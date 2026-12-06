module

public import RKBound.P2.Weight

/-!
# Phase II, part b: diagonal blocks (proof.tex §5.4: `prop:cut`, `prop:geom`, `prop:supp`)

Blueprint: `notes/p2b_blocks_tails_blueprint.md` §1 (nodes D1–D13), check
`notes/p2b_blocks_tails_blueprint_check.md`. Names (interface fix 18): the blueprint's `mom a r u k`
is part a's `momV a r u k = ∑_{i<r} u_i c_i^k`; its `Wt` is part a's `Wt` (`Wt a r q u :=
IsG (momV a r u) q r a u`); I3 is part a's `Wdim_inj_self` (it covers `r = 2`, so gap E1 does not
arise in Lean); I4 is `lemW`.

0-based: the last stage of an `r`-stage block is index `r-1`; "stages 2..r" is `1 ≤ i < r`.
`x := nodes a (r-1)` is proof.tex's `c_r`, `cutLam a r b` is the `λ` of `eq:cut`.

Helper lemmas added by proof agents must carry the prefix `dg_`.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- `(C - c_r) b`, 0-based: `i ↦ (c_i - c_{r-1}) b_i` (vanishes at index `r-1`). -/
def cshift (a : Tab K) (r : ℕ) (b : Vec K) : Vec K := fun i => (nodes a i - nodes a (r - 1)) * b i

/-- The `λ` of `eq:cut`: `(c_{r-1} - c_r) b_{r-1} / (A^T b)_{r-1}` (proof.tex, 1-based). -/
def cutLam (a : Tab K) (r : ℕ) (b : Vec K) : K :=
  (nodes a (r - 2) - nodes a (r - 1)) * b (r - 2) / peelB a r b (r - 2)

/-- The residual `R_w(u) = u^T (w c) - lam w * m_{|w|+1}(u)` on the first `r` stages. -/
def resid (a : Tab K) (r : ℕ) (u : Vec K) (w : Word) : K :=
  dot r u (wvec a w) - lam w * momV a r u (w.length + 1)

/-- `Wt` is the vanishing of all residuals of length `≤ q-2` (definitional). -/
theorem wt_iff_resid (a : Tab K) (r q : ℕ) (u : Vec K) :
    Wt a r q u ↔ ∀ w : Word, w.length + 2 ≤ q → resid a r u w = 0 := by
  simp only [Wt, IsG, resid, sub_eq_zero]

theorem dg_momV_wC (a : Tab K) (r : ℕ) (u : Vec K) (j : ℕ) :
    momV a r u (j + 1) = dot r u (wvec a (wC j)) := by
  unfold momV; congr 1; funext i; exact (wvec_wC a j i).symm

theorem dg_lam_wC (j : ℕ) : lam (wC j : Word) = (1 : K) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show wC (j + 1) = Letter.C :: wC j from rfl]; simp only [lam]; exact ih

theorem dg_lam_A (w : Word) : lam (Letter.A :: w) = (lam w : K) / ((w.length : K) + 2) := by
  simp only [lam]

/-- **D1.** Residuals after one `A^T`. -/
theorem resid_peel (a : Tab K) (r : ℕ) (b : Vec K) (w : Word) :
    resid a (r - 1) (peelB a r b) w =
      resid a r b (Letter.A :: w) - lam w * resid a r b (Letter.A :: wC w.length) := by
  unfold resid
  rw [dg_momV_wC a (r - 1) (peelB a r b) w.length, ← dot_mulA, ← dot_mulA, ← wvec_cons_A,
    ← wvec_cons_A, dg_lam_A, dg_lam_A, dg_lam_wC]
  simp only [List.length_cons, List.length_replicate]
  ring

/-- **D2.** Residuals after `C - g`. -/
theorem resid_shift (a : Tab K) (r : ℕ) (b : Vec K) (g : K) (w : Word) :
    resid a r (fun i => (nodes a i - g) * b i) w =
      resid a r b (Letter.C :: w) - g * resid a r b w := by
  have e1 : dot r (fun i => (nodes a i - g) * b i) (wvec a w) =
      dot r b (wvec a (Letter.C :: w)) - g * dot r b (wvec a w) := by
    rw [wvec_cons_C]; simp only [dot, mulC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ k, momV a r (fun i => (nodes a i - g) * b i) k =
      momV a r b (k + 1) - g * momV a r b k := by
    intro k; simp only [momV, dot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold resid; rw [e1, e2]; simp only [lam, List.length_cons]; ring

/-- **D3.** A vector vanishing at index `r-1` sees only `r-1` stages. -/
theorem dot_pred_of_last {r : ℕ} {x : Vec K} (hx : x (r - 1) = 0) (v : Vec K) :
    dot r x v = dot (r - 1) x v := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rfl
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hx ⊢
    unfold dot
    rw [Finset.sum_range_succ, hx, zero_mul, add_zero]

theorem cshift_last (a : Tab K) (r : ℕ) (b : Vec K) : cshift a r b (r - 1) = 0 := by
  simp [cshift]

/-- `(A^T b)_{r-1} = b_r a_{r,r-1}` (proof.tex, 1-based). -/
theorem peelB_pred (a : Tab K) {r : ℕ} (hr : 2 ≤ r) (b : Vec K) :
    peelB a r b (r - 2) = b (r - 1) * a (r - 1) (r - 2) := by
  unfold peelB
  rw [Finset.sum_eq_single (r - 1)]
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exfalso; omega
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩) h

/-- **D4** (`prop:cut`(b), first half): `A^T b` restricted to `r-1` stages lies in `W_{q-1}`. -/
theorem wt_peel {a : Tab K} {r q : ℕ} {b : Vec K} (h : Wt a r q b) :
    Wt a (r - 1) (q - 1) (peelB a r b) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · intro w hw; omega
  · have h' : Wt a r ((q - 1) + 1) b := by rwa [Nat.sub_add_cancel hq]
    refine (Wt.peelB h').trunc (Nat.sub_le r 1) fun i hi1 hi2 => ?_
    have hi : i = r - 1 := by omega
    subst hi
    exact peelB_last a r b

/-- **D4**, moments: `m_j(A^T b) = m_{j+1}(b)/(j+1)`. -/
theorem momV_peel {a : Tab K} {r q : ℕ} {b : Vec K} (h : Wt a r q b) {j : ℕ} (hj : 1 ≤ j)
    (hjq : j + 2 ≤ q) :
    momV a (r - 1) (peelB a r b) j = momV a r b (j + 1) / ((j : K) + 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have e := h (Letter.A :: wC j') (by simp only [List.length_cons, List.length_replicate]; omega)
  rw [dg_momV_wC a (r - 1) (peelB a r b) j', ← dot_mulA, ← wvec_cons_A, e, dg_lam_A, dg_lam_wC]
  simp only [List.length_cons, List.length_replicate]
  push_cast
  ring

/-- **D5** (`prop:cut`(b), second half): `(C - c_r) b` restricted to `r-1` stages lies in `W_{q-1}`. -/
theorem wt_cshift {a : Tab K} {r q : ℕ} {b : Vec K} (h : Wt a r q b) :
    Wt a (r - 1) (q - 1) (cshift a r b) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · intro w hw; omega
  · have hs := IsG.shiftC h (nodes a (r - 1))
    have hm : momV a r (cshift a r b) =
        fun k => momV a r b (k + 1) - nodes a (r - 1) * momV a r b k := by
      funext k
      unfold momV dot cshift
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hW : Wt a r (q - 1) (cshift a r b) := by
      unfold Wt; rw [hm]; exact hs
    refine hW.trunc (Nat.sub_le r 1) fun i hi1 hi2 => ?_
    have hi : i = r - 1 := by omega
    subst hi
    exact cshift_last a r b

/-- **D5**, moments (no hypothesis). -/
theorem momV_cshift (a : Tab K) (r : ℕ) (b : Vec K) (j : ℕ) :
    momV a (r - 1) (cshift a r b) j = momV a r b (j + 1) - nodes a (r - 1) * momV a r b j := by
  rw [momV, ← dot_pred_of_last (cshift_last a r b)]
  unfold momV dot cshift
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **D6.** A vector vanishing on stages `1..r-1` (0-based) has zero moments `m_k`, `k ≥ 1`. -/
theorem momV_eq_zero_of_P {a : Tab K} {r : ℕ} {u : Vec K}
    (hu : ∀ i, 1 ≤ i → i < r → u i = 0) {k : ℕ} (hk : 1 ≤ k) : momV a r u k = 0 := by
  unfold momV dot
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [nodes_zero, zero_pow (show k ≠ 0 by omega), mul_zero]
  · rw [hu i hi0 hi, zero_mul]

/-- **D7** (`prop:cut`(c), first claim): `(A^T b)_{r-1} ≠ 0` (1-based) if some `m_j ≠ 0`,
`2 ≤ j ≤ r-1`. -/
theorem peel_last_ne [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 3 ≤ r)
    (hW : Wt a r r b) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j ≤ r - 1) (hm : momV a r b j ≠ 0) :
    peelB a r b (r - 2) ≠ 0 := by
  intro h0
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hW1 : Wt a (r - 1) (r - 1) (peelB a r b) := wt_peel hW
  have hz := Wdim_inj_self (hI.mono (Nat.sub_le r 1)) hW1
    (by rw [show r - 1 - 1 = r - 2 by omega]; exact h0)
  have h1 := momV_eq_zero_of_P (a := a) hz (k := j') (by omega)
  rw [momV_peel hW (j := j') (by omega) (by omega)] at h1
  rcases div_eq_zero_iff.1 h1 with h | h
  · exact hm h
  · exact (show ((j' : K) + 1) ≠ 0 by exact_mod_cast Nat.succ_ne_zero j') h

/-- **D8** (`eq:cut`, vector part): `(c_i - c_r) b_i = λ (A^T b)_i` on stages `2..r`. -/
theorem cut_vec [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 3 ≤ r)
    (hW : Wt a r r b) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j ≤ r - 1) (hm : momV a r b j ≠ 0) :
    ∀ i, 1 ≤ i → i < r → (nodes a i - nodes a (r - 1)) * b i = cutLam a r b * peelB a r b i := by
  have hP := peel_last_ne hI hr hW hj2 hjr hm
  have hW1 : Wt a (r - 1) (r - 1)
      (peelB a r b (r - 2) • cshift a r b - cshift a r b (r - 2) • peelB a r b) :=
    ((wt_cshift hW).smul _).sub ((wt_peel hW).smul _)
  have hz := Wdim_inj_self (hI.mono (Nat.sub_le r 1)) hW1 (by
    rw [show r - 1 - 1 = r - 2 by omega]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  intro i hi1 hir
  by_cases hlt : i < r - 1
  · have h := hz i hi1 hlt
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cshift] at h
    unfold cutLam
    rw [div_mul_eq_mul_div, eq_div_iff hP]
    linear_combination h
  · rw [show i = r - 1 by omega, sub_self, zero_mul, peelB_last, mul_zero]

/-- **D9** (`eq:cut`, moment part): `(j+1) c_r m_j = (j+1-λ) m_{j+1}` for `1 ≤ j ≤ r-2`. -/
theorem cut_mom [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 3 ≤ r)
    (hW : Wt a r r b) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j ≤ r - 1) (hm : momV a r b j ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r - 2) :
    ((k : K) + 1) * nodes a (r - 1) * momV a r b k =
      ((k : K) + 1 - cutLam a r b) * momV a r b (k + 1) := by
  have hv := cut_vec hI hr hW hj2 hjr hm
  have e : momV a (r - 1) (cshift a r b) k = cutLam a r b * momV a (r - 1) (peelB a r b) k := by
    unfold momV dot; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [nodes_zero, zero_pow (show k ≠ 0 by omega), mul_zero]
    · simp only [cshift]; rw [hv i hi0 (by omega)]; ring
  rw [momV_cshift, momV_peel hW hk1 (by omega)] at e
  have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← mul_div_assoc, eq_div_iff hk] at e
  linear_combination (-1 : K) * e

theorem dg_lam_wA_ne [CharZero K] (t : ℕ) : (lam (wA t) : K) ≠ 0 := by
  induction t with
  | zero => show (lam ([] : Word) : K) ≠ 0; simp [lam]
  | succ t ih =>
    rw [show wA (t + 1) = Letter.A :: wA t from rfl]
    simp only [lam, List.length_replicate]
    exact div_ne_zero ih (by exact_mod_cast (show t + 2 ≠ 0 by omega))

/-- **D10.** `m_{r-1} ≠ 0` forces `(A^T b)_{r-1} ≠ 0` (1-based), via the word `A^{r-2}`. -/
theorem peel_last_ne_of_top [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hr : 2 ≤ r)
    (hW : Wt a r r b) (hm : momV a r b (r - 1) ≠ 0) : peelB a r b (r - 2) ≠ 0 := by
  intro h0
  have e := hW (wA (r - 2)) (by simp only [List.length_replicate]; omega)
  have hy : ∀ j < 0 + (r - 2), (mulA a)^[r - 2] (fun _ => (1 : K)) j = 0 :=
    mulA_iter_vanish a (fun j hj => absurd hj (Nat.not_lt_zero _)) (r - 2)
  have e2 : dot r b (wvec a (wA (r - 2))) = 0 := by
    rw [wvec, act_eq_actG, actG_wA, nodes, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', dot_mulA]
    unfold dot
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi2 : i < r - 2
    · rw [hy i (by omega), mul_zero]
    · rw [show i = r - 2 by omega, h0, zero_mul]
  rw [e2, show (wA (r - 2)).length + 1 = r - 1 by simp only [List.length_replicate]; omega] at e
  rcases mul_eq_zero.1 e.symm with h | h
  · exact dg_lam_wA_ne (r - 2) h
  · exact hm h

theorem dg_peel_mom_ne [CharZero K] {a : Tab K} {r q : ℕ} {b : Vec K} (hW : Wt a r q b) {j : ℕ}
    (hj : 1 ≤ j) (hjq : j + 2 ≤ q) (hm : momV a r b (j + 1) ≠ 0) :
    momV a (r - 1) (peelB a r b) j ≠ 0 := by
  rw [momV_peel hW hj hjq]
  exact div_ne_zero hm (by exact_mod_cast Nat.succ_ne_zero j)

/-- D9 for the peeled vector `A^T b` on `r-1` stages, written in the moments of `b`. -/
theorem dg_cut_mom_peel [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 4 ≤ r)
    (hW : Wt a r r b) {j : ℕ} (hj2 : 2 ≤ j) (hjr : j ≤ r - 2) (hm : momV a r b (j + 1) ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r - 3) :
    ((k : K) + 2) * nodes a (r - 2) * momV a r b (k + 1) =
      ((k : K) + 1 - cutLam a (r - 1) (peelB a r b)) * momV a r b (k + 1 + 1) := by
  have h := cut_mom (hI.mono (Nat.sub_le r 1)) (by omega) (wt_peel hW) hj2 (by omega)
    (dg_peel_mom_ne hW (by omega) (by omega) hm) hk1 (by omega)
  rw [show r - 1 - 1 = r - 2 by omega, momV_peel hW hk1 (by omega),
    momV_peel hW (j := k + 1) (by omega) (by omega)] at h
  have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (((k + 1 : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hk hk2] at h
  apply mul_right_cancel₀ hk
  push_cast at h
  linear_combination h

/-- **D11** (core of `prop:geom`). -/
theorem geom_step [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 5 ≤ r)
    (hW : Wt a r r b) (hm : ∀ j, 1 ≤ j → j ≤ r - 1 → momV a r b j ≠ 0) :
    cutLam a r b = 0 ∧ nodes a (r - 1) ≠ 0 ∧ nodes a (r - 2) = nodes a (r - 1) ∧
      cutLam a (r - 1) (peelB a r b) = cutLam a r b - 1 := by
  have hm2 : momV a r b 2 ≠ 0 := hm 2 (by norm_num) (by omega)
  have hm3 : momV a r b 3 ≠ 0 := hm 3 (by norm_num) (by omega)
  have hm4 : momV a r b 4 ≠ 0 := hm 4 (by norm_num) (by omega)
  have E1 := cut_mom hI (by omega) hW (j := 2) le_rfl (by omega) hm2 (k := 2) (by norm_num)
    (by omega)
  have E2 := cut_mom hI (by omega) hW (j := 2) le_rfl (by omega) hm2 (k := 3) (by norm_num)
    (by omega)
  have E3 := dg_cut_mom_peel hI (by omega) hW (j := 2) le_rfl (by omega) hm3 (k := 1) le_rfl
    (by omega)
  have E4 := dg_cut_mom_peel hI (by omega) hW (j := 2) le_rfl (by omega) hm3 (k := 2)
    (by norm_num) (by omega)
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] at E1 E2 E3 E4
  have hD : nodes a (r - 1) * (4 * momV a r b 3 ^ 2 - 3 * momV a r b 2 * momV a r b 4) =
      momV a r b 3 * momV a r b 4 := by
    linear_combination momV a r b 3 * E2 - momV a r b 4 * E1
  have hDy : nodes a (r - 2) * (4 * momV a r b 3 ^ 2 - 3 * momV a r b 2 * momV a r b 4) =
      momV a r b 3 * momV a r b 4 := by
    linear_combination momV a r b 3 * E4 - momV a r b 4 * E3
  have h34 : momV a r b 3 * momV a r b 4 ≠ 0 := mul_ne_zero hm3 hm4
  have hDne : 4 * momV a r b 3 ^ 2 - 3 * momV a r b 2 * momV a r b 4 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD; exact h34 hD.symm
  have hxy : nodes a (r - 2) = nodes a (r - 1) := mul_right_cancel₀ hDne (hDy.trans hD.symm)
  have hx : nodes a (r - 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hD; exact h34 hD.symm
  have hmu : cutLam a (r - 1) (peelB a r b) = cutLam a r b - 1 := by
    rw [hxy] at E3
    have h : (cutLam a (r - 1) (peelB a r b) - (cutLam a r b - 1)) * momV a r b 3 = 0 := by
      linear_combination E3 - E1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hm3)
  have hP := peel_last_ne hI (by omega) hW (j := 2) le_rfl (by omega) hm2
  have hv := cut_vec hI (by omega) hW (j := 2) le_rfl (by omega) hm2 (r - 2) (by omega) (by omega)
  rw [hxy, sub_self, zero_mul] at hv
  exact ⟨(mul_eq_zero.1 hv.symm).resolve_right hP, hx, hxy, hmu⟩

/-- **D12** (`prop:geom`): all moments `m_1..m_{r-1}` nonzero forces `r = 5` and geometric
moments with ratio `c_5` (1-based). -/
theorem diag_geom [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 5 ≤ r)
    (hW : Wt a r r b) (hm : ∀ j, 1 ≤ j → j ≤ r - 1 → momV a r b j ≠ 0) :
    r = 5 ∧ nodes a 4 ≠ 0 ∧ ∀ j, 1 ≤ j → j ≤ 3 → momV a r b (j + 1) = nodes a 4 * momV a r b j := by
  obtain ⟨hlam, hx, -, hmu⟩ := geom_step hI hr hW hm
  have hr5 : r = 5 := by
    by_contra hne
    have hm' : ∀ j, 1 ≤ j → j ≤ r - 1 - 1 → momV a (r - 1) (peelB a r b) j ≠ 0 := fun j h1 h2 =>
      dg_peel_mom_ne hW h1 (by omega) (hm (j + 1) (by omega) (by omega))
    obtain ⟨hlam', -, -, -⟩ := geom_step (hI.mono (Nat.sub_le r 1)) (by omega) (wt_peel hW) hm'
    rw [hmu, hlam] at hlam'
    norm_num at hlam'
  have h4 : r - 1 = 4 := by omega
  rw [h4] at hx
  refine ⟨hr5, hx, fun j h1 h3 => ?_⟩
  have e := cut_mom hI (by omega) hW (j := 2) le_rfl (by omega) (hm 2 (by norm_num) (by omega))
    (k := j) h1 (by omega)
  rw [hlam, sub_zero, h4] at e
  have hj : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  apply mul_left_cancel₀ hj
  linear_combination (-1 : K) * e

/-- **D13** (`prop:supp`): the support `S = {j ∈ [1, r-1] : m_j ≠ 0}` is in `{1,2}` (i), in
`{1, r-1}` (ii), or `r = 5` and the moments are geometric with ratio `c_5 ≠ 0` (iii). -/
public theorem diag_supp [CharZero K] {a : Tab K} {r : ℕ} {b : Vec K} (hI : Irred a r) (hr : 5 ≤ r)
    (hW : Wt a r r b) :
    (∀ j, 3 ≤ j → j ≤ r - 1 → momV a r b j = 0) ∨
    (∀ j, 2 ≤ j → j ≤ r - 2 → momV a r b j = 0) ∨
    (r = 5 ∧ nodes a 4 ≠ 0 ∧ momV a r b 1 ≠ 0 ∧
      ∀ j, 1 ≤ j → j ≤ 3 → momV a r b (j + 1) = nodes a 4 * momV a r b j) := by
  by_cases hA : ∀ j, 2 ≤ j → j ≤ r - 1 → momV a r b j = 0
  · exact Or.inl fun j h3 hj => hA j (by omega) hj
  push Not at hA
  obtain ⟨j0, hj02, hj0r, hj0⟩ := hA
  have hD9 : ∀ k, 1 ≤ k → k ≤ r - 2 → ((k : K) + 1) * nodes a (r - 1) * momV a r b k =
      ((k : K) + 1 - cutLam a r b) * momV a r b (k + 1) :=
    fun k hk1 hkr => cut_mom hI (by omega) hW hj02 hj0r hj0 hk1 hkr
  have hP := peel_last_ne hI (by omega) hW hj02 hj0r hj0
  have hv := cut_vec hI (by omega) hW hj02 hj0r hj0 (r - 2) (by omega) (by omega)
  by_cases hx : nodes a (r - 1) = 0
  · -- `x = 0`: `(k - λ) m_k = 0` for `k ∈ [2, r-1]`
    obtain ⟨j1, rfl⟩ : ∃ j1, j0 = j1 + 1 := ⟨j0 - 1, by omega⟩
    have hz : ∀ k, 2 ≤ k → k ≤ r - 1 → ((k : K) - cutLam a r b) * momV a r b k = 0 := by
      intro k hk2 hkr
      obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
      have e := hD9 k1 (by omega) (by omega)
      rw [hx, mul_zero, zero_mul] at e
      push_cast
      linear_combination (-1 : K) * e
    have hlam : cutLam a r b = ((j1 + 1 : ℕ) : K) := by
      rcases mul_eq_zero.1 (hz (j1 + 1) hj02 hj0r) with h | h
      · exact (sub_eq_zero.1 h).symm
      · exact absurd h hj0
    have hoth : ∀ k, 2 ≤ k → k ≤ r - 1 → k ≠ j1 + 1 → momV a r b k = 0 := by
      intro k hk2 hkr hne
      rcases mul_eq_zero.1 (hz k hk2 hkr) with h | h
      · rw [hlam, sub_eq_zero] at h
        exact absurd (by exact_mod_cast h) hne
      · exact h
    by_cases hj2 : j1 + 1 = 2
    · exact Or.inl fun j h3 hj => hoth j (by omega) hj (by omega)
    by_cases hjr : j1 + 1 = r - 1
    · exact Or.inr (Or.inl fun j h2 hj => hoth j h2 (by omega) (by omega))
    exfalso
    have hu := dg_cut_mom_peel hI (by omega) hW (j := j1) (by omega) (by omega) hj0 (k := j1)
      (by omega) (by omega)
    rw [hoth (j1 + 1 + 1) (by omega) (by omega) (by omega), mul_zero] at hu
    have hy : nodes a (r - 2) = 0 := by
      rcases mul_eq_zero.1 hu with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' (by exact_mod_cast (show j1 + 2 ≠ 0 by omega))
        · exact h'
      · exact absurd h hj0
    rw [hy, hx, sub_self, zero_mul, hlam] at hv
    rcases mul_eq_zero.1 hv.symm with h | h
    · exact (show ((j1 + 1 : ℕ) : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero j1) h
    · exact hP h
  · -- `x ≠ 0`
    have hdown : ∀ k, 1 ≤ k → k ≤ r - 2 → momV a r b (k + 1) = 0 → momV a r b k = 0 := by
      intro k hk1 hkr h0
      have e := hD9 k hk1 hkr
      rw [h0, mul_zero] at e
      rcases mul_eq_zero.1 e with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' (by exact_mod_cast Nat.succ_ne_zero k)
        · exact absurd h' hx
      · exact h
    by_cases hQ : momV a r b (r - 2) = 0
    · refine Or.inr (Or.inl fun j h2 hj => ?_)
      have key : ∀ d, ∀ j, 1 ≤ j → j + d = r - 2 → momV a r b j = 0 := by
        intro d
        induction d with
        | zero => intro j _ hj; rw [show j = r - 2 by omega]; exact hQ
        | succ d ih =>
          intro j hj1 hj
          exact hdown j hj1 (by omega) (ih (j + 1) (by omega) (by omega))
      exact key (r - 2 - j) j (by omega) (by omega)
    · have hR : momV a r b (r - 1) ≠ 0 := by
        intro h0
        exact hQ (hdown (r - 2) (by omega) le_rfl (by rw [show r - 2 + 1 = r - 1 by omega]; exact h0))
      have hR' : momV a r b (r - 2 + 1) ≠ 0 := by rw [show r - 2 + 1 = r - 1 by omega]; exact hR
      have b1 := hD9 (r - 2) (by omega) le_rfl
      have b2 := hD9 (r - 3) (by omega) (by omega)
      have u1 := dg_cut_mom_peel hI (by omega) hW (j := r - 2) (by omega) le_rfl hR' (k := r - 3)
        (by omega) le_rfl
      have u2 := dg_cut_mom_peel hI (by omega) hW (j := r - 2) (by omega) le_rfl hR' (k := r - 4)
        (by omega) (by omega)
      rw [show r - 2 + 1 = r - 1 by omega] at b1
      rw [show r - 3 + 1 = r - 2 by omega] at b2
      rw [show r - 3 + 1 + 1 = r - 1 by omega, show r - 3 + 1 = r - 2 by omega] at u1
      rw [show r - 4 + 1 + 1 = r - 2 by omega, show r - 4 + 1 = r - 3 by omega] at u2
      have hc : ∀ t : ℕ, t ≤ r → ((r - t : ℕ) : K) = (r : K) - (t : K) :=
        fun t ht => Nat.cast_sub ht
      rw [hc 2 (by omega)] at b1
      rw [hc 3 (by omega)] at b2 u1
      rw [hc 4 (by omega)] at u2
      simp only [Nat.cast_ofNat] at b1 b2 u1 u2
      set x := nodes a (r - 1) with hxdef
      set y := nodes a (r - 2) with hydef
      set P := momV a r b (r - 3) with hPdef
      set Q := momV a r b (r - 2) with hQdef
      set R := momV a r b (r - 1) with hRdef
      have hD : x * (((r : K) - 1) * Q ^ 2 - ((r : K) - 2) * P * R) = Q * R := by
        linear_combination Q * b1 - R * b2
      have hDy : y * (((r : K) - 1) * Q ^ 2 - ((r : K) - 2) * P * R) = Q * R := by
        linear_combination Q * u1 - R * u2
      have hQR : Q * R ≠ 0 := mul_ne_zero hQ hR
      have hDne : ((r : K) - 1) * Q ^ 2 - ((r : K) - 2) * P * R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hD; exact hQR hD.symm
      have hxy : y = x := mul_right_cancel₀ hDne (hDy.trans hD.symm)
      rw [hxy, sub_self, zero_mul] at hv
      have hlam : cutLam a r b = 0 := (mul_eq_zero.1 hv.symm).resolve_right hP
      have hup : ∀ k, 1 ≤ k → k ≤ r - 2 → momV a r b (k + 1) = x * momV a r b k := by
        intro k hk1 hkr
        have e := hD9 k hk1 hkr
        rw [hlam, sub_zero] at e
        have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        apply mul_left_cancel₀ hk
        linear_combination (-1 : K) * e
      have hall : ∀ j, 1 ≤ j → j ≤ r - 1 → momV a r b j ≠ 0 := by
        have key : ∀ d, ∀ j, 1 ≤ j → j + d = r - 1 → momV a r b j = 0 → R = 0 := by
          intro d
          induction d with
          | zero => intro j _ hj h0; rw [show j = r - 1 by omega] at h0; exact h0
          | succ d ih =>
            intro j hj1 hj h0
            exact ih (j + 1) (by omega) (by omega) (by rw [hup j hj1 (by omega), h0, mul_zero])
        intro j h1 h2 h0
        exact hR (key (r - 1 - j) j h1 (by omega) h0)
      obtain ⟨hr5, h4, hg⟩ := diag_geom hI hr hW hall
      exact Or.inr (Or.inr ⟨hr5, h4, hall 1 le_rfl (by omega), hg⟩)

end RK
