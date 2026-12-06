module

public import RKBound.P2.Blocks.TailSetup

/-!
# Phase II, part b: `lem:T4` (proof.tex §5.6, `eq:rec4`)

Blueprint: `notes/p2b_blocks_tails_blueprint.md` §4.3 (T4a–T4e), with interface fixes
* 19 (E5): T4(e) is dropped; T4(d′) is `H3 = 0 → H2 = 0` with no condition on `a_{s,s-1}`
  (proof: if `a_{s,s-1} ≠ 0`, the old T4(d); if `a_{s,s-1} = 0` and `H2 ≠ 0`, the old T4(e) gives
  `c_e = c_{e+1} = 1`, so `ACv = Av` on the tail and eq:pairC gives `(n+2) H2 = 0`);
* 14: T4(b) returns the orthogonality `∀ i < 3, Lmom n (X^i (X - c_e) h) = 0` (`orth_of_rec4`);
* 13: the wrapper `T4_poly` in the callers' form (`Cat`, `IsRight`, `H j = Lmom (n+j) h`).

0-based: the tail is `e, e+1, e+2, e+3`, `s = e+4`; proof.tex's `c_{s-3}, c_{s-2}` are
`nodes a e, nodes a (e+1)`. Helper lemmas added by proof agents must carry the prefix `t4_`.
-/

open Finset BigOperators Polynomial

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ### Helpers (prefix `t4_`) -/

/-- Linearity of `A^t`. -/
theorem t4_iter_lin (a : Tab K) (α β : K) (x y : Vec K) (t : ℕ) :
    (mulA a)^[t] (fun i => α * x i + β * y i) =
      fun i => α * (mulA a)^[t] x i + β * (mulA a)^[t] y i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext i
    simp only [mulA, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Linearity of `dot`. -/
theorem t4_dot_lin (s : ℕ) (u : Vec K) (α β : K) (x y : Vec K) :
    dot s u (fun i => α * x i + β * y i) = α * dot s u x + β * dot s u y := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The word `A^r C A^i` acting on `v`. -/
theorem t4_act_ACA (a : Tab K) (r i : ℕ) (v : Vec K) :
    act a (wA r ++ Letter.C :: wA i) v = (mulA a)^[r] (mulC a ((mulA a)^[i] v)) := by
  rw [act_eq_actG, actG_append, actG_cons_C, actG_wA, actG_wA]; rfl

/-- `eq:rec4`/`eq:rec5` from an expansion `C A^i v = α A^i v + θ A^{i+1} v` on the tail. -/
theorem t4_rec {a : Tab K} {b d v : Vec K} {n s J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n s J H) {i j : ℕ} {α θ : K}
    (hexp : ∀ k < s, mulC a ((mulA a)^[i] v) k =
      α * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k)
    (hij : i + j + 1 ≤ J) :
    (1 - α) * H (i + j) = (θ + (n : K) + (j : K) + 1) * H (i + j + 1) := by
  have h1 := hT.hC i j hij
  have h2 := tail_dot_congr b (tail_iter_congr a (x := mulC a ((mulA a)^[i] v))
    (y := fun k => α * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k) hexp j)
  rw [h2, t4_iter_lin, t4_dot_lin, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    hT.hb (j + i) (by omega), hT.hb (j + (i + 1)) (by omega), Nat.add_comm j i,
    show j + (i + 1) = i + j + 1 by omega] at h1
  linear_combination -h1

/-- TS3 + TS4: on a tail of length `m` with nonzero leads, `C A^i v = c_{e+i} A^i v + θ A^{i+1} v`
on the stages `< e+m` (the coefficients of `A^l v`, `l ≥ i+2`, are killed by `hd`). -/
theorem t4_expC {a : Tab K} {b d v : Vec K} {n e m J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n (e + m) J H) (hJ : m ≤ J + 1) (hv : ∀ i < e, v i = 0)
    (hlead : ∀ l < m, (mulA a)^[l] v (e + l) ≠ 0)
    (hδ : dot (e + m) d ((mulA a)^[m - 1] v) ≠ 0) {i : ℕ} (hi : i + 1 < m) :
    ∃ θ : K, ∀ k < e + m, mulC a ((mulA a)^[i] v) k =
      nodes a (e + i) * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k := by
  have hx : ∀ k < e + i, mulC a ((mulA a)^[i] v) k = 0 := fun k hk => by
    show nodes a k * _ = 0
    rw [mulA_iter_vanish a hv i k hk, mul_zero]
  obtain ⟨κ, hκ, hκi⟩ := tail_tri_expand a hv hlead (by omega : i < m) hx
  have hz : ∀ l ∈ Finset.Ico (i + 1 + 1) m, κ l = 0 := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have h1 := tail_dexp hT hJ hv hκ (r := m - 1 - l) (by omega)
    have h0 : dot (e + m) d ((mulA a)^[m - 1 - l] (mulC a ((mulA a)^[i] v))) = 0 := by
      rw [← t4_act_ACA]
      exact hT.hd _ (by simp; omega)
    rw [h0, show m - 1 - (m - 1 - l) = l by omega] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hδ
  refine ⟨κ (i + 1), fun k hk => ?_⟩
  rw [hκ k hk, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < m),
    Finset.sum_eq_zero (fun l hl => by rw [hz l hl, zero_mul]), add_zero, hκi]
  have hl0 := hlead i (by omega)
  have : mulC a ((mulA a)^[i] v) (e + i) = nodes a (e + i) * (mulA a)^[i] v (e + i) := rfl
  rw [this, mul_div_cancel_right₀ _ hl0]

/-- TS5: paths through a vanishing edge `a_{k+1+t, k+t}`: `b^T A^t C x = c_k b^T A^t x` over
`k+t+2` stages when `x` vanishes below `k`. -/
theorem t4_lastC (a : Tab K) (u x : Vec K) {k t : ℕ} (hx : ∀ i < k, x i = 0) (ht : 1 ≤ t)
    (ha : a (k + 1 + t) (k + t) = 0) :
    dot (k + 1 + t + 1) u ((mulA a)^[t] (mulC a x)) =
      nodes a k * dot (k + 1 + t + 1) u ((mulA a)^[t] x) := by
  have hy : ∀ i < k + 1, (fun i => (1 : K) * mulC a x i + (-nodes a k) * x i) i = 0 := by
    intro i hi
    show 1 * (nodes a i * x i) + -nodes a k * x i = 0
    by_cases h : i < k
    · rw [hx i h]; ring
    · rw [show i = k by omega]; ring
  have ha' : a (k + 1 + t) (k + 1 + t - 1) = 0 := by
    rw [show k + 1 + t - 1 = k + t by omega]; exact ha
  have h0 := tail_iter_last_zero a u _ hy ht ha'
  rw [t4_iter_lin, t4_dot_lin] at h0
  linear_combination h0

section TailLevel

variable [CharZero K] {a : Tab K} {b d v : Vec K} {n e J : ℕ} {H : ℕ → K}

omit [CharZero K] in
/-- **T4(a)**: `H3 ≠ 0` gives nonzero subdiagonal path, `Cv = c_e v + θ Av` on the tail, and
`eq:rec4`. -/
theorem tail4_a (hT : TailData a b d v n (e + 4) J H) (hJ : 3 ≤ J) (hv : ∀ i < e, v i = 0)
    (hds : d (e + 3) ≠ 0) (_hbs : b (e + 3) ≠ 0) (_hcs : nodes a (e + 3) ≠ 1) (h3 : H 3 ≠ 0) :
    a (e + 3) (e + 2) * a (e + 2) (e + 1) * a (e + 1) e * v e ≠ 0 ∧
    ∃ θ : K, (∀ i < e + 4, mulC a v i = nodes a e * v i + θ * mulA a v i) ∧
      ∀ j ≤ 2, (1 - nodes a e) * H j = (θ + (n : K) + (j : K) + 1) * H (j + 1) := by
  have hH3 : dot (e + 4) b ((mulA a)^[3] v) ≠ 0 := by rw [hT.hb 3 hJ]; exact h3
  have hlead : ∀ l < 4, (mulA a)^[l] v (e + l) ≠ 0 :=
    tail_leads_ne a hv (m := 4) (by norm_num) hH3
  have hδ : dot (e + 4) d ((mulA a)^[4 - 1] v) ≠ 0 := by
    have h := tail_dot_last d ((mulA a)^[3] v) (e + 3) (mulA_iter_vanish a hv 3)
    show dot (e + 3 + 1) d ((mulA a)^[3] v) ≠ 0
    rw [h]; exact mul_ne_zero hds (hlead 3 (by norm_num))
  refine ⟨?_, ?_⟩
  · have hlast : dot (e + 4) b ((mulA a)^[3] v) = b (e + 3) * ((mulA a)^[3] v (e + 3)) :=
      tail_dot_last b ((mulA a)^[3] v) (e + 3) (mulA_iter_vanish a hv 3)
    have hp : (mulA a)^[3] v (e + 3) =
        a (e + 3) (e + 2) * a (e + 2) (e + 1) * a (e + 1) e * v e := by
      rw [mulA_iter_lead a hv 3]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, Nat.add_assoc,
        Nat.reduceAdd]
      ring
    rw [hlast, hp] at hH3
    exact right_ne_zero_of_mul hH3
  obtain ⟨θ, hθ⟩ := t4_expC hT (by omega) hv hlead hδ (i := 0) (by norm_num)
  refine ⟨θ, fun k hk => hθ k hk, fun j hj => ?_⟩
  have := t4_rec hT hθ (j := j) (by omega)
  simpa using this

omit [CharZero K] in
/-- **T4(b)**: `H2 H3 ≠ 0` gives `c_e = c_{e+1}`, `Cv = c_e v` on the tail and
`(1 - c_e) H_j = (n+j+1) H_{j+1}`, `j ≤ 2`. -/
theorem tail4_b (hT : TailData a b d v n (e + 4) J H) (hJ : 3 ≤ J) (hv : ∀ i < e, v i = 0)
    (hds : d (e + 3) ≠ 0) (hbs : b (e + 3) ≠ 0) (hcs : nodes a (e + 3) ≠ 1)
    (h2 : H 2 ≠ 0) (h3 : H 3 ≠ 0) :
    nodes a e = nodes a (e + 1) ∧ (∀ i < e + 4, mulC a v i = nodes a e * v i) ∧
      ∀ j ≤ 2, (1 - nodes a e) * H j = ((n : K) + (j : K) + 1) * H (j + 1) := by
  obtain ⟨-, θ, hθ, hrec⟩ := tail4_a hT hJ hv hds hbs hcs h3
  have hH3 : dot (e + 4) b ((mulA a)^[3] v) ≠ 0 := by rw [hT.hb 3 hJ]; exact h3
  have hlead : ∀ l < 4, (mulA a)^[l] v (e + l) ≠ 0 :=
    tail_leads_ne a hv (m := 4) (by norm_num) hH3
  have hδ : dot (e + 4) d ((mulA a)^[4 - 1] v) ≠ 0 := by
    have h := tail_dot_last d ((mulA a)^[3] v) (e + 3) (mulA_iter_vanish a hv 3)
    show dot (e + 3 + 1) d ((mulA a)^[3] v) ≠ 0
    rw [h]; exact mul_ne_zero hds (hlead 3 (by norm_num))
  obtain ⟨μ, hμ⟩ := t4_expC hT (by omega) hv hlead hδ (i := 1) (by norm_num)
  have f0 : (1 - nodes a (e + 1)) * H 1 = (μ + (n : K) + ((0 : ℕ) : K) + 1) * H 2 :=
    t4_rec hT hμ (j := 0) (by omega)
  have f1 : (1 - nodes a (e + 1)) * H 2 = (μ + (n : K) + ((1 : ℕ) : K) + 1) * H 3 :=
    t4_rec hT hμ (j := 1) (by omega)
  have E1 : (1 - nodes a e) * H 1 = (θ + (n : K) + ((1 : ℕ) : K) + 1) * H 2 := hrec 1 (by norm_num)
  have E2 : (1 - nodes a e) * H 2 = (θ + (n : K) + ((2 : ℕ) : K) + 1) * H 3 := hrec 2 (by norm_num)
  push_cast at f0 f1 E1 E2
  have hD1 : (1 - nodes a e) * (H 2 ^ 2 - H 1 * H 3) = H 2 * H 3 := by
    linear_combination H 2 * E2 - H 3 * E1
  have hD2 : (1 - nodes a (e + 1)) * (H 2 ^ 2 - H 1 * H 3) = H 2 * H 3 := by
    linear_combination H 2 * f1 - H 3 * f0
  have hDne : H 2 ^ 2 - H 1 * H 3 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD1; exact mul_ne_zero h2 h3 hD1.symm
  have hce : nodes a e = nodes a (e + 1) := by
    have : (nodes a (e + 1) - nodes a e) * (H 2 ^ 2 - H 1 * H 3) = 0 := by
      linear_combination hD1 - hD2
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hDne)).symm
  have hθ0 : θ = 0 := by
    have hl1 : mulA a v (e + 1) ≠ 0 := hlead 1 (by norm_num)
    have h' : nodes a (e + 1) * v (e + 1) = nodes a e * v (e + 1) + θ * mulA a v (e + 1) :=
      hθ (e + 1) (by omega)
    have : θ * mulA a v (e + 1) = 0 := by
      rw [← hce] at h'; linear_combination -h'
    exact (mul_eq_zero.1 this).resolve_right hl1
  refine ⟨hce, fun i hi => by rw [hθ i hi, hθ0, zero_mul, add_zero], fun j hj => ?_⟩
  have := hrec j hj
  rwa [hθ0, zero_add] at this

/-- **T4(c)**: `H3 ≠ 0`, `H2 = 0` ⇒ `H1 = 0`. -/
theorem tail4_c (hT : TailData a b d v n (e + 4) J H) (hJ : 3 ≤ J) (hv : ∀ i < e, v i = 0)
    (hds : d (e + 3) ≠ 0) (hbs : b (e + 3) ≠ 0) (hcs : nodes a (e + 3) ≠ 1)
    (h3 : H 3 ≠ 0) (h2 : H 2 = 0) : H 1 = 0 := by
  obtain ⟨-, θ, -, hrec⟩ := tail4_a hT hJ hv hds hbs hcs h3
  have E0 : (1 - nodes a e) * H 0 = (θ + (n : K) + ((0 : ℕ) : K) + 1) * H 1 := hrec 0 (by norm_num)
  have E1 : (1 - nodes a e) * H 1 = (θ + (n : K) + ((1 : ℕ) : K) + 1) * H 2 := hrec 1 (by norm_num)
  have E2 : (1 - nodes a e) * H 2 = (θ + (n : K) + ((2 : ℕ) : K) + 1) * H 3 := hrec 2 (by norm_num)
  push_cast at E0 E1 E2
  have hθ3 : θ + (n : K) + 2 + 1 = 0 := by
    rw [h2, mul_zero] at E2; exact (mul_eq_zero.1 E2.symm).resolve_right h3
  by_contra hH1
  have hc : 1 - nodes a e = 0 := by
    have : (1 - nodes a e) * H 1 = 0 := by rw [E1, h2, mul_zero]
    exact (mul_eq_zero.1 this).resolve_right hH1
  have : (θ + (n : K) + 0 + 1) * H 1 = 0 := by rw [← E0, hc, zero_mul]
  have h' := (mul_eq_zero.1 this).resolve_right hH1
  have : (2 : K) = 0 := by linear_combination hθ3 - h'
  exact two_ne_zero this

/-- **T4(d′)** (E5): `H3 = 0` ⇒ `H2 = 0`. -/
public theorem tail4_d (hT : TailData a b d v n (e + 4) J H) (hJ : 3 ≤ J) (hv : ∀ i < e, v i = 0)
    (_hds : d (e + 3) ≠ 0) (hbs : b (e + 3) ≠ 0) (hcs : nodes a (e + 3) ≠ 1)
    (h3 : H 3 = 0) : H 2 = 0 := by
  by_cases ha : a (e + 3) (e + 2) = 0
  · -- E5: this branch forces `c_e = c_{e+1} = 1`, hence `(n+2) H 2 = 0`.
    by_contra h2
    have hC02 : dot (e + 4) b ((mulA a)^[2] (mulC a v)) =
        H 2 - ((n : K) + ((2 : ℕ) : K) + 1) * H 3 := hT.hC 0 2 (by omega)
    have hC11 : dot (e + 4) b ((mulA a)^[1] (mulC a ((mulA a)^[1] v))) =
        H 2 - ((n : K) + ((1 : ℕ) : K) + 1) * H 3 := hT.hC 1 1 (by omega)
    have hC01 : dot (e + 4) b ((mulA a)^[1] (mulC a v)) =
        H 1 - ((n : K) + ((1 : ℕ) : K) + 1) * H 2 := hT.hC 0 1 (by omega)
    have hb1 : dot (e + 4) b ((mulA a)^[1] v) = H 1 := hT.hb 1 (by omega)
    have hb2 : dot (e + 4) b ((mulA a)^[2] v) = H 2 := hT.hb 2 (by omega)
    have hb2' : dot (e + 4) b ((mulA a)^[1] ((mulA a)^[1] v)) = H 2 := hT.hb 2 (by omega)
    have L0 : dot (e + 4) b ((mulA a)^[2] (mulC a v)) =
        nodes a e * dot (e + 4) b ((mulA a)^[2] v) :=
      t4_lastC a b v (k := e) (t := 2) hv (by norm_num) ha
    have L1 : dot (e + 4) b ((mulA a)^[1] (mulC a ((mulA a)^[1] v))) =
        nodes a (e + 1) * dot (e + 4) b ((mulA a)^[1] ((mulA a)^[1] v)) :=
      t4_lastC a b ((mulA a)^[1] v) (k := e + 1) (t := 1) (mulA_iter_vanish a hv 1)
        (by norm_num) ha
    rw [hC02, hb2, h3] at L0
    rw [hC11, hb2', h3] at L1
    have hce : nodes a e = 1 := by
      have : (1 - nodes a e) * H 2 = 0 := by linear_combination L0
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h2)).symm
    have hc1 : nodes a (e + 1) = 1 := by
      have : (1 - nodes a (e + 1)) * H 2 = 0 := by linear_combination L1
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h2)).symm
    have hy : ∀ i < e + 2, (fun i => (1 : K) * mulC a v i + (-1) * v i) i = 0 := by
      intro i hi
      show 1 * (nodes a i * v i) + -1 * v i = 0
      by_cases h : i < e
      · rw [hv i h]; ring
      · rcases (show i = e ∨ i = e + 1 by omega) with h' | h'
        · rw [h', hce]; ring
        · rw [h', hc1]; ring
    have h0 := tail_iter_last_zero a b _ hy (t := 1) (by norm_num)
      (by rw [show e + 2 + 1 - 1 = e + 2 by omega]; exact ha)
    rw [t4_iter_lin, t4_dot_lin] at h0
    have h0' : 1 * dot (e + 4) b ((mulA a)^[1] (mulC a v)) +
        -1 * dot (e + 4) b ((mulA a)^[1] v) = 0 := h0
    rw [hC01, hb1] at h0'
    have hn : (n : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have : ((n : K) + 1 + 1) * H 2 = 0 := by push_cast at h0'; linear_combination -h0'
    exact h2 ((mul_eq_zero.1 this).resolve_left hn)
  · have hA : dot (e + 4) b ((mulA a)^[3] v) =
        b (e + 3) * a (e + 3) (e + 2) * (mulA a)^[2] v (e + 2) :=
      tail_dot_mulA_last a b _ (e + 2) (mulA_iter_vanish a hv 2)
    rw [hT.hb 3 hJ, h3] at hA
    have hy : (mulA a)^[2] v (e + 2) = 0 :=
      (mul_eq_zero.1 hA.symm).resolve_left (mul_ne_zero hbs ha)
    have hCl : dot (e + 4) b (mulC a ((mulA a)^[2] v)) -
        nodes a (e + 3) * dot (e + 4) b ((mulA a)^[2] v) =
        b (e + 2) * (nodes a (e + 2) - nodes a (e + 3)) * (mulA a)^[2] v (e + 2) :=
      tail_dot_mulC_last a b _ (e + 2) (mulA_iter_vanish a hv 2)
    have hC20 : dot (e + 4) b (mulC a ((mulA a)^[2] v)) =
        H 2 - ((n : K) + ((0 : ℕ) : K) + 1) * H 3 := hT.hC 2 0 (by omega)
    rw [hy, mul_zero, hC20, hT.hb 2 (by omega), h3, mul_zero, sub_zero] at hCl
    have : (1 - nodes a (e + 3)) * H 2 = 0 := by linear_combination hCl
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hcs))

end TailLevel

/-- **Fix 14.** The recurrence `(1-c) L_{n+j} h = (n+j+1) L_{n+j+1} h`, `j ≤ 2`, is the
orthogonality of `(t - c) h` to `1, t, t²` against `(1-t)^n`. -/
theorem orth_of_rec4 [CharZero K] (n : ℕ) (c : K) (h : K[X])
    (hrec : ∀ j ≤ 2, (1 - c) * Lmom (n + j) h = ((n : K) + (j : K) + 1) * Lmom (n + (j + 1)) h) :
    ∀ i < 3, Lmom n (X ^ i * (X - C c) * h) = 0 := by
  have hz : ∀ j ≤ 2, Lmom (n + j) ((X - C c) * h) = 0 := by
    intro j hj
    rw [Lmom_X_sub_C_mul, hrec j hj, show n + (j + 1) = n + j + 1 from rfl]
    push_cast; ring
  have hw : ∀ j ≤ 2, Lmom n ((1 - X) ^ j * ((X - C c) * h)) = 0 := by
    intro j hj; rw [Lmom_one_sub_pow_mul, hz j hj, mul_zero]
  intro i hi
  rw [mul_assoc]
  interval_cases i
  · simpa using hw 0 (by norm_num)
  · rw [show (X : K[X]) ^ 1 * ((X - C c) * h) =
        (1 - X) ^ 0 * ((X - C c) * h) - (1 - X) ^ 1 * ((X - C c) * h) by ring,
      map_sub, hw 0 (by norm_num), hw 1 (by norm_num), sub_zero]
  · rw [show (X : K[X]) ^ 2 * ((X - C c) * h) =
        (1 - X) ^ 2 * ((X - C c) * h) - (1 - X) ^ 1 * ((X - C c) * h) -
          (1 - X) ^ 1 * ((X - C c) * h) + (1 - X) ^ 0 * ((X - C c) * h) by ring,
      map_add, map_sub, map_sub, hw 0 (by norm_num), hw 1 (by norm_num), hw 2 (by norm_num)]
    ring

/-- **`lem:T4`** in the callers' form (fixes 13, 14, 19): (b), (c), (d′) with `H j = Lmom (n+j) h`. -/
public theorem T4_poly [CharZero K] {n p s k e : ℕ} {a : Tab K} {b v : Vec K} {h : K[X]}
    (hG : Cat n p s a b) (hb : b (s - 1) ≠ 0) (hc : nodes a (s - 1) ≠ 1) (hR : IsRight a k v h)
    (hv : ∀ i < e, v i = 0) (hs : e + 4 = s) (hk : k + 5 ≤ p) :
    (Lmom (n + 2) h ≠ 0 → Lmom (n + 3) h ≠ 0 →
      nodes a e = nodes a (e + 1) ∧ ∀ i < 3, Lmom n (X ^ i * (X - C (nodes a e)) * h) = 0) ∧
    (Lmom (n + 3) h ≠ 0 → Lmom (n + 2) h = 0 → Lmom (n + 1) h = 0) ∧
    (Lmom (n + 3) h = 0 → Lmom (n + 2) h = 0) := by
  subst hs
  have hT := tailData_of_cat hG hR (by omega)
  have hJ : 3 ≤ p - 2 - k := by omega
  have hb' : b (e + 3) ≠ 0 := hb
  have hc' : nodes a (e + 3) ≠ 1 := hc
  have hd' : defect a (e + 4) n b (e + 3) ≠ 0 := defect_last_ne n hb hc
  refine ⟨fun h2 h3 => ?_, fun h3 h2 => tail4_c hT hJ hv hd' hb' hc' h3 h2,
    fun h3 => tail4_d hT hJ hv hd' hb' hc' h3⟩
  obtain ⟨hce, -, hrec⟩ := tail4_b hT hJ hv hd' hb' hc' h2 h3
  exact ⟨hce, orth_of_rec4 n (nodes a e) h hrec⟩

end RK
