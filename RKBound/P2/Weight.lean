module

public import RKBound.P2.Irred

@[expose] public section

/-!
# Phase II, part a: the weight spaces `W_q(A_{1:r})` (proof.tex §5.3, `lem:W`, `cor:Wdim`)

Blueprint: `p2a_tools_blueprint.md` nodes 62–66; names fixed by interface fixes 1, 18:
* `momV a r u k = u^T C^k 1 = ∑_{i<r} u_i c_i^k` (p2b's `mom`; renamed because `RK.B85.mom` exists);
  for `k ≥ 1` this is proof.tex's `m_k(u) = u^T C^{k-1} c`;
* `Wt a r q u := IsG (momV a r u) q r a u` (p2b's `Wt`: `u ∈ W_q(A_{1:r})`);
* `InW a r q u` is p2a's form of the same condition, `Wt_iff`;
* `PW a r q = P W_q(A_{1:r}) ⊆ K^{r-1}`.

`lemW` (p2b's I4) and `Wdim_inj` (p2b's I3 for `q = r`, `Wdim_inj_self`; it covers `r = 2`, which
settles p2b's E1) need no lower bounds on `r`, `q` (the conclusions are vacuous for `r ≤ 1`).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- `momV a r u k = ∑_{i<r} u_i c_i^k` (p2b's `mom a r u k`). -/
def momV (a : Tab K) (r : ℕ) (u : Vec K) (k : ℕ) : K := dot r u (fun i => nodes a i ^ k)

/-- `u ∈ W_q(A_{1:r})`: `(A_{1:r}, u)` is a point of `G(ω; q, r)` with `ω`'s moments those of `u`. -/
def Wt (a : Tab K) (r q : ℕ) (u : Vec K) : Prop := IsG (momV a r u) q r a u

/-- p2a's form of `Wt` (proof.tex: `u^T w c = λ_w m_{|w|+1}(u)`, `m_k(u) = u^T C^{k-1} c`). -/
def InW (a : Tab K) (r q : ℕ) (u : Vec K) : Prop :=
  ∀ w : Word, w.length + 2 ≤ q → dot r u (wvec a w) = lam w * dot r u (wvec a (wC w.length))

/-- `P W_q(A_{1:r})`. -/
def PW (a : Tab K) (r q : ℕ) : Submodule K (Fin (r - 1) → K) :=
  Submodule.span K (projP r '' {u | Wt a r q u})

theorem wvec_wC (a : Tab K) (j i : ℕ) : wvec a (wC j) i = nodes a i ^ (j + 1) := by
  induction j with
  | zero => simp [wvec, act]
  | succ j ih =>
    rw [show wC (j + 1) = Letter.C :: wC j from rfl, wvec_cons_C]
    simp only [mulC, ih]; ring

theorem paW_lam_wC (j : ℕ) : lam (wC j : Word) = (1 : K) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show wC (j + 1) = Letter.C :: wC j from rfl]; simp only [lam]; exact ih

theorem paW_lam_A (w : Word) : lam (Letter.A :: w) = (lam w : K) / ((w.length : K) + 2) := by
  simp only [lam]

theorem paW_momV_wC (a : Tab K) (r : ℕ) (u : Vec K) (j : ℕ) :
    momV a r u (j + 1) = dot r u (wvec a (wC j)) := by
  unfold momV; congr 1; funext i; exact (wvec_wC a j i).symm

theorem paW_dot_add_left (s : ℕ) (b b' v : Vec K) : dot s (b + b') v = dot s b v + dot s b' v := by
  unfold dot; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem paW_momV_add (a : Tab K) (r : ℕ) (u u' : Vec K) :
    momV a r (u + u') = momV a r u + momV a r u' := by
  funext k; simp only [momV, Pi.add_apply]; exact paW_dot_add_left r u u' _

theorem paW_momV_smul (a : Tab K) (r : ℕ) (u : Vec K) (c : K) :
    momV a r (c • u) = c • momV a r u := by
  funext k; simp only [momV, Pi.smul_apply, smul_eq_mul]; exact dotG_smul_left r u _ c

theorem paW_momV_sub (a : Tab K) (r : ℕ) (u u' : Vec K) :
    momV a r (u - u') = momV a r u - momV a r u' := by
  funext k; simp only [momV, Pi.sub_apply]; exact dotG_sub_left r u u' _

theorem Wt_iff (a : Tab K) (r q : ℕ) (u : Vec K) : Wt a r q u ↔ InW a r q u := by
  have e : ∀ j, dot r u (wvec a (wC j)) = momV a r u (j + 1) := fun j => by
    unfold momV; congr 1; funext i; exact wvec_wC a j i
  simp only [Wt, IsG, InW, e]

/-- p2b's I0: a point of `G(ω; p, r)` lies in `W_p(A_{1:r})`, with moments those of `ω`. -/
theorem IsG.wt {m : ℕ → K} {p r : ℕ} {a : Tab K} {b : Vec K} (hG : IsG m p r a b) : Wt a r p b := by
  intro w hw
  rw [hG w hw, paW_momV_wC, hG (wC w.length) (by simpa using hw), paW_lam_wC, one_mul,
    List.length_replicate]

theorem IsG.momV_eq {m : ℕ → K} {p r : ℕ} {a : Tab K} {b : Vec K} (hG : IsG m p r a b) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ p) : momV a r b k = m k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [paW_momV_wC, hG (wC j) (by simp; omega), paW_lam_wC, one_mul, List.length_replicate]

theorem Wt.mono {a : Tab K} {r q q' : ℕ} {u : Vec K} (h : Wt a r q u) (hq : q' ≤ q) : Wt a r q' u :=
  IsG.mono h hq

theorem Wt.add {a : Tab K} {r q : ℕ} {u u' : Vec K} (h : Wt a r q u) (h' : Wt a r q u') :
    Wt a r q (u + u') := by
  unfold Wt; rw [paW_momV_add]; exact IsG.add h h'

theorem Wt.smul {a : Tab K} {r q : ℕ} {u : Vec K} (h : Wt a r q u) (c : K) : Wt a r q (c • u) := by
  unfold Wt; rw [paW_momV_smul]; exact IsG.smul h c

theorem Wt.sub {a : Tab K} {r q : ℕ} {u u' : Vec K} (h : Wt a r q u) (h' : Wt a r q u') :
    Wt a r q (u - u') := by
  unfold Wt; rw [paW_momV_sub]; exact IsG.sub h h'

/-- Truncation of a weight vector that vanishes on stages `r'+1..r`. -/
theorem Wt.trunc {a : Tab K} {r r' q : ℕ} {u : Vec K} (h : Wt a r q u) (hr : r' ≤ r)
    (hu : ∀ i, r' ≤ i → i < r → u i = 0) : Wt a r' q u := by
  have e : momV a r u = momV a r' u := by
    funext k; unfold momV; exact dot_trunc hr hu _
  unfold Wt; rw [← e]; exact IsG.trunc h hr hu

/-- `A^T u ∈ W_q` for `u ∈ W_{q+1}` (node 63, on the same `r` stages). -/
theorem Wt.peelB {a : Tab K} {r q : ℕ} {u : Vec K} (h : Wt a r (q + 1) u) : Wt a r q (RK.peelB a r u) := by
  intro w hw
  have h1 := h (Letter.A :: w) (by simp; omega)
  have h2 := h (Letter.A :: wC w.length) (by simp; omega)
  rw [wvec_cons_A, ← dot_peelB] at h1 h2
  rw [paW_momV_wC, h1, h2, paW_lam_A, paW_lam_A, paW_lam_wC]
  simp only [List.length_cons, List.length_replicate]
  ring

/-- `C u ∈ W_q` for `u ∈ W_{q+1}` (node 63). -/
theorem Wt.mulC {a : Tab K} {r q : ℕ} {u : Vec K} (h : Wt a r (q + 1) u) :
    Wt a r q (mulCv (nodes a) u) := by
  intro w hw
  have h1 := h (Letter.C :: w) (by simp; omega)
  have e1 : dot r (mulCv (nodes a) u) (wvec a w) = dot r u (wvec a (Letter.C :: w)) := by
    rw [wvec_cons_C]; unfold dot RK.mulC mulCv
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : momV a r (mulCv (nodes a) u) (w.length + 1) = momV a r u (w.length + 2) := by
    unfold momV dot
    exact Finset.sum_congr rfl fun i _ => by simp only [mulCv]; ring
  rw [e1, h1, e2]
  simp only [lam, List.length_cons]

/-! ## Characteristic-zero versions of lem:W and cor:Wdim

`lemW`, `Wdim_inj` as stated (over an arbitrary field) are false in characteristic 2: over `ZMod 2`,
the tableau with `a 1 0 = 1`, `a 2 1 = 1` (other entries 0) is irreducible on 2 and 3 stages, and
`u = e_1` (`u 1 = 1`, else 0) satisfies `Wt a 2 3 u` and `Wt a 3 3 u`, since `lam [A] = 1/2 = 0` there.
The proofs below use `lam (A :: wC j) = 1/(j+2) ≠ 0`, i.e. `CharZero K`. -/

theorem paW_dot_wC_zero {a : Tab K} {n : ℕ} {x : Vec K} (hx : ∀ i, 1 ≤ i → i < n + 1 → x i = 0)
    (j : ℕ) : dot (n + 1) x (wvec a (wC j)) = 0 := by
  unfold dot
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [wvec_zero, mul_zero]
  · rw [hx i hi0 hi, zero_mul]

theorem paW_lemW_aux [CharZero K] (n : ℕ) :
    ∀ {a : Tab K} {u : Vec K}, Irred a (n + 1) → Wt a (n + 1) (n + 2) u →
      ∀ i, 1 ≤ i → i < n + 1 → u i = 0 := by
  induction n with
  | zero => intro a u _ _ i h1 h2; omega
  | succ n ih =>
    intro a u hI hu
    have hI' : Irred a (n + 1) := hI.mono (by omega)
    have hu' : Wt a (n + 2) (n + 2 + 1) u := hu
    set γ := nodes a (n + 1) with hγ
    -- the peeled vector `A^T u`
    have hP : ∀ i, 1 ≤ i → i < n + 1 → RK.peelB a (n + 2) u i = 0 := by
      refine ih hI' ((Wt.peelB hu').trunc (by omega) fun i h1 h2 => ?_)
      have : i = n + 2 - 1 := by omega
      rw [this]; exact peelB_last a (n + 2) u
    have hP' : ∀ i, 1 ≤ i → i < n + 2 → RK.peelB a (n + 2) u i = 0 := fun i h1 h2 => by
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact hP i h1 h
      · have : i = n + 2 - 1 := by omega
        rw [this]; exact peelB_last a (n + 2) u
    -- the vector `(γ - C) u`
    have hV : ∀ i, 1 ≤ i → i < n + 1 → γ * u i - nodes a i * u i = 0 := by
      have hw : Wt a (n + 2) (n + 2) (γ • u - mulCv (nodes a) u) :=
        ((hu'.mono (by omega) : Wt a (n + 2) (n + 2) u).smul γ).sub hu'.mulC
      have := ih hI' (hw.trunc (by omega) fun i h1 h2 => by
        have : i = n + 1 := by omega
        subst this; simp [mulCv, hγ])
      intro i h1 h2
      simpa [mulCv] using this i h1 h2
    -- all moments are `σ γ^k`
    set σ := ∑ i ∈ Finset.range (n + 1), u (i + 1) with hσ
    have hpow : ∀ i, i < n + 1 → ∀ k, u (i + 1) * nodes a (i + 1) ^ k = u (i + 1) * γ ^ k := by
      intro i hi k
      rcases Nat.lt_or_ge i n with h | h
      · have e : u (i + 1) * nodes a (i + 1) = u (i + 1) * γ := by
          have := hV (i + 1) (by omega) (by omega); linear_combination -this
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ]
          linear_combination (nodes a (i + 1)) * ihk + γ ^ k * e
      · have : i = n := by omega
        subst this; rfl
    have hmom : ∀ k, 1 ≤ k → momV a (n + 2) u k = σ * γ ^ k := by
      intro k hk
      unfold momV dot
      rw [Finset.sum_range_succ']
      simp only [nodes_zero, zero_pow (by omega : k ≠ 0), mul_zero, add_zero]
      rw [hσ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => hpow i (Finset.mem_range.1 hi) k
    -- `σ γ^2 = 0` from the word `A`
    have h2 : σ * γ ^ 2 = 0 := by
      have h1 := hu' [Letter.A] (by simp)
      have e0 : dot (n + 2) u (wvec a [Letter.A]) = 0 := by
        rw [show [Letter.A] = Letter.A :: wC 0 from rfl, wvec_cons_A, ← dot_peelB]
        exact paW_dot_wC_zero hP' 0
      rw [e0, show [Letter.A].length + 1 = 2 from rfl, hmom 2 (by norm_num)] at h1
      have hl : lam [Letter.A] ≠ (0 : K) := by
        rw [show [Letter.A] = Letter.A :: wC 0 from rfl, paW_lam_A, paW_lam_wC]
        simp only [List.length_replicate, Nat.cast_zero, zero_add]
        exact div_ne_zero one_ne_zero two_ne_zero
      exact (mul_eq_zero.1 h1.symm).resolve_left hl
    have hσγ : σ * γ = 0 := by
      have : (σ * γ) * γ = 0 := by rw [← h2]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · rw [h, mul_zero]
    have hzero : ∀ k, 1 ≤ k → momV a (n + 2) u k = 0 := fun k hk => by
      rw [hmom k hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, mul_comm (γ ^ j), ← mul_assoc, hσγ, zero_mul]
    exact irr_c hI fun w hw => by
      rw [hu' w (by omega), hzero _ (by omega), mul_zero]

/-- lem:W in characteristic zero. -/
theorem paW_lemW [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : r + 1 ≤ q) {u : Vec K}
    (hu : Wt a r q u) : ∀ i, 1 ≤ i → i < r → u i = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro i _ h2; omega
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  exact paW_lemW_aux n h (hu.mono hq)

/-- cor:Wdim, injectivity form, in characteristic zero. -/
theorem paW_Wdim_inj [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : q ≤ r) {u : Vec K}
    (hu : Wt a r q u) (hz : ∀ i, q - 1 ≤ i → i < r → u i = 0) : ∀ i, 1 ≤ i → i < r → u i = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · exact fun i _ h2 => hz i (by omega) h2
  have hW := paW_lemW (h.mono (by omega : q - 1 ≤ r)) (by omega : q - 1 + 1 ≤ q)
    (hu.trunc (by omega) hz)
  intro i h1 h2
  rcases Nat.lt_or_ge i (q - 1) with hi | hi
  · exact hW i h1 hi
  · exact hz i hi h2

theorem paW_Wt_zero (a : Tab K) (r q : ℕ) : Wt a r q 0 := by
  intro w _
  simp [momV, dot]

theorem paW_mem_PW {a : Tab K} {r q : ℕ} {y : Fin (r - 1) → K} (hy : y ∈ PW a r q) :
    ∃ u, Wt a r q u ∧ projP r u = y := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact ⟨u, hu, rfl⟩
  | zero => exact ⟨0, paW_Wt_zero a r q, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨u', hu', rfl⟩ := hy
    exact ⟨u + u', hu.add hu', map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨c • u, hu.smul c, map_smul _ _ _⟩

/-- The coordinates `q-2, …, r-2` of `K^{r-1}` (stages `q-1..r-1`). -/
def paW_tail (r q : ℕ) : (Fin (r - 1) → K) →ₗ[K] (Fin (r - q + 1) → K) :=
  LinearMap.pi fun i => if h : q - 2 + i.1 < r - 1 then LinearMap.proj ⟨q - 2 + i.1, h⟩ else 0

/-- cor:Wdim in characteristic zero. -/
theorem paW_Wdim [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : q ≤ r) :
    Module.finrank K (PW a r q) ≤ r - q + 1 := by
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · calc Module.finrank K (PW a r q) ≤ Module.finrank K (Fin (r - 1) → K) :=
          Submodule.finrank_le _
      _ = r - 1 := Module.finrank_fin_fun K
      _ ≤ r - q + 1 := by omega
  let L : PW a r q →ₗ[K] (Fin (r - q + 1) → K) := (paW_tail r q).comp (PW a r q).subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ hLy
    obtain ⟨u, hu, rfl⟩ := paW_mem_PW hy
    have hz : ∀ i, q - 1 ≤ i → i < r → u i = 0 := by
      intro i h1 h2
      have := congrFun hLy ⟨i + 1 - q, by omega⟩
      simp only [L, LinearMap.comp_apply, Submodule.subtype_apply, paW_tail, LinearMap.pi_apply,
        Pi.zero_apply] at this
      rw [dite_eq_left (by omega)] at this
      simp only [LinearMap.proj_apply, projP_apply] at this
      rwa [show q - 2 + (i + 1 - q) + 1 = i by omega] at this
    have h0 := paW_Wdim_inj h hq hu hz
    ext j
    simp only [projP_apply, Submodule.coe_zero, Pi.zero_apply]
    exact h0 _ (by omega) (by omega)
  calc Module.finrank K (PW a r q) ≤ Module.finrank K (Fin (r - q + 1) → K) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ = r - q + 1 := Module.finrank_fin_fun K

/-- lem:W (p2b's I4): on an irreducible `r`-stage block, `W_q` with `q ≥ r+1` has `P W_q = 0`. -/
theorem lemW [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : r + 1 ≤ q) {u : Vec K} (hu : Wt a r q u) :
    ∀ i, 1 ≤ i → i < r → u i = 0 :=
  paW_lemW h hq hu

/-- cor:Wdim, injectivity form: an element of `W_q(A_{1:r})` that vanishes on stages `q..r` has
`P u = 0`. -/
theorem Wdim_inj [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : q ≤ r) {u : Vec K} (hu : Wt a r q u)
    (hz : ∀ i, q - 1 ≤ i → i < r → u i = 0) : ∀ i, 1 ≤ i → i < r → u i = 0 :=
  paW_Wdim_inj h hq hu hz

/-- cor:Wdim at `q = r` (p2b's I3, prop:cut(a); includes `r = 2`). -/
theorem Wdim_inj_self [CharZero K] {a : Tab K} {r : ℕ} (h : Irred a r) {u : Vec K} (hu : Wt a r r u)
    (hz : u (r - 1) = 0) : ∀ i, 1 ≤ i → i < r → u i = 0 :=
  Wdim_inj h le_rfl hu fun i h1 h2 => by
    have : i = r - 1 := by omega
    subst this; exact hz

/-- cor:Wdim: `dim P W_q(A_{1:r}) ≤ r - q + 1`. -/
theorem Wdim [CharZero K] {a : Tab K} {r q : ℕ} (h : Irred a r) (hq : q ≤ r) :
    Module.finrank K (PW a r q) ≤ r - q + 1 :=
  paW_Wdim h hq

end RK

end
