module

public import RKBound.P2.ThmA.Step2b
public import RKBound.P2.RightCut

/-!
# Thm A (part d), Step 2 (a), (c), (d)

Blueprint §3, file `Middle.lean`: A2a, A2c1, A2c2, A2c, A2d. Step 2(e) and the conclusion
c_6 = c_7 are in `Step2e.lean`.

0-based: v_6 = `v 5`, a_76 = `a 6 5`, c_6 = `nodes a 5`, c_7 = `nodes a 6`, u_7 = `u 6`.
Helper lemmas added by proof agents must carry the prefix `d2_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D2

variable {K : Type*} [Field K] [CharZero K]

/-- **A2a** (Step 2(a)): lem:rightcut (k' = 2, r = 5) and eq:star give v with v_6 ≠ 0. -/
public theorem step2a {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    ∃ (v : Vec K) (hh : K[X]), IsRight a 2 v hh ∧ hh ≠ 0 ∧ (∀ i ≤ 4, v i = 0) ∧ v 5 ≠ 0 := by
  obtain ⟨v, hh, hR, hne, hv⟩ := rightcut_A (D0.irred_11 h)
  refine ⟨v, hh, hR, hne, hv, fun h5 => hne (D1.star h hc hR fun i h1 h2 => ?_)⟩
  rcases Nat.lt_or_ge i 5 with hi | hi
  · exact hv i (by omega)
  · rw [show i = 5 by omega]; exact h5

/-- **A2c1**: c, Ac, Cc are independent on stages 2..6 (eq:star for `α t + (β/2 + γ) t²`, then
`(2Ac − Cc)_2 = −c_2²` and c_2 ≠ 0 by lem:irr(d)). -/
theorem indep_c {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {α β γ : K}
    (hz : ∀ i, 1 ≤ i → i ≤ 5 →
      α * nodes a i + β * mulA a (nodes a) i + γ * mulC a (nodes a) i = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hc1 : nodes a 1 ≠ 0 := irr_d (D0.irred_11 h) (by norm_num)
  have hR : IsRight a 2 (α • wvec a [] + β • wvec a [Letter.A] + γ • wvec a [Letter.C])
      (α • wpoly [] X + β • wpoly [Letter.A] X + γ • wpoly [Letter.C] X) :=
    ((((isRight_word a []).mono (by simp)).smul α).add
      (((isRight_word a [Letter.A]).mono (by simp)).smul β)).add
      (((isRight_word a [Letter.C]).mono (by simp)).smul γ)
  have h0 := D1.star h hc hR (fun i h1 h5 => by
    show α * nodes a i + β * mulA a (nodes a) i + γ * mulC a (nodes a) i = 0
    exact hz i h1 h5)
  rw [wpoly_X, wpoly_X, wpoly_X] at h0
  have e1 := congrArg (fun f : K[X] => f.coeff 1) h0
  have e2 := congrArg (fun f : K[X] => f.coeff 2) h0
  simp [lam, coeff_monomial] at e1 e2
  have hA : mulA a (nodes a) 1 = 0 := by simp [mulA, nodes]
  have e3 := hz 1 le_rfl (by norm_num)
  rw [hA, e1] at e3
  simp only [mulC] at e3
  have hγ : γ = 0 := by
    have : γ * (nodes a 1 * nodes a 1) = 0 := by linear_combination e3
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd (mul_self_eq_zero.1 h') hc1
  refine ⟨e1, ?_, hγ⟩
  subst hγ
  linear_combination 2 * e2

/-- A2c2, first part: dim V_1 = 3 for A_{1:7} (A2c1). -/
theorem Vk7_one {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    3 ≤ Module.finrank K (Vk a 7 1) := by
  let f : Fin 3 → (Fin (7 - 1) → K) :=
    ![projP 7 (wvec a []), projP 7 (wvec a [Letter.A]), projP 7 (wvec a [Letter.C])]
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ i, 1 ≤ i → i ≤ 5 →
        g 0 * nodes a i + g 1 * mulA a (nodes a) i + g 2 * mulC a (nodes a) i = 0 := by
      intro i h1 h5
      have := congrFun hg ⟨i - 1, by omega⟩
      simp only [Fin.sum_univ_three, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, projP_apply, Pi.zero_apply] at this
      rw [show i - 1 + 1 = i by omega] at this
      exact this
    obtain ⟨h0, h1, h2⟩ := indep_c h hc hz
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hle : Submodule.span K (Set.range f) ≤ Vk a 7 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨[], by simp, rfl⟩
    · exact Submodule.subset_span ⟨[Letter.A], by simp, rfl⟩
    · exact Submodule.subset_span ⟨[Letter.C], by simp, rfl⟩
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at this
  simpa using this

/-- **A2c2**: words of length ≤ 4 separate stages 2..7 (V_4 = K^6 for A_{1:7}, by the strict
increase of lem:irr(a) from dim V_1 = 3). -/
theorem span7 {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {z : Vec K} (hz : ∀ w : Word, w.length ≤ 4 → dot 7 z (wvec a w) = 0) :
    ∀ i, 1 ≤ i → i ≤ 6 → z i = 0 := by
  have hI : Irred a 7 := (D0.irred_11 h).mono (by norm_num)
  have hM : Mspan a 7 = ⊤ := (irred_iff_span a 7).1 hI
  have h4 := Vk_finrank a 7 (show 1 ≤ 4 by norm_num)
  have h1 := Vk7_one h hc
  rw [hM, finrank_top, Module.finrank_fin_fun] at h4
  have htop : Vk a 7 4 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (Vk a 7 4)
    rw [Module.finrank_fin_fun] at this ⊢
    omega
  have hV : Vk a 7 4 ≤ LinearMap.ker (paI_dotL (projP 7 z)) := by
    rw [Vk, Submodule.span_le]
    rintro y ⟨w, hw, rfl⟩
    show paI_dotL (projP 7 z) (projP 7 (wvec a w)) = 0
    rw [paI_dotL_apply, ← dot_eq_sum_projP z _ (wvec_zero a w)]
    exact hz w hw
  rw [htop] at hV
  intro i hi1 hi6
  have := hV (Submodule.mem_top (x := Pi.single (⟨i - 1, by omega⟩ : Fin (7 - 1)) (1 : K)))
  rw [LinearMap.mem_ker, paI_dotL_apply] at this
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, projP_apply] at this
  rwa [show i - 1 + 1 = i by omega] at this

/-- **A2c** (Step 2(c)): q ≠ 0. -/
public theorem q_ne_zero {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {u : Vec K} {q : K[X]} (hG : IsG (momR n q) 6 11 a u) (hu6 : u 6 = 1)
    (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) : q ≠ 0 := by
  rintro rfl
  have hz : ∀ w : Word, w.length ≤ 4 → dot 7 u (wvec a w) = 0 := by
    intro w hw
    rw [← dot_trunc (by norm_num : 7 ≤ 11) (fun i h1 h2 => hu i h1 (by omega)), hG w (by omega),
      momR_zero_poly]
    simp
  have := span7 h hc hz 6 (by norm_num) le_rfl
  rw [hu6] at this
  exact one_ne_zero this

omit [CharZero K] in
theorem d2_mulA_zero (a : Tab K) {x : Vec K} {k : ℕ} (hx : ∀ i ≤ k, x i = 0) :
    ∀ i ≤ k + 1, mulA a x i = 0 := by
  intro i hi
  unfold mulA
  exact Finset.sum_eq_zero fun j hj => by
    rw [hx j (by rw [Finset.mem_range] at hj; omega), mul_zero]

omit [CharZero K] in
theorem d2_mulA_at (a : Tab K) {x : Vec K} {k : ℕ} (hx : ∀ i ≤ k, x i = 0) :
    mulA a x (k + 2) = a (k + 2) (k + 1) * x (k + 1) := by
  unfold mulA
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
    rw [hx j (by rw [Finset.mem_range] at hj; omega), mul_zero], zero_add]

omit [CharZero K] in
/-- `dot 11 u x = u 6 * x 6` when `x` vanishes on 0..5 and `u` on 7..10. -/
theorem d2_dot_six {u x : Vec K} (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (hx : ∀ i ≤ 5, x i = 0) :
    dot 11 u x = u 6 * x 6 := by
  unfold dot
  rw [Finset.sum_eq_single 6]
  · intro i hi h6
    rw [Finset.mem_range] at hi
    rcases Nat.lt_or_ge i 6 with h' | h'
    · rw [hx i (by omega), mul_zero]
    · rw [hu i (by omega) (by omega), zero_mul]
  · intro h6; simp at h6

omit [CharZero K] in
/-- Second half of A2d: `u^T A² v = 0`, hence `L_n(q J²h) = 0` (no condition on `u 6`). -/
theorem d2_overlap_J2 {n : ℕ} {a : Tab K} {u : Vec K} {q : K[X]} {v : Vec K} {hh : K[X]}
    (hG : IsG (momR n q) 6 11 a u) (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0)
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) :
    Lmom n (q * polyJ (polyJ hh)) = 0 := by
  rw [← pair_right_momR hG hR.mulA.mulA (by norm_num)]
  have h1 := d2_mulA_zero a hv
  have h2 := d2_mulA_zero a h1
  rw [d2_dot_six hu (fun i hi => h2 i (by omega)), h2 6 le_rfl, mul_zero]

/-- First half of A2d with the hypothesis `u 6 = 1` (which `overlap` lacks; see the report):
`u^T(CA − AC − A²)v = 0` gives `(c_7 − c_6) a_76 v_6 = 0`. -/
theorem d2_overlap_u6 {n : ℕ} {a : Tab K} {u : Vec K} {q : K[X]} {v : Vec K} {hh : K[X]}
    (hG : IsG (momR n q) 6 11 a u) (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (hu6 : u 6 = 1)
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) :
    (nodes a 6 - nodes a 5) * a 6 5 * v 5 = 0 := by
  have hRz := (hR.mulA.mulC.sub hR.mulC.mulA).sub hR.mulA.mulA
  have hpoly : X * polyJ hh - polyJ (X * hh) - polyJ (polyJ hh) = 0 := by
    rw [polyJ_X_mul]; ring
  have hd := pair_right_momR hG hRz (by norm_num)
  rw [hpoly, mul_zero, map_zero] at hd
  have hA1 := d2_mulA_zero a hv
  have hCv : ∀ i ≤ 4, mulC a v i = 0 := fun i hi => by simp only [mulC, hv i hi, mul_zero]
  have hA2 := d2_mulA_zero a hCv
  have hAA := d2_mulA_zero a hA1
  have hz : ∀ i ≤ 5, (mulC a (mulA a v) - mulA a (mulC a v) - mulA a (mulA a v)) i = 0 := by
    intro i hi
    simp only [Pi.sub_apply, mulC, hA1 i hi, hA2 i hi, hAA i (by omega), mul_zero, sub_zero]
  rw [d2_dot_six hu hz, hu6, one_mul] at hd
  simp only [Pi.sub_apply, mulC] at hd
  rw [d2_mulA_at a hv, d2_mulA_at a hCv, hAA 6 le_rfl] at hd
  simp only [mulC] at hd
  linear_combination hd

/-- **A2d** (Step 2(d), eq:overlap): `u^T(CA − AC − A²)v = 0` gives `(c_7 − c_6) a_76 v_6 = 0`,
and `u^T A² v = 0` gives `∫ q J²h ω_n = 0`. -/
public theorem overlap {n : ℕ} {a : Tab K} {u : Vec K} {q : K[X]} {v : Vec K} {hh : K[X]}
    (hG : IsG (momR n q) 6 11 a u) (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (hu6 : u 6 = 1)
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) :
    (nodes a 6 - nodes a 5) * a 6 5 * v 5 = 0 ∧ Lmom n (q * polyJ (polyJ hh)) = 0 :=
  -- The stub lacked `hu6`; without it the first conjunct is false (`d2_overlap_counterexample`).
  ⟨d2_overlap_u6 hG hu hu6 hR hv, d2_overlap_J2 hG hu hR hv⟩

/-- `overlap` (first conjunct) fails without `u 6 = 1`: with u = 0, q = 0, v = c and a tableau
with c_1 = … = c_5 = 0, c_6 = 1, c_7 = 2, a_76 = 1 (1-based), all hypotheses hold. -/
theorem d2_overlap_counterexample : ¬ ∀ (n : ℕ) (a : Tab ℚ) (u : Vec ℚ) (q : ℚ[X]) (v : Vec ℚ)
    (hh : ℚ[X]), IsG (momR n q) 6 11 a u → (∀ i, 7 ≤ i → i ≤ 10 → u i = 0) →
      IsRight a 2 v hh → (∀ i ≤ 4, v i = 0) → (nodes a 6 - nodes a 5) * a 6 5 * v 5 = 0 := by
  intro H
  let a : Tab ℚ := fun i j => if (i = 5 ∧ j = 0) ∨ (i = 6 ∧ (j = 0 ∨ j = 5)) then 1 else 0
  have hG : IsG (momR 0 (0 : ℚ[X])) 6 11 a 0 := by
    intro w _
    simp [dot, momR_zero_poly]
  have hR : IsRight a 2 (wvec a []) (wpoly [] X) := (isRight_word a []).mono (by simp)
  have hv : ∀ i ≤ 4, wvec a [] i = 0 := by
    intro i hi
    show nodes a i = 0
    interval_cases i <;> simp [nodes, mulA, a]
  have := H 0 a 0 0 _ _ hG (fun _ _ _ => rfl) hR hv
  have h5 : wvec a [] 5 = 1 := by
    show nodes a 5 = 1
    simp [nodes, mulA, a]
  have h6 : nodes a 6 = 2 := by
    show (∑ j ∈ Finset.range 6, a 6 j * 1) = 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    norm_num
  have h65 : a 6 5 = 1 := by simp [a]
  rw [h5, h6, h65, show nodes a 5 = 1 from h5] at this
  norm_num at this

end RK.ThmA.D2
