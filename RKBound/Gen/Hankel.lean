module

public import RKBound.Peel

@[expose] public section

/-!
# Beta-moment Gram and Hankel matrices are nonsingular (blueprint §3, WP5)

`catMom b k = k! / (b+k+1)!` is the `k`-th moment of the weight `(1-x)^b / b!` on `[0,1]`
(`integral_beta`). For exponents `e : ι → ℕ` (injective) and a shift `a`, the Gram matrix

  `gram K e a b i j = catMom b (e i + e j + a)`

is the Gram matrix of the monomials `x^(e i)` for the weight `x^a (1-x)^b / b!`. Over `ℝ` it is
positive definite (`gram_posDef`): `vᵀ G v = ∫₀¹ P(x)² x^a (1-x)^b / b! dx` with
`P = ∑ v_i x^(e i)`, a nonzero polynomial when `v ≠ 0`, so the nonnegative continuous integrand is
nonzero off a finite set. Its determinant is therefore nonzero over `ℚ` and over every field of
characteristic zero (`gram_det_ne_zero`), and its rows/columns are independent
(`gram_vecMul_eq_zero`, `gram_mulVec_eq_zero`).

The Hankel matrix of §3 is the case `e = Fin.val`: `hankQ a b q i j = catMom b (i + j + a)`.
-/

open Finset BigOperators MeasureTheory

noncomputable section

namespace RK

/-! ### The beta integral -/

/-- `∫₀¹ x^k (1-x)^b / b! dx = k!/(b+k+1)! = catMom b k`. -/
theorem integral_beta (b k : ℕ) :
    ∫ x in (0:ℝ)..1, x ^ k * (1 - x) ^ b / (b.factorial : ℝ) = (catMom b k : ℝ) := by
  induction b generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, integral_pow]
    unfold catMom
    rw [zero_add, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  | succ b ih =>
    have key : ∀ x : ℝ, x ^ k * (1 - x) ^ (b + 1) / ((b + 1).factorial : ℝ)
        = (x ^ k * (1 - x) ^ b / (b.factorial : ℝ)
            - x ^ (k + 1) * (1 - x) ^ b / (b.factorial : ℝ)) / ((b : ℝ) + 1) := by
      intro x
      rw [Nat.factorial_succ]
      push_cast
      have : (b.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    simp only [key]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, ih, ih, catMom_sub]
    · have : (b : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Gram matrices of beta moments -/

variable {ι : Type*}

/-- Gram matrix of the monomials `x^(e i)` for the weight `x^a (1-x)^b / b!` on `[0,1]`. -/
def gram (K : Type*) [Field K] (e : ι → ℕ) (a b : ℕ) : Matrix ι ι K :=
  fun i j => catMom b (e i + e j + a)

/-- The rational matrix maps to the matrix over any field of characteristic zero. -/
theorem gram_map (K : Type*) [Field K] [CharZero K] (e : ι → ℕ) (a b : ℕ) :
    (gram ℚ e a b).map (Rat.castHom K) = gram K e a b := by
  ext i j
  simp [gram, catMom]

variable [Fintype ι]

/-- `vᵀ G v = ∫₀¹ (∑ v_i x^(e i))² x^a (1-x)^b / b! dx`. -/
theorem gram_quad (e : ι → ℕ) (a b : ℕ) (v : ι → ℝ) :
    ∑ i, ∑ j, v i * (catMom b (e i + e j + a) : ℝ) * v j =
      ∫ x in (0:ℝ)..1, (∑ i, v i * x ^ e i) ^ 2 * (x ^ a * (1 - x) ^ b / (b.factorial : ℝ)) := by
  have hpt : ∀ x : ℝ, (∑ i, v i * x ^ e i) ^ 2 * (x ^ a * (1 - x) ^ b / (b.factorial : ℝ))
      = ∑ i, ∑ j, (v i * v j) * (x ^ (e i + e j + a) * (1 - x) ^ b / (b.factorial : ℝ)) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_beta]
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Positivity of the quadratic form for distinct exponents. -/
theorem gram_quad_pos (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) (v : ι → ℝ)
    (hv : v ≠ 0) : 0 < ∑ i, ∑ j, v i * (catMom b (e i + e j + a) : ℝ) * v j := by
  classical
  rw [gram_quad]
  set P : Polynomial ℝ := ∑ i, Polynomial.C (v i) * Polynomial.X ^ e i with hP
  have hPe : ∀ x, P.eval x = ∑ i, v i * x ^ e i := by
    intro x
    simp [hP, Polynomial.eval_finsetSum]
  have hP0 : P ≠ 0 := by
    intro h
    apply hv
    funext j
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (e j)) h
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro i _ hij
      exact ite_eq_right_iff.mpr fun h' => absurd (he h'.symm) hij
    · simp
  have hfin := Polynomial.finite_setOfPred_isRoot hP0
  have hcont : Continuous fun x : ℝ =>
      (∑ i, v i * x ^ e i) ^ 2 * (x ^ a * (1 - x) ^ b / (b.factorial : ℝ)) := by fun_prop
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ (hcont.intervalIntegrable _ _)]
  · refine ⟨zero_lt_one, ?_⟩
    have hsub : Set.Ioo (0:ℝ) 1 \ {x | P.IsRoot x} ⊆
        Function.support (fun x : ℝ =>
          (∑ i, v i * x ^ e i) ^ 2 * (x ^ a * (1 - x) ^ b / (b.factorial : ℝ)))
          ∩ Set.Ioc 0 1 := by
      rintro x ⟨⟨h0, h1⟩, hx⟩
      refine ⟨?_, h0, h1.le⟩
      simp only [Function.mem_support]
      have hne : P.eval x ≠ 0 := hx
      rw [hPe] at hne
      have h1' : (0:ℝ) < 1 - x := by linarith
      have hfac : (b.factorial : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (pow_ne_zero 2 hne)
        (div_ne_zero (mul_ne_zero (pow_ne_zero _ h0.ne') (pow_ne_zero _ h1'.ne')) hfac)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null (hfin.measure_zero volume), Real.volume_Ioo]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have h1' : (0:ℝ) ≤ 1 - x := by linarith [hx.2]
    have h0 : (0:ℝ) ≤ x := hx.1.le
    show (0:ℝ) ≤ _
    positivity

/-- Over `ℝ`, the Gram matrix of beta moments with distinct exponents is positive definite. -/
theorem gram_posDef (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) :
    (gram ℝ e a b).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, gram, add_comm (e i) (e j)]
  · have := gram_quad_pos e he a b x hx
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, gram] using this

/-- The rational Gram matrix of beta moments with distinct exponents is nonsingular. -/
theorem gramQ_det_ne_zero (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) [DecidableEq ι] :
    (gram ℚ e a b).det ≠ 0 := by
  intro h
  have hpos := (gram_posDef e he a b).det_pos
  rw [← gram_map ℝ e a b, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero] at hpos
  exact lt_irrefl _ hpos

variable {K : Type*} [Field K] [CharZero K]

/-- Over any field of characteristic zero, the Gram matrix of beta moments with distinct
exponents is nonsingular. -/
theorem gram_det_ne_zero (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) [DecidableEq ι] :
    (gram K e a b).det ≠ 0 := by
  rw [← gram_map K e a b, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa using gramQ_det_ne_zero e he a b

/-- Row independence: if `∑_i α_i catMom b (e i + e j + a) = 0` for all `j`, then `α = 0`. -/
theorem gram_vecMul_eq_zero (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) (α : ι → K)
    (h : ∀ j, ∑ i, α i * (catMom b (e i + e j + a) : K) = 0) : α = 0 := by
  classical
  by_contra hα
  exact gram_det_ne_zero e he a b (Matrix.exists_vecMul_eq_zero_iff.mp
    ⟨α, hα, funext fun j => by simpa [Matrix.vecMul, dotProduct, gram] using h j⟩)

/-- Column independence: if `∑_j catMom b (e i + e j + a) α_j = 0` for all `i`, then `α = 0`. -/
theorem gram_mulVec_eq_zero (e : ι → ℕ) (he : Function.Injective e) (a b : ℕ) (α : ι → K)
    (h : ∀ i, ∑ j, (catMom b (e i + e j + a) : K) * α j = 0) : α = 0 := by
  classical
  by_contra hα
  exact gram_det_ne_zero e he a b (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨α, hα, funext fun i => by simpa [Matrix.mulVec, dotProduct, gram] using h i⟩)

/-! ### The Hankel case `e = Fin.val` (Butcher's matrix (4.1)) -/

/-- The rational Hankel matrix `catMom b (i + j + a)`, `i, j < q`. -/
def hankQ (a b q : ℕ) : Matrix (Fin q) (Fin q) ℚ := fun i j => catMom b ((i : ℕ) + j + a)

theorem hankQ_eq_gram (a b q : ℕ) : hankQ a b q = gram ℚ (fun i : Fin q => (i : ℕ)) a b := rfl

/-- The real image of `hankQ` is positive definite. -/
theorem hankQ_posDef (a b q : ℕ) : ((hankQ a b q).map (Rat.castHom ℝ)).PosDef := by
  rw [hankQ_eq_gram, gram_map]
  exact gram_posDef _ Fin.val_injective a b

theorem hankQ_det_ne_zero (a b q : ℕ) : (hankQ a b q).det ≠ 0 :=
  gramQ_det_ne_zero _ Fin.val_injective a b

theorem hank_vecMul_injective (a b q : ℕ) (α : Fin q → K)
    (h : ∀ j : Fin q, ∑ i : Fin q, α i * (catMom b ((i : ℕ) + j + a) : K) = 0) : α = 0 :=
  gram_vecMul_eq_zero _ Fin.val_injective a b α h

theorem hank_mulVec_injective (a b q : ℕ) (α : Fin q → K)
    (h : ∀ i : Fin q, ∑ j : Fin q, (catMom b ((i : ℕ) + j + a) : K) * α j = 0) : α = 0 :=
  gram_mulVec_eq_zero _ Fin.val_injective a b α h

end RK
