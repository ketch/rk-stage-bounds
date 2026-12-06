module

public import RKBound.P2.ThmA.System

public section

/-!
# Thm A, part e: from `LmomA` to integer polynomials (blueprint E0.2)

Every hypothesis `LmomA N F = c` of `SystemA` is turned into a polynomial equation in
(n, x, y, c8, a_i) with integer coefficients by expanding F (`LmomA` is linear,
`LmomA_C_mul_X_pow`), multiplying by `(N + D + 1)!` (D = deg F) and rewriting each moment with
`catMom_clear`. Afterwards `linear_combination` reaches the cleared forms used in `Sparse.lean`
and `Geo.lean`.

Helper names in this file (for the proof agent): prefix `br_`.
-/

open Polynomial Finset

noncomputable section

namespace RK.ThmA.Br

open RK.ThmA

variable {K : Type*} [Field K]

/-- E0.2: clearing the denominator of a moment. For `k ≤ D`,
`(n+D+1)! · catMom n k = k! · ∏_{l = k+2}^{D+1} (n + l)`. -/
theorem catMom_clear [CharZero K] (n k D : ℕ) (hk : k ≤ D) :
    ((n + D + 1).factorial : K) * catMom n k =
      (k.factorial : K) * ∏ l ∈ Finset.Ico (k + 2) (D + 2), ((n : K) + l) := by
  have hN : (n + D + 1).factorial =
      (n + k + 1).factorial * ∏ l ∈ Finset.Ico (k + 2) (D + 2), (n + l) := by
    induction D, hk using Nat.le_induction with
    | base => simp
    | succ D hD ih =>
      rw [Finset.prod_Ico_succ_top (by omega), show n + (D + 1) + 1 = (n + D + 1) + 1 by ring,
        Nat.factorial_succ, ih]
      ring
  have hf : ((n + k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold catMom
  rw [hN]
  push_cast
  field_simp

/-- The same in the form `catMom n k = k! / (n! (n+1) ⋯ (n+k+1))`. -/
theorem catMom_mul_prod [CharZero K] (n k : ℕ) :
    (n.factorial : K) * (∏ l ∈ Finset.range (k + 1), ((n : K) + l + 1)) * catMom n k =
      k.factorial := by
  have hN : ∀ k : ℕ, (n + k + 1).factorial =
      n.factorial * ∏ l ∈ Finset.range (k + 1), (n + l + 1) := by
    intro k
    induction k with
    | zero => simp [Nat.factorial_succ]; ring
    | succ k ih =>
      rw [Finset.prod_range_succ, show n + (k + 1) + 1 = (n + k + 1) + 1 by ring,
        Nat.factorial_succ, ih]
      ring
  have hf : ((n + k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((n + k + 1).factorial : K) =
      (n.factorial : K) * ∏ l ∈ Finset.range (k + 1), ((n : K) + l + 1) := by
    rw [hN k]; push_cast; rfl
  unfold catMom
  rw [← hc]
  field_simp

/-- Moments of `X^j * ψ` in terms of the coefficients of ψ. -/
theorem LmomA_X_pow_mul_psiA (N j : ℕ) (a0 a1 a2 a3 : K) :
    LmomA N (X ^ j * psiA a0 a1 a2 a3) =
      a0 * catMom N j + a1 * catMom N (j + 1) + a2 * catMom N (j + 2) + a3 * catMom N (j + 3) := by
  have e : (X ^ j * psiA a0 a1 a2 a3 : K[X]) =
      C a0 * X ^ j + C a1 * X ^ (j + 1) + C a2 * X ^ (j + 2) + C a3 * X ^ (j + 3) := by
    simp only [psiA]; ring
  rw [e]
  simp only [map_add, LmomA_C_mul_X_pow]

end RK.ThmA.Br
