module

public import RKBound.P2.Calc

public section

/-!
# Phase II, part a: `lem:calc` (ii)–(v) (formal integration against `t` and the weights `ω_n`)

Split from `P2/Calc.lean` (blueprint nodes 9–12): the commutator `J t - t J = -J²`, `J^*ω_n = ω_{n+1}`,
`t ω_n = ω_n - (n+1) ω_{n+1}`, and the eq:pair bridge `Lmom_polyJ_iter`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## lem:calc (ii)–(v) -/

/-- lem:calc (ii): `J(t f) = t J f - J² f`. -/
theorem polyJ_X_mul [CharZero K] (f : K[X]) : polyJ (X * f) = X * polyJ f - polyJ (polyJ f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add, mul_add]; ring
  | monomial k c =>
    rw [X_mul_monomial, polyJ_monomial, polyJ_monomial, polyJ_monomial, X_mul_monomial,
      ← map_sub]
    congr 1
    have h1 : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have h2 : (k : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
    push_cast
    field_simp
    ring

/-- lem:calc (ii), iterated: `J^j (t f) = t J^j f - j J^{j+1} f`. -/
theorem polyJ_iter_X_mul [CharZero K] (j : ℕ) (f : K[X]) :
    polyJ^[j] (X * f) = X * polyJ^[j] f - (j : K) • polyJ^[j + 1] f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sub, map_smul, polyJ_X_mul,
      Function.iterate_succ_apply' polyJ (j + 1), Function.iterate_succ_apply' polyJ j]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- lem:calc (iii), `J^* ω_n = ω_{n+1}` in moment form. -/
theorem adjA_catMom [CharZero K] (n : ℕ) : adjA (catMom n : ℕ → K) = catMom (n + 1) := by
  funext k; exact catMom_succ_div n k

/-- lem:calc (iii), `t ω_n = ω_n - (n+1) ω_{n+1}` in moment form. -/
theorem adjC_catMom [CharZero K] (n : ℕ) :
    adjC (catMom n : ℕ → K) = catMom n - ((n : K) + 1) • catMom (n + 1) := by
  funext k
  simp only [adjC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have := catMom_sub (K := K) n k
  linear_combination -this

/-- lem:calc (iv) (the eq:pair bridge): `L_n(J^j f) = L_{n+j}(f)`. -/
theorem Lmom_polyJ_iter [CharZero K] (j : ℕ) : ∀ (n : ℕ) (f : K[X]),
    Lmom n (polyJ^[j] f) = Lmom (n + j) f := by
  induction j with
  | zero => intro n f; rfl
  | succ j ih =>
    intro n f
    rw [Function.iterate_succ_apply, ih]
    show pair (catMom (n + j)) (polyJ f) = pair (catMom (n + (j + 1))) f
    rw [pair_polyJ, adjA_catMom, add_assoc]

/-- `L_n(t f) = L_n f - (n+1) L_{n+1} f` (lem:calc (iii) paired with `f`). -/
theorem Lmom_X_mul [CharZero K] (n : ℕ) (f : K[X]) :
    Lmom n (X * f) = Lmom n f - ((n : K) + 1) * Lmom (n + 1) f := by
  show pair (catMom n) (X * f) = pair (catMom n) f - ((n : K) + 1) * pair (catMom (n + 1)) f
  rw [pair_X_mul, adjC_catMom, pair_sub_left, pair_smul_left]

/-- lem:calc (v): `L_n(J^j(t f)) = L_n(J^j f) - (n+j+1) L_n(J^{j+1} f)`. -/
theorem Lmom_polyJ_X [CharZero K] (n j : ℕ) (f : K[X]) :
    Lmom n (polyJ^[j] (X * f)) = Lmom n (polyJ^[j] f) - ((n : K) + j + 1) * Lmom n (polyJ^[j + 1] f) := by
  rw [Lmom_polyJ_iter, Lmom_polyJ_iter, Lmom_polyJ_iter, Lmom_X_mul, ← add_assoc]
  push_cast
  ring

end RK

end
