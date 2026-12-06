module

public import RKBound.Peel
public import RKBound.Caterpillar
public import RKBound.Gen.Pairing

@[expose] public section

/-!
# Phase II, part a: formal calculus (proof.tex `lem:calc`, `eq:lambda`, `eq:G` in pairing form)

Blueprint: `lean/notes/p2a_tools_blueprint.md` §2, nodes 1–13 (file `P2/Calc.lean`); check
`p2a_tools_blueprint_check.md`; interface fixes `phase2_interface_fixes.md` (items 1, 18).

Design (blueprint D1–D3):
* a weight is a moment sequence `m : ℕ → K` (`m k = ∫₀¹ ω t^k`), as in `IsG`;
* polynomials are Mathlib `K[X]`; `pair m : K[X] →ₗ[K] K` is `f ↦ ∫₀¹ ω f` (`pair m (X^k) = m k`);
* `Lmom n := pair (catMom n)` is `L_n` (moments of `ω_n = (1-t)^n/n!`), so `Lmom n (X^k) = catMom n k`;
* `polyJ` is formal integration from 0 (proof.tex `J`), `wpoly w f` is `w·f`, and the adjoint letters
  act on moment sequences: `adjA m k = m (k+1)/(k+1)`, `adjC m k = m (k+1)`; `adjW w` applies
  `Z₁^*` first.

Names fixed for all parts (interface fix 1, 18): `polyJ` (= p2a `Jp`, p2b `Jop`), `pair`
(= p2c `pairM`), `Lmom` (= p2b `Lpoly`; a linear map, `Lmom n f` has the same values as parts c/d's
`f.sum fun i c => c * catMom n i`, see `Lmom_apply`), `wpoly` (= p2b `polyAct`).
The eq:pair bridge `Lmom n (polyJ^[j] f) = Lmom (n+j) f` is `Lmom_polyJ_iter`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## Definitions -/

/-- Formal integration from 0 (proof.tex `J`): `J t^k = t^(k+1)/(k+1)`. -/
def polyJ : K[X] →ₗ[K] K[X] :=
  Polynomial.lsum (fun k => ((k : K) + 1)⁻¹ • Polynomial.monomial (k + 1))

/-- `∫₀¹ ω f` for the weight `ω` given by its moment sequence `m k = ∫₀¹ ω t^k`. -/
def pair (m : ℕ → K) : K[X] →ₗ[K] K := Polynomial.lsum (fun k => m k • LinearMap.id)

/-- `L_n f = ∫₀¹ f (1-t)^n/n!` (proof.tex `L_n`). -/
def Lmom (n : ℕ) : K[X] →ₗ[K] K := pair (catMom n)

/-- Adjoint of the letter `A` on moment sequences: `(A^* m) k = m (k+1)/(k+1)`. -/
def adjA (m : ℕ → K) : ℕ → K := fun k => m (k + 1) / ((k : K) + 1)

/-- Adjoint of the letter `C` on moment sequences: `(C^* m) k = m (k+1)`. -/
def adjC (m : ℕ → K) : ℕ → K := fun k => m (k + 1)

/-- Words acting on polynomials: `w·f = Z₁(Z₂(⋯(Zₗ f)))` (`A ↦ polyJ`, `C ↦ X * ·`). -/
def wpoly : Word → K[X] → K[X]
  | [], f => f
  | Letter.A :: w, f => polyJ (wpoly w f)
  | Letter.C :: w, f => X * wpoly w f

/-- Adjoint action `w^* m = Zₗ^* ⋯ Z₁^* m` (`Z₁^*` applied first). -/
def adjW : Word → (ℕ → K) → (ℕ → K)
  | [], m => m
  | Letter.A :: w, m => adjW w (adjA m)
  | Letter.C :: w, m => adjW w (adjC m)

/-! ## Monomials and evaluation -/

theorem polyJ_monomial (k : ℕ) (c : K) :
    polyJ (monomial k c) = monomial (k + 1) (((k : K) + 1)⁻¹ * c) := by
  simp [polyJ, Polynomial.lsum_apply, Polynomial.sum_monomial_index, smul_monomial]

theorem polyJ_X_pow (k : ℕ) :
    polyJ (X ^ k : K[X]) = C (((k : K) + 1)⁻¹) * X ^ (k + 1) := by
  rw [← monomial_one_right_eq_X_pow, polyJ_monomial, mul_one, C_mul_X_pow_eq_monomial]

theorem pair_monomial (m : ℕ → K) (k : ℕ) (c : K) : pair m (monomial k c) = m k * c := by
  simp [pair, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem pair_X_pow (m : ℕ → K) (k : ℕ) : pair m (X ^ k : K[X]) = m k := by
  rw [← monomial_one_right_eq_X_pow, pair_monomial, mul_one]

theorem pair_C_mul (m : ℕ → K) (c : K) (f : K[X]) : pair m (C c * f) = c * pair m f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- `pair` in the `Polynomial.sum` form used by parts c/d (`pairM`). -/
theorem pair_apply (m : ℕ → K) (f : K[X]) : pair m f = f.sum fun k c => c * m k := by
  simp only [pair, Polynomial.lsum_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  simp only [Polynomial.sum]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `Lmom` agrees with parts c/d's definition `Lmom N f := f.sum fun i c => c * catMom N i`. -/
theorem Lmom_apply (n : ℕ) (f : K[X]) : Lmom n f = f.sum fun k c => c * catMom n k :=
  pair_apply _ f

theorem Lmom_X_pow (n k : ℕ) : Lmom n (X ^ k : K[X]) = catMom n k := pair_X_pow _ k

theorem Lmom_monomial (n k : ℕ) (c : K) : Lmom n (monomial k c) = catMom n k * c :=
  pair_monomial _ k c

theorem Lmom_C_mul (n : ℕ) (c : K) (f : K[X]) : Lmom n (C c * f) = c * Lmom n f :=
  pair_C_mul _ c f

/-! ## Linearity of `pair` in the weight; linearity of the adjoints -/

theorem pair_add_left (m m' : ℕ → K) (f : K[X]) : pair (m + m') f = pair m f + pair m' f := by
  simp only [pair_apply, Polynomial.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pair_smul_left (c : K) (m : ℕ → K) (f : K[X]) : pair (c • m) f = c * pair m f := by
  simp only [pair_apply, Polynomial.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_sub_left (m m' : ℕ → K) (f : K[X]) : pair (m - m') f = pair m f - pair m' f := by
  simp only [pair_apply, Polynomial.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pair_zero_left (f : K[X]) : pair (0 : ℕ → K) f = 0 := by
  simp [pair_apply, Polynomial.sum]

theorem adjW_add (w : Word) : ∀ m m' : ℕ → K, adjW w (m + m') = adjW w m + adjW w m' := by
  induction w with
  | nil => intro m m'; rfl
  | cons Z w ih =>
    intro m m'
    cases Z
    · show adjW w (adjA (m + m')) = adjW w (adjA m) + adjW w (adjA m')
      rw [← ih]; congr 1; funext k; simp only [adjA, Pi.add_apply]; ring
    · show adjW w (adjC (m + m')) = adjW w (adjC m) + adjW w (adjC m')
      rw [← ih]; rfl

theorem adjW_smul (w : Word) : ∀ (c : K) (m : ℕ → K), adjW w (c • m) = c • adjW w m := by
  induction w with
  | nil => intro c m; rfl
  | cons Z w ih =>
    intro c m
    cases Z
    · show adjW w (adjA (c • m)) = c • adjW w (adjA m)
      rw [← ih]; congr 1; funext k; simp only [adjA, Pi.smul_apply, smul_eq_mul]; ring
    · show adjW w (adjC (c • m)) = c • adjW w (adjC m)
      rw [← ih]; rfl

theorem adjW_zero (w : Word) : adjW w (0 : ℕ → K) = 0 := by
  have h := adjW_smul w (0 : K) (0 : ℕ → K)
  simpa using h

/-! ## lem:calc (i): pairing against letters and words -/

/-- lem:calc (i), letter A. -/
theorem pair_polyJ (m : ℕ → K) (f : K[X]) : pair m (polyJ f) = pair (adjA m) f := by
  have : (pair m).comp polyJ = pair (adjA m) := by
    refine Polynomial.lhom_ext' fun k => LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, polyJ_monomial, pair_monomial, adjA]
    ring
  exact congrArg (fun F : K[X] →ₗ[K] K => F f) this

/-- lem:calc (i), letter C. -/
theorem pair_X_mul (m : ℕ → K) (f : K[X]) : pair m (X * f) = pair (adjC m) f := by
  have : (pair m).comp (LinearMap.mulLeft K X) = pair (adjC m) := by
    refine Polynomial.lhom_ext' fun k => LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, pair_monomial, adjC]
    rw [X_mul_monomial, pair_monomial]
  exact congrArg (fun F : K[X] →ₗ[K] K => F f) this

/-- lem:calc (i) for words: `∫ ω (w·f) = ∫ (w^* ω) f`. -/
theorem pair_wpoly (w : Word) : ∀ (m : ℕ → K) (f : K[X]), pair m (wpoly w f) = pair (adjW w m) f := by
  induction w with
  | nil => intro m f; rfl
  | cons Z w ih =>
    intro m f
    cases Z
    · simp only [wpoly, adjW]; rw [pair_polyJ, ih]
    · simp only [wpoly, adjW]; rw [pair_X_mul, ih]

theorem wpoly_append (w v : Word) (f : K[X]) : wpoly (w ++ v) f = wpoly w (wpoly v f) := by
  induction w with
  | nil => rfl
  | cons Z w ih => cases Z <;> simp only [List.cons_append, wpoly, ih]

theorem adjW_append (w v : Word) : ∀ m : ℕ → K, adjW (w ++ v) m = adjW v (adjW w m) := by
  induction w with
  | nil => intro m; rfl
  | cons Z w ih => intro m; cases Z <;> simp only [List.cons_append, adjW, ih]

/-- Exact images (eq:lambda): `w·t = lam w t^(|w|+1)`. -/
theorem wpoly_X (w : Word) : wpoly w (X : K[X]) = monomial (w.length + 1) (lam w) := by
  induction w with
  | nil => simp [wpoly, lam, monomial_one_one_eq_X]
  | cons Z w ih =>
    cases Z
    · simp only [wpoly, ih, polyJ_monomial, lam, List.length_cons]
      congr 1
      push_cast
      rw [div_eq_inv_mul]
      congr 2
      ring
    · simp only [wpoly, ih, lam, List.length_cons, X_mul_monomial]

/-- eq:G in pairing form. -/
theorem isG_iff_pair (m : ℕ → K) (p s : ℕ) (a : Tab K) (b : Vec K) :
    IsG m p s a b ↔ ∀ w : Word, w.length + 2 ≤ p → dot s b (wvec a w) = pair m (wpoly w X) := by
  simp only [IsG, wpoly_X, pair_monomial, mul_comm]

end RK

end
