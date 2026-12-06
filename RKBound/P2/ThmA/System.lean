module

public import RKBound.Defs

@[expose] public section

/-!
# Thm A: the interface `SystemA` between Steps 1–3 (part d) and Steps 4–5 (part e)

proof.tex, Section 7, eq:system. Definitions as in `notes/p2d_thmA_steps123_blueprint.md` §4.1,
with these changes (all recorded in the stub report of part e):

1. **Interface fix 19 (E5).** With lem:T4(d′) (`H3 = 0 → H2 = 0`) the case (R4) of Step 3 cannot
   occur, so `RowA` has only the rows `R1`, `R2`, `R3`, and `R3` is "G2 = G3 = 0" (part d's §4.1
   already stated R3 this way, with no condition on a_{11,10}; only R4 is removed).
2. **No dependency on part a.** The moment functional is `LmomA N` below, defined exactly like
   part a's `Lmom N = pair (catMom N) = Polynomial.lsum (fun k => catMom N k • LinearMap.id)`, so
   part d's bridge `Lmom N f = LmomA N f` should be `rfl` (or one `simp`). The double integral
   `polyJ (polyJ (hFam x fam))` is written out as `hJ2Fam x fam`; part d proves
   `polyJ (polyJ (hFam x fam)) = hJ2Fam x fam` (three polynomial identities).
3. The divided difference (ψ(t) − ψ(y))/(t − y) is named `qdivA` (part d wrote it inline; same
   polynomial).

Normalization: `LmomA N f = L_N(f) = ⟨f⟩_N / N!` with ⟨f⟩_N = ∫₀¹ (1−t)^N f(t) dt.
-/

open Polynomial

noncomputable section

namespace RK.ThmA

variable {K : Type*} [Field K]

/-- The three families of Step 3 (proof.tex table): geometric, only-m4, only-m1. -/
inductive FamA
  | geo
  | m4
  | m1
  deriving DecidableEq, Repr

/-- The rows of eq:system after interface fix 19 (E5): (R1), (R2), (R3). -/
inductive RowA
  | R1
  | R2
  | R3
  deriving DecidableEq, Repr

/-- `L_N f = ∑ₖ f_k · catMom N k` (= ⟨f⟩_N / N!). Same definition as part a's `Lmom N`. -/
def LmomA (N : ℕ) : K[X] →ₗ[K] K := Polynomial.lsum (fun k => (catMom N k : K) • LinearMap.id)

theorem LmomA_monomial (N k : ℕ) (c : K) : LmomA N (monomial k c) = catMom N k * c := by
  simp [LmomA, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

theorem LmomA_X_pow (N k : ℕ) : LmomA N (X ^ k : K[X]) = catMom N k := by
  rw [← monomial_one_right_eq_X_pow, LmomA_monomial, mul_one]

theorem LmomA_C_mul (N : ℕ) (c : K) (f : K[X]) : LmomA N (C c * f) = c * LmomA N f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem LmomA_C_mul_X_pow (N k : ℕ) (c : K) : LmomA N (C c * X ^ k) = c * catMom N k := by
  rw [LmomA_C_mul, LmomA_X_pow]

/-- h of each family (proof.tex Step 3 table). -/
def hFam (x : K) : FamA → K[X]
  | .geo => X * (X - C x) * (2 * X - C x)
  | .m4 => X * (X - C x)
  | .m1 => X ^ 2 * (X - C x)

/-- J²h of each family, written out (J t^k = t^(k+1)/(k+1)):
geo: t⁵/10 − x t⁴/4 + x² t³/6; m4: t⁴/12 − x t³/6; m1: t⁵/20 − x t⁴/12. -/
def hJ2Fam (x : K) : FamA → K[X]
  | .geo => C (1 / 10) * X ^ 5 - C (x / 4) * X ^ 4 + C (x ^ 2 / 6) * X ^ 3
  | .m4 => C (1 / 12) * X ^ 4 - C (x / 6) * X ^ 3
  | .m1 => C (1 / 20) * X ^ 5 - C (x / 12) * X ^ 4

/-- ψ = a0 + a1 t + a2 t² + a3 t³. -/
def psiA (a0 a1 a2 a3 : K) : K[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3

/-- The divided difference (ψ(t) − ψ(y))/(t − y) of `psiA a0 a1 a2 a3` (a0 drops out). -/
def qdivA (a1 a2 a3 y : K) : K[X] :=
  C a3 * X ^ 2 + C (a2 + a3 * y) * X + C (a1 + a2 * y + a3 * y ^ 2)

/-- Normalization of the moments m_j = `LmomA n (X^j * ψ)`, j = 1..4, of ψ·ω_n. -/
def MomNorm (n : ℕ) (ψ : K[X]) (x : K) : FamA → Prop
  | .geo => ∀ j, 1 ≤ j → j ≤ 4 → LmomA n (X ^ j * ψ) = x ^ (j - 1)
  | .m4 => LmomA n (X * ψ) = 0 ∧ LmomA n (X ^ 2 * ψ) = 0 ∧ LmomA n (X ^ 3 * ψ) = 0 ∧
      LmomA n (X ^ 4 * ψ) = 1
  | .m1 => LmomA n (X * ψ) = 1 ∧ LmomA n (X ^ 2 * ψ) = 0 ∧ LmomA n (X ^ 3 * ψ) = 0 ∧
      LmomA n (X ^ 4 * ψ) = 0

/-- Row conditions, with g = (t − y) h and G_j = L_n(J^j g) = `LmomA (n+j) g`.
(R1): G2 G3 ≠ 0 and the orthogonality of T4(b); (R2): G3 ≠ 0, G1 = G2 = 0; (R3): G2 = G3 = 0. -/
def RowCond (n : ℕ) (g : K[X]) (c8 : K) : RowA → Prop
  | .R1 => LmomA (n + 2) g ≠ 0 ∧ LmomA (n + 3) g ≠ 0 ∧
      ∀ i < 3, LmomA n (X ^ i * (X - C c8) * g) = 0
  | .R2 => LmomA (n + 3) g ≠ 0 ∧ LmomA (n + 1) g = 0 ∧ LmomA (n + 2) g = 0
  | .R3 => LmomA (n + 2) g = 0 ∧ LmomA (n + 3) g = 0

/-- eq:system (proof.tex Step 3), for one family and one row. -/
def SystemA (n : ℕ) (fam : FamA) (row : RowA) (x y c8 a0 a1 a2 a3 : K) : Prop :=
  x ≠ 0 ∧ MomNorm n (psiA a0 a1 a2 a3) x fam ∧
  a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0 ∧
  LmomA n (qdivA a1 a2 a3 y * hJ2Fam x fam) = 0 ∧
  RowCond n ((X - C y) * hFam x fam) c8 row

end RK.ThmA
