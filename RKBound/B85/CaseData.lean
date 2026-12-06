module

public import RKBound.B85.Ops

@[expose] public section

/-!
# Butcher (1985): left and right case data

Blueprint `notes/butcher1985_blueprint.md`, §2 and §7 items 5-7. Stages are 0-based (Butcher's
stage `i` is index `i-1`); docstrings give Butcher's 1-based names.

## Interfaces

* `LCase K` (operator `L`, scalars `P`, `Q`) for a left vector `B^T = b^T L`;
  `RCase K` (operator `L`, scalars `R`, `S`) for a right vector `D = L c`.
* Moment-level properties (formal identities, valid for every middle operator `M` or word `u`):
  - `LCase.Good`    : `B^T M c = P b^T A² M c + Q b^T A M c`        (B-cases A-F);
  - `LCase.GoodBar` : `B̄^T M c = b^T A³ M c + P̄ b^T A² M c + Q̄ b^T A M c`  (`Bbar`);
  - `LCase.GoodTil` : `B̃^T M c = P̃ b^T A M c + Q̃ b^T M c`          (`Btil`);
  - `RCase.Good`    : `b^T u D = R b^T u A c + S b^T u c`            (D-cases a-c);
  - `RCase.GoodBar` : `b^T u D̄ = b^T u A² c + R̄ b^T u A c + S̄ b^T u c`  (`Dbar`).
  The corresponding moments are `uu`, `ubar`, `util` (`uu_spec`, `ubar_spec`, `util_spec`).
* Index layer: `Bvec a b B = b^T L` (as a vector), `Dvec a D = L c`, and the zero patterns
  `BZero` (`B_8 = B_9 = B_10 = 0`, 1-based), `DZero` (`D_1 = D_2 = D_3 = 0`), `BZero7` (`B_7 = 0`),
  `DZero4` (`D_4 = 0`). `W_split` separates `b^T (L M L') c` into `Bvec`, `M`, `Dvec`.

## Cases

* `BCase` (A-F) with `BCase.Hyp n a b k` (Butcher's case conditions, p. 522-523),
  `BCase.data n a b k : LCase K`, `BCase.exhaustive`, `BCase.good`, `BCase.zero`, `BCase.PQ_ne`,
  `BCase.PQ_eq_zero`, and the per-case facts on `P`, `Q`.
* `DCase` (a-c) with `DCase.Hyp`, `DCase.data`, `DCase.exhaustive`, `DCase.good`, `DCase.zero`,
  `DCase.RS_ne`, `DCase.RS_eq_zero`.
* `Bbar n θ₁ θ₂`, `Btil n c₈ c₁₀`, `Dbar φ₁ φ₂` with their `Good` lemmas, explicit entries
  (`Bvec_Bbar`, `Dvec_Dbar`), zero patterns, and the existence of `θ`, `φ` (`exists_theta`,
  `exists_phi`).

The operators of the cases are defined with free scalars (`caseA n b9c t c10`, …) so that the
`Good` lemmas are identities in those scalars; `BCase.data`, `DCase.data` insert the tableau
entries. `nodes a` is never unfolded except through `nodes_zero'` (`c_1 = 0`).
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-! ## Interfaces -/

/-- A left vector `B^T = b^T L` with Butcher's scalars `P`, `Q` (or `P̄, Q̄`, `P̃, Q̃`). -/
structure LCase (K : Type*) where
  /-- The operator `L` with `B^T = b^T L`. -/
  L : Op K
  /-- Butcher's `P`. -/
  P : K
  /-- Butcher's `Q`. -/
  Q : K

/-- A right vector `D = L c` with Butcher's scalars `R`, `S` (or `R̄, S̄`). -/
structure RCase (K : Type*) where
  /-- The operator `L` with `D = L c`. -/
  L : Op K
  /-- Butcher's `R`. -/
  R : K
  /-- Butcher's `S`. -/
  S : K

/-- Butcher's (2.1), left half: `B^T M c = P b^T A² M c + Q b^T A M c` at the moment level, for
every operator `M`; the words of `L` have length `≤ 2`. -/
def LCase.Good (n : ℕ) (B : LCase K) : Prop :=
  Short 2 B.L ∧ ∀ M : Op K,
    mom n (B.L ⋆ M) = B.P * momW n [Letter.A, Letter.A] M + B.Q * momW n [Letter.A] M

/-- Left half of (2.2) (`B̄`): `B̄^T M c = b^T A³ M c + P̄ b^T A² M c + Q̄ b^T A M c`; words of
length `≤ 3`. -/
def LCase.GoodBar (n : ℕ) (B : LCase K) : Prop :=
  Short 3 B.L ∧ ∀ M : Op K,
    mom n (B.L ⋆ M) = momW n [Letter.A, Letter.A, Letter.A] M
      + B.P * momW n [Letter.A, Letter.A] M + B.Q * momW n [Letter.A] M

/-- Left half of the corrected (2.5) (`B̃`): `B̃^T M c = P̃ b^T A M c + Q̃ b^T M c`; words of
length `≤ 2`. -/
def LCase.GoodTil (n : ℕ) (B : LCase K) : Prop :=
  Short 2 B.L ∧ ∀ M : Op K,
    mom n (B.L ⋆ M) = B.P * momW n [Letter.A] M + B.Q * momW n [] M

/-- Butcher's (2.1), right half: `b^T u D = R b^T u A c + S b^T u c` at the moment level, for
every word `u`; the words of `L` have length `≤ 1`. -/
def RCase.Good (n : ℕ) (D : RCase K) : Prop :=
  Short 1 D.L ∧ ∀ u : Word,
    momW n u D.L = D.R * mu n (u ++ [Letter.A]) + D.S * mu n u

/-- Right half of (2.3) (`D̄`): `b^T u D̄ = b^T u A² c + R̄ b^T u A c + S̄ b^T u c`; words of
length `≤ 2`. -/
def RCase.GoodBar (n : ℕ) (D : RCase K) : Prop :=
  Short 2 D.L ∧ ∀ u : Word,
    momW n u D.L = mu n (u ++ [Letter.A, Letter.A]) + D.R * mu n (u ++ [Letter.A]) + D.S * mu n u

theorem RCase.Good.momW {n : ℕ} {D : RCase K} (hD : D.Good n) (u : Word) :
    RK.B85.momW n u D.L = D.R * mu n (u ++ [Letter.A]) + D.S * mu n u := hD.2 u

theorem RCase.GoodBar.momW {n : ℕ} {D : RCase K} (hD : D.GoodBar n) (u : Word) :
    RK.B85.momW n u D.L =
      mu n (u ++ [Letter.A, Letter.A]) + D.R * mu n (u ++ [Letter.A]) + D.S * mu n u := hD.2 u

/-! ### The moments `u_k`, `ū_k`, `ũ_k` (p. 524-525) -/

/-- Butcher's `u_k = P/(8-k+n)! + Q/(7-k+n)!`. -/
def uu (n : ℕ) (P Q : K) (k : ℕ) : K := P * ifac n (8 - k) + Q * ifac n (7 - k)

/-- Butcher's `ū_k = 1/(8-k+n)! + P̄/(7-k+n)! + Q̄/(6-k+n)!`. -/
def ubar (n : ℕ) (P Q : K) (k : ℕ) : K := ifac n (8 - k) + P * ifac n (7 - k) + Q * ifac n (6 - k)

/-- Butcher's `ũ_k = P̃/(7-k+n)! + Q̃/(6-k+n)!`. -/
def util (n : ℕ) (P Q : K) (k : ℕ) : K := P * ifac n (7 - k) + Q * ifac n (6 - k)

/-- `A^m` as a word. -/
abbrev Apow (m : ℕ) : Word := List.replicate m Letter.A

theorem mu_Apow [CharZero K] (n m : ℕ) : (mu n (Apow m) : K) = ifac n (m + 2) := by
  induction m generalizing n with
  | zero => simp [mu, lam, catMom, ifac]
  | succ m ih =>
    rw [Apow, List.replicate_succ, mu_A, ← Apow, ih]
    unfold ifac; congr 3; ring

theorem momW_Apow_one [CharZero K] (n : ℕ) (u : Word) (m : ℕ) :
    momW n u ([(1, Apow m)] : Op K) = mu n (u ++ Apow m) := by
  simp [momW_cons]

theorem Apow_append (k m : ℕ) : Apow k ++ Apow m = Apow (k + m) := by
  rw [Apow, Apow, Apow, List.replicate_add]

/-- **Meaning of `u_k`**: `B^T A^(4-k) c = u_k` (`k ≤ 4`). -/
theorem uu_spec [CharZero K] {n : ℕ} {B : LCase K} (hB : B.Good n) {k : ℕ} (hk : k ≤ 4) :
    mom n (B.L ⋆ [(1, Apow (4 - k))]) = uu n B.P B.Q k := by
  rw [hB.2, momW_Apow_one, momW_Apow_one]
  have e2 : [Letter.A, Letter.A] ++ Apow (4 - k) = Apow (2 + (4 - k)) := by
    rw [← Apow_append]; rfl
  have e1 : [Letter.A] ++ Apow (4 - k) = Apow (1 + (4 - k)) := by
    rw [← Apow_append]; rfl
  rw [e2, e1, mu_Apow, mu_Apow, uu, show 2 + (4 - k) + 2 = 8 - k by omega,
    show 1 + (4 - k) + 2 = 7 - k by omega]

/-- **Meaning of `ū_k`**: `B̄^T A^(3-k) c = ū_k` (`k ≤ 3`). -/
theorem ubar_spec [CharZero K] {n : ℕ} {B : LCase K} (hB : B.GoodBar n) {k : ℕ} (hk : k ≤ 3) :
    mom n (B.L ⋆ [(1, Apow (3 - k))]) = ubar n B.P B.Q k := by
  rw [hB.2, momW_Apow_one, momW_Apow_one, momW_Apow_one]
  have e3 : [Letter.A, Letter.A, Letter.A] ++ Apow (3 - k) = Apow (3 + (3 - k)) := by
    rw [← Apow_append]; rfl
  have e2 : [Letter.A, Letter.A] ++ Apow (3 - k) = Apow (2 + (3 - k)) := by
    rw [← Apow_append]; rfl
  have e1 : [Letter.A] ++ Apow (3 - k) = Apow (1 + (3 - k)) := by
    rw [← Apow_append]; rfl
  rw [e3, e2, e1, mu_Apow, mu_Apow, mu_Apow, ubar, show 3 + (3 - k) + 2 = 8 - k by omega,
    show 2 + (3 - k) + 2 = 7 - k by omega, show 1 + (3 - k) + 2 = 6 - k by omega]

/-- **Meaning of `ũ_k`**: `B̃^T A^(4-k) c = ũ_k` (`k ≤ 4`). -/
theorem util_spec [CharZero K] {n : ℕ} {B : LCase K} (hB : B.GoodTil n) {k : ℕ} (hk : k ≤ 4) :
    mom n (B.L ⋆ [(1, Apow (4 - k))]) = util n B.P B.Q k := by
  rw [hB.2, momW_Apow_one, momW_Apow_one]
  have e1 : [Letter.A] ++ Apow (4 - k) = Apow (1 + (4 - k)) := by
    rw [← Apow_append]; rfl
  rw [e1, List.nil_append, mu_Apow, mu_Apow, util, show 1 + (4 - k) + 2 = 7 - k by omega,
    show 4 - k + 2 = 6 - k by omega]

/-! ### Index layer: `B = L^T b`, `D = L c`, zero patterns -/

/-- The left vector `B^T = b^T L` of a left case (10 stages). -/
def Bvec (a : Tab K) (b : Vec K) (B : LCase K) : Vec K := leftVec a 10 b B.L

/-- The right vector `D = L c` of a right case. -/
def Dvec (a : Tab K) (D : RCase K) : Vec K := vec a D.L (nodes a)

/-- `b^T (L M L') c = B^T M D`. -/
theorem W_split (a : Tab K) (b : Vec K) (B : LCase K) (M : Op K) (D : RCase K) :
    dot 10 b (vec a (B.L ⋆ (M ⋆ D.L)) (nodes a)) = dot 10 (Bvec a b B) (vec a M (Dvec a D)) := by
  rw [vec_omul, vec_omul, Bvec, dot_leftVec, Dvec]

/-- Zero pattern of the left vectors: `B_8 = B_9 = B_10 = 0` (Butcher, 1-based). -/
def BZero (Bv : Vec K) : Prop := Bv 7 = 0 ∧ Bv 8 = 0 ∧ Bv 9 = 0

/-- Zero pattern of the right vectors: `D_1 = D_2 = D_3 = 0` (Butcher, 1-based). -/
def DZero (Dv : Vec K) : Prop := Dv 0 = 0 ∧ Dv 1 = 0 ∧ Dv 2 = 0

/-- The extra zero `B_7 = 0` (1-based; for `B̄` when `c_7 = 1`). -/
def BZero7 (Bv : Vec K) : Prop := Bv 6 = 0

/-- The extra zero `D_4 = 0` (1-based; for `D̄` when `c_4 = 0`). -/
def DZero4 (Dv : Vec K) : Prop := Dv 3 = 0

/-! ## Tactics -/

/-- Proof of `LCase.Good`/`GoodBar`/`GoodTil` for a concrete operator: expand, reduce every word to
the `n+k` level with `momW_C`, `momW_A`, then `field_simp`/`ring`. -/
macro "b85_lgood " d:ident : tactic => `(tactic| (
  refine ⟨by simp [Short, $d:ident, osc, osh, osh', oA, oC], fun M => ?_⟩
  simp only [$d:ident, osc, osh, osh', oA, oC, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, mom_append, mom_nil, add_zero, mom_smulW',
    momW_C, momW_A]
  push_cast
  ring))

/-- Proof of `RCase.Good`/`GoodBar` for a concrete operator. -/
macro "b85_rgood " d:ident : tactic => `(tactic| (
  refine ⟨by simp [Short, $d:ident, osc, osh, osh', oA, oC], fun u => ?_⟩
  simp only [$d:ident, osc, osh, osh', oA, oC, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_cons, momW_nil, add_zero,
    mu_append_C, mu_append_CC, one_mul, mul_one]
  ring))

/-- Evaluate an entry of a concrete left vector `Bvec` as a polynomial in the tableau entries. -/
macro "b85_leval" : tactic => `(tactic| (
  simp only [Bvec, leftVec, leftAct, osc, osh, osh', oA, oC, omul_cons, omul_nil, smulW_cons,
    smulW_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, peelB,
    sum_filter, sum_range_succ, sum_range_zero]
  norm_num))

/-- Evaluate an entry of a concrete right vector `Dvec`. -/
macro "b85_reval" : tactic => `(tactic| (
  simp only [Dvec, vec, act, osc, osh, osh', oA, oC, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, mulA, mulC, sum_range_succ, sum_range_zero, nodes_zero']))

/-! ## B-cases A-F (p. 522-523) -/

section Bcases
open Letter

/-- Case A: `B^T = b^T [b9(c10-c9) A² - b10 a10,9 (c10 - C) A]` with `b9c = b9(c10-c9)`,
`t = b10 a10,9`; `P = b9(c10-c9) - (n+1) b10 a10,9`, `Q = b10 a10,9 (1-c10)`. -/
def caseA (n : ℕ) (b9c t c10 : K) : LCase K :=
  ⟨[(b9c, [A, A]), (-(t * c10), [A]), (t, [C, A])], b9c - ((n : K) + 1) * t, t * (1 - c10)⟩

/-- Case B: `B^T = b^T A (c8 - C)`; `P = n+2`, `Q = -(1-c8)`. -/
def caseB (n : ℕ) (c8 : K) : LCase K := ⟨[(c8, [A]), (-1, [A, C])], (n : K) + 2, -(1 - c8)⟩

/-- Case C: `B^T = b^T [x (1-C) A - y (1-C)(c9-C)]` with `x = b8(1-c8)(c9-c8)`,
`y = b9(1-c9)a98`; `P = (n+1)(x - (n+2) y)`, `Q = (n+1)(1-c9) y`. -/
def caseC (n : ℕ) (x y c9 : K) : LCase K :=
  ⟨[(x, [A]), (-x, [C, A]), (-(y * c9), []), (y * (1 + c9), [C]), (-y, [C, C])],
    ((n : K) + 1) * x - ((n : K) + 1) * ((n : K) + 2) * y, ((n : K) + 1) * (1 - c9) * y⟩

/-- Case D: `B^T = b^T (1-C) A`; `P = n+1`, `Q = 0`. -/
def caseD (n : ℕ) : LCase K := ⟨[(1, [A]), (-1, [C, A])], (n : K) + 1, 0⟩

/-- Case E: `B^T = b^T [(n+2)(1-C) A - (1-C)(c9-C)]`; `P = 0`, `Q = (n+1)(1-c9)`. -/
def caseE (n : ℕ) (c9 : K) : LCase K :=
  ⟨[((n : K) + 2, [A]), (-((n : K) + 2), [C, A]), (-c9, []), (1 + c9, [C]), (-1, [C, C])],
    0, ((n : K) + 1) * (1 - c9)⟩

/-- Case F: `B^T = b^T [(n+1) A² - (c10-C) A]`; `P = 0`, `Q = 1 - c10`. -/
def caseF (n : ℕ) (c10 : K) : LCase K :=
  ⟨[((n : K) + 1, [A, A]), (-c10, [A]), (1, [C, A])], 0, 1 - c10⟩

end Bcases

section good
variable [CharZero K]

theorem caseA_good (n : ℕ) (b9c t c10 : K) : (caseA n b9c t c10).Good n := by b85_lgood caseA
theorem caseB_good (n : ℕ) (c8 : K) : (caseB n c8).Good n := by b85_lgood caseB
theorem caseC_good (n : ℕ) (x y c9 : K) : (caseC n x y c9).Good n := by b85_lgood caseC
theorem caseD_good (n : ℕ) : (caseD n : LCase K).Good n := by b85_lgood caseD
theorem caseE_good (n : ℕ) (c9 : K) : (caseE n c9).Good n := by b85_lgood caseE
theorem caseF_good (n : ℕ) (c10 : K) : (caseF n c10).Good n := by b85_lgood caseF

end good

/-! ### Butcher's quantities from the tableau (0-based indices) -/

/-- `t = b10 a10,9`. -/
def tB (a : Tab K) (b : Vec K) : K := b 9 * a 9 8
/-- `h = b9 (c10 - c9)`. -/
def hB (a : Tab K) (b : Vec K) : K := b 8 * (nodes a 9 - nodes a 8)
/-- `y = b9 (1 - c9) a98`. -/
def yB (a : Tab K) (b : Vec K) : K := b 8 * (1 - nodes a 8) * a 8 7
/-- `x = b8 (1 - c8)(c9 - c8)`. -/
def xB (a : Tab K) (b : Vec K) : K := b 7 * (1 - nodes a 7) * (nodes a 8 - nodes a 7)

/-- The six B-cases. -/
inductive BCase
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Butcher's case conditions (p. 522-523):
A: `t(1-c10) ≠ 0`, `h ≠ (n+1)t`; F: `t(1-c10) ≠ 0`, `h = (n+1)t`; B: `t = 0`, `c10 ≠ 1`;
C: `c10 = 1`, `y ≠ 0`, `x ≠ (n+2)y`; E: `c10 = 1`, `y ≠ 0`, `x = (n+2)y`; D: `c10 = 1`, `y = 0`. -/
def BCase.Hyp (n : ℕ) (a : Tab K) (b : Vec K) : BCase → Prop
  | .A => tB a b * (1 - nodes a 9) ≠ 0 ∧ hB a b ≠ ((n : K) + 1) * tB a b
  | .B => tB a b = 0 ∧ nodes a 9 ≠ 1
  | .C => nodes a 9 = 1 ∧ yB a b ≠ 0 ∧ xB a b ≠ ((n : K) + 2) * yB a b
  | .D => nodes a 9 = 1 ∧ yB a b = 0
  | .E => nodes a 9 = 1 ∧ yB a b ≠ 0 ∧ xB a b = ((n : K) + 2) * yB a b
  | .F => tB a b * (1 - nodes a 9) ≠ 0 ∧ hB a b = ((n : K) + 1) * tB a b

/-- The left case data of the tableau, by case. -/
def BCase.data (n : ℕ) (a : Tab K) (b : Vec K) : BCase → LCase K
  | .A => caseA n (hB a b) (tB a b) (nodes a 9)
  | .B => caseB n (nodes a 7)
  | .C => caseC n (xB a b) (yB a b) (nodes a 8)
  | .D => caseD n
  | .E => caseE n (nodes a 8)
  | .F => caseF n (nodes a 9)

/-- The B-cases are exhaustive. -/
theorem BCase.exhaustive (n : ℕ) (a : Tab K) (b : Vec K) : ∃ k : BCase, k.Hyp n a b := by
  by_cases h1 : tB a b * (1 - nodes a 9) = 0
  · by_cases h10 : nodes a 9 = 1
    · by_cases hy : yB a b = 0
      · exact ⟨.D, h10, hy⟩
      · by_cases hx : xB a b = ((n : K) + 2) * yB a b
        · exact ⟨.E, h10, hy, hx⟩
        · exact ⟨.C, h10, hy, hx⟩
    · refine ⟨.B, ?_, h10⟩
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd (by linear_combination -h) h10
  · by_cases hF : hB a b = ((n : K) + 1) * tB a b
    · exact ⟨.F, h1, hF⟩
    · exact ⟨.A, h1, hF⟩

theorem BCase.good [CharZero K] (n : ℕ) (a : Tab K) (b : Vec K) (k : BCase) :
    (k.data n a b).Good n := by
  cases k
  · exact caseA_good _ _ _ _
  · exact caseB_good _ _
  · exact caseC_good _ _ _ _
  · exact caseD_good _
  · exact caseE_good _ _
  · exact caseF_good _ _

/-! ### Zero patterns of the B-cases -/

section zeroB

-- `norm_num` (in `b85_leval`) closes some of the goals, `ring` or `linear_combination` the rest;
-- the same tactic script is used for every entry
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem caseA_zero (n : ℕ) (a : Tab K) (b : Vec K) : BZero (Bvec a b (BCase.data n a b .A)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [BCase.data, caseA, hB, tB]
    b85_leval <;> ring

theorem caseB_zero (n : ℕ) (a : Tab K) (b : Vec K) (h : tB a b = 0) :
    BZero (Bvec a b (BCase.data n a b .B)) := by
  unfold tB at h
  refine ⟨?_, ?_, ?_⟩
  · simp only [BCase.data, caseB]; b85_leval <;> ring
  · simp only [BCase.data, caseB]; b85_leval <;> linear_combination (nodes a 7 - nodes a 8) * h
  · simp only [BCase.data, caseB]; b85_leval <;> ring

theorem caseC_zero (n : ℕ) (a : Tab K) (b : Vec K) (h10 : nodes a 9 = 1) :
    BZero (Bvec a b (BCase.data n a b .C)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [BCase.data, caseC, xB, yB]
    b85_leval <;> simp only [h10] <;> ring

theorem caseD_zero (n : ℕ) (a : Tab K) (b : Vec K) (h10 : nodes a 9 = 1) (hy : yB a b = 0) :
    BZero (Bvec a b (BCase.data n a b .D)) := by
  unfold yB at hy
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [BCase.data, caseD]
    b85_leval <;> (try simp only [h10]) <;> first | ring1 | linear_combination hy

theorem caseE_zero (n : ℕ) (a : Tab K) (b : Vec K) (h10 : nodes a 9 = 1)
    (hE : xB a b = ((n : K) + 2) * yB a b) :
    BZero (Bvec a b (BCase.data n a b .E)) := by
  unfold xB yB at hE
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [BCase.data, caseE]
    b85_leval <;> (try simp only [h10]) <;> first | ring1 | linear_combination -hE

theorem caseF_zero (n : ℕ) (a : Tab K) (b : Vec K) (hF : hB a b = ((n : K) + 1) * tB a b) :
    BZero (Bvec a b (BCase.data n a b .F)) := by
  unfold hB tB at hF
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [BCase.data, caseF]
    b85_leval <;> first | ring1 | linear_combination -(a 8 7) * hF

/-- **Zero pattern of the B-cases**: `B_8 = B_9 = B_10 = 0` (1-based) in every case. -/
theorem BCase.zero (n : ℕ) (a : Tab K) (b : Vec K) (k : BCase) (h : k.Hyp n a b) :
    BZero (Bvec a b (k.data n a b)) := by
  cases k
  · exact caseA_zero n a b
  · exact caseB_zero n a b h.1
  · exact caseC_zero n a b h.1
  · exact caseD_zero n a b h.1 h.2
  · exact caseE_zero n a b h.1 h.2.2
  · exact caseF_zero n a b h.2

end zeroB

/-! ### `P`, `Q` in the B-cases -/

section PQ
variable [CharZero K]

theorem natCast_add_two_ne_zero (n : ℕ) : (n : K) + 2 ≠ 0 := by
  exact_mod_cast (show n + 2 ≠ 0 by omega)
theorem natCast_add_three_ne_zero (n : ℕ) : (n : K) + 3 ≠ 0 := by
  exact_mod_cast (show n + 3 ≠ 0 by omega)

theorem caseA_PQ {n : ℕ} {a : Tab K} {b : Vec K} (h : BCase.Hyp n a b .A) :
    (BCase.data n a b .A).P ≠ 0 ∧ (BCase.data n a b .A).Q ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [BCase.data, caseA]; exact sub_ne_zero.mpr h.2
  · simp only [BCase.data, caseA]; exact h.1

theorem caseB_P (n : ℕ) (a : Tab K) (b : Vec K) : (BCase.data n a b .B).P ≠ 0 := by
  simp only [BCase.data, caseB]; exact natCast_add_two_ne_zero n

theorem caseC_PQ {n : ℕ} {a : Tab K} {b : Vec K} (h : BCase.Hyp n a b .C) :
    (BCase.data n a b .C).P ≠ 0 ∧ (BCase.data n a b .C).Q ≠ 0 := by
  obtain ⟨-, hy, hx⟩ := h
  have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hc9 : 1 - nodes a 8 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  refine ⟨?_, ?_⟩
  · simp only [BCase.data, caseC]
    rw [show ((n : K) + 1) * xB a b - ((n : K) + 1) * ((n : K) + 2) * yB a b
        = ((n : K) + 1) * (xB a b - ((n : K) + 2) * yB a b) by ring]
    exact mul_ne_zero h1 (sub_ne_zero.mpr hx)
  · simp only [BCase.data, caseC]
    exact mul_ne_zero (mul_ne_zero h1 hc9) hy

theorem caseD_PQ (n : ℕ) (a : Tab K) (b : Vec K) :
    (BCase.data n a b .D).P ≠ 0 ∧ (BCase.data n a b .D).Q = 0 := by
  refine ⟨?_, rfl⟩
  simp only [BCase.data, caseD]; exact Nat.cast_add_one_ne_zero n

theorem caseE_PQ {n : ℕ} {a : Tab K} {b : Vec K} (h : BCase.Hyp n a b .E) :
    (BCase.data n a b .E).P = 0 ∧ (BCase.data n a b .E).Q ≠ 0 := by
  obtain ⟨-, hy, -⟩ := h
  have hc9 : 1 - nodes a 8 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  refine ⟨rfl, ?_⟩
  simp only [BCase.data, caseE]
  exact mul_ne_zero (Nat.cast_add_one_ne_zero n) hc9

theorem caseF_PQ {n : ℕ} {a : Tab K} {b : Vec K} (h : BCase.Hyp n a b .F) :
    (BCase.data n a b .F).P = 0 ∧ (BCase.data n a b .F).Q ≠ 0 := by
  refine ⟨rfl, ?_⟩
  simp only [BCase.data, caseF]
  exact right_ne_zero_of_mul h.1

/-- `P` and `Q` do not both vanish. -/
theorem BCase.PQ_ne {n : ℕ} {a : Tab K} {b : Vec K} {k : BCase} (h : k.Hyp n a b) :
    (k.data n a b).P ≠ 0 ∨ (k.data n a b).Q ≠ 0 := by
  cases k
  · exact Or.inl (caseA_PQ h).1
  · exact Or.inl (caseB_P n a b)
  · exact Or.inl (caseC_PQ h).1
  · exact Or.inl (caseD_PQ n a b).1
  · exact Or.inr (caseE_PQ h).2
  · exact Or.inr (caseF_PQ h).2

/-- `PQ = 0` happens only in B with `c8 = 1`, D, E, F. -/
theorem BCase.PQ_eq_zero {n : ℕ} {a : Tab K} {b : Vec K} {k : BCase} (h : k.Hyp n a b)
    (hPQ : (k.data n a b).P * (k.data n a b).Q = 0) :
    (k = .B ∧ nodes a 7 = 1) ∨ k = .D ∨ k = .E ∨ k = .F := by
  cases k
  · exact absurd hPQ (mul_ne_zero (caseA_PQ h).1 (caseA_PQ h).2)
  · left; refine ⟨rfl, ?_⟩
    rcases mul_eq_zero.mp hPQ with h' | h'
    · exact absurd h' (caseB_P n a b)
    · simp only [BCase.data, caseB] at h'; linear_combination h'
  · exact absurd hPQ (mul_ne_zero (caseC_PQ h).1 (caseC_PQ h).2)
  · simp
  · simp
  · simp

end PQ

/-! ## D-cases a-c (p. 523) -/

section Dcases
open Letter

/-- Case a: `D = [c3(c3-c2) A - a32 c2 (C - c2)] c`; `R = c3(c3-c2) - 2 a32 c2`, `S = a32 c2²`. -/
def casea (c2 c3 a32 : K) : RCase K :=
  ⟨[(c3 * (c3 - c2), [A]), (-(a32 * c2), [C]), (a32 * c2 * c2, [])],
    c3 * (c3 - c2) - 2 * a32 * c2, a32 * c2 ^ 2⟩

/-- Case b: `D = A c`; `R = 1`, `S = 0`. -/
def caseb : RCase K := ⟨[(1, [A])], 1, 0⟩

/-- Case c: `D = [2A - (C - c2)] c`; `R = 0`, `S = c2`. -/
def casec (c2 : K) : RCase K := ⟨[(2, [A]), (-1, [C]), (c2, [])], 0, c2⟩

end Dcases

section goodD
variable [CharZero K]

theorem casea_good (n : ℕ) (c2 c3 a32 : K) : (casea c2 c3 a32).Good n := by b85_rgood casea
theorem caseb_good (n : ℕ) : (caseb : RCase K).Good n := by b85_rgood caseb
theorem casec_good (n : ℕ) (c2 : K) : (casec c2).Good n := by b85_rgood casec

end goodD

/-- The three D-cases. -/
inductive DCase
  | a | b | c
  deriving DecidableEq, Repr

/-- Butcher's case conditions (p. 523), with `c2 = nodes a 1`, `c3 = nodes a 2`, `a32 = a 2 1`:
a: `a32 c2 ≠ 0`, `c3(c3-c2) ≠ 2 a32 c2`; b: `a32 c2 = 0`; c: `c3(c3-c2) = 2 a32 c2 ≠ 0`. -/
def DCase.Hyp (a : Tab K) : DCase → Prop
  | .a => a 2 1 * nodes a 1 ≠ 0 ∧ nodes a 2 * (nodes a 2 - nodes a 1) ≠ 2 * (a 2 1 * nodes a 1)
  | .b => a 2 1 * nodes a 1 = 0
  | .c => a 2 1 * nodes a 1 ≠ 0 ∧ nodes a 2 * (nodes a 2 - nodes a 1) = 2 * (a 2 1 * nodes a 1)

/-- The right case data of the tableau, by case. -/
def DCase.data (a : Tab K) : DCase → RCase K
  | .a => casea (nodes a 1) (nodes a 2) (a 2 1)
  | .b => caseb
  | .c => casec (nodes a 1)

/-- The D-cases are exhaustive. -/
theorem DCase.exhaustive (a : Tab K) : ∃ k : DCase, k.Hyp a := by
  by_cases h : a 2 1 * nodes a 1 = 0
  · exact ⟨.b, h⟩
  · by_cases hc : nodes a 2 * (nodes a 2 - nodes a 1) = 2 * (a 2 1 * nodes a 1)
    · exact ⟨.c, h, hc⟩
    · exact ⟨.a, h, hc⟩

theorem DCase.good [CharZero K] (n : ℕ) (a : Tab K) (k : DCase) : (k.data a).Good n := by
  cases k
  · exact casea_good _ _ _ _
  · exact caseb_good _
  · exact casec_good _ _

/-! ### Zero patterns of the D-cases -/

theorem casea_zero (a : Tab K) : DZero (Dvec a (DCase.data a .a)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [DCase.data, casea]
    b85_reval
    ring

theorem caseb_zero (a : Tab K) (h : a 2 1 * nodes a 1 = 0) : DZero (Dvec a (DCase.data a .b)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [DCase.data, caseb]; b85_reval; ring
  · simp only [DCase.data, caseb]; b85_reval; ring
  · simp only [DCase.data, caseb]; b85_reval; linear_combination h

theorem casec_zero (a : Tab K)
    (h : nodes a 2 * (nodes a 2 - nodes a 1) = 2 * (a 2 1 * nodes a 1)) :
    DZero (Dvec a (DCase.data a .c)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [DCase.data, casec]; b85_reval; ring
  · simp only [DCase.data, casec]; b85_reval; ring
  · simp only [DCase.data, casec]; b85_reval; linear_combination -h

/-- **Zero pattern of the D-cases**: `D_1 = D_2 = D_3 = 0` (1-based) in every case. -/
theorem DCase.zero (a : Tab K) (k : DCase) (h : k.Hyp a) : DZero (Dvec a (k.data a)) := by
  cases k
  · exact casea_zero a
  · exact caseb_zero a h
  · exact casec_zero a h.2

/-! ### `R`, `S` in the D-cases -/

theorem casea_RS {a : Tab K} (h : DCase.Hyp a .a) :
    (DCase.data a .a).R ≠ 0 ∧ (DCase.data a .a).S ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  have hc2 : nodes a 1 ≠ 0 := right_ne_zero_of_mul h1
  refine ⟨?_, ?_⟩
  · simp only [DCase.data, casea]
    intro hR; apply h2; linear_combination hR
  · simp only [DCase.data, casea]
    rw [show a 2 1 * nodes a 1 ^ 2 = (a 2 1 * nodes a 1) * nodes a 1 by ring]
    exact mul_ne_zero h1 hc2

theorem caseb_RS (a : Tab K) : (DCase.data a .b).R ≠ 0 ∧ (DCase.data a .b).S = 0 := by
  simp [DCase.data, caseb]

theorem casec_RS {a : Tab K} (h : DCase.Hyp a .c) :
    (DCase.data a .c).R = 0 ∧ (DCase.data a .c).S ≠ 0 := by
  refine ⟨rfl, ?_⟩
  simp only [DCase.data, casec]
  exact right_ne_zero_of_mul h.1

/-- `R` and `S` do not both vanish. -/
theorem DCase.RS_ne {a : Tab K} {k : DCase} (h : k.Hyp a) :
    (k.data a).R ≠ 0 ∨ (k.data a).S ≠ 0 := by
  cases k
  · exact Or.inl (casea_RS h).1
  · exact Or.inl (caseb_RS a).1
  · exact Or.inr (casec_RS h).2

/-- `RS = 0` happens only in cases b, c. -/
theorem DCase.RS_eq_zero {a : Tab K} {k : DCase} (h : k.Hyp a)
    (hRS : (k.data a).R * (k.data a).S = 0) : k = .b ∨ k = .c := by
  cases k
  · exact absurd hRS (mul_ne_zero (casea_RS h).1 (casea_RS h).2)
  · simp
  · simp

/-! ## `B̄` (p. 523): needs some `c_i = 1`, `i ∈ {8, 9, 10}` -/

/-- `(1-x)(1-θ₁-x)(1-θ₂-x)`. -/
def thetaPoly (θ₁ θ₂ x : K) : K := (1 - x) * (1 - θ₁ - x) * (1 - θ₂ - x)

/-- `B̄^T = b^T (1-C)(1-θ₁-C)(1-θ₂-C) / ((n+1)(n+2)(n+3))`; `P̄ = -(θ₁+θ₂)/(n+3)`,
`Q̄ = θ₁θ₂/((n+2)(n+3))`. -/
def Bbar (n : ℕ) (θ₁ θ₂ : K) : LCase K :=
  ⟨osc (1 / (((n : K) + 1) * ((n : K) + 2) * ((n : K) + 3))) ⋆ osh' 1 ⋆ osh' (1 - θ₁)
      ⋆ osh' (1 - θ₂),
    -(θ₁ + θ₂) / ((n : K) + 3), θ₁ * θ₂ / (((n : K) + 2) * ((n : K) + 3))⟩

/-- Conditions on `θ₁`, `θ₂`: both nonzero, and `thetaPoly θ₁ θ₂ c_i = 0` for `i = 8, 9, 10`
(1-based). -/
def BbarHyp (a : Tab K) (θ₁ θ₂ : K) : Prop :=
  θ₁ ≠ 0 ∧ θ₂ ≠ 0 ∧ thetaPoly θ₁ θ₂ (nodes a 7) = 0 ∧ thetaPoly θ₁ θ₂ (nodes a 8) = 0 ∧
    thetaPoly θ₁ θ₂ (nodes a 9) = 0

open Classical in
/-- `θ(x) = 1 - x` if `x ≠ 1`, else `1`: nonzero, and `(1-x)(1-θ(x)-x) = 0`. -/
def thetaOf (x : K) : K := if x = 1 then 1 else 1 - x

theorem thetaOf_ne_zero (x : K) : thetaOf x ≠ 0 := by
  unfold thetaOf; split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (Ne.symm h)

theorem thetaOf_root (x : K) : (1 - x) * (1 - thetaOf x - x) = 0 := by
  unfold thetaOf; split_ifs with h
  · simp [h]
  · ring

/-- **Existence of `θ`** when some `c_i = 1`, `i ∈ {8, 9, 10}` (1-based). -/
theorem exists_theta (a : Tab K) (h : nodes a 7 = 1 ∨ nodes a 8 = 1 ∨ nodes a 9 = 1) :
    ∃ θ₁ θ₂ : K, BbarHyp a θ₁ θ₂ := by
  have r := thetaOf_root (K := K)
  rcases h with h | h | h
  · refine ⟨thetaOf (nodes a 8), thetaOf (nodes a 9), thetaOf_ne_zero _, thetaOf_ne_zero _,
      ?_, ?_, ?_⟩ <;> unfold thetaPoly
    · simp [h]
    · linear_combination (1 - thetaOf (nodes a 9) - nodes a 8) * r (nodes a 8)
    · linear_combination (1 - thetaOf (nodes a 8) - nodes a 9) * r (nodes a 9)
  · refine ⟨thetaOf (nodes a 7), thetaOf (nodes a 9), thetaOf_ne_zero _, thetaOf_ne_zero _,
      ?_, ?_, ?_⟩ <;> unfold thetaPoly
    · linear_combination (1 - thetaOf (nodes a 9) - nodes a 7) * r (nodes a 7)
    · simp [h]
    · linear_combination (1 - thetaOf (nodes a 7) - nodes a 9) * r (nodes a 9)
  · refine ⟨thetaOf (nodes a 7), thetaOf (nodes a 8), thetaOf_ne_zero _, thetaOf_ne_zero _,
      ?_, ?_, ?_⟩ <;> unfold thetaPoly
    · linear_combination (1 - thetaOf (nodes a 8) - nodes a 7) * r (nodes a 7)
    · linear_combination (1 - thetaOf (nodes a 7) - nodes a 8) * r (nodes a 8)
    · simp [h]

theorem Bbar_good [CharZero K] (n : ℕ) (θ₁ θ₂ : K) : (Bbar n θ₁ θ₂).GoodBar n := by
  have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have h2 := natCast_add_two_ne_zero (K := K) n
  have h3 := natCast_add_three_ne_zero (K := K) n
  refine ⟨by simp [Short, Bbar, osc, osh'], fun M => ?_⟩
  simp only [Bbar, osc, osh', omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, mom_append, mom_smulW', momW_C, momW_A]
  push_cast
  field_simp
  ring

/-- Entries of `B̄`: `B̄_i = b_i thetaPoly θ₁ θ₂ c_i / ((n+1)(n+2)(n+3))`. -/
theorem Bvec_Bbar [CharZero K] (n : ℕ) (a : Tab K) (b : Vec K) (θ₁ θ₂ : K) (i : ℕ) :
    Bvec a b (Bbar n θ₁ θ₂) i =
      b i * thetaPoly θ₁ θ₂ (nodes a i) / (((n : K) + 1) * ((n : K) + 2) * ((n : K) + 3)) := by
  simp only [Bvec, Bbar, leftVec, leftAct, osc, osh', omul_cons, omul_nil, smulW_cons,
    smulW_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    thetaPoly]
  ring

/-- **Zero pattern of `B̄`**: `B̄_8 = B̄_9 = B̄_10 = 0` (1-based). -/
theorem Bbar_zero [CharZero K] (n : ℕ) (a : Tab K) (b : Vec K) {θ₁ θ₂ : K}
    (h : BbarHyp a θ₁ θ₂) : BZero (Bvec a b (Bbar n θ₁ θ₂)) := by
  obtain ⟨-, -, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [Bvec_Bbar] <;> simp [h7, h8, h9]

/-- `B̄_7 = 0` (1-based) when `c7 = 1`. -/
theorem Bbar_zero7 [CharZero K] (n : ℕ) (a : Tab K) (b : Vec K) (θ₁ θ₂ : K) (h : nodes a 6 = 1) :
    BZero7 (Bvec a b (Bbar n θ₁ θ₂)) := by
  rw [BZero7, Bvec_Bbar]; simp [thetaPoly, h]

theorem Bbar_Q_ne [CharZero K] (n : ℕ) {θ₁ θ₂ : K} (h1 : θ₁ ≠ 0) (h2 : θ₂ ≠ 0) :
    (Bbar n θ₁ θ₂).Q ≠ 0 := by
  simp only [Bbar]
  exact div_ne_zero (mul_ne_zero h1 h2)
    (mul_ne_zero (natCast_add_two_ne_zero n) (natCast_add_three_ne_zero n))

/-! ## `B̃` (p. 523, case F) -/

section Btil
open Letter

/-- `B̃^T = b^T ((n+1)A - (c10 - C))(c8 - C)`; `P̃ = (n+1)(1-c10)`, `Q̃ = -(1-c8)(1-c10)`. -/
def Btil (n : ℕ) (c8 c10 : K) : LCase K :=
  ⟨[((n : K) + 1, [A]), (-c10, []), (1, [C])] ⋆ osh' c8,
    ((n : K) + 1) * (1 - c10), -((1 - c8) * (1 - c10))⟩

end Btil

theorem Btil_good [CharZero K] (n : ℕ) (c8 c10 : K) : (Btil n c8 c10).GoodTil n := by
  b85_lgood Btil

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **Zero pattern of `B̃`**: `B̃_8 = B̃_9 = B̃_10 = 0` (1-based) under the hypothesis of case F
(`B̃_9 = (c9 - c8) · hyp_F`). -/
theorem Btil_zero (n : ℕ) (a : Tab K) (b : Vec K) (hF : hB a b = ((n : K) + 1) * tB a b) :
    BZero (Bvec a b (Btil n (nodes a 7) (nodes a 9))) := by
  unfold hB tB at hF
  refine ⟨?_, ?_, ?_⟩
  · simp only [Btil]; b85_leval <;> ring
  · simp only [Btil]; b85_leval <;> linear_combination (nodes a 8 - nodes a 7) * hF
  · simp only [Btil]; b85_leval <;> ring

theorem Btil_PQ [CharZero K] (n : ℕ) {c8 c10 : K} (h8 : c8 ≠ 1) (h10 : c10 ≠ 1) :
    (Btil n c8 c10).P ≠ 0 ∧ (Btil n c8 c10).Q ≠ 0 := by
  have h8' : 1 - c8 ≠ 0 := sub_ne_zero.mpr (Ne.symm h8)
  have h10' : 1 - c10 ≠ 0 := sub_ne_zero.mpr (Ne.symm h10)
  simp only [Btil]
  exact ⟨mul_ne_zero (Nat.cast_add_one_ne_zero n) h10', neg_ne_zero.mpr (mul_ne_zero h8' h10')⟩

/-! ## `D̄` (p. 523) -/

/-- `x(x-φ₁)(x-φ₂)`. -/
def phiPoly (φ₁ φ₂ x : K) : K := x * (x - φ₁) * (x - φ₂)

/-- `D̄ = (1/6)(C-φ₁)(C-φ₂) c`; `R̄ = -(φ₁+φ₂)/3`, `S̄ = φ₁φ₂/6`. -/
def Dbar (φ₁ φ₂ : K) : RCase K :=
  ⟨osc (1 / 6) ⋆ osh φ₁ ⋆ osh φ₂, -(φ₁ + φ₂) / 3, φ₁ * φ₂ / 6⟩

/-- Conditions on `φ₁`, `φ₂`: both nonzero, and `phiPoly φ₁ φ₂ c_i = 0` for `i = 2, 3`
(1-based). -/
def DbarHyp (a : Tab K) (φ₁ φ₂ : K) : Prop :=
  φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ phiPoly φ₁ φ₂ (nodes a 1) = 0 ∧ phiPoly φ₁ φ₂ (nodes a 2) = 0

open Classical in
/-- `φ(x) = x` if `x ≠ 0`, else `1`: nonzero, and `x(x-φ(x)) = 0`. -/
def phiOf (x : K) : K := if x = 0 then 1 else x

theorem phiOf_ne_zero (x : K) : phiOf x ≠ 0 := by
  unfold phiOf; split_ifs with h
  · exact one_ne_zero
  · exact h

theorem phiOf_root (x : K) : x * (x - phiOf x) = 0 := by
  unfold phiOf; split_ifs with h
  · simp [h]
  · ring

/-- **Existence of `φ`** (no hypothesis needed). -/
theorem exists_phi (a : Tab K) : ∃ φ₁ φ₂ : K, DbarHyp a φ₁ φ₂ :=
  ⟨phiOf (nodes a 1), phiOf (nodes a 2), phiOf_ne_zero _, phiOf_ne_zero _,
    by unfold phiPoly; linear_combination (nodes a 1 - phiOf (nodes a 2)) * phiOf_root (nodes a 1),
    by unfold phiPoly; linear_combination (nodes a 2 - phiOf (nodes a 1)) * phiOf_root (nodes a 2)⟩

theorem Dbar_good [CharZero K] (n : ℕ) (φ₁ φ₂ : K) : (Dbar φ₁ φ₂).GoodBar n := by
  b85_rgood Dbar

/-- Entries of `D̄`: `D̄_i = phiPoly φ₁ φ₂ c_i / 6`. -/
theorem Dvec_Dbar (a : Tab K) (φ₁ φ₂ : K) (i : ℕ) :
    Dvec a (Dbar φ₁ φ₂) i = phiPoly φ₁ φ₂ (nodes a i) / 6 := by
  simp only [Dvec, Dbar, vec, act, osc, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, mulC, phiPoly]
  ring

/-- **Zero pattern of `D̄`**: `D̄_1 = D̄_2 = D̄_3 = 0` (1-based). -/
theorem Dbar_zero (a : Tab K) {φ₁ φ₂ : K} (h : DbarHyp a φ₁ φ₂) :
    DZero (Dvec a (Dbar φ₁ φ₂)) := by
  obtain ⟨-, -, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [Dvec_Dbar]
  · simp [phiPoly, nodes_zero']
  · simp [h2]
  · simp [h3]

/-- `D̄_4 = 0` (1-based) when `c4 = 0`. -/
theorem Dbar_zero4 (a : Tab K) (φ₁ φ₂ : K) (h : nodes a 3 = 0) : DZero4 (Dvec a (Dbar φ₁ φ₂)) := by
  rw [DZero4, Dvec_Dbar]; simp [phiPoly, h]

theorem Dbar_S_ne [CharZero K] {φ₁ φ₂ : K} (h1 : φ₁ ≠ 0) (h2 : φ₂ ≠ 0) : (Dbar φ₁ φ₂).S ≠ 0 := by
  simp only [Dbar]
  exact div_ne_zero (mul_ne_zero h1 h2) (by norm_num)

end RK.B85
