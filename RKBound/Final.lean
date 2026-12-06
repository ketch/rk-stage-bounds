module

public import RKBound.Main
public import RKBound.Matrix
import RKBound.B85.Main
import RKBound.P2.ThmA.Main
import RKBound.P2.ThmB.Main
import RKBound.P2.Reductions
import RKBound.Release

public section

/-!
# The stage bound without hypotheses (Phase II)

`stage_bound` (`RKBound/Main.lean`) assumes `Butcher1985 K`, `StatementA K` and `StatementB K`.
All three are now theorems over every field of characteristic zero:

* `RK.B85.butcher1985_holds : Butcher1985 K` (Butcher 1985, `RKBound/B85/`);
* `RK.ThmA.statementA_holds : StatementA K` (proof.tex, Theorem A; `RKBound/P2/ThmA/`);
* `RK.statementB_holds : StatementB K` (proof.tex, Theorem B; `RKBound/P2/ThmB/`).

So an explicit Runge–Kutta method of order `p ≥ 9` has at least `p + 4` stages.

The proof uses only the word (caterpillar) conditions, so the bound also holds under the weaker
hypotheses of proof.tex: `not_cat_9_12_unconditional` (Cat_n(9,12) is empty, word conditions
only, no condition on `∑ b_i`), `stage_bound_cat_unconditional` (any tableau in Cat_n(p,s) with
`p ≥ 9`), and `stage_bound_caterpillar_unconditional` / `stage_bound_matrix_caterpillar_unconditional`
(caterpillar order `p`, i.e. order conditions for rooted caterpillars only).
-/

namespace RK

variable {K : Type*} [Field K] [CharZero K]

/-- **Main theorem.** Over any field of characteristic zero, an explicit `s`-stage Runge–Kutta
method of order `p ≥ 9` has `s ≥ p + 4`. -/
theorem stage_bound_unconditional (a : Tab K) (b : Vec K) (s p : ℕ) (hp : 9 ≤ p)
    (hord : HasOrder a b s p) : p + 4 ≤ s :=
  stage_bound B85.butcher1985_holds ThmA.statementA_holds statementB_holds a b s p hp hord

/-- The same, for a strictly lower triangular Butcher matrix `M` and weights `b`. -/
theorem stage_bound_matrix_unconditional {s : ℕ} {M : Matrix (Fin s) (Fin s) K}
    (hM : StrictLower M) (b : Fin s → K) (p : ℕ) (hp : 9 ≤ p) (hord : MHasOrder M b p) :
    p + 4 ≤ s :=
  stage_bound_matrix B85.butcher1985_holds ThmA.statementA_holds statementB_holds hM b p hp hord

/-- No explicit Runge–Kutta method with 12 or fewer stages has order 9. -/
theorem no_order9_12stages_unconditional (a : Tab K) (b : Vec K) (s : ℕ) (hs : s ≤ 12) :
    ¬ HasOrder a b s 9 :=
  no_order9_12stages B85.butcher1985_holds ThmA.statementA_holds statementB_holds a b s hs

/-- **Theorem (B) + (A) + Butcher 1985, word-only form** (proof.tex, prop:final): for every `n`,
no tableau satisfies the word conditions Cat_n(9,12). No condition on `∑ b_i` is assumed. -/
theorem not_cat_9_12_unconditional (n : ℕ) (a : Tab K) (b : Vec K) : ¬ Cat n 9 12 a b :=
  noCat912 ThmA.statementA_holds statementB_holds n a b

/-- **Stage bound for the weighted word system.** A tableau in Cat_n(p,s) with `p ≥ 9` has
`s ≥ p + 4` (pad to `p + 3` stages and peel `p - 9` times). -/
theorem stage_bound_cat_unconditional {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b)
    (hp : 9 ≤ p) : p + 4 ≤ s := by
  by_contra hs
  have hpad : Cat n p (p + 3) a (cut s b) := IsG.pad h (by omega)
  obtain ⟨b', h'⟩ := cat_peel_iter (p - 9) hpad
  rw [show p - (p - 9) = 9 by omega, show p + 3 - (p - 9) = 12 by omega] at h'
  exact not_cat_9_12_unconditional _ _ _ h'

/-- **Main theorem, caterpillar form.** If an explicit `s`-stage tableau satisfies the order
conditions of all rooted caterpillars with at most `p ≥ 9` vertices, then `s ≥ p + 4`. -/
theorem stage_bound_caterpillar_unconditional (a : Tab K) (b : Vec K) (s p : ℕ) (hp : 9 ≤ p)
    (hord : CaterpillarOrder a b s p) : p + 4 ≤ s :=
  stage_bound_cat_unconditional hord.cat hp

/-- The caterpillar form for a strictly lower triangular Butcher matrix `M` and weights `b`. -/
theorem stage_bound_matrix_caterpillar_unconditional {s : ℕ} {M : Matrix (Fin s) (Fin s) K}
    (hM : StrictLower M) (b : Fin s → K) (p : ℕ) (hp : 9 ≤ p) (hord : MCaterpillarOrder M b p) :
    p + 4 ≤ s :=
  stage_bound_caterpillar_unconditional (toTab M) (toVec b) s p hp
    ((mCaterpillarOrder_iff hM b p).mp hord)

/-- The word-only form for a strictly lower triangular Butcher matrix (Cat_n(p,s) in matrix form). -/
theorem stage_bound_matrix_cat_unconditional {s n : ℕ} {M : Matrix (Fin s) (Fin s) K}
    (hM : StrictLower M) (b : Fin s → K) (p : ℕ) (hp : 9 ≤ p) (h : MCat n p M b) : p + 4 ≤ s :=
  stage_bound_cat_unconditional ((mCat_iff hM b n p).mp h) hp

end RK
