module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Explicit Runge–Kutta methods of order `p ≥ 9` need at least `p + 4` stages

This file states the stage bound `s ≥ p + 4` for every `p ≥ 9`, from the caterpillar order
conditions of orders `2, …, p` alone (part (a) of the main theorem of the companion manuscript).
It imports only Mathlib and defines every object used in the statement.

**Setting.** `K` is an arbitrary field of characteristic zero. An explicit `s`-stage Runge–Kutta
tableau over `K` is a strictly lower-triangular matrix `A : Matrix (Fin s) (Fin s) K` together
with a weight vector `b : Fin s → K`. Stages are indexed by `Fin s`, that is, by `0, …, s - 1`.

**Abscissas.** The abscissas are `c = A e`, where `e` is the vector of ones. No vector `c` appears
below, because the elementary-weight recursion already encodes this: `Φ(τ) = e` for the
one-vertex tree `τ`, so `Φ([τ]) = A e = c`, and in general a leaf child of a vertex contributes
the factor `A e = c` to the weight of that vertex.

**Trees.** A rooted tree is `node ts`, where `ts` is the list of the subtrees at the root
(written `[T₁, …, Tₘ]`); the one-vertex tree `τ` is `node []`. A rooted tree is unordered, so two
terms that differ only in the order of some child lists represent the same tree. The order `|T|`,
the density `γ(T)`, the elementary weight `Φ(T)` and the caterpillar predicate do not depend on
the order of the children, so quantifying over all terms is the same as quantifying over all
rooted trees.

**Statement.** If `b ⬝ᵥ Φ(T) = 1 / γ(T)` for every rooted caterpillar `T` with `2 ≤ |T| ≤ p`,
and `9 ≤ p`, then `p + 4 ≤ s`. The only rooted caterpillar with `|T| < 2` is `τ`, whose condition
is `bᵀ e = 1` (the weights sum to one); this condition is not assumed, because the proof does not
need it. Every explicit Runge–Kutta method of order `p` satisfies the assumed conditions, so such
a method of order `p ≥ 9` has at least `p + 4` stages; for `p = 9` this is the lower bound of
thirteen stages.
-/

open Matrix

namespace ERKOrderNine

/-- Rooted trees: `node [T₁, …, Tₘ]` is the tree whose root has the subtrees `T₁, …, Tₘ`
(written `[T₁, …, Tₘ]`). The order of the list carries no meaning. -/
inductive RTree
  | node : List RTree → RTree

namespace RTree

/-- The one-vertex tree `τ`. -/
def leaf : RTree := node []

mutual
/-- The order `|T|`: the number of vertices, `|[T₁, …, Tₘ]| = 1 + |T₁| + ⋯ + |Tₘ|`. -/
def order : RTree → ℕ
  | node ts => 1 + orderL ts
/-- `|T₁| + ⋯ + |Tₘ|` for a list of trees. -/
def orderL : List RTree → ℕ
  | [] => 0
  | t :: ts => order t + orderL ts
end

mutual
/-- The density: `γ([T₁, …, Tₘ]) = |[T₁, …, Tₘ]| · γ(T₁) ⋯ γ(Tₘ)`, so `γ(τ) = 1`. -/
def gamma : RTree → ℕ
  | node ts => order (node ts) * gammaL ts
/-- `γ(T₁) ⋯ γ(Tₘ)` for a list of trees. -/
def gammaL : List RTree → ℕ
  | [] => 1
  | t :: ts => gamma t * gammaL ts
end

/-- `T` is the one-vertex tree `τ` (a leaf, when `T` is a subtree at some vertex). -/
def isLeaf : RTree → Bool
  | node [] => true
  | node (_ :: _) => false

mutual
/-- **Rooted caterpillar**: every vertex has at most one child that
is not a leaf. For `node ts` this says that at most one tree in `ts` is not `τ`, and that every
tree in `ts` is again a rooted caterpillar. The one-vertex tree `τ = node []` is a rooted
caterpillar. -/
def IsCaterpillar : RTree → Prop
  | node ts => ts.countP (fun t => !t.isLeaf) ≤ 1 ∧ AllCaterpillar ts
/-- Every tree of the list is a rooted caterpillar. -/
def AllCaterpillar : List RTree → Prop
  | [] => True
  | t :: ts => IsCaterpillar t ∧ AllCaterpillar ts
end

end RTree

open RTree

variable {K : Type*} [Field K] {s : ℕ}

/-- The matrix `A` is strictly lower triangular (the method is explicit): `A i j = 0` for
`i ≤ j`. -/
def StrictLower (A : Matrix (Fin s) (Fin s) K) : Prop :=
  ∀ i j : Fin s, i ≤ j → A i j = 0

mutual
/-- The elementary weight `Φ(T)`, a vector indexed by the stages: `Φ(τ) = e` and
`Φ([T₁, …, Tₘ]) = (A Φ(T₁)) ⋯ (A Φ(Tₘ))` with componentwise products. Here `A *ᵥ v` is the
matrix-vector product, `(A *ᵥ v) i = ∑ j, A i j * v j`. In particular `Φ([τ]) = A e = c`. -/
def elementaryWeight (A : Matrix (Fin s) (Fin s) K) : RTree → Fin s → K
  | node ts => elementaryWeightL A ts
/-- The componentwise product `(A Φ(T₁)) ⋯ (A Φ(Tₘ))`; the empty product is `e`. -/
def elementaryWeightL (A : Matrix (Fin s) (Fin s) K) : List RTree → Fin s → K
  | [] => fun _ => 1
  | t :: ts => fun i => (A *ᵥ elementaryWeight A t) i * elementaryWeightL A ts i
end

/-- **Caterpillar conditions of orders `2` through `p`**: `bᵀ Φ(T) = 1 / γ(T)` for every rooted
caterpillar `T` with `2 ≤ |T| ≤ p`. Here `b ⬝ᵥ v = ∑ i, b i * v i`. No condition is imposed for
trees that are not rooted caterpillars, and none for the one-vertex tree `τ` (the only rooted
caterpillar with `|T| < 2`), whose condition would be `bᵀ e = 1`. -/
def CaterpillarOrderFromTwo (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p : ℕ) : Prop :=
  ∀ T : RTree, T.IsCaterpillar → 2 ≤ T.order → T.order ≤ p →
    b ⬝ᵥ elementaryWeight A T = 1 / (T.gamma : K)

/-! ## The statement -/

/-- **Stage bound for every order `p ≥ 9`.** Let `K` be a field of characteristic zero, `A` a
strictly lower-triangular `s × s` matrix over `K` and `b` a weight vector. If the tableau
satisfies the caterpillar conditions of orders `2` through `p`, and `9 ≤ p`, then `p + 4 ≤ s`.
The condition `bᵀ e = 1` is not assumed.

For `p = 9` this says that the caterpillar conditions of orders two through nine, and hence
order nine itself, need at least thirteen stages. -/
theorem caterpillar_stage_bound {K : Type*} [Field K] [CharZero K] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} (hA : StrictLower A) (b : Fin s → K)
    (h : CaterpillarOrderFromTwo A b p) (hp : 9 ≤ p) :
    p + 4 ≤ s := by
  sorry

end ERKOrderNine
