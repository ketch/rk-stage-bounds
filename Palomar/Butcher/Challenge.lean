module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Butcher's stage barriers from the caterpillar order conditions

This file states Corollary 7 (`cor:bounds`) of the linear-systems paper. It imports only Mathlib
and defines every object used in the statement.

**Setting.** `K` is an arbitrary field of characteristic zero. An explicit `s`-stage Runge–Kutta
tableau over `K` is a strictly lower-triangular matrix `A : Matrix (Fin s) (Fin s) K` together
with a weight vector `b : Fin s → K`. Stages are indexed by `Fin s`, that is, by `0, …, s - 1`.

**Abscissas.** The paper assumes `c = A e`, where `e` is the vector of ones. No vector `c` appears
below, because the elementary-weight recursion already encodes this assumption: `Φ(τ) = e` for the
one-vertex tree `τ`, so `Φ([τ]) = A e = c`, and in general a leaf child of a vertex contributes
the factor `A e = c` to the weight of that vertex.

**Trees.** A rooted tree is `node ts`, where `ts` is the list of the subtrees at the root (the
paper's `[T₁, …, Tₘ]`); the one-vertex tree `τ` is `node []`. A rooted tree in the paper is
unordered, so two terms that differ only in the order of some child lists represent the same
tree. The order `|T|`, the density `γ(T)`, the elementary weight `Φ(T)` and the caterpillar
predicate do not depend on the order of the children, so quantifying over all terms is the same
as quantifying over all rooted trees.

**Statement.** If `b ⬝ᵥ Φ(T) = 1 / γ(T)` for every rooted caterpillar `T` with `|T| ≤ p`, then

1. `p + n < s` for every natural number `n` with `u n ≤ p` (Butcher 1975), and
2. `p + 3 ≤ s` if `8 ≤ p` (Butcher 1985),

where `u 0 = 5` and `u (n + 1) = ⌊(4 u n + 2 n + 3) / 3⌋`.
-/

open Matrix

namespace ERKLowerBounds

/-- Rooted trees: `node [T₁, …, Tₘ]` is the tree whose root has the subtrees `T₁, …, Tₘ`
(the paper's `[T₁, …, Tₘ]`). The order of the list carries no meaning. -/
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
/-- **Rooted caterpillar** (Definition 3 of the paper): every vertex has at most one child that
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

/-- **Caterpillar conditions through order `p`** (equation `eq:spine` of the paper):
`bᵀ Φ(T) = 1 / γ(T)` for every rooted caterpillar `T` with `|T| ≤ p`. Here `b ⬝ᵥ v = ∑ i, b i * v i`.
No condition is imposed for trees that are not rooted caterpillars. -/
def CaterpillarOrder (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p : ℕ) : Prop :=
  ∀ T : RTree, T.IsCaterpillar → T.order ≤ p → b ⬝ᵥ elementaryWeight A T = 1 / (T.gamma : K)

/-- Butcher's sequence: `u 0 = 5` and `u (n + 1) = ⌊(4 u n + 2 n + 3) / 3⌋` (`/` is division of
natural numbers, which rounds down). The first values are `5, 7, 11, 17`. -/
def u : ℕ → ℕ
  | 0 => 5
  | n + 1 => (4 * u n + 2 * n + 3) / 3

/-! ## The statement -/

/-- **Corollary 7.** Let `K` be a field of characteristic zero, `A` a strictly lower-triangular
`s × s` matrix over `K` and `b` a weight vector. If the tableau satisfies the caterpillar
conditions through order `p`, then

1. `p + n < s` for every natural number `n` with `u n ≤ p` (Butcher 1975, Theorem 1.1);
2. `p + 3 ≤ s` if `8 ≤ p` (Butcher 1985). -/
theorem caterpillar_stage_barriers {K : Type*} [Field K] [CharZero K] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} (hA : StrictLower A) (b : Fin s → K)
    (h : CaterpillarOrder A b p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) := by
  sorry

end ERKLowerBounds
