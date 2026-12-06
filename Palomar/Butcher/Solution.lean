module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import RKBound.Release

@[expose] public section

/-!
# Butcher's stage barriers from the caterpillar order conditions: proof

This file proves the statement of `Palomar/Butcher/Challenge.lean`. It does not import the
Challenge: the definitions below repeat those of the Challenge word for word, and Comparator
checks that the two sides agree.

The proof applies `RK.matrix_caterpillar_stage_barriers` (`RKBound/Release.lean`). The library
states that theorem for its own tree type `RK.RTree`, so the bridge translates each library tree
into a tree of this file (`toTree`) and shows that the translation preserves the order, the
density, the caterpillar predicate and the elementary weight. The caterpillar conditions of this
file, applied to the translated trees, then give the library's hypothesis
`RK.MCaterpillarOrder`. The two sequences `u` agree (`u_eq`), and `StrictLower` is the library's
`RK.StrictLower` by definition.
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

/-! ## Bridge to the library definitions -/

mutual
/-- Translation of a library tree into a tree of this file. -/
private def toTree : RK.RTree → RTree
  | .node ts => node (toTreeL ts)
/-- Translation of a list of library trees. -/
private def toTreeL : List RK.RTree → List RTree
  | [] => []
  | t :: ts => toTree t :: toTreeL ts
end

mutual
private theorem order_toTree : ∀ t : RK.RTree, (toTree t).order = t.order
  | .node ts => by simp only [toTree, order, RK.RTree.order, orderL_toTreeL ts]
private theorem orderL_toTreeL : ∀ ts : List RK.RTree, orderL (toTreeL ts) = RK.RTree.orderL ts
  | [] => by simp only [toTreeL, orderL, RK.RTree.orderL]
  | t :: ts => by simp only [toTreeL, orderL, RK.RTree.orderL, order_toTree t, orderL_toTreeL ts]
end

mutual
private theorem gamma_toTree : ∀ t : RK.RTree, (toTree t).gamma = t.gamma
  | .node ts => by
    have h := order_toTree (.node ts)
    simp only [toTree] at h
    simp only [toTree, gamma, RK.RTree.gamma, gammaL_toTreeL ts, h]
private theorem gammaL_toTreeL : ∀ ts : List RK.RTree, gammaL (toTreeL ts) = RK.RTree.gammaL ts
  | [] => by simp only [toTreeL, gammaL, RK.RTree.gammaL]
  | t :: ts => by simp only [toTreeL, gammaL, RK.RTree.gammaL, gamma_toTree t, gammaL_toTreeL ts]
end

private theorem isLeaf_toTree : ∀ t : RK.RTree, (toTree t).isLeaf = t.isLeaf
  | .node [] => by simp only [toTree, toTreeL, isLeaf, RK.RTree.isLeaf]
  | .node (_ :: _) => by simp only [toTree, toTreeL, isLeaf, RK.RTree.isLeaf]

private theorem countP_toTreeL : ∀ ts : List RK.RTree,
    (toTreeL ts).countP (fun t => !t.isLeaf) = ts.countP (fun t => !t.isLeaf)
  | [] => by simp only [toTreeL, List.countP_nil]
  | t :: ts => by
    simp only [toTreeL, List.countP_cons, isLeaf_toTree t, countP_toTreeL ts]

mutual
private theorem isCaterpillar_toTree : ∀ t : RK.RTree, t.IsCat → (toTree t).IsCaterpillar
  | .node ts => by
    intro h
    simp only [RK.RTree.IsCat] at h
    simp only [toTree, IsCaterpillar, countP_toTreeL ts]
    exact ⟨h.1, allCaterpillar_toTreeL ts h.2⟩
private theorem allCaterpillar_toTreeL : ∀ ts : List RK.RTree,
    RK.RTree.AllCat ts → AllCaterpillar (toTreeL ts)
  | [] => by
    intro _
    simp only [toTreeL, AllCaterpillar]
  | t :: ts => by
    intro h
    simp only [RK.RTree.AllCat] at h
    simp only [toTreeL, AllCaterpillar]
    exact ⟨isCaterpillar_toTree t h.1, allCaterpillar_toTreeL ts h.2⟩
end

mutual
private theorem elementaryWeight_toTree (A : Matrix (Fin s) (Fin s) K) :
    ∀ t : RK.RTree, elementaryWeight A (toTree t) = RK.mEw A t
  | .node ts => by simp only [toTree, elementaryWeight, RK.mEw, elementaryWeightL_toTreeL A ts]
private theorem elementaryWeightL_toTreeL (A : Matrix (Fin s) (Fin s) K) :
    ∀ ts : List RK.RTree, elementaryWeightL A (toTreeL ts) = RK.mEwL A ts
  | [] => by simp only [toTreeL, elementaryWeightL, RK.mEwL]
  | t :: ts => by
    simp only [toTreeL, elementaryWeightL, RK.mEwL, elementaryWeight_toTree A t,
      elementaryWeightL_toTreeL A ts]
end

/-- The sequence `u` of this file is the library's `RK.u`. -/
private theorem u_eq : ∀ n : ℕ, u n = RK.u n
  | 0 => by simp only [u, RK.u]
  | n + 1 => by simp only [u, RK.u, u_eq n]

/-- The caterpillar conditions of this file imply the library's `RK.MCaterpillarOrder`. -/
private theorem mCaterpillarOrder_of_caterpillarOrder {A : Matrix (Fin s) (Fin s) K}
    {b : Fin s → K} {p : ℕ} (h : CaterpillarOrder A b p) : RK.MCaterpillarOrder A b p := by
  intro t ht hp
  have h1 := h (toTree t) (isCaterpillar_toTree t ht) (by rw [order_toTree]; exact hp)
  rw [elementaryWeight_toTree, gamma_toTree] at h1
  exact h1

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
  have hA' : RK.StrictLower A := hA
  have key := RK.matrix_caterpillar_stage_barriers hA' b (mCaterpillarOrder_of_caterpillarOrder h)
  exact ⟨fun n hn => key.1 n (by rw [← u_eq]; exact hn), key.2⟩

end ERKLowerBounds
