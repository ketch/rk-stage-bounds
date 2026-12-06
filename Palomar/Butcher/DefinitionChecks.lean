module

import Palomar.Butcher.Challenge

/-!
# Checks of the definitions in the Challenge

Small proved instances of the definitions in `Palomar/Butcher/Challenge.lean`. They are kept out
of the Challenge so that it contains only the definitions and the advertised statement.
-/

namespace ERKLowerBounds

open RTree

example : u 0 = 5 ∧ u 1 = 7 ∧ u 2 = 11 ∧ u 3 = 17 := by decide

/-- `τ` has one vertex and density `1`, and is a rooted caterpillar. -/
example : leaf.order = 1 ∧ leaf.gamma = 1 ∧ leaf.IsCaterpillar := by
  simp [leaf, order, orderL, gamma, gammaL, IsCaterpillar, AllCaterpillar]

/-- `[τ, [τ]]` has four vertices and density `4 · 1 · 2 = 8`, and is a rooted caterpillar. -/
example : (node [leaf, node [leaf]]).order = 4 ∧ (node [leaf, node [leaf]]).gamma = 8 ∧
    (node [leaf, node [leaf]]).IsCaterpillar := by
  simp [leaf, order, orderL, gamma, gammaL, IsCaterpillar, AllCaterpillar, isLeaf]

/-- `[[τ], [τ]]`, with five vertices, is not a rooted caterpillar: its root has two children
that are not leaves. -/
example : (node [node [leaf], node [leaf]]).order = 5 ∧
    ¬ (node [node [leaf], node [leaf]]).IsCaterpillar := by
  simp [leaf, order, orderL, IsCaterpillar, AllCaterpillar, isLeaf]

end ERKLowerBounds
