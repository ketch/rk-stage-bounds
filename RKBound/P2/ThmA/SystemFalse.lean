module

public import RKBound.P2.ThmA.Sparse
public import RKBound.P2.ThmA.Geo

public section

/-!
# Thm A Steps 4–5: eq:system has no solution (part e's output)

`systemA_false` is consumed by part d's assembly
`statementA : StatementA K := fun n a b h => by by_contra hc; obtain ⟨…, hs⟩ := thmA_reduction h hc;
exact systemA_false n _ _ _ _ _ _ _ _ _ hs`.
-/

namespace RK.ThmA

variable {K : Type*} [Field K] [CharZero K]

/-- Steps 4–5 of thm:A: for every n ∈ ℕ, no family, row and unknowns satisfy eq:system. -/
theorem systemA_false (n : ℕ) :
    ∀ (fam : FamA) (row : RowA) (x y c8 a0 a1 a2 a3 : K),
      ¬ SystemA n fam row x y c8 a0 a1 a2 a3 := by
  intro fam row x y c8 a0 a1 a2 a3 h
  cases fam with
  | geo => exact Geo.false_geo n row x y c8 a0 a1 a2 a3 h
  | m4 => exact Sp.false_m4 n row x y c8 a0 a1 a2 a3 h
  | m1 => exact Sp.false_m1 n row x y c8 a0 a1 a2 a3 h

end RK.ThmA
