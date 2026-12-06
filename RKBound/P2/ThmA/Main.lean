module

public import RKBound.P2.ThmA.Reduction
public import RKBound.P2.ThmA.SystemFalse

public section

/-!
# Thm A: `StatementA K` (= F(m, 8, 11) for every m)

Assembly (blueprint §4.3): Steps 1–3 (`thmA_reduction`, part d) and Steps 4–5 (`systemA_false`,
part e).
-/

namespace RK.ThmA

variable {K : Type*} [Field K] [CharZero K]

/-- **Statement (A)**: every point of Cat_m(8,11) over a field of characteristic zero has
c_11 = 1. -/
theorem statementA_holds : StatementA K := fun n a b h => by
  by_contra hc
  obtain ⟨fam, row, x, y, c8, a0, a1, a2, a3, hs⟩ := thmA_reduction h hc
  exact systemA_false n fam row x y c8 a0 a1 a2 a3 hs

end RK.ThmA
