module

public import RKBound.B85.Case0
public import RKBound.B85.Case1to5
public import RKBound.B85.Case6to11
public import RKBound.B85.Case12to16
public import RKBound.Main

public section

/-!
# Butcher (1985): no tableau satisfies `Cat n 8 10` (assembly)

The case tree of blueprint §4 (checked in `notes/butcher1985_blueprint_check.md` §6), assembled
from the case lemmas `case0` … `case16`. Every arrow goes to a higher-numbered case; every leaf is
`False`. Built on `Rows*`, `AuxVec` and `Case*` (interfaces `notes/b85_interfaces.md`); the
whole chain is proved, with no `sorry`.
-/

open Finset BigOperators

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K] [CharZero K]

/-- Every point with a B-case and a D-case leads to a contradiction. -/
theorem Pt.false (x : Pt K) : False := by
  by_cases hPQ : x.P * x.Q = 0 <;> by_cases hRS : x.R * x.S = 0
  · exact case16 x ⟨hPQ, hRS⟩
  · obtain ⟨hR, hS⟩ := mul_ne_zero_iff.mp hRS
    rcases case6 x ⟨hPQ, hR, hS⟩ with h7 | h8 | h9 | h10
    · exact case8 x (case7 x h7)
    · exact case8 x h8
    · rcases case9 x h9 with h10 | h11
      · exact case11 x (case10 x h10)
      · exact case11 x h11
    · exact case11 x (case10 x h10)
  · obtain ⟨hP, hQ⟩ := mul_ne_zero_iff.mp hPQ
    rcases case12 x ⟨hP, hQ, hRS⟩ with h13 | h14 | h15
    · exact case14 x (case13 x h13)
    · exact case14 x h14
    · exact case15 x h15
  · obtain ⟨hP, hQ⟩ := mul_ne_zero_iff.mp hPQ
    obtain ⟨hR, hS⟩ := mul_ne_zero_iff.mp hRS
    by_cases hu : x.u 0 * x.R + x.u 1 * x.S = 0
    · rcases case1 x ⟨hP, hQ, hR, hS, hu⟩ with h2 | h4
      · exact case3 x (case2 x h2)
      · exact case5 x (case4 x h4)
    · exact case0 x ⟨hP, hQ, hR, hS, hu⟩

/-- **Butcher (1985)**: no 10-stage tableau over a field of characteristic 0 satisfies all
conditions (1.3), for any `n`. -/
theorem not_cat_8_10 (n : ℕ) (a : Tab K) (b : Vec K) : ¬ Cat n 8 10 a b := by
  intro h
  obtain ⟨kB, hkB⟩ := BCase.exhaustive n a b
  obtain ⟨kD, hkD⟩ := DCase.exhaustive a
  exact Pt.false ⟨n, a, b, kB, kD, h, hkB, hkD⟩

/-- The hypothesis `Butcher1985 K` of `RKBound/Main.lean` holds. -/
theorem butcher1985_holds : Butcher1985 K := fun n a b => not_cat_8_10 n a b

end RK.B85
