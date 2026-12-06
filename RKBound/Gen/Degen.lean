module

public import RKBound.Gen.Reduce

public section

/-!
# WP4: degeneracy, Butcher's Lemma 4.1 and Theorem 4.2

Blueprint `notes/butcher1975_blueprint.md` §2.1, §2.2, §8 WP4. Statements fixed by WP0.
The proofs below use only WP2 (`GOrd.pad`, `GOrd.peel`, `GOrd.shift`, `GOrd.weight`,
`GOrd.dropLast`, `noGen_shift`).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 4.1.** If every scheme with `N+1` effective stages and order `p` is degenerate, no
scheme with `N` effective stages has order `p` (pad with a stage with `c = 0`, `b = 0`). -/
theorem noGen_of_allDegen_succ {N p : ℕ} (h : AllDegen K (N + 1) p) : NoGen K N p := by
  rintro c d a b ⟨m, n, hG⟩
  have hG' := hG.pad (c' := Function.update c N 0)
    (fun i hi => by simp [Function.update, hi.ne])
  have := (h _ d a _ ⟨m, n, hG'⟩).2
  simp at this

/-- **Theorem 4.2.** If every scheme with `N` effective stages and order `p` is degenerate, no
scheme with `N+1` effective stages has order `p+1`. -/
theorem thm42 {N p : ℕ} (h : AllDegen K N p) : NoGen K (N + 1) (p + 1) := by
  rintro c d a b ⟨m, n, hG⟩
  -- Lemma 3.4: stages 0..N-1 are degenerate
  have h1 := h c d a _ ⟨m, n + 1, by simpa using hG.peel⟩
  -- Lemma 3.5: stages 1..N are degenerate
  have h2 := h _ _ _ _ ⟨m + 1, n, by simpa using hG.shift⟩
  rcases N with _ | N
  · -- `Degen 0 c` says `c 0 = 0` and `c 0 = 1`
    have := h1.1.symm.trans h1.2
    simp at this
  · obtain ⟨-, hc1⟩ := h1
    obtain ⟨-, hc2⟩ := h2
    simp only [shV_apply, Nat.add_sub_cancel] at hc1 hc2
    -- Lemma 3.7: the weights `b (1-c)/(n+1)` vanish at the last two stages
    have hW := hG.weight
    simp only [Nat.add_sub_cancel] at hW
    have hW1 := hW.dropLast (by simp [hc2])
    have hW2 := hW1.dropLast (by
      simp only [Nat.add_sub_cancel, weightB_apply]
      rw [hc1]; simp)
    simp only [Nat.add_sub_cancel] at hW2
    exact noGen_of_allDegen_succ h c d a _ ⟨m, n + 1, by simpa using hW2⟩

/-- Theorem 4.2 combined with Theorem 3.6. -/
theorem thm42_iter {N p l : ℕ} (hl : 1 ≤ l) (h : AllDegen K N p) : NoGen K (N + l) (p + l) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
  have := noGen_shift l (thm42 h)
  rwa [show N + 1 + l = N + (1 + l) by omega, show p + 1 + l = p + (1 + l) by omega] at this

end RK

end
