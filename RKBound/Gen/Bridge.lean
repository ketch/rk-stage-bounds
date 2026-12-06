module

public import RKBound.Gen.Basic
public import RKBound.Caterpillar

/-!
# WP3: ordinary tableaux as generalized schemes, Butcher's Theorem 3.3

Blueprint `notes/butcher1975_blueprint.md` §1.4, §8 WP3. An ordinary `s`-stage tableau
`(a, b)` (stages `0..s-1`, Butcher's `1..s`) gives a generalized scheme with `N = s - 1` effective
stages by dropping stage `0` (where every word vector vanishes, `wvec_zero`):
`c' = d' = genC a` (`= nodes a ∘ succ`), `a' = shT 1 a`, `b' = shV 1 b`. The word conditions of
`Cat n p s` are exactly the `(1, n)`-conditions (`lamG 1 = lam`); the mass condition is not used.
Statements fixed by WP0. (The optional `RTree.InTPrime` of §8 WP3 item 4 is not included: it is
documentation only and not on the critical path.)
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- The generalized action on the shifted data is the ordinary word vector, shifted. -/
theorem actG_toGen (a : Tab K) (w : Word) (i : ℕ) :
    actG (shT 1 a) (genC a) w (genC a) i = wvec a w (i + 1) := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A =>
      show (∑ j ∈ range i, a (i + 1) (j + 1) * actG (shT 1 a) (genC a) w (genC a) j)
        = ∑ j ∈ range (i + 1), a (i + 1) j * wvec a w j
      rw [Finset.sum_range_succ']
      simp [ih, wvec_zero]
    | C =>
      show genC a i * actG (shT 1 a) (genC a) w (genC a) i = nodes a (i + 1) * wvec a w (i + 1)
      rw [ih]; rfl

/-- Dropping a first stage where the vector vanishes. -/
theorem dot_succ_of_zero (s : ℕ) (b v : Vec K) (hv : v 0 = 0) :
    dot (s + 1) b v = dot s (shV 1 b) (shV 1 v) := by
  unfold dot
  rw [Finset.sum_range_succ']
  simp [hv]

/-- **Theorem 3.3 (specialization).** `Cat n p s` gives a generalized scheme of `(1, n)`-order
`p` with `s - 1` effective stages and `d = c`. -/
public theorem Cat.toGen [CharZero K] {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b) :
    GOrd 1 n p (s - 1) (genC a) (genC a) (shT 1 a) (shV 1 b) := by
  intro w hw
  have hc := h w hw
  rw [lamG_one]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa [dot] using hc
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [Nat.add_sub_cancel, ← hc, dot_succ_of_zero s' b _ (wvec_zero a w)]
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [actG_toGen]

end RK

end
