module

public import RKBound.P2.Red
public import RKBound.P2.Reductions
public import RKBound.B85.Main

/-!
# Phase II, part c: Step 0 of thm:B (proof.tex §6)

Blueprint: `notes/p2c_thmB_blueprint.md` §3, nodes B0a–B0f.
* B0a (`IsG.dropLast`) is part a's `RK.IsG.dropLast` (`P2/Reductions.lean`).
* B0f (δ_12 ≠ 0) is not needed here: part a's `leftcut_B` takes `b 11 ≠ 0`, `nodes a 11 ≠ 1`
  (interface fix 9) and derives δ_s ≠ 0 inside (`defect_last_ne`).
* B0e uses the blueprint's merged case `b_12 a_{12,11} = 0` (no `lem:red`, no stage deletion).

0-based: c_12 = `nodes a 11`, b_12 = `b 11`, a_{12,11} = `a 11 10`. Helper lemmas added by proof
agents must carry the prefix `thmB0_`.
-/

open Finset BigOperators

noncomputable section

namespace RK

namespace ThmB

variable {K : Type*} [Field K]

/-- B0b: `(A^T b)_11 = b_12 a_{12,11}` (1-based) over 12 stages. -/
theorem peelB_12_10 (a : Tab K) (b : Vec K) : peelB a 12 b 10 = b 11 * a 11 10 := by
  unfold peelB
  rw [show (range 12).filter (fun i => 10 < i) = {11} by ext i; simp; omega]
  simp

variable [CharZero K]

/-- B0c (cor:911 at s = 11): Cat_n(9,11) is empty, by peeling and Butcher (1985). -/
theorem not_cat_9_11 (n : ℕ) (a : Tab K) (b : Vec K) : ¬ Cat n 9 11 a b := fun h =>
  B85.not_cat_8_10 (n + 1) a _ (peel h)

/-- B0d (Step 0, first sentence): a point of Cat_n(9,12) has an irreducible tableau. -/
public theorem irred_of_cat_9_12 {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b) : Irred a 12 := by
  by_contra hI
  obtain ⟨a', b', h'⟩ := cat_red h hI
  exact not_cat_9_11 n a' b' h'

/-- B0e (Step 0, merged cases): `b_12 a_{12,11} ≠ 0`. -/
theorem ba_ne_zero {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b) : b 11 * a 11 10 ≠ 0 := by
  intro h0
  have hp : Cat (n + 1) 8 11 a (peelB a 12 b) := peel h
  have h10 : peelB a 12 b (11 - 1) = 0 := by
    rw [show 11 - 1 = 10 from rfl, peelB_12_10]; exact h0
  exact B85.not_cat_8_10 (n + 1) a _ (IsG.dropLast (m := catMom (n + 1)) hp h10)

/-- `b_12 ≠ 0` at a point of Cat_n(9,12). -/
public theorem b_ne {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b) : b 11 ≠ 0 :=
  (mul_ne_zero_iff.mp (ba_ne_zero h)).1

/-- `a_{12,11} ≠ 0` at a point of Cat_n(9,12) (not needed under E5, kept for reference). -/
theorem a_ne {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b) : a 11 10 ≠ 0 :=
  (mul_ne_zero_iff.mp (ba_ne_zero h)).2

end ThmB

end RK

end
