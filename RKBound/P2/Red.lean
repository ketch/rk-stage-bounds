module

public import RKBound.P2.Irred

/-!
# Phase II, part a: `lem:red` (deleting a stage of a reducible tableau)

Blueprint: `p2a_tools_blueprint.md` node 47 (the formulas there were checked numerically,
`check_p2a_red.py`). 0-based: from `¬ Irred a s` one gets a stage `M` (`1 ≤ M < s`, proof.tex stage
`M+1`) and coefficients `κ l` (`1 ≤ l < M`) with `w c` at `M` equal to `∑ κ_l (w c)_l` for every word
(`red_rel`). Stage `M` is deleted: `redSig M` reindexes the remaining stages, `redTab` and `redB`
redistribute the coefficients of stage `M` (rows below `M` and the weight `b_M`).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- Reindexing after deleting stage `M`: `i ↦ i` for `i < M`, `i ↦ i + 1` otherwise. -/
def redSig (M i : ℕ) : ℕ := if i < M then i else i + 1

/-- Entries `a'_{ij}`, `j ≥ 1`, of the reduced tableau. -/
def redA (a : Tab K) (M : ℕ) (κ : ℕ → K) (i j : ℕ) : K :=
  a (redSig M i) (redSig M j) + if M < redSig M i ∧ 1 ≤ j ∧ j < M then a (redSig M i) M * κ j else 0

/-- The reduced tableau; column 0 is chosen so that the nodes are kept (`red_nodes`). -/
def redTab (a : Tab K) (M : ℕ) (κ : ℕ → K) : Tab K := fun i j =>
  if j = 0 then nodes a (redSig M i) - ∑ j' ∈ Finset.Ico 1 i, redA a M κ i j' else redA a M κ i j

/-- The reduced weights. -/
def redB (b : Vec K) (M : ℕ) (κ : ℕ → K) : Vec K := fun j =>
  b (redSig M j) + if 1 ≤ j ∧ j < M then b M * κ j else 0

/-! ### Helpers (prefix `paX_`) -/

/-- One `A` step of `red_wvec`, for a vector `x` with `x 0 = 0` satisfying the relation. -/
theorem paX_A_step (a : Tab K) {M : ℕ} (κ : ℕ → K) (hM : 1 ≤ M) (x : Vec K) (hx0 : x 0 = 0)
    (hrel : x M = ∑ l ∈ Finset.Ico 1 M, κ l * x l) (i : ℕ) :
    ∑ j ∈ range i, redTab a M κ i j * x (redSig M j)
      = ∑ l ∈ range (redSig M i), a (redSig M i) l * x l := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : redSig M 0 = 0 := by simp [redSig]; omega
    rw [this]; simp
  have hσ0 : redSig M 0 = 0 := by simp [redSig]; omega
  have hσi : 0 < redSig M i := by unfold redSig; split_ifs <;> omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hi, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hσi, hσ0, hx0]
  simp only [mul_zero, zero_add]
  have e : ∀ j ∈ Finset.Ico 1 i, redTab a M κ i j * x (redSig M j)
      = redA a M κ i j * x (redSig M j) := fun j hj => by
    simp only [Finset.mem_Ico] at hj
    simp only [redTab, ite_eq_right (show j ≠ 0 by omega)]
  rw [Finset.sum_congr rfl e]
  by_cases hiM : i < M
  · have hσ : redSig M i = i := by simp [redSig, hiM]
    rw [hσ]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hσj : redSig M j = j := by simp [redSig]; omega
    simp only [redA, hσ, hσj]
    rw [ite_eq_right (by omega), add_zero]
  · have hσ : redSig M i = i + 1 := by simp [redSig, hiM]
    rw [hσ]
    -- split the left sum at `M`
    rw [← Finset.sum_Ico_consecutive _ hM (show M ≤ i by omega),
      ← Finset.sum_Ico_consecutive _ hM (show M ≤ i + 1 by omega),
      Finset.sum_eq_sum_Ico_succ_bot (show M < i + 1 by omega)]
    have e1 : ∑ j ∈ Finset.Ico 1 M, redA a M κ i j * x (redSig M j)
        = ∑ j ∈ Finset.Ico 1 M, a (i + 1) j * x j + a (i + 1) M * ∑ j ∈ Finset.Ico 1 M, κ j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hσj : redSig M j = j := by simp [redSig]; omega
      simp only [redA, hσ, hσj]
      rw [ite_eq_left (by omega)]
      ring
    have e2 : ∑ j ∈ Finset.Ico M i, redA a M κ i j * x (redSig M j)
        = ∑ j ∈ Finset.Ico (M + 1) (i + 1), a (i + 1) j * x j := by
      rw [← Finset.sum_Ico_add' (fun j => a (i + 1) j * x j) M i 1]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hσj : redSig M j = j + 1 := by simp [redSig]; omega
      simp only [redA, hσ, hσj]
      rw [ite_eq_right (by omega), add_zero]
    rw [e1, e2, ← hrel]
    ring

/-- A dependency `P(w c)_M = ∑ κ_l P(w c)_l` from reducibility. -/
theorem red_rel {a : Tab K} {s : ℕ} (h : ¬ Irred a s) :
    ∃ (M : ℕ) (κ : ℕ → K), 1 ≤ M ∧ M < s ∧
      ∀ w : Word, wvec a w M = ∑ l ∈ Finset.Ico 1 M, κ l * wvec a w l := by
  classical
  unfold Irred at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  set S := Finset.univ.filter (fun i : Fin (s - 1) => x i ≠ 0) with hSdef
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  set m := S.max' hS with hmdef
  have hm : x m ≠ 0 := by
    have := S.max'_mem hS
    simpa [S] using this
  have hgt : ∀ i : Fin (s - 1), m < i → x i = 0 := by
    intro i hi
    by_contra h'
    exact absurd (S.le_max' i (by simp [S, h'])) (not_le.2 hi)
  let x' : ℕ → K := fun n => if hn : n < s - 1 then x ⟨n, hn⟩ else 0
  have hx' : ∀ i : Fin (s - 1), x' i.1 = x i := fun i => by simp [x', i.2]
  have hm' : x' m.1 = x m := hx' m
  let κ : ℕ → K := fun l => -x' (l - 1) / x m
  have hms := m.2
  refine ⟨m.1 + 1, κ, by omega, by omega, fun w => ?_⟩
  have h0 := hx w
  have e1 : ∑ i : Fin (s - 1), x i * wvec a w (i.1 + 1)
      = ∑ n ∈ range (s - 1), x' n * wvec a w (n + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => x' n * wvec a w (n + 1)) (s - 1)]
    exact Finset.sum_congr rfl fun i _ => by rw [hx']
  have e2 : ∑ n ∈ range (s - 1), x' n * wvec a w (n + 1)
      = ∑ n ∈ range (m.1 + 1), x' n * wvec a w (n + 1) := by
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
    · intro n hn hn'
      simp only [Finset.mem_range, not_lt] at hn hn'
      have : x' n = 0 := by
        simp only [x', dite_eq_left hn]
        exact hgt ⟨n, hn⟩ (by rw [Fin.lt_def]; simp; omega)
      rw [this, zero_mul]
  rw [e1, e2, Finset.sum_range_succ, hm'] at h0
  have key : wvec a w (m.1 + 1) = -(∑ n ∈ range m.1, x' n * wvec a w (n + 1)) / x m := by
    rw [eq_div_iff hm]
    linear_combination h0
  rw [key, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, neg_div, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [κ]
  rw [show 1 + n - 1 = n by omega, show 1 + n = n + 1 by omega]
  ring

theorem red_nodes (a : Tab K) {M : ℕ} (κ : ℕ → K) (hM : 1 ≤ M) (i : ℕ) :
    nodes (redTab a M κ) i = nodes a (redSig M i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : redSig M 0 = 0 := by simp [redSig]; omega
    rw [this]
    simp [nodes, mulA]
  · show ∑ j ∈ range i, redTab a M κ i j * 1 = nodes a (redSig M i)
    simp only [mul_one]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hi]
    have e : ∑ j ∈ Finset.Ico (0 + 1) i, redTab a M κ i j = ∑ j ∈ Finset.Ico 1 i, redA a M κ i j :=
      Finset.sum_congr rfl fun j hj => by
        simp only [Finset.mem_Ico] at hj
        simp only [redTab, ite_eq_right (show j ≠ 0 by omega)]
    rw [e]
    have h0 : redTab a M κ i 0 = nodes a (redSig M i) - ∑ j' ∈ Finset.Ico 1 i, redA a M κ i j' :=
      ite_eq_left (rfl : (0 : ℕ) = 0)
    rw [h0]
    ring

theorem red_wvec (a : Tab K) {M : ℕ} (κ : ℕ → K) (hM : 1 ≤ M)
    (hrel : ∀ w : Word, wvec a w M = ∑ l ∈ Finset.Ico 1 M, κ l * wvec a w l) (w : Word) (i : ℕ) :
    wvec (redTab a M κ) w i = wvec a w (redSig M i) := by
  induction w generalizing i with
  | nil => exact red_nodes a κ hM i
  | cons Z w ih =>
    cases Z with
    | C =>
      show nodes (redTab a M κ) i * wvec (redTab a M κ) w i
        = nodes a (redSig M i) * wvec a w (redSig M i)
      rw [red_nodes a κ hM, ih]
    | A =>
      show ∑ j ∈ range i, redTab a M κ i j * wvec (redTab a M κ) w j
        = ∑ l ∈ range (redSig M i), a (redSig M i) l * wvec a w l
      rw [Finset.sum_congr rfl fun j _ => by rw [ih j]]
      exact paX_A_step a κ hM (wvec a w) (wvec_zero a w) (hrel w) i

theorem red_dot (a : Tab K) (b : Vec K) {M s : ℕ} (κ : ℕ → K) (hM : 1 ≤ M) (hMs : M < s)
    (hrel : ∀ w : Word, wvec a w M = ∑ l ∈ Finset.Ico 1 M, κ l * wvec a w l) (w : Word) :
    dot (s - 1) (redB b M κ) (wvec (redTab a M κ) w) = dot s b (wvec a w) := by
  unfold dot
  simp only [red_wvec a κ hM hrel w]
  set x := wvec a w with hxdef
  have hx0 : x 0 = 0 := wvec_zero a w
  have hrelx : x M = ∑ l ∈ Finset.Ico 1 M, κ l * x l := hrel w
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le M) (show M ≤ n by omega),
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le M) (show M ≤ n + 1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show M < n + 1 by omega), hrelx]
  have e1 : ∑ j ∈ Finset.Ico 0 M, redB b M κ j * x (redSig M j)
      = ∑ j ∈ Finset.Ico 0 M, b j * x j + b M * ∑ j ∈ Finset.Ico 1 M, κ j * x j := by
    have e0 : ∑ j ∈ Finset.Ico 1 M, κ j * x j = ∑ j ∈ Finset.Ico 0 M, κ j * x j := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (show 0 < M by omega), hx0, mul_zero, zero_add]
    rw [e0, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hσj : redSig M j = j := by simp [redSig]; omega
    simp only [redB, hσj]
    by_cases h1 : 1 ≤ j
    · rw [ite_eq_left ⟨h1, hj.2⟩]; ring
    · have : j = 0 := by omega
      subst this
      rw [hx0]; ring
  have e2 : ∑ j ∈ Finset.Ico M n, redB b M κ j * x (redSig M j)
      = ∑ j ∈ Finset.Ico (M + 1) (n + 1), b j * x j := by
    rw [← Finset.sum_Ico_add' (fun j => b j * x j) M n 1]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hσj : redSig M j = j + 1 := by simp [redSig]; omega
    simp only [redB, hσj]
    rw [ite_eq_right (by omega), add_zero]
  rw [e1, e2]
  ring

/-- lem:red: a point of `G(ω; p, s)` with a reducible tableau gives a point of `G(ω; p, s-1)`. -/
theorem lem_red {m : ℕ → K} {p s : ℕ} {a : Tab K} {b : Vec K} (hG : IsG m p s a b) (h : ¬ Irred a s) :
    ∃ (a' : Tab K) (b' : Vec K), IsG m p (s - 1) a' b' := by
  obtain ⟨M, κ, hM, hMs, hrel⟩ := red_rel h
  refine ⟨redTab a M κ, redB b M κ, fun w hw => ?_⟩
  rw [red_dot a b κ hM hMs hrel w]
  exact hG w hw

/-- lem:red for `Cat` (p2c's/p2d's T-red). -/
public theorem cat_red {n p s : ℕ} {a : Tab K} {b : Vec K} (hG : Cat n p s a b) (h : ¬ Irred a s) :
    ∃ (a' : Tab K) (b' : Vec K), Cat n p (s - 1) a' b' :=
  lem_red hG h

end RK

end
