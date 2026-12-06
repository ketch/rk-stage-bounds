module

public import Mathlib

public section

/-!
# Abstract linear algebra for Butcher's Theorem 4.3 (WP6)

Two field-generic lemmas used in the proof of Butcher (1975), Theorem 4.3
(blueprint `notes/butcher1975_blueprint.md`, §2.4):

* `rank_dichotomy` (and the variants `rank_dichotomy_rows`, `rank_dichotomy_lastRows`,
  `rank_dichotomy_finset`, `rank_dichotomy_finset_lastRows`): if two families of vectors on a
  finite stage set pair to a block matrix `[[H, 0], [0, Z]]` with `H` invertible and `Z` of rank
  at most `e`, and there are too few stages (`card κ + q + e < 2 (q + r)`), then the last `r`
  rows or the last `r` columns are linearly dependent.
* `staircase` (and `staircase_of_sum_eq_zero`, `staircase_linearIndependent`, `staircase_mono`,
  `staircase_anti`): a nonzero vanishing combination of vectors with a triangular pivot structure
  forces some pivot value to vanish.

Both hold over an arbitrary field `K`; no characteristic assumption is needed.

Notation. For vectors `x y : κ → K` the pairing is `∑ k, x k * y k` (Mathlib's `x ⬝ᵥ y`).
Butcher's matrix `U` has rows `u₀ i` (`i < q`) and `u₁ t` (`t < r`); his `V` has columns
`v₀ j` (`j < q`) and `v₁ t` (`t < r`); the entries of `U V` are the pairings.
-/

open Finset Matrix

namespace RK

variable {K : Type*} [Field K]

/-! ## Rank dichotomy -/

/-- A matrix whose rows `t` with `t + e < r` vanish has rank at most `e`. -/
theorem rank_le_of_lastRows {n : Type*} [Fintype n] {r e : ℕ} (Z : Matrix (Fin r) n K)
    (hZ : ∀ (t : Fin r) (t' : n), (t : ℕ) + e < r → Z t t' = 0) : Z.rank ≤ e := by
  classical
  let s : Finset (Fin r) := univ.filter fun t => r ≤ (t : ℕ) + e
  have hmem : ∀ t, t ∈ s ↔ r ≤ (t : ℕ) + e := fun t => by simp [s]
  have hsupp : Function.support Z.row ⊆ (s : Set (Fin r)) := by
    intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.mem_coe, hmem]
    by_contra h
    exact ht (funext fun t' => hZ t t' (by omega))
  refine (Z.rank_le_card_of_support_subset s hsupp).trans ?_
  calc s.card ≤ (range e).card := by
        refine card_le_card_of_injOn (fun t => (t : ℕ) + e - r) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, hmem] at ht
          rw [Finset.mem_coe, mem_range]
          show (t : ℕ) + e - r < e
          have := t.isLt
          omega
        · intro t ht t' ht' h
          rw [Finset.mem_coe, hmem] at ht ht'
          have h' : (t : ℕ) + e - r = (t' : ℕ) + e - r := h
          exact Fin.ext (by omega)
    _ = e := card_range e

/-- **Rank dichotomy** (Butcher's rank count in Theorem 4.3, generalized).

Let `κ` be a finite stage set, `u₀ i, v₀ j` (`i, j < q`) and `u₁ t, v₁ t` (`t < r`) vectors on
`κ`. Suppose the pairing matrix `(∑ k, u k * v k)` has the block form `[[H, 0], [0, Z]]` with
`det H ≠ 0` and `rank Z ≤ e`, and `card κ + q + e < 2 (q + r)`. Then either the lower rows are
dependent (a nonzero `α` with `∑ t, α t • u₁ t = 0`, Butcher's case "rank U < q + r") or the
lower columns are dependent (a nonzero `β` with `∑ t, β t • v₁ t = 0`).

Mapping onto Butcher's `U_k V_k` (blueprint §2.4): `κ` = the `N - 1` stages used by the pair,
`u₀ i` = the rows `b^T X_i` with `X_i = A C^i` resp. `C^i`, `u₁ t` = `b^T β A^t` resp.
`b^T γ A^t`, `v₀ j` = the columns `C^j d` (resp. `C^j A d`, `C^{j+1} d`), `v₁ t` = `A^t δ d`
(resp. `A^t ε d`, ...); `H` is a nonzero rational multiple of a Hankel matrix (WP5), the off-diagonal
blocks vanish by the annihilation identities (WP7), and `Z` has rank `≤ e` because its rows
`t < r - e` vanish (`rank_dichotomy_lastRows`). The count is the blueprint's index fact
`N - 1 + q + e < 2 (q + r)`. The corner block `Z` is never evaluated beyond its rank bound.

Proof: if `u₁` and `v₁` were both independent, then all `q + r` columns `v₀, v₁` are independent
(pairing with `u₀` and `det H ≠ 0` kill the `v₀` coefficients), and `U₁ V = [0 | Z]` where `U₁`
has rows `u₁`; Sylvester's inequality gives `r + (q + r) ≤ rank Z + card κ ≤ e + card κ`,
contradicting the count. Only the lower rows `u₁` need to be independent, so `u₀` enters only
through the pairings. -/
theorem rank_dichotomy {κ : Type*} [Fintype κ] {q r e : ℕ}
    (u₀ : Fin q → κ → K) (u₁ : Fin r → κ → K) (v₀ : Fin q → κ → K) (v₁ : Fin r → κ → K)
    (H : Matrix (Fin q) (Fin q) K) (hdet : H.det ≠ 0)
    (hH : ∀ i j, ∑ k, u₀ i k * v₀ j k = H i j)
    (h01 : ∀ i t, ∑ k, u₀ i k * v₁ t k = 0)
    (h10 : ∀ t j, ∑ k, u₁ t k * v₀ j k = 0)
    (hZ : (Matrix.of fun t t' => ∑ k, u₁ t k * v₁ t' k).rank ≤ e)
    (hcount : Fintype.card κ + q + e < 2 * (q + r)) :
    (∃ α : Fin r → K, α ≠ 0 ∧ ∑ t, α t • u₁ t = 0) ∨
      (∃ β : Fin r → K, β ≠ 0 ∧ ∑ t, β t • v₁ t = 0) := by
  classical
  by_contra hcon
  rw [not_or, not_exists, not_exists] at hcon
  obtain ⟨hu, hv⟩ := hcon
  -- the lower rows and the lower columns are independent
  have hu' : LinearIndependent K u₁ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    by_contra ht
    exact hu g ⟨fun h => ht (congrFun h t), hg⟩
  -- all columns are independent
  let W : Fin q ⊕ Fin r → κ → K := Sum.elim v₀ v₁
  have hW : LinearIndependent K W := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [W, Sum.elim_inl, Sum.elim_inr] at hg
    have hl : (fun j => g (Sum.inl j)) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hdet
      funext i
      have h := congrArg (fun f : κ → K => u₀ i ⬝ᵥ f) hg
      simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, dotProduct_zero,
        smul_eq_mul] at h
      have h01' : ∀ t, u₀ i ⬝ᵥ v₁ t = 0 := fun t => h01 i t
      have hH' : ∀ j, u₀ i ⬝ᵥ v₀ j = H i j := fun j => hH i j
      simp only [h01', hH', mul_zero, sum_const_zero, add_zero] at h
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [← h]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hl' : ∀ j, g (Sum.inl j) = 0 := fun j => congrFun hl j
    simp only [hl', zero_smul, sum_const_zero, zero_add] at hg
    have hr : ∀ t, g (Sum.inr t) = 0 := by
      intro t
      by_contra ht
      exact hv (fun t => g (Sum.inr t)) ⟨fun h => ht (congrFun h t), hg⟩
    rintro (j | t)
    · exact hl' j
    · exact hr t
  -- Sylvester
  let U₁ : Matrix (Fin r) κ K := Matrix.of u₁
  let V : Matrix κ (Fin q ⊕ Fin r) K := (Matrix.of W)ᵀ
  let Z : Matrix (Fin r) (Fin r) K := Matrix.of fun t t' => ∑ k, u₁ t k * v₁ t' k
  have hrU : U₁.rank = r := by
    have := LinearIndependent.rank_matrix (M := U₁) hu'
    simpa using this
  have hrV : V.rank = q + r := by
    have := LinearIndependent.rank_matrix (M := Matrix.of W) hW
    simp only [V, rank_transpose]
    simpa using this
  have hprod : U₁ * V = fromCols 0 Z := by
    ext t (j | t')
    · exact h10 t j
    · rfl
  have hB : Z * Matrix.fromCols (0 : Matrix (Fin r) (Fin q) K) (1 : Matrix (Fin r) (Fin r) K)
      = fromCols 0 Z := by
    rw [mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
  have hrP : (U₁ * V).rank ≤ e := by
    rw [hprod, ← hB]
    exact (rank_mul_le_left _ _).trans hZ
  have hsyl := rank_mul_ge U₁ V
  omega

/-- `rank_dichotomy` with the rank hypothesis on the lower-right block replaced by: its rows
outside a set `s` of at most `e` indices vanish. -/
theorem rank_dichotomy_rows {κ : Type*} [Fintype κ] {q r e : ℕ}
    (u₀ : Fin q → κ → K) (u₁ : Fin r → κ → K) (v₀ : Fin q → κ → K) (v₁ : Fin r → κ → K)
    (H : Matrix (Fin q) (Fin q) K) (hdet : H.det ≠ 0)
    (hH : ∀ i j, ∑ k, u₀ i k * v₀ j k = H i j)
    (h01 : ∀ i t, ∑ k, u₀ i k * v₁ t k = 0)
    (h10 : ∀ t j, ∑ k, u₁ t k * v₀ j k = 0)
    (s : Finset (Fin r)) (hs : s.card ≤ e)
    (hZ : ∀ t, t ∉ s → ∀ t', ∑ k, u₁ t k * v₁ t' k = 0)
    (hcount : Fintype.card κ + q + e < 2 * (q + r)) :
    (∃ α : Fin r → K, α ≠ 0 ∧ ∑ t, α t • u₁ t = 0) ∨
      (∃ β : Fin r → K, β ≠ 0 ∧ ∑ t, β t • v₁ t = 0) := by
  refine rank_dichotomy u₀ u₁ v₀ v₁ H hdet hH h01 h10 ?_ hcount
  refine (rank_le_card_of_support_subset _ s ?_).trans hs
  intro t ht
  by_contra h
  exact ht (funext fun t' => hZ t h t')

/-- `rank_dichotomy` with the lower-right block vanishing on its rows `t < r - e` (blueprint
§2.4: the undetermined entries `(t, t')` have `t + t' ≥ p - 4`, so they lie in rows
`t ≥ p - 3 - r`, and `e = (2r + 3) - p`). -/
theorem rank_dichotomy_lastRows {κ : Type*} [Fintype κ] {q r e : ℕ}
    (u₀ : Fin q → κ → K) (u₁ : Fin r → κ → K) (v₀ : Fin q → κ → K) (v₁ : Fin r → κ → K)
    (H : Matrix (Fin q) (Fin q) K) (hdet : H.det ≠ 0)
    (hH : ∀ i j, ∑ k, u₀ i k * v₀ j k = H i j)
    (h01 : ∀ i t, ∑ k, u₀ i k * v₁ t k = 0)
    (h10 : ∀ t j, ∑ k, u₁ t k * v₀ j k = 0)
    (hZ : ∀ t t' : Fin r, (t : ℕ) + e < r → ∑ k, u₁ t k * v₁ t' k = 0)
    (hcount : Fintype.card κ + q + e < 2 * (q + r)) :
    (∃ α : Fin r → K, α ≠ 0 ∧ ∑ t, α t • u₁ t = 0) ∨
      (∃ β : Fin r → K, β ≠ 0 ∧ ∑ t, β t • v₁ t = 0) :=
  rank_dichotomy u₀ u₁ v₀ v₁ H hdet hH h01 h10
    (rank_le_of_lastRows _ fun t t' h => by simpa using hZ t t' h) hcount

/-- `rank_dichotomy` for vectors on an arbitrary index type `ι` (e.g. `ℕ`, with the stage set
`S = range N` minus the omitted stage), with all pairings summed over a finset `S` of stages.
The conclusion is a nonzero combination of the lower rows, or of the lower columns, vanishing
at every stage of `S`. -/
theorem rank_dichotomy_finset {ι : Type*} (S : Finset ι) {q r e : ℕ}
    (u₀ : Fin q → ι → K) (u₁ : Fin r → ι → K) (v₀ : Fin q → ι → K) (v₁ : Fin r → ι → K)
    (H : Matrix (Fin q) (Fin q) K) (hdet : H.det ≠ 0)
    (hH : ∀ i j, ∑ k ∈ S, u₀ i k * v₀ j k = H i j)
    (h01 : ∀ i t, ∑ k ∈ S, u₀ i k * v₁ t k = 0)
    (h10 : ∀ t j, ∑ k ∈ S, u₁ t k * v₀ j k = 0)
    (hZ : (Matrix.of fun t t' => ∑ k ∈ S, u₁ t k * v₁ t' k).rank ≤ e)
    (hcount : S.card + q + e < 2 * (q + r)) :
    (∃ α : Fin r → K, α ≠ 0 ∧ ∀ k ∈ S, ∑ t, α t * u₁ t k = 0) ∨
      (∃ β : Fin r → K, β ≠ 0 ∧ ∀ k ∈ S, ∑ t, β t * v₁ t k = 0) := by
  have hsum : ∀ f : ι → K, ∑ k : S, f k = ∑ k ∈ S, f k := fun f => sum_coe_sort S f
  have h := rank_dichotomy (κ := S) (e := e)
    (fun i k => u₀ i k) (fun t k => u₁ t k) (fun j k => v₀ j k) (fun t k => v₁ t k) H hdet
    (fun i j => by rw [hsum (fun k => u₀ i k * v₀ j k)]; exact hH i j)
    (fun i t => by rw [hsum (fun k => u₀ i k * v₁ t k)]; exact h01 i t)
    (fun t j => by rw [hsum (fun k => u₁ t k * v₀ j k)]; exact h10 t j)
    (by
      have hM : (Matrix.of fun (t t' : Fin r) => ∑ k : S, u₁ t k * v₁ t' k) =
          Matrix.of fun t t' => ∑ k ∈ S, u₁ t k * v₁ t' k := by
        ext t t'
        exact hsum (fun k => u₁ t k * v₁ t' k)
      rw [hM]
      exact hZ)
    (by simpa using hcount)
  rcases h with ⟨α, hα, h⟩ | ⟨β, hβ, h⟩
  · refine Or.inl ⟨α, hα, fun k hk => ?_⟩
    have := congrFun h ⟨k, hk⟩
    simpa using this
  · refine Or.inr ⟨β, hβ, fun k hk => ?_⟩
    have := congrFun h ⟨k, hk⟩
    simpa using this

/-- `rank_dichotomy_finset` with the lower-right block vanishing on its rows `t < r - e`.
This is the form intended for WP8 (`pair1`, `pair2`, `pair3`). -/
theorem rank_dichotomy_finset_lastRows {ι : Type*} (S : Finset ι) {q r e : ℕ}
    (u₀ : Fin q → ι → K) (u₁ : Fin r → ι → K) (v₀ : Fin q → ι → K) (v₁ : Fin r → ι → K)
    (H : Matrix (Fin q) (Fin q) K) (hdet : H.det ≠ 0)
    (hH : ∀ i j, ∑ k ∈ S, u₀ i k * v₀ j k = H i j)
    (h01 : ∀ i t, ∑ k ∈ S, u₀ i k * v₁ t k = 0)
    (h10 : ∀ t j, ∑ k ∈ S, u₁ t k * v₀ j k = 0)
    (hZ : ∀ t t' : Fin r, (t : ℕ) + e < r → ∑ k ∈ S, u₁ t k * v₁ t' k = 0)
    (hcount : S.card + q + e < 2 * (q + r)) :
    (∃ α : Fin r → K, α ≠ 0 ∧ ∀ k ∈ S, ∑ t, α t * u₁ t k = 0) ∨
      (∃ β : Fin r → K, β ≠ 0 ∧ ∀ k ∈ S, ∑ t, β t * v₁ t k = 0) :=
  rank_dichotomy_finset S u₀ u₁ v₀ v₁ H hdet hH h01 h10
    (rank_le_of_lastRows _ fun t t' h => by simpa using hZ t t' h) hcount

/-! ## Staircases -/

/-- **Staircase lemma.** Let `w t` (`t ∈ ι`, a finite linear order) be vectors on a stage set
`κ` with pivot positions `π t`, triangular in the sense that `w t' (π t) = 0` whenever `t < t'`.
If a nonzero combination `∑ t', α t' * w t'` vanishes at every pivot position, then at the first
index `t` with `α t ≠ 0` the pivot value `w t (π t)` is `0`.

Use in Butcher's argument (blueprint §2.4, "Staircases"): after `rank_dichotomy` gives a
dependence among the last `r` rows `b^T β A^t` (pivot at stage `N - 2 - t`, zero beyond it) or
the last `r` columns `A^t δ d` (pivot at stage `t`, zero before it), etc., this lemma shows that
some pivot value, a product such as `(1 - c_{N-2}) b_{N-1} ∏ a_{…}` or `c_0 d_0 ∏ a_{…}`, is
zero. Only vanishing at the pivots is needed, so the stage set need not be ordered;
`staircase_mono` and `staircase_anti` give the two ordered forms. -/
theorem staircase {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → κ → K) (π : ι → κ) (htri : ∀ t t', t < t' → w t' (π t) = 0)
    (α : ι → K) (hα : α ≠ 0) (hvan : ∀ t, ∑ t', α t' * w t' (π t) = 0) :
    ∃ t, α t ≠ 0 ∧ (∀ t', t' < t → α t' = 0) ∧ w t (π t) = 0 := by
  classical
  let S : Finset ι := univ.filter fun t => α t ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hα (funext fun t => by simpa using h (mem_univ t))
  let t₀ := S.min' hS
  have ht₀ : α t₀ ≠ 0 := by simpa [S] using S.min'_mem hS
  have hbelow : ∀ t', t' < t₀ → α t' = 0 := by
    intro t' ht'
    by_contra h
    exact absurd (S.min'_le t' (by simpa [S] using h)) (not_le.mpr ht')
  refine ⟨t₀, ht₀, hbelow, ?_⟩
  have h := hvan t₀
  rw [sum_eq_single t₀] at h
  · exact (mul_eq_zero.mp h).resolve_left ht₀
  · intro t' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hbelow t' hlt, zero_mul]
    · rw [htri t₀ t' hgt, mul_zero]
  · intro h'; exact absurd (mem_univ t₀) h'

/-- `staircase` for a vanishing combination of vectors, `∑ t, α t • w t = 0`. -/
theorem staircase_of_sum_eq_zero {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → κ → K) (π : ι → κ) (htri : ∀ t t', t < t' → w t' (π t) = 0)
    (α : ι → K) (hα : α ≠ 0) (hdep : ∑ t, α t • w t = 0) :
    ∃ t, w t (π t) = 0 := by
  obtain ⟨t, -, -, h⟩ := staircase w π htri α hα fun t => by
    have := congrFun hdep (π t)
    simpa using this
  exact ⟨t, h⟩

/-- Contrapositive of `staircase`: triangular vectors with nonzero pivots are independent. -/
theorem staircase_linearIndependent {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → κ → K) (π : ι → κ) (htri : ∀ t t', t < t' → w t' (π t) = 0)
    (hpiv : ∀ t, w t (π t) ≠ 0) : LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  by_contra ht
  obtain ⟨t', h⟩ := staircase_of_sum_eq_zero w π htri g (fun h => ht (congrFun h t)) hg
  exact hpiv t' h

/-- Ordered staircase, pivots increasing: `π` strictly monotone and `w t` vanishing before its
pivot (`k < π t`). Butcher's columns `A^t δ d` (pivot at stage `t`), `A^t ε d` (pivot `t + 1`). -/
theorem staircase_mono {ι κ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ]
    (w : ι → κ → K) (π : ι → κ) (hπ : StrictMono π) (hz : ∀ t k, k < π t → w t k = 0)
    (α : ι → K) (hα : α ≠ 0) (hvan : ∀ t, ∑ t', α t' * w t' (π t) = 0) :
    ∃ t, α t ≠ 0 ∧ (∀ t', t' < t → α t' = 0) ∧ w t (π t) = 0 :=
  staircase w π (fun _ _ h => hz _ _ (hπ h)) α hα hvan

/-- Ordered staircase, pivots decreasing: `π` strictly antitone and `w t` vanishing beyond its
pivot (`π t < k`). Butcher's rows `b^T β A^t` (pivot at stage `N - 2 - t`), `b^T γ A^t`
(pivot `N - 1 - t`). -/
theorem staircase_anti {ι κ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ]
    (w : ι → κ → K) (π : ι → κ) (hπ : StrictAnti π) (hz : ∀ t k, π t < k → w t k = 0)
    (α : ι → K) (hα : α ≠ 0) (hvan : ∀ t, ∑ t', α t' * w t' (π t) = 0) :
    ∃ t, α t ≠ 0 ∧ (∀ t', t' < t → α t' = 0) ∧ w t (π t) = 0 :=
  staircase w π (fun _ _ h => hz _ _ (hπ h)) α hα hvan

end RK
