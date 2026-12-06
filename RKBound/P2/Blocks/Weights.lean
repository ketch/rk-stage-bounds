module

public import RKBound.P2.Blocks.Diag
public import RKBound.P2.Hankel

/-!
# Phase II, part b: polynomial weights (proof.tex §5.4, `prop:weights`, `lem:hforms`)

Blueprint: `notes/p2b_blocks_tails_blueprint.md` §2 (W1–W8), with the interface fixes
* 15: weights are polynomials `q : K[X]` with moments `momR ν q k = Lmom ν (q * X^k)`
  (= the blueprint's `momP ν d q.coeff`, part a's `momR_eq_sum_coeff`); W4's conclusion is `q = 0`;
* 16: `prop:supp` (r = 5) and `lem:hforms` merged into `hforms` returning part d's H1–H5;
* 17: the geometric case of W7 is `m j = m 1 * x^(j-1)` (`1 ≤ j ≤ 4`) and returns `x = nodes a 4`
  (also in H5), so callers can identify the two `x`.
W2 (`hank_zero`) is part a's `hankel_a`; W3 (`Pnu_orth`) is part a's `Pnu_orth`/`Pnu_momR`;
`Pnu` is part a's. W6 (`prop:weights`(c)) is omitted: it was used only by `lem:66`(b), dropped by E5
(interface fix 19).

Helper lemmas added by proof agents must carry the prefix `wts_`.
-/

open Finset BigOperators Polynomial

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- **W1 + D13** for an arbitrary weight `m` (proof.tex: "the block carries m"). -/
theorem supp_isG [CharZero K] {m : ℕ → K} {a : Tab K} {r : ℕ} {u : Vec K} (hI : Irred a r)
    (hr : 5 ≤ r) (hG : IsG m r r a u) :
    (∀ j, 3 ≤ j → j ≤ r - 1 → m j = 0) ∨
    (∀ j, 2 ≤ j → j ≤ r - 2 → m j = 0) ∨
    (r = 5 ∧ nodes a 4 ≠ 0 ∧ m 1 ≠ 0 ∧ ∀ j, 1 ≤ j → j ≤ 3 → m (j + 1) = nodes a 4 * m j) := by
  have hW := hG.wt
  have hmv : ∀ k, 1 ≤ k → k ≤ r - 1 → momV a r u k = m k := fun k hk1 hk =>
    hG.momV_eq hk1 (by omega)
  rcases diag_supp hI hr hW with h | h | ⟨h5, hx, h1, hg⟩
  · left
    intro j hj3 hj
    rw [← hmv j (by omega) hj]
    exact h j hj3 hj
  · right; left
    intro j hj2 hj
    rw [← hmv j (by omega) (by omega)]
    exact h j hj2 hj
  · right; right
    subst h5
    refine ⟨rfl, hx, ?_, ?_⟩
    · rw [← hmv 1 le_rfl (by omega)]; exact h1
    · intro j hj1 hj3
      rw [← hmv j hj1 (by omega), ← hmv (j + 1) (by omega) (by omega)]
      exact hg j hj1 hj3

/-- **W4** (`prop:weights`(a)): a 6-stage irreducible block cannot carry `q ω_ν` with
`deg q ≤ 2`, `q ≠ 0`. -/
public theorem weights_a [CharZero K] {ν : ℕ} {q : K[X]} {a : Tab K} {u : Vec K} (hI : Irred a 6)
    (hq : q.natDegree ≤ 2) (hG : IsG (momR ν q) 6 6 a u) : q = 0 := by
  rcases supp_isG hI (by norm_num) hG with h | h | ⟨h5, -⟩
  · exact hankel_a ν 3 3 (by omega) fun i hi => h (3 + i) (by omega) (by omega)
  · exact hankel_a ν 2 3 (by omega) fun i hi => h (2 + i) (by omega) (by omega)
  · norm_num at h5

/-- **W5** (`prop:weights`(b), eq:Bsupp): `deg q ≤ 3`, `q ≠ 0`, 6-stage irreducible block. -/
public theorem weights_b [CharZero K] {ν : ℕ} {q : K[X]} {a : Tab K} {u : Vec K} (hI : Irred a 6)
    (hq : q.natDegree ≤ 3) (hq0 : q ≠ 0) (hG : IsG (momR ν q) 6 6 a u) :
    (momR ν q 3 = 0 ∧ momR ν q 4 = 0 ∧ momR ν q 5 = 0 ∧ momR ν q 2 ≠ 0) ∨
    (momR ν q 2 = 0 ∧ momR ν q 3 = 0 ∧ momR ν q 4 = 0 ∧ momR ν q 1 ≠ 0 ∧ momR ν q 5 ≠ 0) := by
  rcases supp_isG hI (by norm_num) hG with h | h | ⟨h5, -⟩
  · left
    refine ⟨h 3 le_rfl (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega), ?_⟩
    intro h2
    refine hq0 (hankel_a ν 2 4 (by omega) fun i hi => ?_)
    interval_cases i
    · exact h2
    · exact h 3 le_rfl (by omega)
    · exact h 4 (by omega) (by omega)
    · exact h 5 (by omega) (by omega)
  · right
    refine ⟨h 2 le_rfl (by omega), h 3 (by omega) (by omega), h 4 (by omega) (by omega), ?_, ?_⟩
    · intro h1
      refine hq0 (hankel_a ν 1 4 (by omega) fun i hi => ?_)
      interval_cases i
      · exact h1
      · exact h 2 le_rfl (by omega)
      · exact h 3 (by omega) (by omega)
      · exact h 4 (by omega) (by omega)
    · intro h5
      refine hq0 (hankel_a ν 2 4 (by omega) fun i hi => ?_)
      interval_cases i
      · exact h 2 le_rfl (by omega)
      · exact h 3 (by omega) (by omega)
      · exact h 4 (by omega) (by omega)
      · exact h5
  · norm_num at h5

/-- **W7** (`prop:weights`(d)): `deg q ≤ 2`, `q ≠ 0`, 5-stage irreducible block. In the geometric
case `x = c_5` (1-based) is a root of `P_ν` (E3: no `cor:hankel`(c) needed). -/
public theorem weights_d [CharZero K] {ν : ℕ} {q : K[X]} {a : Tab K} {u : Vec K} (hI : Irred a 5)
    (hq : q.natDegree ≤ 2) (hq0 : q ≠ 0) (hG : IsG (momR ν q) 5 5 a u) :
    (momR ν q 3 = 0 ∧ momR ν q 4 = 0 ∧ momR ν q 2 ≠ 0) ∨
    (momR ν q 2 = 0 ∧ momR ν q 3 = 0 ∧ momR ν q 1 ≠ 0 ∧ momR ν q 4 ≠ 0) ∨
    (∃ x : K, x = nodes a 4 ∧ x ≠ 0 ∧ momR ν q 1 ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ 4 → momR ν q j = momR ν q 1 * x ^ (j - 1)) ∧ Pnu ν x = 0) := by
  rcases supp_isG hI (by norm_num) hG with h | h | ⟨-, hx, h1, hg⟩
  · left
    refine ⟨h 3 le_rfl (by omega), h 4 (by omega) (by omega), fun h2 =>
      hq0 (hankel_a ν 2 3 (by omega) fun i hi => ?_)⟩
    interval_cases i
    · exact h2
    · exact h 3 le_rfl (by omega)
    · exact h 4 (by omega) (by omega)
  · right; left
    refine ⟨h 2 le_rfl (by omega), h 3 (by omega) (by omega), fun h1 =>
      hq0 (hankel_a ν 1 3 (by omega) fun i hi => ?_), fun h4 =>
      hq0 (hankel_a ν 2 3 (by omega) fun i hi => ?_)⟩
    · interval_cases i
      · exact h1
      · exact h 2 le_rfl (by omega)
      · exact h 3 (by omega) (by omega)
    · interval_cases i
      · exact h 2 le_rfl (by omega)
      · exact h 3 (by omega) (by omega)
      · exact h4
  · right; right
    have g2 : momR ν q 2 = nodes a 4 * momR ν q 1 := hg 1 le_rfl (by norm_num)
    have g3 : momR ν q 3 = nodes a 4 * momR ν q 2 := hg 2 (by norm_num) (by norm_num)
    have g4 : momR ν q 4 = nodes a 4 * momR ν q 3 := hg 3 (by norm_num) le_rfl
    have hgeo : ∀ j, 1 ≤ j → j ≤ 4 → momR ν q j = momR ν q 1 * nodes a 4 ^ (j - 1) := by
      intro j hj1 hj4
      interval_cases j
      · simp
      · rw [g2]; ring
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; ring
    refine ⟨nodes a 4, rfl, hx, h1, hgeo, ?_⟩
    have hP := Pnu_momR ν hq
    rw [g4, g3, g2] at hP
    have hmP : momR ν q 1 * Pnu ν (nodes a 4) = 0 := by
      unfold Pnu; linear_combination hP
    exact (mul_eq_zero.1 hmP).resolve_left h1

/-! ### `lem:hforms` (W8), as five scalar lemmas and the merged corollary (fix 16) -/

section hforms

variable {m1 m2 m3 m4 α β γ : K}

/-- H1: `m3 = m4 = 0`, `m2 ≠ 0` ⇒ `α = β = 0`. -/
theorem hforms_H1 (h3 : m3 = 0) (h4 : m4 = 0) (h2 : m2 ≠ 0)
    (e1 : α * m1 + β * m2 + γ * m3 = 0) (e2 : α * m2 + β * m3 + γ * m4 = 0) :
    α = 0 ∧ β = 0 := by
  subst h3 h4
  have hα : α = 0 := by
    have : α * m2 = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_right h2
  refine ⟨hα, ?_⟩
  subst hα
  have : β * m2 = 0 := by linear_combination e1
  exact (mul_eq_zero.1 this).resolve_right h2

/-- H2: `m2 = m3 = m4 = 0`, `m1 ≠ 0` ⇒ `α = 0`. -/
theorem hforms_H2 (h2 : m2 = 0) (h3 : m3 = 0) (h1 : m1 ≠ 0)
    (e1 : α * m1 + β * m2 + γ * m3 = 0) : α = 0 := by
  subst h2 h3
  have : α * m1 = 0 := by linear_combination e1
  exact (mul_eq_zero.1 this).resolve_right h1

/-- H3: `m2 = m3 = 0`, `m1 ≠ 0`, `m4 ≠ 0` ⇒ `α = γ = 0`. -/
theorem hforms_H3 (h2 : m2 = 0) (h3 : m3 = 0) (h1 : m1 ≠ 0) (h4 : m4 ≠ 0)
    (e1 : α * m1 + β * m2 + γ * m3 = 0) (e2 : α * m2 + β * m3 + γ * m4 = 0) :
    α = 0 ∧ γ = 0 := by
  subst h2 h3
  have ha : α * m1 = 0 := by linear_combination e1
  have hc : γ * m4 = 0 := by linear_combination e2
  exact ⟨(mul_eq_zero.1 ha).resolve_right h1, (mul_eq_zero.1 hc).resolve_right h4⟩

/-- H4: `m2 = m3 = 0`, `m4 ≠ 0` ⇒ `γ = 0`. -/
theorem hforms_H4 (h2 : m2 = 0) (h3 : m3 = 0) (h4 : m4 ≠ 0)
    (e2 : α * m2 + β * m3 + γ * m4 = 0) : γ = 0 := by
  subst h2 h3
  have hc : γ * m4 = 0 := by linear_combination e2
  exact (mul_eq_zero.1 hc).resolve_right h4

/-- H5: geometric moments `m_{j} = m1 x^{j-1}`, `x ≠ 0`, `m1 ≠ 0` ⇒ `h = γ t (t-x)(t-x/2)`. -/
theorem hforms_H5 [CharZero K] {x : K} (hx : x ≠ 0) (h1 : m1 ≠ 0) (h2 : m2 = m1 * x)
    (h3 : m3 = m1 * x ^ 2) (h4 : m4 = m1 * x ^ 3)
    (e1 : α * m1 + β * m2 + γ * m3 = 0)
    (e3 : α * m2 / 2 + β * m3 / 3 + γ * m4 / 4 = 0) :
    α = γ * x ^ 2 / 2 ∧ β = -3 * γ * x / 2 := by
  subst h2 h3 h4
  have hA : α + β * x + γ * x ^ 2 = 0 := by
    have : m1 * (α + β * x + γ * x ^ 2) = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left h1
  have hB : α / 2 + β * x / 3 + γ * x ^ 2 / 4 = 0 := by
    have : (m1 * x) * (α / 2 + β * x / 3 + γ * x ^ 2 / 4) = 0 := by linear_combination e3
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h1 hx)
  have hβ : β + 3 * γ * x / 2 = 0 := by
    have : x * (β + 3 * γ * x / 2) = 0 := by linear_combination 3 * hA - 6 * hB
    exact (mul_eq_zero.1 this).resolve_left hx
  exact ⟨by linear_combination hA - x * hβ, by linear_combination hβ⟩

end hforms

/-- **`prop:supp` (r = 5) + `lem:hforms`** (interface fixes 8, 16; part d's `T-hforms`). The three
equations are `∫ r h = ∫ r t h = ∫ r Jh = 0` for `h = α t + β t² + γ t³`, in moments. -/
public theorem hforms [CharZero K] {m : ℕ → K} {a : Tab K} {u : Vec K} (hI : Irred a 5)
    (hG : IsG m 5 5 a u) (hm : ¬ (m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0)) {α β γ : K}
    (e1 : α * m 1 + β * m 2 + γ * m 3 = 0) (e2 : α * m 2 + β * m 3 + γ * m 4 = 0)
    (e3 : α * m 2 / 2 + β * m 3 / 3 + γ * m 4 / 4 = 0) :
    (m 3 = 0 ∧ m 4 = 0 ∧ m 2 ≠ 0 ∧ α = 0 ∧ β = 0) ∨
    (m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 1 ≠ 0 ∧ α = 0) ∨
    (m 2 = 0 ∧ m 3 = 0 ∧ m 1 ≠ 0 ∧ m 4 ≠ 0 ∧ α = 0 ∧ γ = 0) ∨
    (m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 ∧ m 4 ≠ 0 ∧ γ = 0) ∨
    (∃ x : K, x = nodes a 4 ∧ x ≠ 0 ∧ m 1 ≠ 0 ∧
      (∀ j, 1 ≤ j → j ≤ 4 → m j = m 1 * x ^ (j - 1)) ∧
      α = γ * x ^ 2 / 2 ∧ β = -3 * γ * x / 2) := by
  rcases supp_isG hI le_rfl hG with h | h | ⟨-, hx, h1, hg⟩
  · have h3 : m 3 = 0 := h 3 le_rfl (by norm_num)
    have h4 : m 4 = 0 := h 4 (by norm_num) (by norm_num)
    by_cases h2 : m 2 = 0
    · have h1 : m 1 ≠ 0 := fun h1 => hm ⟨h1, h2, h3, h4⟩
      exact Or.inr (Or.inl ⟨h2, h3, h4, h1, hforms_H2 h2 h3 h1 e1⟩)
    · obtain ⟨hα, hβ⟩ := hforms_H1 h3 h4 h2 e1 e2
      exact Or.inl ⟨h3, h4, h2, hα, hβ⟩
  · have h2 : m 2 = 0 := h 2 le_rfl (by norm_num)
    have h3 : m 3 = 0 := h 3 (by norm_num) (by norm_num)
    by_cases h4 : m 4 = 0
    · have h1 : m 1 ≠ 0 := fun h1 => hm ⟨h1, h2, h3, h4⟩
      exact Or.inr (Or.inl ⟨h2, h3, h4, h1, hforms_H2 h2 h3 h1 e1⟩)
    · by_cases h1 : m 1 = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, hforms_H4 h2 h3 h4 e2⟩)))
      · obtain ⟨hα, hγ⟩ := hforms_H3 h2 h3 h1 h4 e1 e2
        exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h1, h4, hα, hγ⟩))
  · have g2 : m 2 = nodes a 4 * m 1 := hg 1 le_rfl (by norm_num)
    have g3 : m 3 = nodes a 4 * m 2 := hg 2 (by norm_num) (by norm_num)
    have g4 : m 4 = nodes a 4 * m 3 := hg 3 (by norm_num) le_rfl
    have hgeo : ∀ j, 1 ≤ j → j ≤ 4 → m j = m 1 * nodes a 4 ^ (j - 1) := by
      intro j hj1 hj4
      interval_cases j
      · simp
      · rw [g2]; ring
      · rw [g3, g2]; ring
      · rw [g4, g3, g2]; ring
    obtain ⟨hα, hβ⟩ := hforms_H5 hx h1 (by rw [g2]; ring) (by rw [g3, g2]; ring)
      (by rw [g4, g3, g2]; ring) e1 e3
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨nodes a 4, rfl, hx, h1, hgeo, hα, hβ⟩)))

end RK
