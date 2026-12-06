module

public import RKBound.P2.ThmA.Step0
public import RKBound.P2.LeftCut
public import RKBound.P2.Blocks.Weights
public import RKBound.P2.Blocks.Tail5

/-!
# Thm A (part d), Step 1: eq:star

Blueprint §3, file `Star.lean` (A1a–A1d, A1f, A1g), with interface fix 19 (E5): Step 1 has two
cases only (H4 ≠ 0: T5(a) and A1c give h = 0; H4 = 0: T5(b′) gives H3 = 0). Node A1e and lem:66
are dropped. Here H j = `Lmom (n+j) h`.

Helper lemmas added by proof agents must carry the prefix `d1_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D1

variable {K : Type*} [Field K] [CharZero K]

/-- **A1a** (cor:leftcut with k = 3, j = 6). -/
theorem step1_left {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    ∃ (u : Vec K) (q : K[X]), q ≠ 0 ∧ q.natDegree ≤ 3 ∧ IsG (momR n q) 5 11 a u ∧
      (∀ i, 5 ≤ i → u i = 0) ∧ IsG (momR n q) 5 5 a u ∧ Irred a 5 :=
  leftcut_A h (D0.irred_11 h) (D0.b10_ne_zero h) hc

/-- **A1b** (cor:hankel(b), a = 1, d = 3): the moments m_1..m_4 of a nonzero cubic weight do not
all vanish. -/
public theorem mom_ne_zero (ν : ℕ) {q : K[X]} (hq0 : q ≠ 0) (hq : q.natDegree ≤ 3) :
    ¬ (momR ν q 1 = 0 ∧ momR ν q 2 = 0 ∧ momR ν q 3 = 0 ∧ momR ν q 4 = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  apply hq0
  apply hankel_one ν 3 hq
  intro j hj1 hj4
  interval_cases j <;> assumption

/-- Cleared form of `L_N(α t + β t² + γ t³) = 0`. -/
theorem d1_clear (N : ℕ) (α β γ : K) (e : Lmom N (D0.cub3 α β γ) = 0) :
    α * (((N : K) + 3) * ((N : K) + 4)) + 2 * β * ((N : K) + 4) + 6 * γ = 0 := by
  have hX : Lmom N (X : K[X]) = catMom N 1 := by rw [← Lmom_X_pow, pow_one]
  have hL : Lmom N (D0.cub3 α β γ) = α * catMom N 1 + β * catMom N 2 + γ * catMom N 3 := by
    unfold D0.cub3
    rw [map_add, map_add, Lmom_C_mul, Lmom_C_mul, Lmom_C_mul, hX, Lmom_X_pow, Lmom_X_pow]
  have g1 : ((N + 1 + 1).factorial : K) = ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have g2 : ((N + 2 + 1).factorial : K) =
      ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K) := by
    rw [show N + 2 + 1 = N + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have g3 : ((N + 3 + 1).factorial : K) =
      ((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K) := by
    rw [show N + 3 + 1 = N + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.factorial_succ]; push_cast; ring
  have hf : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (N : K) + 1 ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
  have h2 : (N : K) + 2 ≠ 0 := by exact_mod_cast (show N + 2 ≠ 0 by omega)
  have h3 : (N : K) + 3 ≠ 0 := by exact_mod_cast (show N + 3 ≠ 0 by omega)
  have h4 : (N : K) + 4 ≠ 0 := by exact_mod_cast (show N + 4 ≠ 0 by omega)
  have hD : (((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; exact ⟨⟨⟨⟨h4, h3⟩, h2⟩, h1⟩, hf⟩
  have m1 : (((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K)) *
      catMom N 1 = ((N : K) + 3) * ((N : K) + 4) := by
    unfold catMom; rw [g1]; simp only [Nat.factorial_one, Nat.cast_one]; field_simp
  have m2 : (((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K)) *
      catMom N 2 = 2 * ((N : K) + 4) := by
    unfold catMom; rw [g2]
    simp only [Nat.factorial_two, Nat.cast_ofNat]; field_simp
  have m3 : (((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) * (N.factorial : K)) *
      catMom N 3 = 6 := by
    unfold catMom; rw [g3]
    simp only [show Nat.factorial 3 = 6 by rfl, Nat.cast_ofNat]; field_simp
  rw [hL] at e
  linear_combination (((N : K) + 4) * ((N : K) + 3) * ((N : K) + 2) * ((N : K) + 1) *
    (N.factorial : K)) * e - α * m1 - β * m2 - γ * m3

/-- **A1c** (Step 1, first bullet): H1 = H2 = H3 = 0 forces h = 0 on T_2. -/
theorem star_H123 (n : ℕ) (α β γ : K) (e1 : Lmom (n + 1) (D0.cub3 α β γ) = 0)
    (e2 : Lmom (n + 2) (D0.cub3 α β γ) = 0) (e3 : Lmom (n + 3) (D0.cub3 α β γ) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have c1 := d1_clear (n + 1) α β γ e1
  have c2 := d1_clear (n + 2) α β γ e2
  have c3 := d1_clear (n + 3) α β γ e3
  push_cast at c1 c2 c3
  have hα : α = 0 := by linear_combination (c3 - 2 * c2 + c1) / 2
  have hβ : β = 0 := by linear_combination (c2 - c1) / 2 - ((n : K) + 5) * hα
  have hγ : γ = 0 := by
    linear_combination c1 / 6 - (((n : K) + 4) * ((n : K) + 5)) / 6 * hα - ((n : K) + 5) / 3 * hβ
  exact ⟨hα, hβ, hγ⟩

/-- **A1d** (Step 1, eq:quad): H3 = H4 = 0 gives h = γ t π with
π = t² − 6t/(n+8) + 6/((n+7)(n+8)). -/
theorem star_pi (n : ℕ) (α β γ : K) (e3 : Lmom (n + 3) (D0.cub3 α β γ) = 0)
    (e4 : Lmom (n + 4) (D0.cub3 α β γ) = 0) :
    α * (((n : K) + 7) * ((n : K) + 8)) = 6 * γ ∧ β * ((n : K) + 8) = -6 * γ := by
  have c3 := d1_clear (n + 3) α β γ e3
  have c4 := d1_clear (n + 4) α β γ e4
  push_cast at c3 c4
  have hβ : β = -(α * ((n : K) + 7)) := by linear_combination (c4 - c3) / 2
  constructor
  · linear_combination -c4 + 2 * ((n : K) + 8) * hβ
  · linear_combination c4 - ((n : K) + 8) * hβ

/-- **A1g, case H5** (point-mass comparison): the forms of lem:hforms (H5) and eq:quad are
incompatible, by `9(n+8)B − (3x(n+8)+12)(n+7)A = 36(n+4)`. -/
theorem star_H5_false (n : ℕ) (x γ : K) (hγ : γ ≠ 0)
    (e1 : γ * x ^ 2 / 2 * (((n : K) + 7) * ((n : K) + 8)) = 6 * γ)
    (e2 : -3 * γ * x / 2 * ((n : K) + 8) = -6 * γ) : False := by
  have h4 : (n : K) + 4 ≠ 0 := by exact_mod_cast (show n + 4 ≠ 0 by omega)
  have key : γ * (36 * ((n : K) + 4)) = 0 := by
    linear_combination (18 * ((n : K) + 8)) * e1 + (2 * (3 * x * ((n : K) + 8) + 12) * ((n : K) + 7)) * e2
  rcases mul_eq_zero.1 key with h | h
  · exact hγ h
  · exact h4 (by linear_combination h / 36)

/-- **A1g, eq:star.** A right combination of length ≤ 2 vanishing on stages 2..6 (Lean 1..5)
has h = 0. -/
public theorem star {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {v : Vec K} {hh : K[X]} (hR : IsRight a 2 v hh) (hv : ∀ i, 1 ≤ i → i ≤ 5 → v i = 0) :
    hh = 0 := by
  have hv0 : ∀ i < 6, v i = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact hR.zero_at
    · exact hv i h1 (by omega)
  obtain ⟨hT5a, hT5b⟩ := T5_poly h (D0.b10_ne_zero h) hc hR hv0 (by norm_num : 6 + 5 = 11)
    (by norm_num : 2 + 6 ≤ 8)
  obtain ⟨α, β, γ, hdec⟩ : ∃ α β γ : K, hh = D0.cub3 α β γ := ⟨_, _, _, D0.cubic_decomp hR⟩
  subst hdec
  have n7 : (n : K) + 7 ≠ 0 := by exact_mod_cast (show n + 7 ≠ 0 by omega)
  have n8 : (n : K) + 8 ≠ 0 := by exact_mod_cast (show n + 8 ≠ 0 by omega)
  have fin : α = 0 → β = 0 → γ = 0 → D0.cub3 α β γ = 0 := by
    rintro rfl rfl rfl; simp [D0.cub3]
  by_cases h4 : Lmom (n + 4) (D0.cub3 α β γ) = 0
  · have h3 := hT5b h4
    obtain ⟨p1, p2⟩ := star_pi n α β γ h3 h4
    obtain ⟨u1, q1, hq10, hq1, hG1, hu1, hG15, hI5⟩ := step1_left h hc
    obtain ⟨e1, e2, e3⟩ := D0.orth3 hG1 (fun i h5 _ => hu1 i h5) hR (fun i hi => hv0 i (by omega))
    obtain ⟨l1, l2, l3⟩ := D0.lin_eqs n q1 α β γ
    rw [l1] at e1
    rw [l2] at e2
    rw [l3] at e3
    have hγ0 : γ = 0 → D0.cub3 α β γ = 0 := by
      intro hγ
      subst hγ
      have hα : α = 0 := by
        rcases mul_eq_zero.1 (show α * (((n : K) + 7) * ((n : K) + 8)) = 0 by rw [p1]; ring) with h | h
        · exact h
        · exact absurd h (mul_ne_zero n7 n8)
      have hβ : β = 0 := by
        rcases mul_eq_zero.1 (show β * ((n : K) + 8) = 0 by rw [p2]; ring) with h | h
        · exact h
        · exact absurd h n8
      exact fin hα hβ rfl
    rcases hforms hI5 hG15 (mom_ne_zero n hq10 hq1) e1 e2 e3 with
      ⟨-, -, -, hα, -⟩ | ⟨-, -, -, -, hα⟩ | ⟨-, -, -, -, -, hγ⟩ | ⟨-, -, -, -, hγ⟩ |
      ⟨x, -, -, -, -, hα, hβ⟩
    · exact hγ0 (by subst hα; linear_combination -p1 / 6)
    · exact hγ0 (by subst hα; linear_combination -p1 / 6)
    · exact hγ0 hγ
    · exact hγ0 hγ
    · by_cases hγ : γ = 0
      · exact hγ0 hγ
      · rw [hα] at p1
        rw [hβ] at p2
        exact (star_H5_false n x γ hγ p1 p2).elim
  · obtain ⟨h1, h2, h3⟩ := hT5a h4
    obtain ⟨hα, hβ, hγ⟩ := star_H123 n α β γ h1 h2 h3
    exact fin hα hβ hγ

end RK.ThmA.D1
