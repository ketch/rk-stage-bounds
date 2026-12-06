module

public import RKBound.P2.ThmA.Step2e

public section

/-!
# Thm A (part d), Step 3: reduction to eq:system

Blueprint §3, file `Step3.lean` (A3a–A3e), with interface fix 19 (E5): the rows are R1, R2, R3 only
(T4(d′): G3 = 0 ⇒ G2 = 0), so (R4), node A0h and lem:66(b) are not used.
y = c_6 = c_7 (`nodes a 5 = nodes a 6`), ψ = (t − y) q, g = (t − y) h, G_j = `Lmom (n+j) g`,
c8 = `nodes a 7`.

Helper lemmas added by proof agents must carry the prefix `d3_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D3

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **A3a** (left part): (C − yI)u has weight (t − y) q ω_n, order 5, and lives on stages 1..5. -/
theorem step3_left {n : ℕ} {a : Tab K} {u : Vec K} {q : K[X]} {y : K}
    (hG : IsG (momR n q) 6 11 a u) (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0)
    (hy5 : nodes a 5 = y) (hy6 : nodes a 6 = y) :
    IsG (momR n ((X - C y) * q)) 5 11 a (fun i => (nodes a i - y) * u i) ∧
      ∀ i, 5 ≤ i → i ≤ 10 → (nodes a i - y) * u i = 0 := by
  refine ⟨?_, fun i h5 h10 => ?_⟩
  · have e : (fun k => momR n q (k + 1) - y * momR n q k) = momR n ((X - C y) * q) :=
      funext (momR_shift n q y)
    have := hG.shiftC y
    rw [e] at this
    exact this
  · obtain rfl | rfl | hi : i = 5 ∨ i = 6 ∨ 7 ≤ i := by omega
    · rw [hy5, sub_self, zero_mul]
    · rw [hy6, sub_self, zero_mul]
    · rw [hu i hi h10, mul_zero]

omit [CharZero K] in
/-- **A3b** (right part): (C − yI)v is a right combination of length ≤ 3 with polynomial
(t − y) h, vanishing on stages 1..7. -/
theorem step3_right {a : Tab K} {v : Vec K} {hh : K[X]} {y : K} (hR : IsRight a 2 v hh)
    (hv : ∀ i ≤ 4, v i = 0) (hy5 : nodes a 5 = y) (hy6 : nodes a 6 = y) :
    IsRight a 3 (fun i => (nodes a i - y) * v i) ((X - C y) * hh) ∧
      ∀ i < 7, (nodes a i - y) * v i = 0 := by
  refine ⟨hR.shift y, fun i hi => ?_⟩
  obtain hi4 | rfl | rfl : i ≤ 4 ∨ i = 5 ∨ i = 6 := by omega
  · rw [hv i hi4, mul_zero]
  · rw [hy5, sub_self, zero_mul]
  · rw [hy6, sub_self, zero_mul]

/-- **A3c** (the rows, E5 form): lem:T4 on g gives (R1), (R2) or (R3). -/
theorem step3_rows {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {v' : Vec K} {g : K[X]} (hR : IsRight a 3 v' g) (hv : ∀ i < 7, v' i = 0) :
    RowCond n g (nodes a 7) .R1 ∨ RowCond n g (nodes a 7) .R2 ∨ RowCond n g (nodes a 7) .R3 := by
  obtain ⟨hb4, hc4, hd4⟩ := T4_poly h (D0.b10_ne_zero h) hc hR hv (by norm_num : 7 + 4 = 11)
    (by norm_num : 3 + 5 ≤ 8)
  by_cases h3 : Lmom (n + 3) g = 0
  · exact Or.inr (Or.inr ⟨hd4 h3, h3⟩)
  · by_cases h2 : Lmom (n + 2) g = 0
    · exact Or.inr (Or.inl ⟨h3, hc4 h3 h2, h2⟩)
    · exact Or.inl ⟨h2, h3, (hb4 h2 h3).2⟩

/-- G_N of a monomial: `L_N((t − y) γ t^d) = γ m_d ((d+1)/(N+d+2) − y)`, in the cleared form. -/
theorem d3_G_mono (N d : ℕ) (y γ : K) :
    LmomA N ((X - C y) * (C γ * X ^ d)) * ((N : K) + d + 2) =
      γ * catMom N d * (((d : K) + 1) - y * ((N : K) + d + 2)) := by
  have e : (X - C y) * (C γ * X ^ d) = C γ * X ^ (d + 1) - C (γ * y) * X ^ d := by
    rw [C_mul]; ring
  have hN : ((N : K) + d + 2) ≠ 0 := by exact_mod_cast (by omega : N + d + 2 ≠ 0)
  rw [e, map_sub, LmomA_C_mul_X_pow, LmomA_C_mul_X_pow, RK.catMom_succ']
  field_simp

/-- If G_N of a monomial vanishes, y (N+d+2) = d+1. -/
theorem d3_y_of_G {N d : ℕ} {y γ : K} (hγ : γ ≠ 0) (h : LmomA N ((X - C y) * (C γ * X ^ d)) = 0) :
    y * ((N : K) + d + 2) = (d : K) + 1 := by
  have e := d3_G_mono N d y γ
  rw [h, zero_mul] at e
  have hc : γ * catMom N d ≠ 0 := mul_ne_zero hγ (catMom_ne_zero N d)
  have := (mul_eq_zero.1 e.symm).resolve_left hc
  linear_combination -this

omit [CharZero K] in
/-- `L_N(t^j (C k ψ)) = k m_j(ψ)`. -/
theorem d3_mom (N j : ℕ) (k : K) (ψ : K[X]) :
    LmomA N (X ^ j * (C k * ψ)) = k * momR N ψ j := by
  rw [show X ^ j * (C k * ψ) = C k * (ψ * X ^ j) by ring, LmomA_C_mul]
  rfl

omit [CharZero K] in
theorem d3_mom1 (N : ℕ) (k : K) (ψ : K[X]) : LmomA N (X * (C k * ψ)) = k * momR N ψ 1 := by
  rw [← d3_mom, pow_one]

/-- **A3d**: a monomial h = γ t^d (d = 1, 2, 3) satisfies no row (R1: cor:hankel(a) with k = 3;
R2, R3: two different values of y). -/
theorem not_monomial (n : ℕ) {y c8 γ : K} {d : ℕ} (hγ : γ ≠ 0) (_hd1 : 1 ≤ d) (_hd3 : d ≤ 3)
    (row : RowA) : ¬ RowCond n ((X - C y) * (C γ * X ^ d)) c8 row := by
  have hd0 : ((d : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
  cases row with
  | R1 =>
    rintro ⟨-, -, h4⟩
    have hf : ((X - C c8) * (X - C y) : K[X]) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    apply hf
    refine hankel_a_Lmom n d 3 ?_ fun i hi => ?_
    · refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_sub_C, natDegree_X_sub_C]; norm_num
    · have := h4 i hi
      rw [show (X ^ i * (X - C c8) * ((X - C y) * (C γ * X ^ d)) : K[X]) =
          C γ * (X ^ d * X ^ i * ((X - C c8) * (X - C y))) by ring, LmomA_C_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hγ
  | R2 =>
    rintro ⟨-, h1, h2⟩
    have e1 := d3_y_of_G hγ h1
    have e2 := d3_y_of_G hγ h2
    push_cast at e1 e2
    have hy : y = 0 := by linear_combination e2 - e1
    rw [hy] at e1
    exact hd0 (by linear_combination -e1)
  | R3 =>
    rintro ⟨h2, h3⟩
    have e2 := d3_y_of_G hγ h2
    have e3 := d3_y_of_G hγ h3
    push_cast at e2 e3
    have hy : y = 0 := by linear_combination e3 - e2
    rw [hy] at e2
    exact hd0 (by linear_combination -e2)

/-- **A3e** (the three families): lem:hforms for (C − yI)u (prop:supp, r = 5) gives h in one
of the families geo, m4, m1 (monomials excluded by `hmono`), with ψ normalized. -/
theorem families {n : ℕ} {a : Tab K} {u : Vec K} {ψ : K[X]} {v : Vec K} {hh : K[X]}
    (hI5 : Irred a 5) (hG : IsG (momR n ψ) 5 5 a u) (hψ0 : ψ ≠ 0) (hψ : ψ.natDegree ≤ 3)
    (hR : IsRight a 2 v hh) (hne : hh ≠ 0)
    (e1 : Lmom n (ψ * hh) = 0) (e2 : Lmom n (ψ * (X * hh)) = 0) (e3 : Lmom n (ψ * polyJ hh) = 0)
    (hmono : ∀ (γ : K) (d : ℕ), γ ≠ 0 → 1 ≤ d → d ≤ 3 → hh ≠ C γ * X ^ d) :
    ∃ (fam : FamA) (x κ κ' : K), x ≠ 0 ∧ κ ≠ 0 ∧ κ' ≠ 0 ∧ hh = C κ * hFam x fam ∧
      MomNorm n (C κ' * ψ) x fam := by
  obtain ⟨α, β, γ, rfl⟩ : ∃ α β γ : K, hh = D0.cub3 α β γ := ⟨_, _, _, D0.cubic_decomp hR⟩
  obtain ⟨l1, l2, l3⟩ := D0.lin_eqs n ψ α β γ
  rw [l1] at e1
  rw [l2] at e2
  rw [l3] at e3
  have hm := D1.mom_ne_zero n hψ0 hψ
  have hz : D0.cub3 (0 : K) 0 0 = 0 := by simp [D0.cub3]
  rcases RK.hforms hI5 hG hm e1 e2 e3 with ⟨-, -, -, hα, hβ⟩ | ⟨h2, h3, h4, h1, hα⟩ |
      ⟨-, -, -, -, hα, hγ⟩ | ⟨h1, h2, h3, h4, hγ⟩ | ⟨x, -, hx, h1, hgeo, hα, hβ⟩
  · -- H1: γ t³
    subst hα hβ
    have hγ : γ ≠ 0 := by rintro rfl; exact hne hz
    exact absurd (by simp [D0.cub3]) (hmono γ 3 hγ (by norm_num) le_rfl)
  · -- H2: β t² + γ t³, family m1
    subst hα
    by_cases hγ : γ = 0
    · subst hγ
      have hβ : β ≠ 0 := by rintro rfl; exact hne hz
      exact absurd (by simp [D0.cub3]) (hmono β 2 hβ (by norm_num) (by norm_num))
    by_cases hβ : β = 0
    · subst hβ
      exact absurd (by simp [D0.cub3]) (hmono γ 3 hγ (by norm_num) le_rfl)
    obtain ⟨x, hxd⟩ : ∃ x : K, x = -β / γ := ⟨_, rfl⟩
    have hx : x ≠ 0 := by rw [hxd]; exact div_ne_zero (neg_ne_zero.2 hβ) hγ
    have hb : β = -(γ * x) := by rw [hxd]; field_simp
    refine ⟨.m1, x, γ, 1 / momR n ψ 1, hx, hγ, one_div_ne_zero h1, ?_, ?_⟩
    · subst hb
      simp only [D0.cub3, hFam, map_neg, map_mul, map_zero]
      ring
    · simp only [MomNorm, d3_mom, d3_mom1, h2, h3, h4, mul_zero]
      exact ⟨by field_simp, trivial, trivial, trivial⟩
  · -- H3: β t²
    subst hα hγ
    have hβ : β ≠ 0 := by rintro rfl; exact hne hz
    exact absurd (by simp [D0.cub3]) (hmono β 2 hβ (by norm_num) (by norm_num))
  · -- H4: α t + β t², family m4
    subst hγ
    by_cases hβ : β = 0
    · subst hβ
      have hα : α ≠ 0 := by rintro rfl; exact hne hz
      exact absurd (by simp [D0.cub3]) (hmono α 1 hα le_rfl (by norm_num))
    by_cases hα : α = 0
    · subst hα
      exact absurd (by simp [D0.cub3]) (hmono β 2 hβ (by norm_num) (by norm_num))
    obtain ⟨x, hxd⟩ : ∃ x : K, x = -α / β := ⟨_, rfl⟩
    have hx : x ≠ 0 := by rw [hxd]; exact div_ne_zero (neg_ne_zero.2 hα) hβ
    have ha : α = -(β * x) := by rw [hxd]; field_simp
    refine ⟨.m4, x, β, 1 / momR n ψ 4, hx, hβ, one_div_ne_zero h4, ?_, ?_⟩
    · subst ha
      simp only [D0.cub3, hFam, map_neg, map_mul, map_zero]
      ring
    · simp only [MomNorm, d3_mom, d3_mom1, h1, h2, h3, mul_zero]
      exact ⟨trivial, trivial, trivial, by field_simp⟩
  · -- H5: γ t (t − x)(t − x/2), family geo
    subst hα hβ
    have hγ : γ ≠ 0 := by
      rintro rfl
      apply hne
      simp [D0.cub3]
    obtain ⟨κ, rfl⟩ : ∃ κ : K, γ = 2 * κ := ⟨γ / 2, by ring⟩
    have hκ : κ ≠ 0 := by rintro rfl; exact hγ (mul_zero 2)
    refine ⟨.geo, x, κ, 1 / momR n ψ 1, hx, hκ, one_div_ne_zero h1, ?_, ?_⟩
    · rw [show 2 * κ * x ^ 2 / 2 = κ * x ^ 2 by ring, show -3 * (2 * κ) * x / 2 = -(3 * κ * x) by ring]
      simp only [D0.cub3, hFam, map_neg, map_mul, map_pow, map_ofNat]
      ring
    · intro j hj1 hj4
      rw [d3_mom, hgeo j hj1 hj4]
      field_simp

end RK.ThmA.D3
