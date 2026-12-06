module

public import RKBound.P2.ThmA.Step2
public import RKBound.P2.Blocks.Tail4

/-!
# Thm A (part d), Step 2(e): a_76 ≠ 0, hence c_6 = c_7

Blueprint §3, file `Middle.lean` (A2e1, A2e2, A2e5, A2e, A2f) and `Cert2e.lean` (A2e3, A2e4).
The positivity argument of proof.tex (real embedding of ℚ(x)) is replaced by `catMom_ne_zero`
for the monomials and by Bézout certificates with P_{n+1} for the cubic (blueprint §5 item 10).

`Pnu ν x` is part a's P_ν(x) = (ν+5)(ν+6)(ν+7)x³ − 12(ν+5)(ν+6)x² + 36(ν+5)x − 24.
Helper lemmas added by proof agents must carry the prefix `d2e_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D2e

variable {K : Type*} [Field K] [CharZero K]

/-- The cubic of the geometric case, ρ = t (t − x)(t − x/2). -/
def rhoCub (x : K) : K[X] := X * (X - C x) * (X - C (x / 2))

/-! ### Helpers (prefix `d2e_`) -/

/-- `catMom N (k+1) = catMom N k (k+1)/(N+k+2)` in the instances used below. -/
theorem d2e_cm3 (N : ℕ) : (catMom N 3 : K) = catMom N 2 * 3 / ((N : K) + 4) := by
  have e := catMom_succ' (K := K) N 2
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at e
  rw [e, show (N : K) + 2 + 2 = N + 4 by ring]; ring

theorem d2e_cm4 (N : ℕ) : (catMom N 4 : K) = catMom N 3 * 4 / ((N : K) + 5) := by
  have e := catMom_succ' (K := K) N 3
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at e
  rw [e, show (N : K) + 3 + 2 = N + 5 by ring]; ring

theorem d2e_cm5 (N : ℕ) : (catMom N 5 : K) = catMom N 4 * 5 / ((N : K) + 6) := by
  have e := catMom_succ' (K := K) N 4
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at e
  rw [e, show (N : K) + 4 + 2 = N + 6 by ring]; ring

theorem d2e_cm6 (N : ℕ) : (catMom N 6 : K) = catMom N 5 * 6 / ((N : K) + 7) := by
  have e := catMom_succ' (K := K) N 5
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at e
  rw [e, show (N : K) + 5 + 2 = N + 7 by ring]; ring

theorem d2e_cast_ne (N k : ℕ) (hk : 0 < k) : (N : K) + k ≠ 0 := by
  exact_mod_cast (show N + k ≠ 0 by omega)

/-- `J ρ = t⁴/4 − x t³/2 + x² t²/4`. -/
theorem d2e_J_rho (x : K) :
    polyJ (rhoCub x) = C (1 / 4) * X ^ 4 - C (x / 2) * X ^ 3 + C (x ^ 2 / 4) * X ^ 2 := by
  have e0 : rhoCub x = C 1 * X ^ 3 - C (x + x / 2) * X ^ 2 + C (x * (x / 2)) * X ^ 1 := by
    simp only [rhoCub, map_add, map_mul, map_one]; ring
  rw [e0, map_add, map_sub, D0.d0_polyJ_C_mul_X_pow, D0.d0_polyJ_C_mul_X_pow,
    D0.d0_polyJ_C_mul_X_pow]
  have h1 : (1 : K) / (((3 : ℕ) : K) + 1) = 1 / 4 := by norm_num
  have h2 : (x + x / 2) / (((2 : ℕ) : K) + 1) = x / 2 := by push_cast; ring
  have h3 : x * (x / 2) / (((1 : ℕ) : K) + 1) = x ^ 2 / 4 := by push_cast; ring
  rw [h1, h2, h3]

theorem d2e_LJ (N j : ℕ) (x : K) :
    Lmom N (X ^ j * polyJ (rhoCub x)) =
      catMom N (j + 4) / 4 - x / 2 * catMom N (j + 3) + x ^ 2 / 4 * catMom N (j + 2) := by
  rw [d2e_J_rho, mul_add, mul_sub, map_add, map_sub,
    show (X : K[X]) ^ j * (C (1 / 4) * X ^ 4) = C (1 / 4) * X ^ (j + 4) by ring,
    show (X : K[X]) ^ j * (C (x / 2) * X ^ 3) = C (x / 2) * X ^ (j + 3) by ring,
    show (X : K[X]) ^ j * (C (x ^ 2 / 4) * X ^ 2) = C (x ^ 2 / 4) * X ^ (j + 2) by ring,
    Lmom_C_mul, Lmom_C_mul, Lmom_C_mul, Lmom_X_pow, Lmom_X_pow, Lmom_X_pow]
  ring

/-- Clearing denominators in `L_N(Jρ)`. -/
theorem d2e_LJ0_key (N : ℕ) (x : K) :
    Lmom N (polyJ (rhoCub x)) * (4 * ((N : K) + 4) * ((N : K) + 5)) =
      catMom N 2 * (x ^ 2 * ((N : K) + 4) * ((N : K) + 5) - 6 * x * ((N : K) + 5) + 12) := by
  have e := d2e_LJ N 0 x
  rw [pow_zero, one_mul] at e
  simp only [Nat.reduceAdd] at e
  rw [e, d2e_cm4, d2e_cm3]
  have h4 := d2e_cast_ne (K := K) N 4 (by norm_num)
  have h5 := d2e_cast_ne (K := K) N 5 (by norm_num)
  push_cast at h4 h5
  field_simp
  ring

theorem d2e_LJ0_num {N : ℕ} {x : K} (hL : Lmom N (polyJ (rhoCub x)) = 0) :
    x ^ 2 * ((N : K) + 4) * ((N : K) + 5) - 6 * x * ((N : K) + 5) + 12 = 0 := by
  have k := d2e_LJ0_key N x
  rw [hL, zero_mul] at k
  exact (mul_eq_zero.1 k.symm).resolve_left (catMom_ne_zero N 2)

omit [CharZero K] in
/-- `P_{n+1}(x)` expanded. -/
theorem d2e_P {n : ℕ} {x : K} (hx : Pnu (n + 1) x = 0) :
    ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * x ^ 3 - 12 * ((n : K) + 6) * ((n : K) + 7) * x ^ 2
      + 36 * ((n : K) + 6) * x - 24 = 0 := by
  unfold Pnu at hx; push_cast at hx; linear_combination hx

/-- Clearing denominators in the Gram determinant of `Jρ`. -/
theorem d2e_Gamma_key (n : ℕ) (x : K) :
    (Lmom n (polyJ (rhoCub x)) * Lmom n (X ^ 2 * polyJ (rhoCub x)) -
      Lmom n (X * polyJ (rhoCub x)) ^ 2) *
      (16 * ((n : K) + 4) ^ 2 * ((n : K) + 5) ^ 2 * ((n : K) + 6) ^ 2 * ((n : K) + 7)) =
    catMom n 2 ^ 2 * (3 * ((n : K) + 1) *
      ((n : K) ^ 4 * x ^ 4 + 24 * (n : K) ^ 3 * x ^ 4 - 16 * (n : K) ^ 3 * x ^ 3
        + 215 * (n : K) ^ 2 * x ^ 4 - 288 * (n : K) ^ 2 * x ^ 3 + 96 * (n : K) ^ 2 * x ^ 2
        + 852 * (n : K) * x ^ 4 - 1712 * (n : K) * x ^ 3 + 1128 * (n : K) * x ^ 2 - 240 * (n : K) * x
        + 1260 * x ^ 4 - 3360 * x ^ 3 + 3312 * x ^ 2 - 1440 * x + 240)) := by
  have e0 := d2e_LJ n 0 x
  have e1 := d2e_LJ n 1 x
  have e2 := d2e_LJ n 2 x
  rw [pow_zero, one_mul] at e0
  rw [pow_one] at e1
  simp only [Nat.reduceAdd] at e0 e1 e2
  rw [e0, e1, e2, d2e_cm6, d2e_cm5, d2e_cm4, d2e_cm3]
  have h4 := d2e_cast_ne (K := K) n 4 (by norm_num)
  have h5 := d2e_cast_ne (K := K) n 5 (by norm_num)
  have h6 := d2e_cast_ne (K := K) n 6 (by norm_num)
  have h7 := d2e_cast_ne (K := K) n 7 (by norm_num)
  push_cast at h4 h5 h6 h7
  field_simp
  ring

/-- The Gram determinant of `J t^d` against `ω_n` is nonzero (it equals
`r² c_m² (m+1)(n+1)/((n+m+2)²(n+m+3))`, m = d+1, r = 1/(d+1)). -/
theorem d2e_gram_mono (n d : ℕ) :
    Lmom n (polyJ (X ^ d : K[X])) * Lmom n (X ^ 2 * polyJ (X ^ d : K[X])) -
      Lmom n (X * polyJ (X ^ d : K[X])) ^ 2 ≠ 0 := by
  rw [polyJ_X_pow,
    show (X : K[X]) ^ 2 * (C (((d : K) + 1)⁻¹) * X ^ (d + 1)) = C (((d : K) + 1)⁻¹) * X ^ (d + 1 + 2)
      by ring,
    show (X : K[X]) * (C (((d : K) + 1)⁻¹) * X ^ (d + 1)) = C (((d : K) + 1)⁻¹) * X ^ (d + 1 + 1)
      by ring,
    Lmom_C_mul, Lmom_C_mul, Lmom_C_mul, Lmom_X_pow, Lmom_X_pow, Lmom_X_pow]
  have e1 : (catMom n (d + 1 + 1) : K) =
      catMom n (d + 1) * (((d + 1 : ℕ) : K) + 1) / ((n : K) + ((d + 1 : ℕ) : K) + 2) :=
    catMom_succ' n (d + 1)
  have e2 : (catMom n (d + 1 + 2) : K) =
      catMom n (d + 1 + 1) * (((d + 1 + 1 : ℕ) : K) + 1) / ((n : K) + ((d + 1 + 1 : ℕ) : K) + 2) :=
    catMom_succ' n (d + 1 + 1)
  rw [e2, e1]
  have hd : (d : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero d
  have hc := catMom_ne_zero (K := K) n (d + 1)
  have h2 : (n : K) + ((d + 1 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (show n + (d + 1) + 2 ≠ 0 by omega)
  have h3 : (n : K) + ((d + 1 + 1 : ℕ) : K) + 2 ≠ 0 := by
    exact_mod_cast (show n + (d + 1 + 1) + 2 ≠ 0 by omega)
  have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hd2 : ((d + 1 : ℕ) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (d + 1)
  intro h0
  have key : ((d : K) + 1)⁻¹ ^ 2 * catMom n (d + 1) ^ 2 * (((d + 1 : ℕ) : K) + 1) * ((n : K) + 1) = 0 := by
    linear_combination (norm := skip)
      (((n : K) + ((d + 1 : ℕ) : K) + 2) ^ 2 * ((n : K) + ((d + 1 + 1 : ℕ) : K) + 2)) * h0
    field_simp
    push_cast
    ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd)) (pow_ne_zero _ hc)) hd2) hn
    key

omit [CharZero K] in
/-- From `∫ (t − c) g ω_n = ∫ t (t − c) g ω_n = 0`: the Gram determinant of `g` vanishes. -/
theorem d2e_gram_zero (n : ℕ) (c : K) (g : K[X]) (o0 : Lmom n ((X - C c) * g) = 0)
    (o1 : Lmom n (X * (X - C c) * g) = 0) :
    Lmom n g * Lmom n (X ^ 2 * g) - Lmom n (X * g) ^ 2 = 0 := by
  rw [show (X - C c) * g = X * g - C c * g by ring, map_sub, Lmom_C_mul] at o0
  rw [show X * (X - C c) * g = X ^ 2 * g - C c * (X * g) by ring, map_sub, Lmom_C_mul] at o1
  linear_combination Lmom n g * o1 - Lmom n (X * g) * o0

omit [CharZero K] in
theorem d2e_Lmom_J_C_mul (N : ℕ) (γ : K) (f : K[X]) :
    Lmom N (polyJ (C γ * f)) = γ * Lmom N (polyJ f) := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, Lmom_C_mul]

omit [CharZero K] in
/-- Core of A2e: a nonzero multiple of ρ with H'_2, H'_3 ≠ 0 and nonzero Gram determinant cannot
satisfy the conclusion of T4(b). -/
theorem d2e_core (n : ℕ) {γ c : K} (hγ : γ ≠ 0) {ρ : K[X]}
    (hT : Lmom (n + 2) (polyJ (C γ * ρ)) ≠ 0 → Lmom (n + 3) (polyJ (C γ * ρ)) ≠ 0 →
      ∀ i < 3, Lmom n (X ^ i * (X - C c) * polyJ (C γ * ρ)) = 0)
    (h2 : Lmom (n + 2) (polyJ ρ) ≠ 0) (h3 : Lmom (n + 3) (polyJ ρ) ≠ 0)
    (hΓ : Lmom n (polyJ ρ) * Lmom n (X ^ 2 * polyJ ρ) - Lmom n (X * polyJ ρ) ^ 2 ≠ 0) : False := by
  rw [d2e_Lmom_J_C_mul] at hT
  rw [d2e_Lmom_J_C_mul] at hT
  have ho := hT (mul_ne_zero hγ h2) (mul_ne_zero hγ h3)
  have hJ : polyJ (C γ * ρ) = C γ * polyJ ρ := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  have o : ∀ i < 3, Lmom n (X ^ i * (X - C c) * polyJ ρ) = 0 := by
    intro i hi
    have e := ho i hi
    rw [hJ, show (X : K[X]) ^ i * (X - C c) * (C γ * polyJ ρ) =
      C γ * (X ^ i * (X - C c) * polyJ ρ) by ring, Lmom_C_mul] at e
    exact (mul_eq_zero.1 e).resolve_left hγ
  have o0 := o 0 (by norm_num)
  have o1 := o 1 (by norm_num)
  rw [pow_zero, one_mul] at o0
  rw [pow_one] at o1
  exact hΓ (d2e_gram_zero n c _ o0 o1)

/-- **A2e1**: if a_76 = 0, peeling u gives a left vector of order 5 on stages 1..5 with weight
q' ω_{n+1}, q' = `peelPoly n q` (J^*). -/
theorem peel_u {n : ℕ} {a : Tab K} {u : Vec K} {q : K[X]} (hq0 : q ≠ 0) (hq : q.natDegree ≤ 2)
    (hG : IsG (momR n q) 6 11 a u) (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (ha : a 6 5 = 0) :
    IsG (momR (n + 1) (peelPoly n q)) 5 11 a (peelB a 11 u) ∧
      (∀ i, 5 ≤ i → i ≤ 10 → peelB a 11 u i = 0) ∧ peelPoly n q ≠ 0 ∧
      (peelPoly n q).natDegree ≤ 2 := by
  refine ⟨?_, ?_, peelPoly_ne_zero n hq0, (peelPoly_natDegree_le n q).trans hq⟩
  · have e := hG.peelLeft
    rw [adjA_momR] at e
    exact e
  · intro i h5 h10
    unfold peelB
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases Nat.lt_or_ge j 7 with hj7 | hj7
    · obtain ⟨rfl, rfl⟩ : i = 5 ∧ j = 6 := by omega
      rw [ha, mul_zero]
    · rw [hu j hj7 (by omega), zero_mul]

/-- **A2e2**: if a_76 = 0, h is γt³, γt² or γ t(t − x)(t − x/2) with P_{n+1}(x) = 0
(T-wts(d) with ν = n+1 and lem:hforms on the block A_{1:5}). -/
theorem three_h {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) {u : Vec K} {q : K[X]}
    (hq0 : q ≠ 0) (hq : q.natDegree ≤ 2) (hG : IsG (momR n q) 6 11 a u)
    (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (ha : a 6 5 = 0) {v : Vec K} {hh : K[X]}
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) (hne : hh ≠ 0) :
    ∃ γ : K, γ ≠ 0 ∧ (hh = C γ * X ^ 3 ∨ hh = C γ * X ^ 2 ∨
      ∃ x : K, Pnu (n + 1) x = 0 ∧ hh = C γ * rhoCub x) := by
  obtain ⟨hG', hu', hq'0, hq'd⟩ := peel_u hq0 hq hG hu ha
  set q' := peelPoly n q
  have hI5 : Irred a 5 := (D0.irred_11 h).mono (by norm_num)
  have hG5 : IsG (momR (n + 1) q') 5 5 a (peelB a 11 u) :=
    hG'.trunc (by norm_num) fun i h1 h2 => hu' i h1 (by omega)
  obtain ⟨e1, e2, e3⟩ := D0.orth3 hG' hu' hR hv
  have hdec := D0.cubic_decomp hR
  set α := hh.coeff 1
  set β := hh.coeff 2
  set γ := hh.coeff 3
  obtain ⟨l1, l2, l3⟩ := D0.lin_eqs (n + 1) q' α β γ
  rw [hdec, l1] at e1
  rw [hdec, l2] at e2
  rw [hdec, l3] at e3
  have hm := D1.mom_ne_zero (n + 1) hq'0 (by omega)
  have W := weights_d hI5 hq'd hq'0 hG5
  have Hf := hforms hI5 hG5 hm e1 e2 e3
  have hγ0 : γ ≠ 0 → ∀ f : K[X], hh = C γ * f → ∃ γ' : K, γ' ≠ 0 ∧ hh = C γ' * f :=
    fun hγ f hf => ⟨γ, hγ, hf⟩
  rcases W with ⟨m3, m4, m2⟩ | ⟨m2, m3, m1, m4⟩ | ⟨x0, hx0, hx0ne, m1, hgeo, hP⟩
  · rcases Hf with ⟨-, -, -, hα, hβ⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨x, -, hx, hm1, hg, -⟩
    · have hf : hh = C γ * X ^ 3 := by rw [hdec, hα, hβ]; simp [D0.cub3]
      refine ⟨γ, fun h0 => hne ?_, Or.inl hf⟩
      rw [hf, h0, map_zero, zero_mul]
    · exact absurd h2 m2
    · exact absurd h2 m2
    · exact absurd h2 m2
    · have := hg 3 (by norm_num) (by norm_num)
      rw [m3] at this
      exact absurd this.symm (mul_ne_zero hm1 (pow_ne_zero _ hx))
  · rcases Hf with ⟨-, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, -, -, hα, hγ⟩ | ⟨h1, -⟩ | ⟨x, -, hx, hm1, hg, -⟩
    · exact absurd h4 m4
    · exact absurd h4 m4
    · have hf : hh = C β * X ^ 2 := by rw [hdec, hα, hγ]; simp [D0.cub3]
      refine ⟨β, fun h0 => hne ?_, Or.inr (Or.inl hf)⟩
      rw [hf, h0, map_zero, zero_mul]
    · exact absurd h1 m1
    · have := hg 2 (by norm_num) (by norm_num)
      rw [m2] at this
      exact absurd this.symm (mul_ne_zero hm1 (by simpa using hx))
  · rcases Hf with ⟨h3, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h1, -⟩ | ⟨x, hx, -, -, -, hα, hβ⟩
    · have := hgeo 3 (by norm_num) (by norm_num)
      rw [h3] at this
      exact absurd this.symm (mul_ne_zero m1 (pow_ne_zero _ hx0ne))
    · have := hgeo 2 (by norm_num) (by norm_num)
      rw [h2] at this
      exact absurd this.symm (mul_ne_zero m1 (by simpa using hx0ne))
    · have := hgeo 2 (by norm_num) (by norm_num)
      rw [h2] at this
      exact absurd this.symm (mul_ne_zero m1 (by simpa using hx0ne))
    · exact absurd h1 m1
    · rw [← hx0] at hx
      subst hx
      have hf : hh = C γ * rhoCub x := by
        rw [hdec, hα, hβ]
        simp only [D0.cub3, rhoCub]
        rw [show γ * x ^ 2 / 2 = γ * (x * (x / 2)) by ring,
          show -3 * γ * x / 2 = -(γ * (x + x / 2)) by ring]
        simp only [map_mul, map_neg, map_add]
        ring
      refine ⟨γ, fun h0 => hne ?_, Or.inr (Or.inr ⟨x, hP, hf⟩)⟩
      rw [hf, h0, map_zero, zero_mul]

/-- **A2e3, monomials**: L_N(J t^d) ≠ 0. -/
theorem Jmono_ne (N d : ℕ) : Lmom N (polyJ (X ^ d : K[X])) ≠ 0 := by
  rw [polyJ_X_pow, Lmom_C_mul, Lmom_X_pow]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero d)) (catMom_ne_zero _ _)

/-- **A2e3, cubic, H'_2** (Bézout certificate with P_{n+1},
Res = 576(n+3)²(n+4)(n+6)(n+7)²). -/
theorem Jcub_ne2 (n : ℕ) {x : K} (hx : Pnu (n + 1) x = 0) : Lmom (n + 2) (polyJ (rhoCub x)) ≠ 0 := by
  intro hL
  have hN := d2e_LJ0_num hL
  have hP := d2e_P hx
  push_cast at hN
  have hR : ((576 * (n + 3) ^ 2 * (n + 4) * (n + 6) * (n + 7) ^ 2 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (by positivity)
  push_cast at hR
  apply hR
  linear_combination
    (12 * ((n : K) + 3) * ((n : K) + 6) * ((n : K) + 7) ^ 3 *
      ((n : K) ^ 2 * x + 14 * (n : K) * x - 2 * (n : K) + 48 * x - 24)) * hP +
    (-12 * ((n : K) + 3) * ((n : K) + 6) ^ 2 * ((n : K) + 7) ^ 2 *
      ((n : K) ^ 3 * x ^ 2 + 23 * (n : K) ^ 2 * x ^ 2 - 8 * (n : K) ^ 2 * x + 176 * (n : K) * x ^ 2
        - 120 * (n : K) * x + 448 * x ^ 2 - 448 * x + 48)) * hN

/-- **A2e3, cubic, H'_3** (Res = 576(n+4)²(n+5)²(n+7)(n+8)). -/
theorem Jcub_ne3 (n : ℕ) {x : K} (hx : Pnu (n + 1) x = 0) : Lmom (n + 3) (polyJ (rhoCub x)) ≠ 0 := by
  intro hL
  have hN := d2e_LJ0_num hL
  have hP := d2e_P hx
  push_cast at hN
  have hR : ((576 * (n + 4) ^ 2 * (n + 5) ^ 2 * (n + 7) * (n + 8) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (by positivity)
  push_cast at hR
  apply hR
  linear_combination
    (12 * ((n : K) + 4) * ((n : K) + 7) * ((n : K) + 8) ^ 2 *
      ((n : K) ^ 3 * x + 21 * (n : K) ^ 2 * x - 2 * (n : K) ^ 2 + 146 * (n : K) * x - 30 * (n : K)
        + 336 * x - 106)) * hP +
    (-12 * ((n : K) + 4) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) *
      ((n : K) ^ 4 * x ^ 2 + 29 * (n : K) ^ 3 * x ^ 2 - 8 * (n : K) ^ 3 * x + 314 * (n : K) ^ 2 * x ^ 2
        - 166 * (n : K) ^ 2 * x + 1504 * (n : K) * x ^ 2 - 1138 * (n : K) * x + 36 * (n : K)
        + 2688 * x ^ 2 - 2576 * x + 216)) * hN

/-- **A2e4**: the Gram determinant Γ = I_0 I_2 − I_1² of Jρ against ω_n is nonzero
(Res = 26873856(n+2)²(n+3)⁴(n+6)⁴(n+7)²). -/
theorem Gamma_ne (n : ℕ) {x : K} (hx : Pnu (n + 1) x = 0) :
    Lmom n (polyJ (rhoCub x)) * Lmom n (X ^ 2 * polyJ (rhoCub x)) -
      Lmom n (X * polyJ (rhoCub x)) ^ 2 ≠ 0 := by
  intro hΓ
  have k := d2e_Gamma_key n x
  rw [hΓ, zero_mul] at k
  have hN0 := (mul_eq_zero.1 k.symm).resolve_left (pow_ne_zero _ (catMom_ne_zero n 2))
  have hN : 3 * ((n : K) + 1) *
      ((n : K) ^ 4 * x ^ 4 + 24 * (n : K) ^ 3 * x ^ 4 - 16 * (n : K) ^ 3 * x ^ 3
        + 215 * (n : K) ^ 2 * x ^ 4 - 288 * (n : K) ^ 2 * x ^ 3 + 96 * (n : K) ^ 2 * x ^ 2
        + 852 * (n : K) * x ^ 4 - 1712 * (n : K) * x ^ 3 + 1128 * (n : K) * x ^ 2 - 240 * (n : K) * x
        + 1260 * x ^ 4 - 3360 * x ^ 3 + 3312 * x ^ 2 - 1440 * x + 240) = 0 := hN0
  have hP := d2e_P hx
  have hR : ((26873856 * (n + 1) ^ 3 * (n + 2) ^ 2 * (n + 3) ^ 4 * (n + 6) ^ 4 * (n + 7) ^ 2 : ℕ) : K)
      ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  push_cast at hR
  apply hR
  linear_combination
    (46656 * ((n : K) + 1) ^ 3 * ((n : K) + 3) ^ 2 * ((n : K) + 6) ^ 4 * ((n : K) + 7) ^ 2 *
      ((n : K) ^ 7 * x ^ 3 + 41 * (n : K) ^ 6 * x ^ 3 - 12 * (n : K) ^ 6 * x ^ 2
        + 685 * (n : K) ^ 5 * x ^ 3 - 436 * (n : K) ^ 5 * x ^ 2 + 44 * (n : K) ^ 5 * x
        + 5987 * (n : K) ^ 4 * x ^ 3 - 6100 * (n : K) ^ 4 * x ^ 2 + 1424 * (n : K) ^ 4 * x
        - 24 * (n : K) ^ 4 + 28882 * (n : K) ^ 3 * x ^ 3 - 41532 * (n : K) ^ 3 * x ^ 2
        + 15948 * (n : K) ^ 3 * x - 1200 * (n : K) ^ 3 + 72524 * (n : K) ^ 2 * x ^ 3
        - 138944 * (n : K) ^ 2 * x ^ 2 + 76648 * (n : K) ^ 2 * x - 11448 * (n : K) ^ 2
        + 71304 * (n : K) * x ^ 3 - 186608 * (n : K) * x ^ 2 + 141424 * (n : K) * x
        - 32160 * (n : K) - 10080 * x ^ 3 - 13440 * x ^ 2 + 30624 * x - 10464)) * hP +
    (-15552 * ((n : K) + 1) ^ 2 * ((n : K) + 3) ^ 2 * ((n : K) + 6) ^ 4 * ((n : K) + 7) ^ 2 *
      ((n : K) ^ 6 * x ^ 2 + 38 * (n : K) ^ 5 * x ^ 2 - 8 * (n : K) ^ 5 * x
        + 565 * (n : K) ^ 4 * x ^ 2 - 248 * (n : K) ^ 4 * x + 4112 * (n : K) ^ 3 * x ^ 2
        - 2760 * (n : K) ^ 3 * x + 96 * (n : K) ^ 3 + 14596 * (n : K) ^ 2 * x ^ 2
        - 13384 * (n : K) ^ 2 * x + 1056 * (n : K) ^ 2 + 19664 * (n : K) * x ^ 2
        - 25264 * (n : K) * x + 3072 * (n : K) - 2688 * x ^ 2 - 6720 * x + 960)) * hN

omit [CharZero K] in
/-- **A2e5**: if a_76 = 0, Av vanishes on stages 1..7 (Lean 0..6). -/
theorem mulA_supp7 {a : Tab K} {v : Vec K} (hv : ∀ i ≤ 4, v i = 0) (ha : a 6 5 = 0) :
    ∀ i < 7, mulA a v i = 0 := by
  intro i hi
  unfold mulA
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rcases Nat.lt_or_ge j 5 with h5 | h5
  · rw [hv j (by omega), mul_zero]
  · obtain ⟨rfl, rfl⟩ : i = 6 ∧ j = 5 := by omega
    rw [ha, zero_mul]

/-- **A2e** (Step 2(e)): a_76 ≠ 0 (T4(b) on Av against the three forms of A2e2). -/
theorem a65_ne_zero {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {u : Vec K} {q : K[X]} (hq0 : q ≠ 0) (hq : q.natDegree ≤ 2) (hG : IsG (momR n q) 6 11 a u)
    (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) {v : Vec K} {hh : K[X]} (hR : IsRight a 2 v hh)
    (hv : ∀ i ≤ 4, v i = 0) (hne : hh ≠ 0) : a 6 5 ≠ 0 := by
  intro ha
  obtain ⟨γ, hγ, hform⟩ := three_h h hq0 hq hG hu ha hR hv hne
  have hT := T4_poly h (D0.b10_ne_zero h) hc hR.mulA (mulA_supp7 hv ha)
    (by norm_num : 7 + 4 = 11) (by norm_num : 2 + 1 + 5 ≤ 8)
  obtain ⟨hT4b, -, -⟩ := hT
  have hT' : ∀ ρ : K[X], hh = C γ * ρ →
      (Lmom (n + 2) (polyJ (C γ * ρ)) ≠ 0 → Lmom (n + 3) (polyJ (C γ * ρ)) ≠ 0 →
        ∀ i < 3, Lmom n (X ^ i * (X - C (nodes a 7)) * polyJ (C γ * ρ)) = 0) := by
    intro ρ hρ h2 h3
    subst hρ
    exact (hT4b h2 h3).2
  rcases hform with hf | hf | ⟨x, hP, hf⟩
  · exact d2e_core n hγ (hT' _ hf) (Jmono_ne _ _) (Jmono_ne _ _) (d2e_gram_mono n 3)
  · exact d2e_core n hγ (hT' _ hf) (Jmono_ne _ _) (Jmono_ne _ _) (d2e_gram_mono n 2)
  · exact d2e_core n hγ (hT' _ hf) (Jcub_ne2 n hP) (Jcub_ne3 n hP) (Gamma_ne n hP)

/-- **A2f** (conclusion of Step 2): c_6 = c_7. -/
public theorem c5_eq_c6 {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1)
    {u : Vec K} {q : K[X]} (hq0 : q ≠ 0) (hq : q.natDegree ≤ 2) (hG : IsG (momR n q) 6 11 a u)
    (hu : ∀ i, 7 ≤ i → i ≤ 10 → u i = 0) (hu6 : u 6 = 1) {v : Vec K} {hh : K[X]}
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) (hne : hh ≠ 0) (hv5 : v 5 ≠ 0) :
    nodes a 5 = nodes a 6 := by
  obtain ⟨ho, -⟩ := D2.overlap hG hu hu6 hR hv
  have ha := a65_ne_zero h hc hq0 hq hG hu hR hv hne
  rcases mul_eq_zero.1 ho with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (sub_eq_zero.1 h2).symm
    · exact absurd h2 ha
  · exact absurd h1 hv5

end RK.ThmA.D2e
