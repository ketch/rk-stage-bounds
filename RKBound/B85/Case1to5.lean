module

public import RKBound.B85.Rows1
public import RKBound.B85.Rows2

/-!
# Butcher (1985), cases 1-5 (stubs)

`PQRS ≠ 0`, `u0R + u1S = 0` (blueprint §4, cases 1-5; Butcher pp. 530-532). Uses rows 1-8 and
12-19. Throughout, `R = u1 k`, `S = -u0 k` with `k = R/u1 ≠ 0`, and Butcher's `D = u1² - u0u2` is
`x.dl`. Interfaces `notes/b85_interfaces.md`.

Each case lemma goes from its hypotheses (`Pt.Hyp1` … `Pt.Hyp5`, defined in `Table.lean`) to the
hypotheses of a later case or to `False`; the case tree is assembled in `Main.lean`.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K] [CharZero K]

/-! ### Helpers (prefix `c15_`) -/

theorem c15_cancel {k e : K} (hk : k ≠ 0) (h : k * e = 0) : e = 0 :=
  (mul_eq_zero.mp h).resolve_left hk

theorem c15_n3 (n : ℕ) : (n : K) + 3 ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by omega)
theorem c15_n4 (n : ℕ) : (n : K) + 4 ≠ 0 := by exact_mod_cast (show n + 4 ≠ 0 by omega)
theorem c15_n7 (n : ℕ) : (n : K) + 7 ≠ 0 := by exact_mod_cast (show n + 7 ≠ 0 by omega)
theorem c15_n8 (n : ℕ) : (n : K) + 8 ≠ 0 := by exact_mod_cast (show n + 8 ≠ 0 by omega)

theorem c15_uu0 (n : ℕ) (P Q : K) : uu n P Q 0 = (P + ((n : K) + 8) * Q) * ifac n 8 := by
  show P * ifac n 8 + Q * ifac n 7 = _
  rw [ifac_7]; ring

theorem c15_uu1 (n : ℕ) (P Q : K) :
    uu n P Q 1 = ((n : K) + 8) * (P + ((n : K) + 7) * Q) * ifac n 8 := by
  show P * ifac n 7 + Q * ifac n 6 = _
  rw [ifac_7, ifac_6]; ring

theorem c15_uu2 (n : ℕ) (P Q : K) :
    uu n P Q 2 = ((n : K) + 7) * ((n : K) + 8) * (P + ((n : K) + 6) * Q) * ifac n 8 := by
  show P * ifac n 6 + Q * ifac n 5 = _
  rw [ifac_6, ifac_5]; ring

theorem c15_uu3 (n : ℕ) (P Q : K) :
    uu n P Q 3 =
      ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * (P + ((n : K) + 5) * Q) * ifac n 8 := by
  show P * ifac n 5 + Q * ifac n 4 = _
  rw [ifac_5, ifac_4]; ring

/-- `u2 = 2(n+7)u1 - (n+7)(n+8)u0`. -/
theorem c15_rec2 (n : ℕ) (P Q : K) :
    uu n P Q 2 = 2 * ((n : K) + 7) * uu n P Q 1 - ((n : K) + 7) * ((n : K) + 8) * uu n P Q 0 := by
  rw [c15_uu0, c15_uu1, c15_uu2]; ring

/-- `d = u0u1u3 - 2u0u2² + u1²u2 = 2PQ²(n+7)(n+8)²/(n+8)!³ ≠ 0`. -/
theorem c15_d_ne (n : ℕ) {P Q : K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    uu n P Q 0 * uu n P Q 1 * uu n P Q 3 - 2 * uu n P Q 0 * uu n P Q 2 ^ 2
      + uu n P Q 1 ^ 2 * uu n P Q 2 ≠ 0 := by
  have e : uu n P Q 0 * uu n P Q 1 * uu n P Q 3 - 2 * uu n P Q 0 * uu n P Q 2 ^ 2
      + uu n P Q 1 ^ 2 * uu n P Q 2
      = 2 * P * Q ^ 2 * ((n : K) + 7) * ((n : K) + 8) ^ 2 * ifac n 8 ^ 3 := by
    rw [c15_uu0, c15_uu1, c15_uu2, c15_uu3]; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP)
    (pow_ne_zero 2 hQ)) (c15_n7 n)) (pow_ne_zero 2 (c15_n8 n))) (pow_ne_zero 3 (ifac_ne_zero n 8))

theorem c15_hB (x : Pt K) : x.B.Good x.n := BCase.good x.n x.a x.b x.kB
theorem c15_hD (x : Pt K) : x.D.Good x.n := DCase.good x.n x.a x.kD
theorem c15_hBz (x : Pt K) : BZero x.Bv := BCase.zero x.n x.a x.b x.kB x.hkB
theorem c15_hDz (x : Pt K) : DZero x.Dv := DCase.zero x.a x.kD x.hkD

/-- Under the hypotheses of case 1, `u0 ≠ 0` and `u1 ≠ 0` (if one vanishes so does the other,
since `RS ≠ 0`; then `P = Q = 0` because `det [[f8, f7], [f7, f6]] = -(n+8)/(n+8)!² ≠ 0`). -/
theorem case1_u_ne (x : Pt K) (h : x.Hyp1) : x.u 0 ≠ 0 ∧ x.u 1 ≠ 0 := by
  obtain ⟨-, hQ, hR, hS, h1⟩ := h
  have key : ¬ (x.u 0 = 0 ∧ x.u 1 = 0) := by
    rintro ⟨h0, h1'⟩
    have e : ((x.n : K) + 8) * x.u 0 - x.u 1 = ((x.n : K) + 8) * x.Q * ifac x.n 8 := by
      simp only [Pt.u, c15_uu0, c15_uu1]; ring
    rw [h0, h1'] at e
    exact mul_ne_zero (mul_ne_zero (c15_n8 x.n) hQ) (ifac_ne_zero x.n 8) (by rw [← e]; ring)
  constructor
  · intro h0
    refine key ⟨h0, ?_⟩
    have : x.u 1 * x.S = 0 := by rw [h0] at h1; linear_combination h1
    exact (mul_eq_zero.mp this).resolve_right hS
  · intro h1'
    refine key ⟨?_, h1'⟩
    have : x.u 0 * x.R = 0 := by rw [h1'] at h1; linear_combination h1
    exact (mul_eq_zero.mp this).resolve_right hR

/-- `R = u1 k`, `S = -u0 k`, `k ≠ 0` under the hypotheses of case 1. -/
theorem c15_k (x : Pt K) (h : x.Hyp1) :
    ∃ k : K, k ≠ 0 ∧ x.R = x.u 1 * k ∧ x.S = -(x.u 0 * k) := by
  obtain ⟨hu0, hu1⟩ := case1_u_ne x h
  obtain ⟨-, -, hR, -, h1⟩ := h
  refine ⟨x.R / x.u 1, div_ne_zero hR hu1, by field_simp, ?_⟩
  field_simp
  linear_combination h1

/-- **Case 1**: `Y1 = 0`, so `X1 = B7 a76 a65 a54 D4 = 0`. The branch `a65 = 0` is contradictory
(`Y3, Y5, Y6`: `E5 D² = -u0² u1 d ≠ 0`); otherwise `a54 D4 = 0` (case 2) or `B7 a76 = 0`
(case 4). -/
public theorem case1 (x : Pt K) (h : x.Hyp1) : x.Hyp2 ∨ x.Hyp4 := by
  have h' := h
  obtain ⟨hu0, hu1⟩ := case1_u_ne x h
  obtain ⟨k, hk, hR, hS⟩ := c15_k x h
  obtain ⟨hP, hQ, -, -, h1⟩ := h'
  have r1 : X1 x.a x.Bv x.Dv = Y1 (uu x.n x.P x.Q) x.R x.S :=
    row1 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  have hX1 : x.Bv 6 * x.a 6 5 * x.a 5 4 * (x.a 4 3 * x.Dv 3) = 0 := by
    have hY : Y1 (uu x.n x.P x.Q) x.R x.S = 0 := h1
    have h0 : X1 x.a x.Bv x.Dv = 0 := r1.trans hY
    unfold X1 at h0; linear_combination h0
  rcases mul_eq_zero.mp hX1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h65
    · exact Or.inr ⟨h, h3⟩
    · exfalso
      have r3 : X3 x.a x.Bv x.Dv = Y3 (uu x.n x.P x.Q) x.R x.S x.c4 :=
        row3 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
      have r5 : X5 x.a x.Bv x.Dv = Y5 (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 :=
        row5 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
      have r6 : X6 x.a x.Bv x.Dv = Y6 (uu x.n x.P x.Q) x.R x.S x.c7 :=
        row6 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
      simp only [X3, X5, X6, h65, mul_zero, zero_mul] at r3 r5 r6
      rw [hR, hS] at r3 r5 r6
      unfold Y3 at r3; unfold Y5 at r5; unfold Y6 at r6
      have e3 : x.c4 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
        c15_cancel hk (by linear_combination r3)
      have e7 : x.c7 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
        c15_cancel hk (by linear_combination r6)
      have e5 : x.c4 * x.c7 * (x.u 1 * x.u 2 - x.u 0 * x.u 3)
          - x.c4 * (4 * x.u 1 ^ 2 - 3 * x.u 0 * x.u 2)
          - x.c7 * (3 * x.u 1 ^ 2 - 2 * x.u 0 * x.u 2) + 7 * x.u 0 * x.u 1 = 0 :=
        c15_cancel hk (by linear_combination -r5)
      have hd := c15_d_ne x.n hP hQ
      apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) hu1) hd
      linear_combination (-(x.u 1 ^ 2 - x.u 0 * x.u 2) ^ 2) * e5
        + (x.c7 * (x.u 1 ^ 2 - x.u 0 * x.u 2) * (x.u 1 * x.u 2 - x.u 0 * x.u 3)
          - (x.u 1 ^ 2 - x.u 0 * x.u 2) * (4 * x.u 1 ^ 2 - 3 * x.u 0 * x.u 2)) * e3
        + (x.u 0 * x.u 1 * (x.u 1 * x.u 2 - x.u 0 * x.u 3)
          - (x.u 1 ^ 2 - x.u 0 * x.u 2) * (3 * x.u 1 ^ 2 - 2 * x.u 0 * x.u 2)) * e7
  · exact Or.inl ⟨h, h2⟩

/-- **Case 2**: `a54 D4 = 0` gives `X4 = X6 = 0`, so `c6 D = c7 D = u0u1`, `D ≠ 0`, `c6 = c7`.
If `D4 ≠ 0` then `a54 = 0` and rows 12, 13, 4 give `A2 = B2 = 0`, `A2 - B2 = (6+2n)u0u1 ≠ 0`. -/
public theorem case2 (x : Pt K) (h : x.Hyp2) : x.Hyp3 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hu0, hu1⟩ := case1_u_ne x h1
  obtain ⟨k, hk, hR, hS⟩ := c15_k x h1
  have r4 : X4 x.a x.Bv x.Dv = Y4 (uu x.n x.P x.Q) x.R x.S x.c6 :=
    row4 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  have r6 : X6 x.a x.Bv x.Dv = Y6 (uu x.n x.P x.Q) x.R x.S x.c7 :=
    row6 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  simp only [X4, X6, mul_assoc, h2, mul_zero] at r4 r6
  rw [hR, hS] at r4 r6
  unfold Y4 at r4; unfold Y6 at r6
  have e6 : x.c6 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination r4)
  have e7 : x.c7 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination r6)
  have hD : x.u 1 ^ 2 - x.u 0 * x.u 2 ≠ 0 := by
    intro hD0
    exact mul_ne_zero hu0 hu1 (by linear_combination -e6 + x.c6 * hD0)
  have h67 : x.c6 = x.c7 := by
    have := c15_cancel hD (by linear_combination e6 - e7 :
      (x.u 1 ^ 2 - x.u 0 * x.u 2) * (x.c6 - x.c7) = 0)
    linear_combination this
  have hc6 : x.c6 * (x.u 1 ^ 2 - x.u 0 * x.u 2) = x.u 0 * x.u 1 := by linear_combination e6
  by_cases hD4 : x.Dv 3 = 0
  · exact ⟨h1, hD4, h67, hc6, hD⟩
  · exfalso
    have ha : x.a 4 3 = 0 := (mul_eq_zero.mp h2).resolve_right hD4
    have r12 : Y12 (uu x.n x.P x.Q) x.c6 = 0 := row12 x.cat (c15_hB x) (c15_hBz x) h67.symm ha
    have r13 : Y13 x.n x.R x.S x.c6 = 0 := row13 x.cat (c15_hD x) (c15_hDz x) h67.symm ha
    rw [hR, hS] at r13
    unfold Y13 at r13; unfold Y12 at r12
    rw [ifac_7, ifac_6] at r13
    have e42 : x.c6 * ((x.n : K) + 8) * (x.u 1 - ((x.n : K) + 7) * x.u 0)
        - (4 * x.u 1 - 3 * ((x.n : K) + 8) * x.u 0) = 0 :=
      c15_cancel (mul_ne_zero hk (ifac_ne_zero x.n 8)) (by linear_combination -r13)
    have rec2 : x.u 2 = 2 * ((x.n : K) + 7) * x.u 1 - ((x.n : K) + 7) * ((x.n : K) + 8) * x.u 0 :=
      c15_rec2 x.n x.P x.Q
    apply mul_ne_zero (mul_ne_zero two_ne_zero (c15_n3 x.n)) (mul_ne_zero (pow_ne_zero 2 hu0) hu1)
    linear_combination (-(x.u 0 * x.u 1)) * e42
      - (x.u 0 * ((x.n : K) + 8) * (x.u 1 - ((x.n : K) + 7) * x.u 0) + x.u 1 ^ 2
        - x.u 0 * (2 * ((x.n : K) + 7) * x.u 1 - ((x.n : K) + 7) * ((x.n : K) + 8) * x.u 0)) * r12
      - x.u 1 * e6 - x.c6 * x.u 1 * x.u 0 * rec2

/-- **Case 3**: rows 7, 14 give `c5 D = u0u1`, so `c5 = c6`; rows 15, 16 (`c5 = c6 = c7`,
`D4 = 0`) give `kD = 0`. -/
public theorem case3 (x : Pt K) (h : x.Hyp3) : False := by
  obtain ⟨h1, hD4, h67, hc6, hD⟩ := h
  obtain ⟨k, hk, hR, hS⟩ := c15_k x h1
  have hc6' : x.c6 * (x.u 1 ^ 2 - x.u 0 * x.u 2) = x.u 0 * x.u 1 := hc6
  have hD' : x.u 1 ^ 2 - x.u 0 * x.u 2 ≠ 0 := hD
  have h67' : nodes x.a 5 = nodes x.a 6 := h67
  have r7 : X7 x.a x.Bv x.Dv = Y7 (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 :=
    row7 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  have r14 : Y14 (uu x.n x.P x.Q) x.R x.S x.c5 x.c6 = 0 :=
    row14 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) h67.symm hD4
  rw [X7, h67'] at r7
  simp only [sub_self, mul_zero, zero_mul] at r7
  rw [← h67, hR, hS] at r7
  rw [hR, hS] at r14
  unfold Y7 at r7; unfold Y14 at r14
  have e5 : x.c5 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination r14 + r7 - k * hc6')
  have h56 : x.c5 = x.c6 := by
    have := c15_cancel hD' (by linear_combination e5 - hc6' :
      (x.u 1 ^ 2 - x.u 0 * x.u 2) * (x.c5 - x.c6) = 0)
    linear_combination this
  have hc : (nodes x.a 5 = nodes x.a 4 ∧ nodes x.a 6 = nodes x.a 4 ∧ x.Dv 3 = 0) ∨
      (nodes x.a 4 = nodes x.a 3 ∧ nodes x.a 5 = nodes x.a 3 ∧ x.Bv 6 = 0) :=
    Or.inl ⟨h56.symm, h67.symm.trans h56.symm, hD4⟩
  have r15 : Y15 (uu x.n x.P x.Q) x.R x.S x.c5 = 0 :=
    row15 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) hc
  have r16 : Y16 (uu x.n x.P x.Q) x.R x.S x.c5 = 0 :=
    row16 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) hc
  rw [hR, hS] at r15 r16
  unfold Y15 at r15; unfold Y16 at r16
  exact mul_ne_zero hk hD' (by linear_combination r16 - r15)

/-- **Case 4**: `B7 a76 = 0` gives `X3 = X8 = 0`, so `c4 D = c5 D = u0u1`, `c4 = c5`. If `B7 ≠ 0`
then `a76 = 0` and rows 17, 18, 3 give `A4 = B4 = 0`, `A4 - B4 = (8+2n)u0u1 ≠ 0`. -/
public theorem case4 (x : Pt K) (h : x.Hyp4) : x.Hyp5 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hu0, hu1⟩ := case1_u_ne x h1
  obtain ⟨k, hk, hR, hS⟩ := c15_k x h1
  have r3 : X3 x.a x.Bv x.Dv = Y3 (uu x.n x.P x.Q) x.R x.S x.c4 :=
    row3 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  have r8 : X8 x.a x.Bv x.Dv = Y8 (uu x.n x.P x.Q) x.R x.S x.c5 :=
    row8 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  simp only [X3, X8, h2, zero_mul] at r3 r8
  rw [hR, hS] at r3 r8
  unfold Y3 at r3; unfold Y8 at r8
  have e4 : x.c4 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination r3)
  have e5 : x.c5 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination r8)
  have hD : x.u 1 ^ 2 - x.u 0 * x.u 2 ≠ 0 := by
    intro hD0
    exact mul_ne_zero hu0 hu1 (by linear_combination -e4 + x.c4 * hD0)
  have h45 : x.c4 = x.c5 := by
    have := c15_cancel hD (by linear_combination e4 - e5 :
      (x.u 1 ^ 2 - x.u 0 * x.u 2) * (x.c4 - x.c5) = 0)
    linear_combination this
  have hc4 : x.c4 * (x.u 1 ^ 2 - x.u 0 * x.u 2) = x.u 0 * x.u 1 := by linear_combination e4
  by_cases hB7 : x.Bv 6 = 0
  · exact ⟨h1, hB7, h45, hc4, hD⟩
  · exfalso
    have ha : x.a 6 5 = 0 := (mul_eq_zero.mp h2).resolve_left hB7
    have r17 : Y17 (uu x.n x.P x.Q) x.c4 = 0 := row17 x.cat (c15_hB x) (c15_hBz x) h45.symm ha
    have r18 : Y18 x.n x.R x.S x.c4 = 0 := row18 x.cat (c15_hD x) (c15_hDz x) h45.symm ha
    rw [hR, hS] at r18
    unfold Y18 at r18; unfold Y17 at r17
    rw [ifac_7, ifac_6] at r18
    have e18 : x.c4 * ((x.n : K) + 8) * (x.u 1 - ((x.n : K) + 7) * x.u 0)
        - (3 * x.u 1 - 2 * ((x.n : K) + 8) * x.u 0) = 0 :=
      c15_cancel (mul_ne_zero hk (ifac_ne_zero x.n 8)) (by linear_combination -r18)
    have rec2 : x.u 2 = 2 * ((x.n : K) + 7) * x.u 1 - ((x.n : K) + 7) * ((x.n : K) + 8) * x.u 0 :=
      c15_rec2 x.n x.P x.Q
    apply mul_ne_zero (mul_ne_zero two_ne_zero (c15_n4 x.n)) (mul_ne_zero (pow_ne_zero 2 hu0) hu1)
    linear_combination (-(x.u 0 * x.u 1)) * e18
      - (x.u 0 * ((x.n : K) + 8) * (x.u 1 - ((x.n : K) + 7) * x.u 0) + x.u 1 ^ 2
        - x.u 0 * (2 * ((x.n : K) + 7) * x.u 1 - ((x.n : K) + 7) * ((x.n : K) + 8) * x.u 0)) * r17
      - x.u 1 * e4 - x.c4 * x.u 1 * x.u 0 * rec2

/-- **Case 5**: rows 19, 2 give `c6 D = u0u1`, so `c4 = c5 = c6`; rows 15, 16 (`c4 = c5 = c6`,
`B7 = 0`) give `kD = 0`. -/
public theorem case5 (x : Pt K) (h : x.Hyp5) : False := by
  obtain ⟨h1, hB7, h45, hc4, hD⟩ := h
  obtain ⟨k, hk, hR, hS⟩ := c15_k x h1
  have hc4' : x.c4 * (x.u 1 ^ 2 - x.u 0 * x.u 2) = x.u 0 * x.u 1 := hc4
  have hD' : x.u 1 ^ 2 - x.u 0 * x.u 2 ≠ 0 := hD
  have h45' : nodes x.a 4 = nodes x.a 3 := h45.symm
  have r2 : X2 x.a x.Bv x.Dv = Y2 (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 :=
    row2 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x)
  have r19 : Y19 (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 = 0 :=
    row19 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) h45.symm hB7
  rw [X2, h45'] at r2
  simp only [sub_self, mul_zero, zero_mul] at r2
  rw [hR, hS] at r2 r19
  unfold Y2 at r2; unfold Y19 at r19
  have e6 : x.c6 * (x.u 1 ^ 2 - x.u 0 * x.u 2) - x.u 0 * x.u 1 = 0 :=
    c15_cancel hk (by linear_combination -r2 - r19 - k * hc4')
  have h64 : x.c6 = x.c4 := by
    have := c15_cancel hD' (by linear_combination e6 - hc4' :
      (x.u 1 ^ 2 - x.u 0 * x.u 2) * (x.c6 - x.c4) = 0)
    linear_combination this
  have hc : (nodes x.a 5 = nodes x.a 4 ∧ nodes x.a 6 = nodes x.a 4 ∧ x.Dv 3 = 0) ∨
      (nodes x.a 4 = nodes x.a 3 ∧ nodes x.a 5 = nodes x.a 3 ∧ x.Bv 6 = 0) :=
    Or.inr ⟨h45.symm, h64, hB7⟩
  have r15 : Y15 (uu x.n x.P x.Q) x.R x.S x.c5 = 0 :=
    row15 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) hc
  have r16 : Y16 (uu x.n x.P x.Q) x.R x.S x.c5 = 0 :=
    row16 x.cat (c15_hB x) (c15_hD x) (c15_hBz x) (c15_hDz x) hc
  rw [hR, hS] at r15 r16
  unfold Y15 at r15; unfold Y16 at r16
  exact mul_ne_zero hk hD' (by linear_combination r16 - r15)

end RK.B85
