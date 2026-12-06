module

public import RKBound.B85.Rows1
public import RKBound.B85.Rows2
public import RKBound.B85.Rows3
public import RKBound.B85.AuxVec

/-!
# Butcher (1985), cases 6-11 (stubs)

`PQ = 0`, `RS ≠ 0` (blueprint §4, cases 6-11; Butcher pp. 532-536). Here `u_j = (P+Q)/(8-j+N)!`
with `N = x.NP` (`n` if `Q = 0`, `n - 1` if `P = 0`; an element of `K`, see `Pt.NP`), and
`V = x.V`; (5.1) is `RS + c4 V = 0`. Interfaces `notes/b85_interfaces.md`.

Each case lemma goes from its hypotheses (`Pt.Hyp6` … `Pt.Hyp11`) to those of a later case or to
`False`. Case 10 is split into `case10_PQstar` (`B*`, `AuxVec.lean`), `case10_c7` and `case10_eps`
(ε-certificate `case10_eps_cert`); `case10` is proved from them.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K] [CharZero K]

/-! ### Helpers (prefix `c611_`) -/

theorem c611_cancel {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

theorem c611_cancel' {a b : K} (ha : a ≠ 0) (h : b * a = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_right ha

theorem c611_hB (x : Pt K) : x.B.Good x.n := BCase.good x.n x.a x.b x.kB
theorem c611_hD (x : Pt K) : x.D.Good x.n := DCase.good x.n x.a x.kD
theorem c611_hBz (x : Pt K) : BZero x.Bv := BCase.zero x.n x.a x.b x.kB x.hkB
theorem c611_hDz (x : Pt K) : DZero x.Dv := DCase.zero x.a x.kD x.hkD

/-- `m + c ≠ 0` for `c = k + 1`. -/
theorem c611_cast_ne (m : ℕ) {c : K} (k : ℕ) (hc : c = (k : K) + 1) : (m : K) + c ≠ 0 := by
  have : (m : K) + c = ((m + k + 1 : ℕ) : K) := by rw [hc]; push_cast; ring
  rw [this]; exact Nat.cast_ne_zero.mpr (by omega)

/-- `N + c ≠ 0` for `c = k + 2` (`N = n` or `n - 1`). -/
theorem c611_NP_ne (x : Pt K) {c : K} (k : ℕ) (hc : c = (k : K) + 2) : x.NP + c ≠ 0 := by
  unfold Pt.NP; split_ifs
  · have : (x.n : K) - 1 + c = ((x.n + k + 1 : ℕ) : K) := by rw [hc]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
  · have : (x.n : K) + c = ((x.n + k + 2 : ℕ) : K) := by rw [hc]; push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.mpr (by omega)

/-- The moments `u_k` when `P = 0` (`N = n - 1`), in terms of `ifac n 8`. -/
theorem c611_uP0 (x : Pt K) (hP : x.P = 0) :
    x.NP = (x.n : K) - 1 ∧
      uu x.n x.P x.Q 0 = x.Q * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 1 = x.Q * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 2 = x.Q * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 3 = x.Q * ((x.n : K) + 5) * ((x.n : K) + 6) * ((x.n : K) + 7)
        * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 4 = x.Q * ((x.n : K) + 4) * ((x.n : K) + 5) * ((x.n : K) + 6)
        * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8 := by
  refine ⟨by simp [Pt.NP, hP], ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [uu, hP, zero_mul, zero_add, Nat.reduceSub, ifac_7, ifac_6, ifac_5, ifac_4, ifac_3]
    ring

/-- The moments `u_k` when `Q = 0`, `P ≠ 0` (`N = n`), in terms of `ifac n 8`. -/
theorem c611_uQ0 (x : Pt K) (hP : x.P ≠ 0) (hQ : x.Q = 0) :
    x.NP = (x.n : K) ∧
      uu x.n x.P x.Q 0 = x.P * ifac x.n 8 ∧
      uu x.n x.P x.Q 1 = x.P * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 2 = x.P * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 3 = x.P * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8 ∧
      uu x.n x.P x.Q 4 = x.P * ((x.n : K) + 5) * ((x.n : K) + 6) * ((x.n : K) + 7)
        * ((x.n : K) + 8) * ifac x.n 8 := by
  refine ⟨by simp [Pt.NP, hP], by simp only [uu, hQ, zero_mul, add_zero, Nat.reduceSub], ?_, ?_,
    ?_, ?_⟩ <;>
  · simp only [uu, hQ, zero_mul, add_zero, Nat.reduceSub, ifac_7, ifac_6, ifac_5, ifac_4]
    ring

/-- `u_k = (P+Q)/(8-k+N)!` (blueprint case 6) in the form `u_k = w (N+8)(N+7)…`, `w ≠ 0`. -/
theorem c611_uw (x : Pt K) (hPQ : x.P * x.Q = 0) :
    ∃ w : K, w ≠ 0 ∧ uu x.n x.P x.Q 0 = w ∧ uu x.n x.P x.Q 1 = (x.NP + 8) * w ∧
      uu x.n x.P x.Q 2 = (x.NP + 7) * (x.NP + 8) * w ∧
      uu x.n x.P x.Q 3 = (x.NP + 6) * (x.NP + 7) * (x.NP + 8) * w ∧
      uu x.n x.P x.Q 4 = (x.NP + 5) * (x.NP + 6) * (x.NP + 7) * (x.NP + 8) * w := by
  have hz := ifac_ne_zero (K := K) x.n 8
  by_cases hP : x.P = 0
  · have hQ : x.Q ≠ 0 := (BCase.PQ_ne x.hkB).resolve_left (not_not.mpr hP)
    obtain ⟨hN, h0, h1, h2, h3, h4⟩ := c611_uP0 x hP
    refine ⟨x.Q * ((x.n : K) + 8) * ifac x.n 8,
      mul_ne_zero (mul_ne_zero hQ (c611_cast_ne x.n 7 (by norm_num))) hz, h0, ?_, ?_, ?_, ?_⟩
    · rw [h1, hN]; ring
    · rw [h2, hN]; ring
    · rw [h3, hN]; ring
    · rw [h4, hN]; ring
  · have hQ : x.Q = 0 := (mul_eq_zero.mp hPQ).resolve_left hP
    obtain ⟨hN, h0, h1, h2, h3, h4⟩ := c611_uQ0 x hP hQ
    refine ⟨x.P * ifac x.n 8, mul_ne_zero hP hz, h0, ?_, ?_, ?_, ?_⟩
    · rw [h1, hN]; ring
    · rw [h2, hN]; ring
    · rw [h3, hN]; ring
    · rw [h4, hN]; ring

/-- `ū_0, ū_1, ū_2` in terms of `ifac n 8`. -/
theorem c611_ubar (n : ℕ) (Pb Qb : K) :
    ubar n Pb Qb 0 = (1 + Pb * ((n : K) + 8) + Qb * ((n : K) + 7) * ((n : K) + 8)) * ifac n 8 ∧
      ubar n Pb Qb 1 = (((n : K) + 8) + Pb * ((n : K) + 7) * ((n : K) + 8)
        + Qb * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * ifac n 8 ∧
      ubar n Pb Qb 2 = (((n : K) + 7) * ((n : K) + 8) + Pb * ((n : K) + 6) * ((n : K) + 7)
        * ((n : K) + 8) + Qb * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8))
        * ifac n 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [ubar, Nat.reduceSub, ifac_7, ifac_6, ifac_5, ifac_4]
    ring

/-- `ũ_0, ũ_1, ũ_2` in terms of `ifac n 8`. -/
theorem c611_util (n : ℕ) (Pp Qt : K) :
    util n Pp Qt 0 = (Pp * ((n : K) + 8) + Qt * ((n : K) + 7) * ((n : K) + 8)) * ifac n 8 ∧
      util n Pp Qt 1 = (Pp * ((n : K) + 7) * ((n : K) + 8)
        + Qt * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * ifac n 8 ∧
      util n Pp Qt 2 = (Pp * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)
        + Qt * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * ifac n 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [util, Nat.reduceSub, ifac_7, ifac_6, ifac_5, ifac_4]
    ring

/-- In B-case F: `P = 0`, `Q = 1 - c10`, and the F hypothesis. -/
theorem c611_F (x : Pt K) (hF : x.kB = .F) :
    x.P = 0 ∧ x.Q = 1 - x.c10 ∧ hB x.a x.b = ((x.n : K) + 1) * tB x.a x.b ∧
      tB x.a x.b * (1 - x.c10) ≠ 0 := by
  have hk := x.hkB
  rw [hF] at hk
  refine ⟨?_, ?_, hk.2, hk.1⟩
  · show (BCase.data x.n x.a x.b x.kB).P = 0
    rw [hF]; rfl
  · show (BCase.data x.n x.a x.b x.kB).Q = 1 - x.c10
    rw [hF]; rfl

/-- **Case 6**: `M = (P+Q)²/((8+N)!(7+N)!) [RS; V] [1, -1]`, so (3.1)-(3.3) read
`(RS + c4V)(1-c6) = (RS + c4V)(1-c7) = (RS + c5V)(1-c7) = 0`; `V ≠ 0` since `RS ≠ 0`. -/
public theorem case6 (x : Pt K) (h : x.Hyp6) : x.Hyp7 ∨ x.Hyp8 ∨ x.Hyp9 ∨ x.Hyp10 := by
  obtain ⟨hPQ, hR, hS⟩ := h
  obtain ⟨w, hw, h0, h1, h2, h3, -⟩ := c611_uw x hPQ
  have hN8 : x.NP + 8 ≠ 0 := c611_NP_ne x 6 (by norm_num)
  have hc := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have e1 := row1 hc hB hD hBz hDz
  have e2 := row2 hc hB hD hBz hDz
  have e3 := row3 hc hB hD hBz hDz
  have e4 := row4 hc hB hD hBz hDz
  have e5 := row5 hc hB hD hBz hDz
  have e6 := row6 hc hB hD hBz hDz
  have e7 := row7 hc hB hD hBz hDz
  have e8 := row8 hc hB hD hBz hDz
  have i1 : X1 x.a x.Bv x.Dv * X2 x.a x.Bv x.Dv = X3 x.a x.Bv x.Dv * X4 x.a x.Bv x.Dv := by
    unfold X1 X2 X3 X4; ring
  have i2 : X1 x.a x.Bv x.Dv * X5 x.a x.Bv x.Dv = X3 x.a x.Bv x.Dv * X6 x.a x.Bv x.Dv := by
    unfold X1 X3 X5 X6; ring
  have i3 : X1 x.a x.Bv x.Dv * X7 x.a x.Bv x.Dv = X6 x.a x.Bv x.Dv * X8 x.a x.Bv x.Dv := by
    unfold X1 X6 X7 X8; ring
  rw [e1, e2, e3, e4] at i1
  rw [e1, e3, e5, e6] at i2
  rw [e1, e6, e7, e8] at i3
  simp only [Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, h0, h1, h2, h3] at i1 i2 i3
  have hw2 : (x.NP + 8) * w ^ 2 ≠ 0 := mul_ne_zero hN8 (pow_ne_zero 2 hw)
  -- (3.1)-(3.3): `[1 c] M [1 c'] = (N+8) w² (RS + cV)(1 - c')`
  have k1 : (x.R * x.S + x.c4 * x.V) * (1 - x.c6) = 0 :=
    c611_cancel hw2 (by simp only [Pt.V]; linear_combination i1)
  have k2 : (x.R * x.S + x.c4 * x.V) * (1 - x.c7) = 0 :=
    c611_cancel hw2 (by simp only [Pt.V]; linear_combination i2)
  have k3 : (x.R * x.S + x.c5 * x.V) * (1 - x.c7) = 0 :=
    c611_cancel hw2 (by simp only [Pt.V]; linear_combination i3)
  by_cases h7 : x.c7 = 1
  · by_cases h6 : x.c6 = 1
    · exact Or.inl ⟨⟨hPQ, hR, hS⟩, h6, h7⟩
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hPQ, hR, hS⟩, h7, h6,
        c611_cancel' (sub_ne_zero.mpr (Ne.symm h6)) k1⟩))
  · have h7' : 1 - x.c7 ≠ 0 := sub_ne_zero.mpr (Ne.symm h7)
    have k4 := c611_cancel' h7' k2
    have k5 := c611_cancel' h7' k3
    have hV : x.V ≠ 0 := by
      intro hV
      rw [hV, mul_zero, add_zero] at k4
      exact mul_ne_zero hR hS k4
    have h45 : x.c4 = x.c5 := by
      have : (x.c4 - x.c5) * x.V = 0 := by linear_combination k4 - k5
      exact sub_eq_zero.mp (c611_cancel' hV this)
    by_cases h67 : x.c6 = x.c7
    · exact Or.inr (Or.inl ⟨⟨hPQ, hR, hS⟩, h45, h67⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨⟨hPQ, hR, hS⟩, h45, h67, k4⟩))

/-- **Case 7**: `c6 = c7 = 1`; `Y5 + Y6 = 0` and `Y7 = 0` are nonzero multiples of
`c4(N+8)(R+(N+7)S) - (4R+3(N+8)S)` and the same with `c5`; `R + (N+7)S ≠ 0`. So `c4 = c5`. -/
public theorem case7 (x : Pt K) (h : x.Hyp7) : x.Hyp8 := by
  obtain ⟨⟨hPQ, hR, hS⟩, h6, h7⟩ := h
  refine ⟨⟨hPQ, hR, hS⟩, ?_, h6.trans h7.symm⟩
  obtain ⟨w, hw, h0, h1, h2, h3, -⟩ := c611_uw x hPQ
  have hN3 : x.NP + 3 ≠ 0 := c611_NP_ne x 1 (by norm_num)
  have hN4 : x.NP + 4 ≠ 0 := c611_NP_ne x 2 (by norm_num)
  have hN8 : x.NP + 8 ≠ 0 := c611_NP_ne x 6 (by norm_num)
  have hc := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have h6' : nodes x.a 5 = 1 := h6
  have h7' : nodes x.a 6 = 1 := h7
  have z5 : X5 x.a x.Bv x.Dv = 0 := by unfold X5; rw [h6', h7']; ring
  have z6 : X6 x.a x.Bv x.Dv = 0 := by unfold X6; rw [h6', h7']; ring
  have z7 : X7 x.a x.Bv x.Dv = 0 := by unfold X7; rw [h6', h7']; ring
  have e5 := (row5 hc hB hD hBz hDz).symm.trans z5
  have e6 := (row6 hc hB hD hBz hDz).symm.trans z6
  have e7 := (row7 hc hB hD hBz hDz).symm.trans z7
  simp only [Y5, Y6, Y7, h0, h1, h2, h3, h7'] at e5 e6 e7
  have hw3 : w * (x.NP + 3) ≠ 0 := mul_ne_zero hw hN3
  -- `E(c) = (c(N+8) - 4) t + (N+4) S` with `t = R + (N+7) S`
  have q4 : (x.c4 * (x.NP + 8) - 4) * (x.R + (x.NP + 7) * x.S) + (x.NP + 4) * x.S = 0 :=
    c611_cancel hw3 (by linear_combination e5 + e6)
  have q5 : (x.c5 * (x.NP + 8) - 4) * (x.R + (x.NP + 7) * x.S) + (x.NP + 4) * x.S = 0 :=
    c611_cancel hw3 (by linear_combination e7)
  have ht : x.R + (x.NP + 7) * x.S ≠ 0 := by
    intro ht
    rw [ht, mul_zero, zero_add] at q4
    exact mul_ne_zero hN4 hS q4
  have : (x.c4 - x.c5) * ((x.NP + 8) * (x.R + (x.NP + 7) * x.S)) = 0 := by
    linear_combination q4 - q5
  exact sub_eq_zero.mp (c611_cancel' (mul_ne_zero hN8 ht) this)

/-- **Case 8**: rows 11, 7, 10 give `r_i · (1, -(c4+c6), c4c6) = 0` for three rows with determinant
`2(N+3)²(N+4) ≠ 0` (uses `S ≠ 0`). -/
public theorem case8 (x : Pt K) (h : x.Hyp8) : False := by
  obtain ⟨⟨hPQ, hR, hS⟩, h45, h67⟩ := h
  obtain ⟨w, hw, h0, h1, h2, h3, h4⟩ := c611_uw x hPQ
  have hN3 : x.NP + 3 ≠ 0 := c611_NP_ne x 1 (by norm_num)
  have hN4 : x.NP + 4 ≠ 0 := c611_NP_ne x 2 (by norm_num)
  have hc := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have h45' : nodes x.a 4 = nodes x.a 3 := h45.symm
  have h67' : nodes x.a 6 = nodes x.a 5 := h67.symm
  have z7 : X7 x.a x.Bv x.Dv = 0 := by unfold X7; rw [h67']; ring
  have e7 := (row7 hc hB hD hBz hDz).symm.trans z7
  have e10 := row10 hc hB hD hBz hDz h45' h67'
  have e11 := row11 hc hB hBz h45' h67'
  simp only [Y7, Y10, Y11, h0, h1, h2, h3, h4, h45', h67'] at e7 e10 e11
  have : 2 * x.S ^ 2 * w * (x.NP + 3) * (x.NP + 4) = 0 := by
    linear_combination
      (x.NP ^ 2 * x.S ^ 2 + 2 * x.NP * x.R * x.S + 13 * x.NP * x.S ^ 2 + x.R ^ 2
        + 12 * x.R * x.S + 42 * x.S ^ 2) * e11
      - (2 * x.NP * x.S + x.R + 12 * x.S) * e7 + x.S * e10
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hS)) hw) hN3) hN4 this

/-- **Case 9**: if some of `c8, c9, c10` is `1`, case 11. Otherwise the B-case is F (`Pt.kB_eq_F`)
with `c8 ≠ 1`, and rows 1, 8, 20, 21 (`B̃`) give `X8X20 = X1X21`,
`Y8Y20 - Y1Y21 ∝ (c10-1)²(c8-1)(c5V + RS)`; with (5.1), `(c4 - c5) V = 0`, `c4 = c5` (case 10). -/
public theorem case9 (x : Pt K) (h : x.Hyp9) : x.Hyp10 ∨ x.Hyp11 := by
  by_cases hc : x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1
  · exact Or.inr ⟨h, hc⟩
  left
  obtain ⟨⟨hPQ, hR, hS⟩, h7, h6, h51⟩ := h
  have hF := x.kB_eq_F hPQ hc
  obtain ⟨hP, hQ, hFh, -⟩ := c611_F x hF
  push Not at hc
  obtain ⟨h8, -, h10⟩ := hc
  obtain ⟨hN, h0, h1, h2, -, -⟩ := c611_uP0 x hP
  have hcat := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have hBt := Btil_good (K := K) x.n (nodes x.a 7) (nodes x.a 9)
  have hBtz := Btil_zero x.n x.a x.b hFh
  have e1 := row1 hcat hB hD hBz hDz
  have e8 := row8 hcat hB hD hBz hDz
  have e20 := row20 hcat hBt hD hBtz hDz
  have e21 := row21 hcat hBt hD hBtz hDz
  have i : X8 x.a x.Bv x.Dv * X20 x.a (Bvec x.a x.b (Btil x.n (nodes x.a 7) (nodes x.a 9))) x.Dv
      = X1 x.a x.Bv x.Dv * X21 x.a (Bvec x.a x.b (Btil x.n (nodes x.a 7) (nodes x.a 9))) x.Dv := by
    unfold X1 X8 X20 X21; ring
  rw [e1, e8, e20, e21] at i
  obtain ⟨t0, t1, t2⟩ := c611_util (K := K) x.n (Btil x.n (nodes x.a 7) (nodes x.a 9)).P
    (Btil x.n (nodes x.a 7) (nodes x.a 9)).Q
  simp only [Y1, Y8, Y20, Y21, h0, h1, h2, t0, t1, t2] at i
  simp only [Btil] at i
  have hz := ifac_ne_zero (K := K) x.n 8
  have hQ0 : x.Q ≠ 0 := by rw [hQ]; exact sub_ne_zero.mpr (Ne.symm h10)
  -- `Y8 Y20 - Y1 Y21 = Q (c10-1)(c8-1)(n+7)(n+8)² (c5 V + RS) / (n+8)!²`
  have k : (x.Q * ifac x.n 8 ^ 2 * (x.c10 - 1) * (x.c8 - 1) * ((x.n : K) + 7) * ((x.n : K) + 8) ^ 2)
      * (x.c5 * x.V + x.R * x.S) = 0 := by
    simp only [Pt.V, hN]; linear_combination i
  have hne : x.Q * ifac x.n 8 ^ 2 * (x.c10 - 1) * (x.c8 - 1) * ((x.n : K) + 7)
      * ((x.n : K) + 8) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ0 (pow_ne_zero 2 hz))
      (sub_ne_zero.mpr h10)) (sub_ne_zero.mpr h8)) (c611_cast_ne x.n 6 (by norm_num)))
      (pow_ne_zero 2 (c611_cast_ne x.n 7 (by norm_num)))
  have k' := c611_cancel hne k
  have hV : x.V ≠ 0 := by
    intro hV
    rw [hV, mul_zero, add_zero] at h51
    exact mul_ne_zero hR hS h51
  have h45 : x.c4 = x.c5 :=
    sub_eq_zero.mp (c611_cancel' hV (by linear_combination h51 - k'))
  exact ⟨⟨hPQ, hR, hS⟩, h45, fun h67 => h6 (h67.trans h7), h51⟩

/-- **Case 10, `P* = Q* = 0`**: `B*` (`Bstar10`, `case10_Bst_moment`, `case10_Bst_index`) gives
`e2 = e3 = e4 = 0` (`S ≠ 0`, `P+Q ≠ 0`), hence `-2(N+4)P* = 0` and `(N+3)(N+8)Q* = 0` with
`P* = B6(c7-c6) - (N+3)B7a76`, `Q* = B7a76(1-c7)`. -/
theorem case10_PQstar (x : Pt K) (h : x.Hyp10) :
    x.Bv 5 * (x.c7 - x.c6) - (x.NP + 3) * (x.Bv 6 * x.a 6 5) = 0 ∧
      x.Bv 6 * x.a 6 5 * (1 - x.c7) = 0 := by
  obtain ⟨⟨hPQ, hR, hS⟩, h45, -, -⟩ := h
  obtain ⟨w, hw, h0, h1, h2, h3, h4⟩ := c611_uw x hPQ
  have hN3 : x.NP + 3 ≠ 0 := c611_NP_ne x 1 (by norm_num)
  have hN4 : x.NP + 4 ≠ 0 := c611_NP_ne x 2 (by norm_num)
  have hN8 : x.NP + 8 ≠ 0 := c611_NP_ne x 6 (by norm_num)
  have hcat := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have h45' : nodes x.a 4 = nodes x.a 3 := h45.symm
  have hm := case10_Bst_moment hcat hB hD (x.Bv 5) (x.Bv 6 * x.a 6 5) (nodes x.a 3) (nodes x.a 5)
    (nodes x.a 6)
  have hi := case10_Bst_index x.a hBz hDz h45'
  have E1 := hm.1.symm.trans hi.1
  have E2 := hm.2.1.symm.trans hi.2.1
  have E3 := hm.2.2.symm.trans hi.2.2
  simp only [Y17, Y11, Y15, Y10, Y8, Y19, h0, h1, h2, h3, h4] at E1 E2 E3
  -- `-2(N+4) w S² P* = ((N+6)(N+7)S² + R² + 2(N+6)RS) I1 + S I2 - (R + 2(N+6)S) I3`
  have P1 : (-2 * (x.NP + 4) * w * x.S ^ 2)
      * (x.Bv 5 * (x.c7 - x.c6) - (x.NP + 3) * (x.Bv 6 * x.a 6 5)) = 0 := by
    linear_combination ((x.NP + 7) * (x.NP + 6) * x.S ^ 2 + x.R ^ 2 + 2 * (x.NP + 6) * x.R * x.S)
      * E1 + x.S * E2 + (-x.R - 2 * (x.NP + 6) * x.S) * E3
  have hP1 : -2 * (x.NP + 4) * w * x.S ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hN4) hw) (pow_ne_zero 2 hS)
  have hPs := c611_cancel hP1 P1
  refine ⟨hPs, ?_⟩
  -- `w S ((N+3)(N+8) Q* + (N c4 + N + 8 c4) P*) = ((N+6)S + R) I1 - I3`
  have Q1 : (w * x.S * (x.NP + 3) * (x.NP + 8)) * (x.Bv 6 * x.a 6 5 * (1 - x.c7)) = 0 := by
    linear_combination ((x.NP + 6) * x.S + x.R) * E1 - E3
      - w * x.S * (x.NP * x.c4 + x.NP + 8 * x.c4) * hPs
  exact c611_cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero hw hS) hN3) hN8) Q1

/-- **Case 10, `c7 = 1`**: if `c7 ≠ 1`, `P* = Q* = 0` give `B7a76 = 0`, `B6 = 0`, so `X1 = X6 = 0`;
`Y1 = 0` gives `R = -(N+8)S`, and then `Y6 ∝ (c7-1)S ≠ 0`. -/
theorem case10_c7 (x : Pt K) (h : x.Hyp10) : x.c7 = 1 := by
  obtain ⟨hPs, hQs⟩ := case10_PQstar x h
  obtain ⟨⟨hPQ, -, hS⟩, -, h67, -⟩ := h
  by_contra h7
  have hγ : x.Bv 6 * x.a 6 5 = 0 := c611_cancel' (sub_ne_zero.mpr (Ne.symm h7)) hQs
  have hβ : x.Bv 5 = 0 := by
    rw [hγ, mul_zero, sub_zero] at hPs
    exact c611_cancel' (sub_ne_zero.mpr (Ne.symm h67)) hPs
  obtain ⟨w, hw, h0, h1, h2, -, -⟩ := c611_uw x hPQ
  have hN8 : x.NP + 8 ≠ 0 := c611_NP_ne x 6 (by norm_num)
  have hcat := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have z1 : X1 x.a x.Bv x.Dv = 0 := by
    unfold X1; linear_combination (x.a 5 4 * x.a 4 3 * x.Dv 3) * hγ
  have z6 : X6 x.a x.Bv x.Dv = 0 := by
    unfold X6; linear_combination ((nodes x.a 5 - nodes x.a 6) * x.a 5 4 * x.a 4 3 * x.Dv 3) * hβ
  have e1 := (row1 hcat hB hD hBz hDz).symm.trans z1
  have e6 := (row6 hcat hB hD hBz hDz).symm.trans z6
  simp only [Y1, Y6, h0, h1, h2] at e1 e6
  -- `Y6 - (5 - c7(N+8)) Y1 = (N+8) w S (c7 - 1)`
  have : (w * (x.NP + 8) * x.S) * (x.c7 - 1) = 0 := by
    linear_combination e6 - (5 - x.c7 * (x.NP + 8)) * e1
  exact h7 (sub_eq_zero.mp (c611_cancel (mul_ne_zero (mul_ne_zero hw hN8) hS) this))

/-- **Case 10, ε-step**: with `c7 = 1`, if none of `c8, c9, c10` is `1` the B-case is F
(`Pt.kB_eq_F`, `N = n - 1`); `Y3 = 0`, `Y5 - Y3 - Y2 = 0` give `H1 = H2 = 0`; the ε-factors
(`case10_F_moment`, `case10_F_index`, `case10_eps_cert`) give `(n+1)ε6ε9ε10 H0H3 = 0` with
`H0H3 ≠ 0` (`R ≠ 0`) and `ε6 = 1 - c6 ≠ 0`; so `c9 = 1` or `c10 = 1`. -/
theorem case10_eps (x : Pt K) (h : x.Hyp10) (hc7 : x.c7 = 1) :
    x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1 := by
  obtain ⟨⟨hPQ, hR, -⟩, h45, h67, -⟩ := h
  by_contra hc
  have hF := x.kB_eq_F hPQ hc
  obtain ⟨hP, hQ, -, -⟩ := c611_F x hF
  push Not at hc
  obtain ⟨-, h9, h10⟩ := hc
  obtain ⟨-, h0, h1, h2, h3, -⟩ := c611_uP0 x hP
  have hcat := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have h45' : nodes x.a 4 = nodes x.a 3 := h45.symm
  have z2 : X2 x.a x.Bv x.Dv = 0 := by unfold X2; rw [h45']; ring
  have z3 : X3 x.a x.Bv x.Dv = 0 := by unfold X3; rw [h45']; ring
  have z5 : X5 x.a x.Bv x.Dv = 0 := by unfold X5; rw [h45']; ring
  have e2 := (row2 hcat hB hD hBz hDz).symm.trans z2
  have e3 := (row3 hcat hB hD hBz hDz).symm.trans z3
  have e5 := (row5 hcat hB hD hBz hDz).symm.trans z5
  simp only [Y2, Y3, Y5, h0, h1, h2, h3] at e2 e3 e5
  have hz := ifac_ne_zero (K := K) x.n 8
  have hQ0 : x.Q ≠ 0 := by rw [hQ]; exact sub_ne_zero.mpr (Ne.symm h10)
  -- (5.5), (5.6): `Y3 = Q H1/(n+8)!`, `Y5 - Y3 - Y2 = (c6 - c7) Q H2/(n+8)!`
  have H1 : hH1 (x.n : K) x.R x.S x.c4 = 0 :=
    c611_cancel (mul_ne_zero hQ0 hz) (by unfold hH1; linear_combination e3)
  have H2 : hH2 (x.n : K) x.R x.S x.c4 = 0 :=
    c611_cancel (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h67) hQ0) hz)
      (by unfold hH2; linear_combination e5 - e3 - e2)
  -- the ε-factors
  have hFm := case10_F_moment hcat hD x.c4 x.c6 x.c9 x.c10
  have hFi := case10_F_index x.a x.b hDz h45'
  have F1 : dot 10 x.b (vec x.a (opF1 (nodes x.a 3) (nodes x.a 9)) x.Dv) =
      fF1 (x.n : K) x.R x.S x.c4 x.c10 * ifac x.n 8 := by
    have := hFm.1; rw [vec_omul] at this; exact this
  have F2 : dot 10 x.b (vec x.a (opF2 (nodes x.a 3) (nodes x.a 5) (nodes x.a 8) (nodes x.a 9)) x.Dv) =
      fF2 (x.n : K) x.R x.S x.c4 x.c6 x.c9 x.c10 * ifac x.n 8 := by
    have := hFm.2.1; rw [vec_omul] at this; exact this
  have F3 : dot 10 x.b (vec x.a (opF3 (nodes x.a 3) (nodes x.a 8) (nodes x.a 9)) x.Dv) =
      fF3 (x.n : K) x.R x.S x.c4 x.c9 x.c10 * ifac x.n 8 := by
    have := hFm.2.2.1; rw [vec_omul] at this; exact this
  have F4 : dot 10 x.b (vec x.a (opF4 (nodes x.a 3) (nodes x.a 5) (nodes x.a 9)) x.Dv) =
      fF4 (x.n : K) x.R x.S x.c4 x.c6 x.c10 * ifac x.n 8 := by
    have := hFm.2.2.2; rw [vec_omul] at this; exact this
  rw [F1, F2, F3, F4] at hFi
  have FF : fF1 (x.n : K) x.R x.S x.c4 x.c10 * fF2 (x.n : K) x.R x.S x.c4 x.c6 x.c9 x.c10
      - fF3 (x.n : K) x.R x.S x.c4 x.c9 x.c10 * fF4 (x.n : K) x.R x.S x.c4 x.c6 x.c10 = 0 :=
    c611_cancel' (pow_ne_zero 2 hz) (by linear_combination hFi)
  have cert := case10_eps_cert (x.n : K) x.R x.S x.c4 x.c6 x.c9 x.c10
  rw [FF, H1, H2, zero_add, mul_zero, mul_zero, add_zero] at cert
  have h6 : 1 - x.c6 ≠ 0 := sub_ne_zero.mpr (fun h => h67 (h.symm.trans hc7.symm))
  have hne : ((x.n : K) + 6) * ((x.n : K) + 1) * (1 - x.c6) * (1 - x.c9) * (1 - x.c10) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (c611_cast_ne x.n 5 (by norm_num))
      (c611_cast_ne x.n 0 (by norm_num))) h6) (sub_ne_zero.mpr (Ne.symm h9)))
      (sub_ne_zero.mpr (Ne.symm h10))
  have hprod : hH0 (x.n : K) x.R x.S x.c4 * hH3 (x.n : K) x.R x.S x.c4 = 0 :=
    c611_cancel hne (by linear_combination cert)
  -- `H0 ≠ 0`, `H3 ≠ 0`: with `H1 = H2 = 0` either would force `R = 0`
  unfold hH0 hH1 hH2 hH3 at *
  rcases mul_eq_zero.mp hprod with H0 | H3
  · have : (6 : K) * x.R = 0 := by
      linear_combination (((x.n : K) + 6) * ((x.n : K) + 7)) * H0 - (2 * ((x.n : K) + 6)) * H1 + H2
    exact hR (c611_cancel (by norm_num) this)
  · have : (6 * ((x.n : K) + 8)) * x.R = 0 := by
      linear_combination (((x.n : K) + 5) * ((x.n : K) + 6)) * H1 - (2 * ((x.n : K) + 5)) * H2 + H3
    exact hR (c611_cancel (mul_ne_zero (by norm_num) (c611_cast_ne x.n 7 (by norm_num))) this)

/-- **Case 10** (proved from `case10_c7`, `case10_eps`). -/
public theorem case10 (x : Pt K) (h : x.Hyp10) : x.Hyp11 := by
  have hc7 := case10_c7 x h
  have he := case10_eps x h hc7
  obtain ⟨h6, -, h67, h51⟩ := h
  exact ⟨⟨h6, hc7, fun h1 => h67 (h1.trans hc7.symm), h51⟩, he⟩

/-- **Case 11**: `B̄` exists (`exists_theta`); rows 1-5, 8, 22, 23; `X3X22 = X1X23` gives (5.7);
`(5.7) - (u0ū1 - ū0u1)(5.1) ∝ c4 S Q̄ (R + (N+8)S)` (`c4 ≠ 0` by (5.1)), so `R = -(N+8)S`,
`c4 = 1`; then each factor of `X1 = 0` is contradictory. -/
public theorem case11 (x : Pt K) (h : x.Hyp11) : False := by
  obtain ⟨⟨⟨hPQ, hR, hS⟩, h7, h6, h51⟩, hc⟩ := h
  obtain ⟨θ1, θ2, hθ⟩ := exists_theta x.a hc
  have hcat := x.cat
  have hB := c611_hB x
  have hD := c611_hD x
  have hBz := c611_hBz x
  have hDz := c611_hDz x
  have hBb := Bbar_good (K := K) x.n θ1 θ2
  have hBbz := Bbar_zero x.n x.a x.b hθ
  have hBb7 := Bbar_zero7 x.n x.a x.b θ1 θ2 h7
  have hQb := Bbar_Q_ne (K := K) x.n hθ.1 hθ.2.1
  have hz := ifac_ne_zero (K := K) x.n 8
  have hN8 : x.NP + 8 ≠ 0 := c611_NP_ne x 6 (by norm_num)
  have hN4 : x.NP + 4 ≠ 0 := c611_NP_ne x 2 (by norm_num)
  have h7' : nodes x.a 6 = 1 := h7
  have e1 := row1 hcat hB hD hBz hDz
  have e3 := row3 hcat hB hD hBz hDz
  have e22 := row22 hcat hBb hD hBbz hBb7 hDz
  have e23 := row23 hcat hBb hD hBbz hBb7 hDz
  have hc4 : x.c4 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at h51
    exact mul_ne_zero hR hS h51
  have i : X3 x.a x.Bv x.Dv * X22 x.a (Bvec x.a x.b (Bbar x.n θ1 θ2)) x.Dv
      = X1 x.a x.Bv x.Dv * X23 x.a (Bvec x.a x.b (Bbar x.n θ1 θ2)) x.Dv := by
    unfold X1 X3 X22 X23; ring
  rw [e1, e3, e22, e23] at i
  obtain ⟨b0, b1, b2⟩ := c611_ubar (K := K) x.n (Bbar x.n θ1 θ2).P (Bbar x.n θ1 θ2).Q
  simp only [Y1, Y3, Y22, Y23, b0, b1, b2] at i e22 e23
  generalize (Bbar x.n θ1 θ2).P = Pb at i e22 e23
  generalize (Bbar x.n θ1 θ2).Q = Qb at i e22 e23 hQb
  -- Step A: `X3 X22 = X1 X23`, i.e. (5.7); with (5.1) it gives `R + (N+8) S = 0`
  have ht : x.R + (x.NP + 8) * x.S = 0 := by
    by_cases hP : x.P = 0
    · obtain ⟨hN, h0, h1, h2, -, -⟩ := c611_uP0 x hP
      have hQ0 : x.Q ≠ 0 := (BCase.PQ_ne x.hkB).resolve_left (not_not.mpr hP)
      simp only [h0, h1, h2] at i
      simp only [Pt.V, hN] at h51
      have k : (2 * x.Q * x.S * x.c4 * ifac x.n 8 ^ 2 * ((x.n : K) + 8))
          * (x.R + ((x.n : K) + 7) * x.S) = 0 := by
        linear_combination i - (x.Q * ((x.n : K) + 8) * ifac x.n 8
            * ((((x.n : K) + 8) + Pb * ((x.n : K) + 7) * ((x.n : K) + 8)
              + Qb * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8)
          - (1 + Pb * ((x.n : K) + 8) + Qb * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8
            * (x.Q * ((x.n : K) + 7) * ((x.n : K) + 8) * ifac x.n 8)) * h51
      have hne : 2 * x.Q * x.S * x.c4 * ifac x.n 8 ^ 2 * ((x.n : K) + 8) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hQ0) hS) hc4)
          (pow_ne_zero 2 hz)) (c611_cast_ne x.n 7 (by norm_num))
      rw [hN]; linear_combination c611_cancel hne k
    · have hQ : x.Q = 0 := (mul_eq_zero.mp hPQ).resolve_left hP
      obtain ⟨hN, h0, h1, h2, -, -⟩ := c611_uQ0 x hP hQ
      simp only [h0, h1, h2] at i
      simp only [Pt.V, hN] at h51
      have k : (2 * x.P * Qb * x.S * x.c4 * ifac x.n 8 ^ 2 * ((x.n : K) + 7) * ((x.n : K) + 8))
          * (x.R + ((x.n : K) + 8) * x.S) = 0 := by
        linear_combination i - (x.P * ifac x.n 8
            * ((((x.n : K) + 8) + Pb * ((x.n : K) + 7) * ((x.n : K) + 8)
              + Qb * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8)
          - (1 + Pb * ((x.n : K) + 8) + Qb * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8
            * (x.P * ((x.n : K) + 8) * ifac x.n 8)) * h51
      have hne : 2 * x.P * Qb * x.S * x.c4 * ifac x.n 8 ^ 2 * ((x.n : K) + 7) * ((x.n : K) + 8)
          ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero two_ne_zero hP) hQb) hS) hc4) (pow_ne_zero 2 hz))
          (c611_cast_ne x.n 6 (by norm_num))) (c611_cast_ne x.n 7 (by norm_num))
      rw [hN]; linear_combination c611_cancel hne k
  -- Step B: `c4 = 1` from (5.1) at `R = -(N+8) S`
  have hc41 : nodes x.a 3 = 1 := by
    have : ((x.NP + 8) * x.S ^ 2) * (x.c4 - 1) = 0 := by
      simp only [Pt.V] at h51
      linear_combination h51 - (x.S + x.c4 * (x.R + (x.NP + 6) * x.S)) * ht
    exact sub_eq_zero.mp (c611_cancel (mul_ne_zero hN8 (pow_ne_zero 2 hS)) this)
  obtain ⟨w, hw, h0, h1, h2, h3, -⟩ := c611_uw x hPQ
  have hwS : w * (x.NP + 8) * x.S ≠ 0 := mul_ne_zero (mul_ne_zero hw hN8) hS
  have h6' : x.c6 - 1 ≠ 0 := sub_ne_zero.mpr h6
  -- `Y1 = w (R + (N+8) S) = 0`, so `X1 = B7 a76 a65 a54 D4 = 0`
  have hX1 : X1 x.a x.Bv x.Dv = 0 := by
    rw [e1]; simp only [Y1, h0, h1]; linear_combination w * ht
  unfold X1 at hX1
  have hX1' : (x.Bv 6 * x.a 6 5) * x.a 5 4 * (x.a 4 3 * x.Dv 3) = 0 := by linear_combination hX1
  rcases mul_eq_zero.mp hX1' with hX | hb
  · rcases mul_eq_zero.mp hX with ha | hc
    · -- `B7 a76 = 0`: `Y8 ∝ c5 - 1`, then `Y2 + Y3 - Y5 ∝ (c6 - 1)(N+4)`
      have z8 : X8 x.a x.Bv x.Dv = 0 := by
        unfold X8
        linear_combination ((nodes x.a 5 - nodes x.a 4) * (x.a 5 3 * x.Dv 3 + x.a 5 4 * x.Dv 4)) * ha
      have e8 := (row8 hcat hB hD hBz hDz).symm.trans z8
      simp only [Y8, h0, h1, h2] at e8
      have hc51 : nodes x.a 4 = 1 := by
        have : (w * (x.NP + 8) * x.S) * (x.c5 - 1) = 0 := by
          linear_combination e8 - w * (4 - x.c5 * (x.NP + 8)) * ht
        exact sub_eq_zero.mp (c611_cancel hwS this)
      have z2 : X2 x.a x.Bv x.Dv = 0 := by unfold X2; rw [hc51, hc41]; ring
      have z3 : X3 x.a x.Bv x.Dv = 0 := by unfold X3; rw [hc51, hc41]; ring
      have z5 : X5 x.a x.Bv x.Dv = 0 := by unfold X5; rw [hc51, hc41]; ring
      have e2 := (row2 hcat hB hD hBz hDz).symm.trans z2
      have e3' := (row3 hcat hB hD hBz hDz).symm.trans z3
      have e5 := (row5 hcat hB hD hBz hDz).symm.trans z5
      simp only [Y2, Y3, Y5, h0, h1, h2, h3, hc41, h7'] at e2 e3' e5
      have : (w * (x.NP + 8) * x.S * (x.NP + 4)) * (x.c6 - 1) = 0 := by
        linear_combination -e2 - e3' + e5 + ((x.c6 - 1) * w * (x.NP + 8) * (x.NP + 4)) * ht
      exact h6' (c611_cancel (mul_ne_zero hwS hN4) this)
    · -- `a65 = 0`: `X22 = X23 = 0`, so `Y22 = Y23 = 0`, contradicting `Q̄ ≠ 0`
      have z22 : X22 x.a (Bvec x.a x.b (Bbar x.n θ1 θ2)) x.Dv = 0 := by unfold X22; rw [hc]; ring
      have z23 : X23 x.a (Bvec x.a x.b (Bbar x.n θ1 θ2)) x.Dv = 0 := by unfold X23; rw [hc]; ring
      have f22 := e22.symm.trans z22
      have f23 := e23.symm.trans z23
      rw [hc41] at f23
      by_cases hP : x.P = 0
      · obtain ⟨hN, -⟩ := c611_uP0 x hP
        have ht' : x.R + ((x.n : K) + 7) * x.S = 0 := by rw [hN] at ht; linear_combination ht
        have : -2 * x.S * ifac x.n 8 = 0 := by
          linear_combination ((x.n : K) + 3) * f22 + f23
            - (((x.n : K) + 6) * ((1 + Pb * ((x.n : K) + 8) + Qb * ((x.n : K) + 7) * ((x.n : K) + 8))
                * ifac x.n 8)
              - (((x.n : K) + 8) + Pb * ((x.n : K) + 7) * ((x.n : K) + 8)
                + Qb * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8) * ht'
        exact mul_ne_zero (mul_ne_zero (by norm_num) hS) hz this
      · have hQ : x.Q = 0 := (mul_eq_zero.mp hPQ).resolve_left hP
        obtain ⟨hN, -⟩ := c611_uQ0 x hP hQ
        have ht' : x.R + ((x.n : K) + 8) * x.S = 0 := by rw [hN] at ht; linear_combination ht
        have : (-2 * ((x.n : K) + 7) * ((x.n : K) + 8) * x.S * ifac x.n 8) * Qb = 0 := by
          linear_combination ((x.n : K) + 4) * f22 + f23
            - (((x.n : K) + 7) * ((1 + Pb * ((x.n : K) + 8) + Qb * ((x.n : K) + 7) * ((x.n : K) + 8))
                * ifac x.n 8)
              - (((x.n : K) + 8) + Pb * ((x.n : K) + 7) * ((x.n : K) + 8)
                + Qb * ((x.n : K) + 6) * ((x.n : K) + 7) * ((x.n : K) + 8)) * ifac x.n 8) * ht'
        exact hQb (c611_cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (c611_cast_ne x.n 6 (by norm_num))) (c611_cast_ne x.n 7 (by norm_num))) hS) hz) this)
  · -- `a54 D4 = 0`: `Y4 ∝ c6 - 1`
    have z4 : X4 x.a x.Bv x.Dv = 0 := by
      unfold X4
      linear_combination ((x.Bv 5 * x.a 5 4 + x.Bv 6 * x.a 6 4) * (nodes x.a 4 - nodes x.a 5)) * hb
    have e4 := (row4 hcat hB hD hBz hDz).symm.trans z4
    simp only [Y4, h0, h1, h2] at e4
    have : (w * (x.NP + 8) * x.S) * (x.c6 - 1) = 0 := by
      linear_combination e4 - w * (4 - x.c6 * (x.NP + 8)) * ht
    exact h6' (c611_cancel hwS this)

end RK.B85
