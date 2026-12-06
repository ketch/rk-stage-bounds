module

public import RKBound.B85.Rows1
public import RKBound.B85.Rows2
public import RKBound.B85.Rows3
public import RKBound.B85.AuxVec

/-!
# Butcher (1985), cases 12-16 (stubs)

`RS = 0` (blueprint §4, cases 12-16; Butcher pp. 536-540). `K = x.KR` (`n` if `S = 0`, `n - 1` if
`R = 0`; an element of the field), `W2 = x.W2`, and (6.1) is `(1 - c7) W2 + PQ = 0`
(`= w1 + c7 w2` with Butcher's `w1 = W2 + PQ`, `w2 = -W2`). In case 16 also `N = x.NP`.
Interfaces `notes/b85_interfaces.md`.

Case 12 is split into `case12_split` (the rank-one `M`) and `case12_Dstar` (`D*`, `AuxVec.lean`);
case 16 into `case16_split`, `case16_c45`, `case16_c67`, `case16_Bstar` (`B*` and (6.7)) and
`case16_final` (`B̄`, `D̄`, (6.8)-(6.10)). `case12` and `case16` are proved from these.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K] [CharZero K]

/-! ## Helpers (prefix `c1216_`)

Algebraic lemmas over free variables; the case lemmas collect the row identities and call them.
Certificates computed with sympy (`u_k`, `ū_k` as polynomials times `f = ifac n 8`). -/

theorem c1216_uu0 (n : ℕ) (P Q : K) : uu n P Q 0 = P * ifac n 8 + Q * ifac n 7 := rfl
theorem c1216_uu1 (n : ℕ) (P Q : K) : uu n P Q 1 = P * ifac n 7 + Q * ifac n 6 := rfl
theorem c1216_uu2 (n : ℕ) (P Q : K) : uu n P Q 2 = P * ifac n 6 + Q * ifac n 5 := rfl
theorem c1216_uu3 (n : ℕ) (P Q : K) : uu n P Q 3 = P * ifac n 5 + Q * ifac n 4 := rfl
theorem c1216_uu4 (n : ℕ) (P Q : K) : uu n P Q 4 = P * ifac n 4 + Q * ifac n 3 := rfl
theorem c1216_ub0 (n : ℕ) (P Q : K) :
    ubar n P Q 0 = ifac n 8 + P * ifac n 7 + Q * ifac n 6 := rfl
theorem c1216_ub1 (n : ℕ) (P Q : K) :
    ubar n P Q 1 = ifac n 7 + P * ifac n 6 + Q * ifac n 5 := rfl
theorem c1216_ub2 (n : ℕ) (P Q : K) :
    ubar n P Q 2 = ifac n 6 + P * ifac n 5 + Q * ifac n 4 := rfl

/-- Unfold the `Y`-column and the moments into polynomials times `ifac n 8`. -/
syntax "c1216_ev" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| c1216_ev $[$l:location]?) =>
    `(tactic| simp only [Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10, Y13, Y16, Y22, Y24, Y25, Y26, Y28,
      c1216_uu0, c1216_uu1, c1216_uu2, c1216_uu3, c1216_uu4, c1216_ub0, c1216_ub1, c1216_ub2,
      ifac_7, ifac_6, ifac_5, ifac_4, ifac_3] $[$l:location]?)

/-- Close `a₁ * ⋯ * a_k ≠ 0` from hypotheses `a_i ≠ 0` (and numerals). -/
macro "c1216_nz" : tactic =>
  `(tactic| ((repeat' (first | apply mul_ne_zero | apply pow_ne_zero)) <;>
    first | assumption | norm_num))

theorem c1216_n2 (n : ℕ) : (n : K) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
theorem c1216_n3 (n : ℕ) : (n : K) + 3 ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by omega)
theorem c1216_n6 (n : ℕ) : (n : K) + 6 ≠ 0 := by exact_mod_cast (show n + 6 ≠ 0 by omega)
theorem c1216_n7 (n : ℕ) : (n : K) + 7 ≠ 0 := by exact_mod_cast (show n + 7 ≠ 0 by omega)
theorem c1216_n8 (n : ℕ) : (n : K) + 8 ≠ 0 := by exact_mod_cast (show n + 8 ≠ 0 by omega)

theorem c1216_cl {a b : K} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := (mul_eq_zero.mp h).resolve_left ha
theorem c1216_cr {a b : K} (h : a * b = 0) (hb : b ≠ 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_right hb

/-- `u0 = u1 = 0` forces `Q = 0`. -/
theorem c1216_uu_01 (n : ℕ) (P Q : K) (h0 : uu n P Q 0 = 0) (h1 : uu n P Q 1 = 0) : Q = 0 := by
  have hf := ifac_ne_zero (K := K) n 8
  have h8 := c1216_n8 (K := K) n
  rw [c1216_uu0, ifac_7] at h0
  rw [c1216_uu1, ifac_7, ifac_6] at h1
  exact c1216_cl (show (((n : K) + 8) * ifac n 8) * Q = 0 by linear_combination ((n : K) + 8) * h0 - h1)
    (mul_ne_zero h8 hf)

/-- `u1 = u2 = 0` forces `Q = 0`. -/
theorem c1216_uu_12 (n : ℕ) (P Q : K) (h1 : uu n P Q 1 = 0) (h2 : uu n P Q 2 = 0) : Q = 0 := by
  have hf := ifac_ne_zero (K := K) n 8
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  rw [c1216_uu1, ifac_7, ifac_6] at h1
  rw [c1216_uu2, ifac_6, ifac_5] at h2
  exact c1216_cl (show (((n : K) + 7) * ((n : K) + 8) * ifac n 8) * Q = 0 by
    linear_combination ((n : K) + 7) * h1 - h2) (by c1216_nz)

theorem c1216_RS (x : Pt K) (h : x.R * x.S = 0) :
    (x.R = 0 ∧ x.S ≠ 0) ∨ (x.S = 0 ∧ x.R ≠ 0) := by
  by_cases hR : x.R = 0
  · exact Or.inl ⟨hR, (DCase.RS_ne x.hkD).resolve_left (not_not.mpr hR)⟩
  · exact Or.inr ⟨(mul_eq_zero.mp h).resolve_left hR, hR⟩

theorem c1216_PQ (x : Pt K) (h : x.P * x.Q = 0) :
    (x.P = 0 ∧ x.Q ≠ 0) ∨ (x.Q = 0 ∧ x.P ≠ 0) := by
  by_cases hP : x.P = 0
  · exact Or.inl ⟨hP, (BCase.PQ_ne x.hkB).resolve_left (not_not.mpr hP)⟩
  · exact Or.inr ⟨(mul_eq_zero.mp h).resolve_left hP, hP⟩

/-! ### Rows for a point -/

section rowsPt
variable (x : Pt K)

theorem c1216_r1 : X1 x.a x.Bv x.Dv = Y1 (uu x.n x.P x.Q) x.R x.S :=
  row1 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r2 : X2 x.a x.Bv x.Dv = Y2 (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 :=
  row2 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r3 : X3 x.a x.Bv x.Dv = Y3 (uu x.n x.P x.Q) x.R x.S x.c4 :=
  row3 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r4 : X4 x.a x.Bv x.Dv = Y4 (uu x.n x.P x.Q) x.R x.S x.c6 :=
  row4 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r5 : X5 x.a x.Bv x.Dv = Y5 (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 :=
  row5 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r6 : X6 x.a x.Bv x.Dv = Y6 (uu x.n x.P x.Q) x.R x.S x.c7 :=
  row6 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r7 : X7 x.a x.Bv x.Dv = Y7 (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 :=
  row7 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)
theorem c1216_r8 : X8 x.a x.Bv x.Dv = Y8 (uu x.n x.P x.Q) x.R x.S x.c5 :=
  row8 x.cat (BCase.good x.n x.a x.b x.kB) (DCase.good x.n x.a x.kD)
    (BCase.zero x.n x.a x.b x.kB x.hkB) (DCase.zero x.a x.kD x.hkD)

end rowsPt

/-! ### Butcher's `M` when `RS = 0` -/

theorem c1216_Mbil_S0 (n : ℕ) (P Q R p q : K) :
    Mbil (uu n P Q) R 0 p q = ((n : K) + 8) * ifac n 8 ^ 2 * R ^ 2 * p *
      ((1 - q) * (P ^ 2 + 2 * ((n : K) + 7) * P * Q + ((n : K) + 7) * ((n : K) + 8) * Q ^ 2)
        + P * Q) := by
  simp only [Mbil, c1216_uu0, c1216_uu1, c1216_uu2, c1216_uu3, ifac_7, ifac_6, ifac_5, ifac_4]
  ring

theorem c1216_Mbil_R0 (n : ℕ) (P Q S p q : K) :
    Mbil (uu n P Q) 0 S p q = ((n : K) + 7) * ((n : K) + 8) ^ 2 * ifac n 8 ^ 2 * S ^ 2 * p *
      ((1 - q) * (P ^ 2 + 2 * ((n : K) - 1 + 7) * P * Q
        + ((n : K) - 1 + 7) * ((n : K) - 1 + 8) * Q ^ 2) + P * Q) := by
  simp only [Mbil, c1216_uu0, c1216_uu1, c1216_uu2, c1216_uu3, ifac_7, ifac_6, ifac_5, ifac_4]
  ring

/-- With `RS = 0`: `[1 p] M [1 q]^T = κ p ((1-q) W2 + PQ)`, `κ ≠ 0` (Butcher's
`M = (R+S)²/((8+K)!(7+K)!) [0;1][w1, w2]`). -/
theorem c1216_Mbil (x : Pt K) (hRS : x.R * x.S = 0) : ∃ κ : K, κ ≠ 0 ∧ ∀ p q : K,
    Mbil (uu x.n x.P x.Q) x.R x.S p q = κ * p * ((1 - q) * x.W2 + x.P * x.Q) := by
  have hf := ifac_ne_zero (K := K) x.n 8
  have h7 := c1216_n7 (K := K) x.n
  have h8 := c1216_n8 (K := K) x.n
  rcases c1216_RS x hRS with ⟨hR, hS⟩ | ⟨hS, hR⟩
  · refine ⟨((x.n : K) + 7) * ((x.n : K) + 8) ^ 2 * ifac x.n 8 ^ 2 * x.S ^ 2, by c1216_nz,
      fun p q => ?_⟩
    rw [Pt.W2, Pt.KR, ite_eq_left hR, hR, c1216_Mbil_R0]
  · refine ⟨((x.n : K) + 8) * ifac x.n 8 ^ 2 * x.R ^ 2, by c1216_nz, fun p q => ?_⟩
    rw [Pt.W2, Pt.KR, ite_eq_right hR, hS, c1216_Mbil_S0]

/-- `W2 ≠ 0` when exactly one of `P`, `Q` vanishes. -/
theorem c1216_W2_ne (x : Pt K) (hPQ : x.P * x.Q = 0) : x.W2 ≠ 0 := by
  rcases c1216_PQ x hPQ with ⟨hP, hQ⟩ | ⟨hQ, hP⟩
  · have hK : x.KR + 7 ≠ 0 ∧ x.KR + 8 ≠ 0 := by
      unfold Pt.KR
      split_ifs
      · exact ⟨by rw [show (x.n : K) - 1 + 7 = x.n + 6 by ring]; exact c1216_n6 _,
          by rw [show (x.n : K) - 1 + 8 = x.n + 7 by ring]; exact c1216_n7 _⟩
      · exact ⟨c1216_n7 _, c1216_n8 _⟩
    obtain ⟨hK7, hK8⟩ := hK
    have : (x.KR + 7) * (x.KR + 8) * x.Q ^ 2 ≠ 0 := by c1216_nz
    intro h; rw [Pt.W2, hP] at h; exact this (by linear_combination h)
  · intro h; rw [Pt.W2, hQ] at h; exact pow_ne_zero 2 hP (by linear_combination h)

/-! ### Algebra of the cases -/

/-- Case 12, `D*`: `J1 = J2 = J3 = 0` with `Q, c4 ≠ 0` force `δ = g = 0`. -/
theorem c1216_dstar (n : ℕ) (P Q R S c4 c7 d g : K) (hQ : Q ≠ 0) (hc4 : c4 ≠ 0)
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0))
    (eJ1 : -d * Y13 n R S c7 + g * Y9 n R S c4 c7 = 0)
    (eJ2 : -d * Y16 (uu n P Q) R S c7 + g * Y10 (uu n P Q) R S c4 c7 = 0)
    (eJ3 : -d * Y8 (uu n P Q) R S c7 + g * Y2 (uu n P Q) R S c4 c7 = 0) : d = 0 ∧ g = 0 := by
  have hf := ifac_ne_zero (K := K) n 8
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  c1216_ev at eJ1 eJ2 eJ3
  rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · have hd : d = 2 * g := by
      have h : (6 * S * ifac n 8 * ((n : K) + 8) * Q ^ 2) * (d - 2 * g) = 0 := by
        linear_combination -((Q ^ 2 * ((n : K) + 5) * ((n : K) + 6) + 2 * ((n : K) + 5) * Q * P
          + P ^ 2) * eJ1 + (-2 * ((n : K) + 5) * Q - P) * eJ3 + Q * eJ2)
      linear_combination c1216_cl h (by c1216_nz)
    subst hd
    have hg : g = 0 := c1216_cl (show (2 * S * c4 * ifac n 8 * ((n : K) + 7) * ((n : K) + 8) * Q)
      * g = 0 by linear_combination (((n : K) + 5) * Q + P) * eJ1 - eJ3) (by c1216_nz)
    subst hg
    exact ⟨by ring, rfl⟩
  · have hd : d = 3 * g := by
      have h : (8 * R * ifac n 8 * Q ^ 2) * (d - 3 * g) = 0 := by
        linear_combination -((Q ^ 2 * ((n : K) + 6) * ((n : K) + 7) + 2 * ((n : K) + 6) * Q * P
          + P ^ 2) * eJ1 + (-2 * ((n : K) + 6) * Q - P) * eJ3 + Q * eJ2)
      linear_combination c1216_cl h (by c1216_nz)
    subst hd
    have hg : g = 0 := c1216_cl (show (3 * R * c4 * ifac n 8 * ((n : K) + 8) * Q) * g = 0 by
      linear_combination (((n : K) + 6) * Q + P) * eJ1 - eJ3) (by c1216_nz)
    subst hg
    exact ⟨by ring, rfl⟩

/-- Case 12, end of the `D*` branch: `Y1 = Y3 = 0` with `Q, c4 ≠ 0` is impossible. -/
theorem c1216_y13 (n : ℕ) (P Q R S c4 : K) (hQ : Q ≠ 0) (hc4 : c4 ≠ 0)
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0))
    (e1 : 0 = Y1 (uu n P Q) R S) (e3 : 0 = Y3 (uu n P Q) R S c4) : False := by
  simp only [Y1, Y3] at e1 e3
  rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · have hu1 : uu n P Q 1 = 0 := c1216_cr (show uu n P Q 1 * S = 0 by linear_combination -e1) hS
    have hu2 : uu n P Q 2 = 0 := c1216_cr (show uu n P Q 2 * (c4 * S) = 0 by
      linear_combination e3 - 2 * e1) (mul_ne_zero hc4 hS)
    exact hQ (c1216_uu_12 n P Q hu1 hu2)
  · have hu0 : uu n P Q 0 = 0 := c1216_cr (show uu n P Q 0 * R = 0 by linear_combination -e1) hR
    have hu1 : uu n P Q 1 = 0 := c1216_cr (show uu n P Q 1 * (c4 * R) = 0 by
      linear_combination e3 - 3 * e1) (mul_ne_zero hc4 hR)
    exact hQ (c1216_uu_01 n P Q hu0 hu1)

/-- Case 13: `Y2 = Y3 = Y5 = 0` at `c4 = 0` give `c6 = c7`. -/
theorem c1216_c13 (n : ℕ) (P Q R S c4 c6 c7 : K) (hQ : Q ≠ 0)
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0)) (h4 : c4 = 0)
    (e2 : 0 = Y2 (uu n P Q) R S c4 c6) (e3 : 0 = Y3 (uu n P Q) R S c4)
    (e5 : 0 = Y5 (uu n P Q) R S c4 c7) : c6 = c7 := by
  subst h4
  simp only [Y2, Y3, Y5] at e2 e3 e5
  have k : (c6 - c7) * (3 * uu n P Q 1 * R + 2 * uu n P Q 2 * S) = 0 := by
    linear_combination e2 + e3 - e5
  rcases mul_eq_zero.mp k with hk | hz
  · exact sub_eq_zero.mp hk
  · exfalso
    rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
    · have hu2 : uu n P Q 2 = 0 := c1216_cr (show uu n P Q 2 * (2 * S) = 0 by
        linear_combination hz) (mul_ne_zero two_ne_zero hS)
      have hu1 : uu n P Q 1 = 0 := c1216_cr (show uu n P Q 1 * (8 * S) = 0 by
        linear_combination -e5 + c7 * hz) (by c1216_nz)
      exact hQ (c1216_uu_12 n P Q hu1 hu2)
    · have hu1 : uu n P Q 1 = 0 := c1216_cr (show uu n P Q 1 * (3 * R) = 0 by
        linear_combination hz) (by c1216_nz)
      have hu0 : uu n P Q 0 = 0 := c1216_cr (show uu n P Q 0 * (15 * R) = 0 by
        linear_combination -e5 + c7 * hz) (by c1216_nz)
      exact hQ (c1216_uu_01 n P Q hu0 hu1)

/-- Case 14: `Y9 = Y2 = Y10 = 0` (`Q ≠ 0`) is impossible (determinants `-72`, `-24`). -/
theorem c1216_c14 (n : ℕ) (P Q R S c4 c6 : K) (hQ : Q ≠ 0)
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0))
    (e9 : Y9 n R S c4 c6 = 0) (e2 : Y2 (uu n P Q) R S c4 c6 = 0)
    (e10 : Y10 (uu n P Q) R S c4 c6 = 0) : False := by
  have hf := ifac_ne_zero (K := K) n 8
  have h8 := c1216_n8 (K := K) n
  c1216_ev at e9 e2 e10
  rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · have h : (12 * S * ifac n 8 * ((n : K) + 8)) * Q ^ 2 = 0 := by
      linear_combination (Q ^ 2 * ((n : K) + 5) * ((n : K) + 6) + 2 * ((n : K) + 5) * Q * P
        + P ^ 2) * e9 + (-2 * ((n : K) + 5) * Q - P) * e2 + Q * e10
    exact pow_ne_zero 2 hQ (c1216_cl h (by c1216_nz))
  · have h : (24 * R * ifac n 8) * Q ^ 2 = 0 := by
      linear_combination (Q ^ 2 * ((n : K) + 6) * ((n : K) + 7) + 2 * ((n : K) + 6) * Q * P
        + P ^ 2) * e9 + (-2 * ((n : K) + 6) * Q - P) * e2 + Q * e10
    exact pow_ne_zero 2 hQ (c1216_cl h (by c1216_nz))

/-- Case 15 with `S = 0` (`K = n`). -/
theorem c1216_c15S (n : ℕ) (P Q R S Rb Sb c5 c6 c7 : K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hS : S = 0) (hR : R ≠ 0) (hc5 : c5 ≠ 0) (hSb : Sb ≠ 0)
    (e61 : (1 - c7) * (P ^ 2 + 2 * ((n : K) + 7) * P * Q + ((n : K) + 7) * ((n : K) + 8) * Q ^ 2)
      + P * Q = 0)
    (eE : Y6 (uu n P Q) R S c7 * Y24 (uu n P Q) Rb Sb = Y1 (uu n P Q) R S * Y25 (uu n P Q) Rb Sb c7)
    (hbr : Y1 (uu n P Q) R S = 0 → Y8 (uu n P Q) R S c5 = 0 ∨
      (Y4 (uu n P Q) R S c6 = 0 ∧ (c6 = c7 → Y7 (uu n P Q) R S c5 c7 = 0)) ∨
      (Y24 (uu n P Q) Rb Sb = 0 ∧ Y25 (uu n P Q) Rb Sb c7 = 0)) : False := by
  subst hS
  have hf := ifac_ne_zero (K := K) n 8
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  have hc7 : c7 - 1 ≠ 0 := by
    intro h
    have h1 : c7 = 1 := by linear_combination h
    rw [h1] at e61
    exact mul_ne_zero hP hQ (by linear_combination e61)
  c1216_ev at eE hbr
  have hP' : P + ((n : K) + 8) * Q = 0 := by
    have h : (2 * R * ifac n 8 ^ 2 * ((n : K) + 8) * Q * Sb * (c7 - 1) * ((n : K) + 7))
        * (P + ((n : K) + 8) * Q) = 0 := by
      linear_combination eE - R * ifac n 8 ^ 2 * ((n : K) + 8) * (Rb + 2 * ((n : K) + 7) * Sb) * e61
    exact c1216_cl h (by c1216_nz)
  have hPe : P = -(((n : K) + 8) * Q) := by linear_combination hP'
  subst hPe
  have hc70 : c7 = 0 := c1216_cl (show (Q ^ 2 * ((n : K) + 8)) * c7 = 0 by
    linear_combination -e61) (by c1216_nz)
  subst hc70
  rcases hbr (by ring) with hY8 | ⟨hY4, hY7⟩ | ⟨hY24, hY25⟩
  · exact (by c1216_nz : Q * R * c5 * ifac n 8 * ((n : K) + 8) ≠ 0) (by linear_combination hY8)
  · have hc6 : c6 = 0 := c1216_cl (show (Q * R * ifac n 8 * ((n : K) + 8)) * c6 = 0 by
      linear_combination hY4) (by c1216_nz)
    exact (by c1216_nz : 4 * Q * R * c5 * ifac n 8 * ((n : K) + 8) ≠ 0)
      (by linear_combination hY7 hc6)
  · exact (by c1216_nz : Q * ifac n 8 * ((n : K) + 8) * ((n : K) + 7) * Sb ≠ 0)
      (by linear_combination -2 * hY24 + hY25 / 2)

/-- Case 15 with `R = 0` (`K = n - 1`). -/
theorem c1216_c15R (n : ℕ) (P Q R S Rb Sb c5 c6 c7 : K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hR : R = 0) (hS : S ≠ 0) (hc5 : c5 ≠ 0)
    (e61 : (1 - c7) * (P ^ 2 + 2 * ((n : K) - 1 + 7) * P * Q
      + ((n : K) - 1 + 7) * ((n : K) - 1 + 8) * Q ^ 2) + P * Q = 0)
    (eE : Y6 (uu n P Q) R S c7 * Y24 (uu n P Q) Rb Sb = Y1 (uu n P Q) R S * Y25 (uu n P Q) Rb Sb c7)
    (hbr : Y1 (uu n P Q) R S = 0 → Y8 (uu n P Q) R S c5 = 0 ∨
      (Y4 (uu n P Q) R S c6 = 0 ∧ (c6 = c7 → Y7 (uu n P Q) R S c5 c7 = 0)) ∨
      (Y24 (uu n P Q) Rb Sb = 0 ∧ Y25 (uu n P Q) Rb Sb c7 = 0)) : False := by
  subst hR
  have hf := ifac_ne_zero (K := K) n 8
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  have hc7 : c7 - 1 ≠ 0 := by
    intro h
    have h1 : c7 = 1 := by linear_combination h
    rw [h1] at e61
    exact mul_ne_zero hP hQ (by linear_combination e61)
  c1216_ev at eE hbr
  have hP' : P + ((n : K) + 7) * Q = 0 := by
    have h : (2 * S * ifac n 8 ^ 2 * ((n : K) + 8) * Q * (c7 - 1)) * (P + ((n : K) + 7) * Q) = 0 := by
      linear_combination eE + S * ifac n 8 ^ 2 * ((n : K) + 8)
        * (1 - ((n : K) + 7) * ((n : K) + 8) * Sb) * e61
    exact c1216_cl h (by c1216_nz)
  have hPe : P = -(((n : K) + 7) * Q) := by linear_combination hP'
  subst hPe
  have hc70 : c7 = 0 := c1216_cl (show (Q ^ 2 * ((n : K) + 7)) * c7 = 0 by
    linear_combination -e61) (by c1216_nz)
  subst hc70
  rcases hbr (by ring) with hY8 | ⟨hY4, hY7⟩ | ⟨hY24, hY25⟩
  · exact (by c1216_nz : Q * S * c5 * ifac n 8 * ((n : K) + 7) * ((n : K) + 8) ≠ 0)
      (by linear_combination hY8)
  · have hc6 : c6 = 0 := c1216_cl (show (Q * S * ifac n 8 * ((n : K) + 7) * ((n : K) + 8)) * c6 = 0
      by linear_combination hY4) (by c1216_nz)
    exact (by c1216_nz : 3 * Q * S * c5 * ifac n 8 * ((n : K) + 7) * ((n : K) + 8) ≠ 0)
      (by linear_combination hY7 hc6)
  · exact (by c1216_nz : 2 * Q * ifac n 8 ≠ 0) (by linear_combination hY25 - 3 * hY24)

/-- Case 16, `c4 = c5 = 0`: `Y3 ≠ 0`. -/
theorem c1216_c16a (n : ℕ) (P Q R S c4 : K) (hPQ : (P = 0 ∧ Q ≠ 0) ∨ (Q = 0 ∧ P ≠ 0))
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0)) (h4 : c4 = 0)
    (e : 0 = Y3 (uu n P Q) R S c4) : False := by
  subst h4
  have hf := ifac_ne_zero (K := K) n 8
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  c1216_ev at e
  rcases hPQ with ⟨rfl, hQ⟩ | ⟨rfl, hP⟩ <;> rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · exact (by c1216_nz : 2 * Q * S * ifac n 8 * ((n : K) + 7) * ((n : K) + 8) ≠ 0)
      (by linear_combination -e)
  · exact (by c1216_nz : 3 * Q * R * ifac n 8 * ((n : K) + 8) ≠ 0) (by linear_combination -e)
  · exact (by c1216_nz : 2 * P * S * ifac n 8 * ((n : K) + 8) ≠ 0) (by linear_combination -e)
  · exact (by c1216_nz : 3 * P * R * ifac n 8 ≠ 0) (by linear_combination -e)

/-- Case 16, `c6 = c7 = 1`: `Y6 ≠ 0`. -/
theorem c1216_c16b (n : ℕ) (P Q R S c7 : K) (hPQ : (P = 0 ∧ Q ≠ 0) ∨ (Q = 0 ∧ P ≠ 0))
    (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0)) (h7 : c7 = 1)
    (e : 0 = Y6 (uu n P Q) R S c7) : False := by
  subst h7
  have hf := ifac_ne_zero (K := K) n 8
  have h2 := c1216_n2 (K := K) n
  have h3 := c1216_n3 (K := K) n
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  c1216_ev at e
  rcases hPQ with ⟨rfl, hQ⟩ | ⟨rfl, hP⟩ <;> rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · exact (by c1216_nz : Q * S * ifac n 8 * ((n : K) + 2) * ((n : K) + 7) * ((n : K) + 8) ≠ 0)
      (by linear_combination e)
  · exact (by c1216_nz : Q * R * ifac n 8 * ((n : K) + 2) * ((n : K) + 8) ≠ 0)
      (by linear_combination e)
  · exact (by c1216_nz : P * S * ifac n 8 * ((n : K) + 3) * ((n : K) + 8) ≠ 0)
      (by linear_combination e)
  · exact (by c1216_nz : P * R * ifac n 8 * ((n : K) + 3) ≠ 0) (by linear_combination e)

/-- Case 16, end: `X1X26 = X8X22` and `X1X28 = X22X24` (rows 1, 8, 22, 24, 26, 28) are
incompatible with `c5 Q̄ S̄ ≠ 0` (four sub-cases; `(6.9)` is not needed). -/
theorem c1216_c16f (n : ℕ) (P Q R S c5 Pb Qb Rb Sb : K)
    (hPQ : (P = 0 ∧ Q ≠ 0) ∨ (Q = 0 ∧ P ≠ 0)) (hRS : (R = 0 ∧ S ≠ 0) ∨ (S = 0 ∧ R ≠ 0))
    (hc5 : c5 ≠ 0) (hQb : Qb ≠ 0) (hSb : Sb ≠ 0)
    (E1 : Y1 (uu n P Q) R S * Y26 (ubar n Pb Qb) R S c5 =
      Y8 (uu n P Q) R S c5 * Y22 (ubar n Pb Qb) R S)
    (E3 : Y1 (uu n P Q) R S * Y28 (ubar n Pb Qb) Rb Sb =
      Y22 (ubar n Pb Qb) R S * Y24 (uu n P Q) Rb Sb) : False := by
  have hf := ifac_ne_zero (K := K) n 8
  have h6 := c1216_n6 (K := K) n
  have h7 := c1216_n7 (K := K) n
  have h8 := c1216_n8 (K := K) n
  c1216_ev at E1 E3
  rcases hPQ with ⟨rfl, hQ⟩ | ⟨rfl, hP⟩ <;> rcases hRS with ⟨rfl, hS⟩ | ⟨rfl, hR⟩
  · have hL : ((n : K) + 6) * ((n : K) + 7) * Qb - 1 = 0 := c1216_cl
      (show (Q * S ^ 2 * c5 * ifac n 8 ^ 2 * ((n : K) + 7) * ((n : K) + 8) ^ 2)
        * (((n : K) + 6) * ((n : K) + 7) * Qb - 1) = 0 by linear_combination E1) (by c1216_nz)
    exact (by c1216_nz : 2 * Q * S * ifac n 8 ^ 2 * ((n : K) + 8) ≠ 0)
      (by linear_combination Q * S * ifac n 8 ^ 2 * ((n : K) + 8) * ((n : K) + 8)
        * (((n : K) + 6) * ((n : K) + 7) * Sb - 1) * hL + ((n : K) + 6) * E3)
  · have hL : ((n : K) + 7) * ((n : K) + 8) * Qb - 1 = 0 := c1216_cl
      (show (Q * R ^ 2 * c5 * ifac n 8 ^ 2 * ((n : K) + 8))
        * (((n : K) + 7) * ((n : K) + 8) * Qb - 1) = 0 by linear_combination E1) (by c1216_nz)
    exact (by c1216_nz : 2 * Q * R * ifac n 8 ^ 2 * ((n : K) + 8) * Sb ≠ 0)
      (by linear_combination Q * R * ifac n 8 ^ 2 * ((n : K) + 8)
        * (Rb + 2 * ((n : K) + 6) * Sb) * hL + E3)
  · have hL : Pb + 2 * ((n : K) + 6) * Qb = 0 := c1216_cl
      (show (P * S ^ 2 * c5 * ifac n 8 ^ 2 * ((n : K) + 7) * ((n : K) + 8) ^ 2)
        * (Pb + 2 * ((n : K) + 6) * Qb) = 0 by linear_combination E1) (by c1216_nz)
    exact (by c1216_nz : 2 * P * S * ifac n 8 ^ 2 * ((n : K) + 8) * Qb ≠ 0)
      (by linear_combination P * S * ifac n 8 ^ 2 * ((n : K) + 8)
        * (((n : K) + 7) * ((n : K) + 8) * Sb - 1) * hL + E3)
  · have hL : Pb + 2 * ((n : K) + 7) * Qb = 0 := c1216_cl
      (show (P * R ^ 2 * c5 * ifac n 8 ^ 2 * ((n : K) + 8))
        * (Pb + 2 * ((n : K) + 7) * Qb) = 0 by linear_combination E1) (by c1216_nz)
    exact (by c1216_nz : 2 * P * R * ifac n 8 ^ 2 * ((n : K) + 8) * ((n : K) + 7) * Qb * Sb ≠ 0)
      (by linear_combination P * R * ifac n 8 ^ 2 * ((n : K) + 8)
        * (Rb + 2 * ((n : K) + 7) * Sb) * hL + E3)

/-- **Case 12, split**: `M = (R+S)²/((8+K)!(7+K)!) [0; 1] [w1, w2]` with `w1 + w2 = PQ ≠ 0`, so
`c4(w1 + c6w2) = c4(w1 + c7w2) = c5(w1 + c7w2) = 0` and `w2 ≠ 0` when `c4 ≠ 0`. -/
theorem case12_split (x : Pt K) (h : x.Hyp12) :
    (x.c4 = 0 ∧ x.c5 = 0) ∨ (x.c4 = 0 ∧ x.c5 ≠ 0 ∧ (1 - x.c7) * x.W2 + x.P * x.Q = 0) ∨
      (x.c4 ≠ 0 ∧ x.c6 = x.c7) := by
  obtain ⟨hP, hQ, hRS⟩ := h
  obtain ⟨κ, hκ, hM⟩ := c1216_Mbil x hRS
  have m1 : Mbil (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 = 0 := by
    rw [← Y_bil1, ← c1216_r1 x, ← c1216_r2 x, ← c1216_r3 x, ← c1216_r4 x]
    unfold X1 X2 X3 X4; ring
  have m2 : Mbil (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 = 0 := by
    rw [← Y_bil2, ← c1216_r1 x, ← c1216_r5 x, ← c1216_r3 x, ← c1216_r6 x]
    unfold X1 X5 X3 X6; ring
  have m3 : Mbil (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 = 0 := by
    rw [← Y_bil3, ← c1216_r1 x, ← c1216_r7 x, ← c1216_r6 x, ← c1216_r8 x]
    unfold X1 X7 X6 X8; ring
  rw [hM] at m1 m2 m3
  have hPQ : x.P * x.Q ≠ 0 := mul_ne_zero hP hQ
  by_cases h4 : x.c4 = 0
  · by_cases h5 : x.c5 = 0
    · exact Or.inl ⟨h4, h5⟩
    · exact Or.inr (Or.inl ⟨h4, h5, c1216_cl m3 (mul_ne_zero hκ h5)⟩)
  · refine Or.inr (Or.inr ⟨h4, ?_⟩)
    have a1 := c1216_cl m1 (mul_ne_zero hκ h4)
    have a2 := c1216_cl m2 (mul_ne_zero hκ h4)
    have hW : x.W2 ≠ 0 := by
      intro hW; apply hPQ; rw [hW] at a1; linear_combination a1
    have : (x.c7 - x.c6) * x.W2 = 0 := by linear_combination a1 - a2
    exact (sub_eq_zero.mp (c1216_cr this hW)).symm

/-- **Case 12, `D*`**: with `c4 ≠ 0`, `c6 = c7`, `c4 ≠ c5`: `D*` (`Dstar12`, `case12_Dst_moment`,
`case12_Dst_index`) gives `t1 = t2 = t3 = 0` (`Q ≠ 0`), hence `R* = S* = 0`, `a54 D4 = 0`,
`D5 = 0`, `X1 = X3 = 0`, and `Y1 = Y3 = 0` force `c4 = 0`. -/
theorem case12_Dstar (x : Pt K) (h : x.Hyp12) (h4 : x.c4 ≠ 0) (h67 : x.c6 = x.c7)
    (h45 : x.c4 ≠ x.c5) : False := by
  obtain ⟨hP, hQ, hRS⟩ := h
  have hB := BCase.good x.n x.a x.b x.kB
  have hD := DCase.good x.n x.a x.kD
  have hBz := BCase.zero x.n x.a x.b x.kB x.hkB
  have hDz := DCase.zero x.a x.kD x.hkD
  obtain ⟨m1, m2, m3⟩ := case12_Dst_moment x.cat hB hD ((nodes x.a 4 - nodes x.a 3) * x.Dv 4)
    (x.a 4 3 * x.Dv 3) (nodes x.a 3) (nodes x.a 6)
  obtain ⟨i1, i2, i3⟩ := case12_Dst_index x.a x.b hBz hDz h67.symm
  have j1 : -((nodes x.a 4 - nodes x.a 3) * x.Dv 4) * Y13 x.n x.R x.S x.c7
      + x.a 4 3 * x.Dv 3 * Y9 x.n x.R x.S x.c4 x.c7 = 0 := m1.symm.trans i1
  have j2 : -((nodes x.a 4 - nodes x.a 3) * x.Dv 4) * Y16 (uu x.n x.P x.Q) x.R x.S x.c7
      + x.a 4 3 * x.Dv 3 * Y10 (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 = 0 := m2.symm.trans i2
  have j3 : -((nodes x.a 4 - nodes x.a 3) * x.Dv 4) * Y8 (uu x.n x.P x.Q) x.R x.S x.c7
      + x.a 4 3 * x.Dv 3 * Y2 (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 = 0 := m3.symm.trans i3
  obtain ⟨hd, hg⟩ := c1216_dstar x.n x.P x.Q x.R x.S x.c4 x.c7 _ _ hQ h4 (c1216_RS x hRS) j1 j2 j3
  have hD5 : x.Dv 4 = 0 := c1216_cl hd (sub_ne_zero.mpr (Ne.symm h45))
  have e1 := c1216_r1 x
  have e3 := c1216_r3 x
  have z1 : X1 x.a x.Bv x.Dv = 0 := by
    unfold X1; linear_combination x.Bv 6 * x.a 6 5 * x.a 5 4 * hg
  have z3 : X3 x.a x.Bv x.Dv = 0 := by
    unfold X3; rw [hD5]; ring
  rw [z1] at e1
  rw [z3] at e3
  exact c1216_y13 x.n x.P x.Q x.R x.S x.c4 hQ h4 (c1216_RS x hRS) e1 e3

/-- **Case 12** (proved from `case12_split`, `case12_Dstar`). -/
public theorem case12 (x : Pt K) (h : x.Hyp12) : x.Hyp13 ∨ x.Hyp14 ∨ x.Hyp15 := by
  rcases case12_split x h with ⟨h4, h5⟩ | ⟨h4, h5, h61⟩ | ⟨h4, h67⟩
  · exact Or.inl ⟨h, h4, h5⟩
  · exact Or.inr (Or.inr ⟨h, h4, h5, h61⟩)
  · by_cases h45 : x.c4 = x.c5
    · exact Or.inr (Or.inl ⟨h, h45, h67⟩)
    · exact (case12_Dstar x h h4 h67 h45).elim

/-- **Case 13**: `c4 = c5 = 0`; `Y5 = K0 + c7K1`, `Y2 + Y3 = K0 + c6K1` with `K1 ≠ 0`, so
`c6 = c7`. -/
public theorem case13 (x : Pt K) (h : x.Hyp13) : x.Hyp14 := by
  obtain ⟨h12, h4, h5⟩ := h
  refine ⟨h12, by rw [h4, h5], ?_⟩
  have e2 := c1216_r2 x
  have e3 := c1216_r3 x
  have e5 := c1216_r5 x
  have h4' : nodes x.a 3 = 0 := h4
  have h5' : nodes x.a 4 = 0 := h5
  have z2 : X2 x.a x.Bv x.Dv = 0 := by unfold X2; rw [h4', h5']; ring
  have z3 : X3 x.a x.Bv x.Dv = 0 := by unfold X3; rw [h4', h5']; ring
  have z5 : X5 x.a x.Bv x.Dv = 0 := by unfold X5; rw [h4', h5']; ring
  rw [z2] at e2
  rw [z3] at e3
  rw [z5] at e5
  exact c1216_c13 x.n x.P x.Q x.R x.S x.c4 x.c6 x.c7 h12.2.1 (c1216_RS x h12.2.2) h4 e2 e3 e5

/-- **Case 14**: rows 2, 9, 10: `(Y9, G1, G2) = (R+S)·scale·(matrix)·(1, -(c4+c6), c4c6)` with
determinant `-72` (`S = 0`) or `-24` (`R = 0`); uses `Q ≠ 0`. -/
public theorem case14 (x : Pt K) (h : x.Hyp14) : False := by
  obtain ⟨⟨hP, hQ, hRS⟩, h45, h67⟩ := h
  have hB := BCase.good x.n x.a x.b x.kB
  have hD := DCase.good x.n x.a x.kD
  have hBz := BCase.zero x.n x.a x.b x.kB x.hkB
  have hDz := DCase.zero x.a x.kD x.hkD
  have e9 : Y9 x.n x.R x.S x.c4 x.c6 = 0 := row9 x.cat hD hDz h45.symm h67.symm
  have e10 : Y10 (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 = 0 :=
    row10 x.cat hB hD hBz hDz h45.symm h67.symm
  have h54 : nodes x.a 4 = nodes x.a 3 := h45.symm
  have e2 : Y2 (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 = 0 := by
    rw [← c1216_r2 x]; unfold X2; rw [h54]; ring
  exact c1216_c14 x.n x.P x.Q x.R x.S x.c4 x.c6 hQ (c1216_RS x hRS) e9 e2 e10

/-- **Case 15**: `D̄` (`exists_phi`, `D̄_4 = 0` since `c4 = 0`); rows 1, 4-8, 24, 25;
`X6X24 = X1X25`; with (6.1) and `c7 ≠ 1` (from (6.1), as `PQ ≠ 0`): `P = -(K+8)Q`, `c7 = 0`; then
each factor of `X1 = 0` is contradictory. -/
public theorem case15 (x : Pt K) (h : x.Hyp15) : False := by
  obtain ⟨⟨hP, hQ, hRS⟩, h4, h5, h61⟩ := h
  obtain ⟨φ₁, φ₂, hφ⟩ := exists_phi x.a
  have hB := BCase.good x.n x.a x.b x.kB
  have hBz := BCase.zero x.n x.a x.b x.kB x.hkB
  have hDb := Dbar_good (K := K) x.n φ₁ φ₂
  have hDbz := Dbar_zero x.a hφ
  have hDbz4 := Dbar_zero4 x.a φ₁ φ₂ h4
  have hSb : (Dbar φ₁ φ₂).S ≠ 0 := Dbar_S_ne hφ.1 hφ.2.1
  have r24 : X24 x.a x.Bv (Dvec x.a (Dbar φ₁ φ₂)) =
      Y24 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S := row24 x.cat hB hDb hBz hDbz hDbz4
  have r25 : X25 x.a x.Bv (Dvec x.a (Dbar φ₁ φ₂)) =
      Y25 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S x.c7 :=
    row25 x.cat hB hDb hBz hDbz hDbz4
  have r1 := c1216_r1 x
  have r4 := c1216_r4 x
  have r6 := c1216_r6 x
  have r7 := c1216_r7 x
  have r8 := c1216_r8 x
  have eE : Y6 (uu x.n x.P x.Q) x.R x.S x.c7 * Y24 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S
      = Y1 (uu x.n x.P x.Q) x.R x.S * Y25 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S x.c7 := by
    rw [← r6, ← r24, ← r1, ← r25]; unfold X6 X24 X1 X25; ring
  have hbr : Y1 (uu x.n x.P x.Q) x.R x.S = 0 → Y8 (uu x.n x.P x.Q) x.R x.S x.c5 = 0 ∨
      (Y4 (uu x.n x.P x.Q) x.R x.S x.c6 = 0 ∧
        (x.c6 = x.c7 → Y7 (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 = 0)) ∨
      (Y24 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S = 0 ∧
        Y25 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S x.c7 = 0) := by
    intro hY1
    rw [← r1] at hY1
    unfold X1 at hY1
    have hY7 : x.c6 = x.c7 → Y7 (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 = 0 := by
      intro h67
      have h67' : nodes x.a 5 = nodes x.a 6 := h67
      rw [← r7]; unfold X7; rw [h67']; ring
    rcases mul_eq_zero.mp hY1 with h1 | hD4
    · rcases mul_eq_zero.mp h1 with h1 | ha43
      · rcases mul_eq_zero.mp h1 with h1 | ha54
        · left; rw [← r8]; unfold X8; rw [h1]; ring
        · right; right
          exact ⟨by rw [← r24]; unfold X24; rw [ha54]; ring,
            by rw [← r25]; unfold X25; rw [ha54]; ring⟩
      · exact Or.inr (Or.inl ⟨by rw [← r4]; unfold X4; rw [ha43]; ring, hY7⟩)
    · exact Or.inr (Or.inl ⟨by rw [← r4]; unfold X4; rw [hD4]; ring, hY7⟩)
  rcases c1216_RS x hRS with ⟨hR, hS⟩ | ⟨hS, hR⟩
  · have e61 : (1 - x.c7) * (x.P ^ 2 + 2 * ((x.n : K) - 1 + 7) * x.P * x.Q
        + ((x.n : K) - 1 + 7) * ((x.n : K) - 1 + 8) * x.Q ^ 2) + x.P * x.Q = 0 := by
      rw [Pt.W2, Pt.KR, ite_eq_left hR] at h61; exact h61
    exact c1216_c15R x.n x.P x.Q x.R x.S _ _ x.c5 x.c6 x.c7 hP hQ hR hS h5 e61 eE hbr
  · have e61 : (1 - x.c7) * (x.P ^ 2 + 2 * ((x.n : K) + 7) * x.P * x.Q
        + ((x.n : K) + 7) * ((x.n : K) + 8) * x.Q ^ 2) + x.P * x.Q = 0 := by
      rw [Pt.W2, Pt.KR, ite_eq_right hR] at h61; exact h61
    exact c1216_c15S x.n x.P x.Q x.R x.S _ _ x.c5 x.c6 x.c7 hP hQ hS hR h5 hSb e61 eE hbr

/-- **Case 16, split**: `M = C [0 0; 1 -1]`, `C ≠ 0`, so `c4(1-c6) = c4(1-c7) = c5(1-c7) = 0`. -/
theorem case16_split (x : Pt K) (h : x.Hyp16) :
    (x.c4 = 0 ∧ x.c5 = 0) ∨ (x.c6 = 1 ∧ x.c7 = 1) ∨
      (x.c4 = 0 ∧ x.c5 ≠ 0 ∧ x.c6 ≠ 1 ∧ x.c7 = 1) := by
  obtain ⟨hPQ, hRS⟩ := h
  obtain ⟨κ, hκ, hM⟩ := c1216_Mbil x hRS
  have hW := c1216_W2_ne x hPQ
  have m1 : Mbil (uu x.n x.P x.Q) x.R x.S x.c4 x.c6 = 0 := by
    rw [← Y_bil1, ← c1216_r1 x, ← c1216_r2 x, ← c1216_r3 x, ← c1216_r4 x]
    unfold X1 X2 X3 X4; ring
  have m2 : Mbil (uu x.n x.P x.Q) x.R x.S x.c4 x.c7 = 0 := by
    rw [← Y_bil2, ← c1216_r1 x, ← c1216_r5 x, ← c1216_r3 x, ← c1216_r6 x]
    unfold X1 X5 X3 X6; ring
  have m3 : Mbil (uu x.n x.P x.Q) x.R x.S x.c5 x.c7 = 0 := by
    rw [← Y_bil3, ← c1216_r1 x, ← c1216_r7 x, ← c1216_r6 x, ← c1216_r8 x]
    unfold X1 X7 X6 X8; ring
  rw [hM] at m1 m2 m3
  have a1 : x.c4 * (1 - x.c6) = 0 := c1216_cr (show (x.c4 * (1 - x.c6)) * (κ * x.W2) = 0 by
    linear_combination m1 - κ * x.c4 * hPQ) (mul_ne_zero hκ hW)
  have a2 : x.c4 * (1 - x.c7) = 0 := c1216_cr (show (x.c4 * (1 - x.c7)) * (κ * x.W2) = 0 by
    linear_combination m2 - κ * x.c4 * hPQ) (mul_ne_zero hκ hW)
  have a3 : x.c5 * (1 - x.c7) = 0 := c1216_cr (show (x.c5 * (1 - x.c7)) * (κ * x.W2) = 0 by
    linear_combination m3 - κ * x.c5 * hPQ) (mul_ne_zero hκ hW)
  by_cases h4 : x.c4 = 0
  · by_cases h5 : x.c5 = 0
    · exact Or.inl ⟨h4, h5⟩
    · have h7 : x.c7 = 1 := by
        have := (mul_eq_zero.mp a3).resolve_left h5; linear_combination -this
      by_cases h6 : x.c6 = 1
      · exact Or.inr (Or.inl ⟨h6, h7⟩)
      · exact Or.inr (Or.inr ⟨h4, h5, h6, h7⟩)
  · have h6 : x.c6 = 1 := by
      have := (mul_eq_zero.mp a1).resolve_left h4; linear_combination -this
    have h7 : x.c7 = 1 := by
      have := (mul_eq_zero.mp a2).resolve_left h4; linear_combination -this
    exact Or.inr (Or.inl ⟨h6, h7⟩)

/-- **Case 16, `c4 = c5 = 0`**: `X3 = 0` but `Y3 ≠ 0`. -/
theorem case16_c45 (x : Pt K) (h : x.Hyp16) (h4 : x.c4 = 0) (h5 : x.c5 = 0) : False := by
  have e3 := c1216_r3 x
  have h4' : nodes x.a 3 = 0 := h4
  have h5' : nodes x.a 4 = 0 := h5
  have z3 : X3 x.a x.Bv x.Dv = 0 := by unfold X3; rw [h4', h5']; ring
  rw [z3] at e3
  exact c1216_c16a x.n x.P x.Q x.R x.S x.c4 (c1216_PQ x h.1) (c1216_RS x h.2) h4 e3

/-- **Case 16, `c6 = c7 = 1`**: `X6 = 0` but `Y6 ∝ (N+3) ≠ 0`. -/
theorem case16_c67 (x : Pt K) (h : x.Hyp16) (h6 : x.c6 = 1) (h7 : x.c7 = 1) : False := by
  have e6 := c1216_r6 x
  have h6' : nodes x.a 5 = 1 := h6
  have h7' : nodes x.a 6 = 1 := h7
  have z6 : X6 x.a x.Bv x.Dv = 0 := by unfold X6; rw [h6', h7']; ring
  rw [z6] at e6
  exact c1216_c16b x.n x.P x.Q x.R x.S x.c7 (c1216_PQ x h.1) (c1216_RS x h.2) h7 e6

-- The statement's hypotheses on `c4`, `c6`, `c7` are not needed by this proof.
set_option linter.unusedVariables false in
/-- **Case 16, `B*`**: if none of `c8, c9, c10` is `1`, the B-case is F (`Pt.kB_eq_F`);
`B* = Bst16` has `B*_9 = B*_10 = 0` (`case16_Bst_zero`), (6.7) vanishes at the index layer
(`case16_G_index`) and its moment value is `c5(1-c10)²(1-c8)(R+S)²/((K+6)!(K+7)!) ≠ 0`
(`case16_G_moment`, `case16_G_prod`). -/
theorem case16_Bstar (x : Pt K) (h : x.Hyp16) (h4 : x.c4 = 0) (h5 : x.c5 ≠ 0) (h6 : x.c6 ≠ 1)
    (h7 : x.c7 = 1) : x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1 := by
  by_contra hc
  have h8' : 1 - nodes x.a 7 ≠ 0 := sub_ne_zero.mpr (fun e => hc (Or.inl e.symm))
  have h10' : 1 - nodes x.a 9 ≠ 0 := sub_ne_zero.mpr (fun e => hc (Or.inr (Or.inr e.symm)))
  have h5' : nodes x.a 4 ≠ 0 := h5
  have hF := x.kB_eq_F h.1 hc
  have hk := x.hkB
  rw [hF] at hk
  obtain ⟨h89, h99⟩ := case16_Bst_zero x.n x.a x.b hk.2
  have hDz := DCase.zero x.a x.kD x.hkD
  have hI := case16_G_index (Dv := x.Dv) x.a h89 h99 hDz
  obtain ⟨g1, g2, g3, g4⟩ :=
    case16_G_moment x.cat (DCase.good x.n x.a x.kD) (nodes x.a 4) (nodes x.a 7)
  rw [vec_omul] at g1 g2 g3 g4
  have g1' : dot 10 (Bst16 x.n x.a x.b) (vec x.a (opG1 (nodes x.a 4) (nodes x.a 7)) x.Dv) =
      (1 - nodes x.a 9) * gG1 (x.n : K) x.R x.S (nodes x.a 4) (nodes x.a 7) * ifac x.n 8 := g1
  have g2' : dot 10 (Bst16 x.n x.a x.b) (vec x.a opG2 x.Dv) =
      (1 - nodes x.a 9) * gG2 (x.n : K) x.R x.S * ifac x.n 8 := g2
  have g3' : dot 10 (Bst16 x.n x.a x.b) (vec x.a (opG3 (nodes x.a 7)) x.Dv) =
      (1 - nodes x.a 9) * gG3 (x.n : K) x.R x.S (nodes x.a 7) * ifac x.n 8 := g3
  have g4' : dot 10 (Bst16 x.n x.a x.b) (vec x.a (opG4 (nodes x.a 4)) x.Dv) =
      (1 - nodes x.a 9) * gG4 (x.n : K) x.R x.S (nodes x.a 4) * ifac x.n 8 := g4
  rw [g1', g2', g3', g4'] at hI
  have hp := case16_G_prod (x.n : K) x.R x.S (nodes x.a 4) (nodes x.a 7)
  have key : (1 - nodes x.a 9) ^ 2 * ifac x.n 8 ^ 2 * ((1 - nodes x.a 7) * ((x.n : K) + 7)
      * ((x.n : K) + 8) ^ 2 * (nodes x.a 4 * (x.R ^ 2 + 2 * x.R * x.S * ((x.n : K) + 6)
        + x.S ^ 2 * ((x.n : K) + 6) * ((x.n : K) + 7)) + x.R * x.S)) = 0 := by
    linear_combination hI - (1 - nodes x.a 9) ^ 2 * ifac x.n 8 ^ 2 * hp
  have hf := ifac_ne_zero (K := K) x.n 8
  have n6 := c1216_n6 (K := K) x.n
  have n7 := c1216_n7 (K := K) x.n
  have n8 := c1216_n8 (K := K) x.n
  rcases c1216_RS x h.2 with ⟨hR, hS⟩ | ⟨hS, hR⟩
  · rw [hR] at key
    exact (by c1216_nz : (1 - nodes x.a 9) ^ 2 * ifac x.n 8 ^ 2 * (1 - nodes x.a 7)
      * ((x.n : K) + 7) * ((x.n : K) + 8) ^ 2 * nodes x.a 4 * x.S ^ 2 * ((x.n : K) + 6)
      * ((x.n : K) + 7) ≠ 0) (by linear_combination key)
  · rw [hS] at key
    exact (by c1216_nz : (1 - nodes x.a 9) ^ 2 * ifac x.n 8 ^ 2 * (1 - nodes x.a 7)
      * ((x.n : K) + 7) * ((x.n : K) + 8) ^ 2 * nodes x.a 4 * x.R ^ 2 ≠ 0)
      (by linear_combination key)

-- The statement's hypotheses on `c4`, `c6`, `c7` are not needed by this proof.
set_option linter.unusedVariables false in
/-- **Case 16, end**: `B̄` (`exists_theta`), `D̄` (`exists_phi`); `X1X26 = X8X22`,
`X1X27 = X4X24`, `X1X28 = X22X24` give (6.8), (6.9) and the corrected (6.10), incompatible with
`Q̄ S̄ ≠ 0` (blueprint §4 case 16). -/
theorem case16_final (x : Pt K) (h : x.Hyp16) (h4 : x.c4 = 0) (h5 : x.c5 ≠ 0) (h6 : x.c6 ≠ 1)
    (h7 : x.c7 = 1) (hc : x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1) : False := by
  obtain ⟨hPQ, hRS⟩ := h
  obtain ⟨θ₁, θ₂, hθ⟩ := exists_theta x.a hc
  obtain ⟨φ₁, φ₂, hφ⟩ := exists_phi x.a
  have hB := BCase.good x.n x.a x.b x.kB
  have hD := DCase.good x.n x.a x.kD
  have hBz := BCase.zero x.n x.a x.b x.kB x.hkB
  have hDz := DCase.zero x.a x.kD x.hkD
  have hBb := Bbar_good (K := K) x.n θ₁ θ₂
  have hBbz := Bbar_zero x.n x.a x.b hθ
  have hBbz7 := Bbar_zero7 x.n x.a x.b θ₁ θ₂ h7
  have hDb := Dbar_good (K := K) x.n φ₁ φ₂
  have hDbz := Dbar_zero x.a hφ
  have hDbz4 := Dbar_zero4 x.a φ₁ φ₂ h4
  have r1 := c1216_r1 x
  have r8 := c1216_r8 x
  have r22 : X22 x.a (Bvec x.a x.b (Bbar x.n θ₁ θ₂)) x.Dv =
      Y22 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) x.R x.S :=
    row22 x.cat hBb hD hBbz hBbz7 hDz
  have r26 : X26 x.a (Bvec x.a x.b (Bbar x.n θ₁ θ₂)) x.Dv =
      Y26 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) x.R x.S x.c5 :=
    row26 x.cat hBb hD hBbz hBbz7 hDz
  have r24 : X24 x.a x.Bv (Dvec x.a (Dbar φ₁ φ₂)) =
      Y24 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S := row24 x.cat hB hDb hBz hDbz hDbz4
  have r28 : X28 x.a (Bvec x.a x.b (Bbar x.n θ₁ θ₂)) (Dvec x.a (Dbar φ₁ φ₂)) =
      Y28 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S :=
    row28 x.cat hBb hDb hBbz hBbz7 hDbz hDbz4
  have E1 : Y1 (uu x.n x.P x.Q) x.R x.S
        * Y26 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) x.R x.S x.c5 =
      Y8 (uu x.n x.P x.Q) x.R x.S x.c5
        * Y22 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) x.R x.S := by
    rw [← r1, ← r26, ← r8, ← r22]; unfold X1 X26 X8 X22; ring
  have E3 : Y1 (uu x.n x.P x.Q) x.R x.S
        * Y28 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S =
      Y22 (ubar x.n (Bbar x.n θ₁ θ₂).P (Bbar x.n θ₁ θ₂).Q) x.R x.S
        * Y24 (uu x.n x.P x.Q) (Dbar φ₁ φ₂).R (Dbar φ₁ φ₂).S := by
    rw [← r1, ← r28, ← r22, ← r24]; unfold X1 X28 X22 X24; ring
  exact c1216_c16f x.n x.P x.Q x.R x.S x.c5 _ _ _ _ (c1216_PQ x hPQ) (c1216_RS x hRS) h5
    (Bbar_Q_ne x.n hθ.1 hθ.2.1) (Dbar_S_ne hφ.1 hφ.2.1) E1 E3

/-- **Case 16** (proved from the parts). -/
public theorem case16 (x : Pt K) (h : x.Hyp16) : False := by
  rcases case16_split x h with ⟨h4, h5⟩ | ⟨h6, h7⟩ | ⟨h4, h5, h6, h7⟩
  · exact case16_c45 x h h4 h5
  · exact case16_c67 x h h6 h7
  · exact case16_final x h h4 h5 h6 h7 (case16_Bstar x h h4 h5 h6 h7)

end RK.B85
