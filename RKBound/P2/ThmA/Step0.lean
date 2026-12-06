module

public import RKBound.B85.Main
public import RKBound.P2.Red
public import RKBound.P2.Left
public import RKBound.P2.ThmA.System

@[expose] public section

/-!
# Thm A (part d), setup: Step 0 facts, bridges to part e, generic tools

Blueprint `notes/p2d_thmA_steps123_blueprint.md` §3 (A0a, A0b, A0c, A0k specialized), with interface
fix 19 (E5): node A0h (`two_peel`) and lem:66 are not needed and are omitted.

0-based indices: proof.tex stage i is Lean index i − 1 (`b 10` = b_11, `nodes a 10` = c_11).
Helper lemmas added by proof agents must carry the prefix `d0_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D0

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- **A0a.** If `b_11 = 0`, the first 10 stages are a point of Cat_n(8,10). -/
theorem cat_8_10_of_b_zero {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hb : b 10 = 0) :
    Cat n 8 10 a b :=
  IsG.dropLast h hb

/-- **A0b.** A point of Cat_n(8,11) is irreducible (lem:red and Butcher 1985). -/
theorem irred_11 {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) : Irred a 11 := by
  by_contra hI
  obtain ⟨a', b', h'⟩ := cat_red h hI
  exact RK.B85.butcher1985_holds n a' b' h'

/-- **A0c.** `b_11 ≠ 0` (A0a and Butcher 1985). -/
theorem b10_ne_zero {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) : b 10 ≠ 0 :=
  fun hb => RK.B85.butcher1985_holds n a b (cat_8_10_of_b_zero h hb)

omit [CharZero K] in
/-- Bridge to part e: `LmomA` is part a's `Lmom`. -/
theorem Lmom_eq_LmomA (N : ℕ) (f : K[X]) : Lmom N f = LmomA N f := rfl

theorem d0_polyJ_C_mul_X_pow (c : K) (k : ℕ) :
    polyJ (C c * X ^ k) = C (c / ((k : K) + 1)) * X ^ (k + 1) := by
  rw [← smul_eq_C_mul, map_smul, polyJ_X_pow, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  congr 2
  field_simp

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
/-- Bridge to part e: J²h of each family. -/
theorem polyJ_polyJ_hFam (x : K) (fam : FamA) : polyJ (polyJ (hFam x fam)) = hJ2Fam x fam := by
  cases fam
  · have e : hFam x .geo = C 2 * X ^ 3 - C (3 * x) * X ^ 2 + C (x ^ 2) * X ^ 1 := by
      simp only [hFam, map_mul, map_pow, C_ofNat]; ring
    rw [e, map_add, map_sub, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow,
      map_add, map_sub, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow]
    simp only [hJ2Fam]
    congr 1
    · congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
    · congr 1 <;> congr 1 <;> push_cast <;> ring
  · have e : hFam x .m4 = C 1 * X ^ 2 - C x * X ^ 1 := by simp only [hFam, map_one]; ring
    rw [e, map_sub, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow, map_sub, d0_polyJ_C_mul_X_pow,
      d0_polyJ_C_mul_X_pow]
    simp only [hJ2Fam]; congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
  · have e : hFam x .m1 = C 1 * X ^ 3 - C x * X ^ 2 := by simp only [hFam, map_one]; ring
    rw [e, map_sub, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow, map_sub, d0_polyJ_C_mul_X_pow,
      d0_polyJ_C_mul_X_pow]
    simp only [hJ2Fam]; congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring

/-- The polynomial `α t + β t² + γ t³` (an element of T_2). -/
def cub3 (α β γ : K) : K[X] := C α * X + C β * X ^ 2 + C γ * X ^ 3

omit [CharZero K] in
/-- Right polynomials of length ≤ 2 lie in T_2 = span{t, t², t³}. -/
theorem cubic_decomp {a : Tab K} {v : Vec K} {hh : K[X]} (hR : IsRight a 2 v hh) :
    hh = cub3 (hh.coeff 1) (hh.coeff 2) (hh.coeff 3) := by
  have h0 := hR.coeff_zero
  have hd := hR.natDegree_le
  unfold cub3
  ext k
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | rfl | hk
  · simp [h0]
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have : k ≠ 1 := by omega
    have : k ≠ 2 := by omega
    have : k ≠ 3 := by omega
    simp [*, eq_comm]

/-- The three moment equations of lem:hforms for `h = α t + β t² + γ t³` against the weight
`q ω_ν` (`∫ r h`, `∫ r t h`, `∫ r Jh` with r = q ω_ν). -/
theorem lin_eqs (ν : ℕ) (q : K[X]) (α β γ : K) :
    Lmom ν (q * cub3 α β γ) = α * momR ν q 1 + β * momR ν q 2 + γ * momR ν q 3 ∧
    Lmom ν (q * (X * cub3 α β γ)) = α * momR ν q 2 + β * momR ν q 3 + γ * momR ν q 4 ∧
    Lmom ν (q * polyJ (cub3 α β γ)) =
      α * momR ν q 2 / 2 + β * momR ν q 3 / 3 + γ * momR ν q 4 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : q * cub3 α β γ = C α * (q * X ^ 1) + C β * (q * X ^ 2) + C γ * (q * X ^ 3) := by
      unfold cub3; ring
    rw [e, map_add, map_add, Lmom_C_mul, Lmom_C_mul, Lmom_C_mul]
    rfl
  · have e : q * (X * cub3 α β γ) = C α * (q * X ^ 2) + C β * (q * X ^ 3) + C γ * (q * X ^ 4) := by
      unfold cub3; ring
    rw [e, map_add, map_add, Lmom_C_mul, Lmom_C_mul, Lmom_C_mul]
    rfl
  · have e : polyJ (cub3 α β γ) =
        C (α / ((1 : ℕ) + 1 : K)) * X ^ (1 + 1) + C (β / ((2 : ℕ) + 1 : K)) * X ^ (2 + 1) +
          C (γ / ((3 : ℕ) + 1 : K)) * X ^ (3 + 1) := by
      unfold cub3
      rw [show C α * (X : K[X]) = C α * X ^ 1 by rw [pow_one], map_add, map_add, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow, d0_polyJ_C_mul_X_pow]
    have e' : q * polyJ (cub3 α β γ) = C (α / 2) * (q * X ^ 2) + C (β / 3) * (q * X ^ 3) +
        C (γ / 4) * (q * X ^ 4) := by
      rw [e]; push_cast; norm_num; ring
    rw [e', map_add, map_add, Lmom_C_mul, Lmom_C_mul, Lmom_C_mul, ← momR_def, ← momR_def,
      ← momR_def]
    ring

omit [CharZero K] in
/-- **A0k instance** (eq:leftid with disjoint supports; used by A1f, A2e1, A3a). A left vector
of order 5 supported on stages 1..5 (Lean 0..4) and a right combination of length ≤ 2 vanishing
on stages 1..5 give `∫ q h ω_ν = ∫ q t h ω_ν = ∫ q Jh ω_ν = 0`. -/
theorem orth3 {ν : ℕ} {q : K[X]} {a : Tab K} {u v : Vec K} {hh : K[X]}
    (hG : IsG (momR ν q) 5 11 a u) (hu : ∀ i, 5 ≤ i → i ≤ 10 → u i = 0)
    (hR : IsRight a 2 v hh) (hv : ∀ i ≤ 4, v i = 0) :
    Lmom ν (q * hh) = 0 ∧ Lmom ν (q * (X * hh)) = 0 ∧ Lmom ν (q * polyJ hh) = 0 := by
  have hd : ∀ w : Vec K, (∀ i ≤ 4, w i = 0) → dot 11 u w = 0 := by
    intro w hw
    unfold dot
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h4 : i ≤ 4
    · rw [hw i h4, mul_zero]
    · rw [hu i (by omega) (by omega), zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pair_right_momR hG hR (by norm_num)]
    exact hd v hv
  · rw [← pair_right_momR hG hR.mulC (by norm_num)]
    refine hd _ fun i hi => ?_
    simp only [RK.mulC, hv i hi, mul_zero]
  · rw [← pair_right_momR hG hR.mulA (by norm_num)]
    refine hd _ fun i hi => ?_
    simp only [RK.mulA]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hv j (by omega), mul_zero]

end RK.ThmA.D0
