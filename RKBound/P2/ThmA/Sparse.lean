module

public import RKBound.P2.ThmA.Bridge
public import RKBound.P2.Cert.Exceptional
public import RKBound.Gen.Hankel

/-!
# Thm A Step 4: the sparse families (blueprint part e, E1, nodes S1–S13)

Family `m4` ↔ d = 1 (h = t(t − x)), family `m1` ↔ d = 2 (h = t²(t − x)). In both, `MomNorm` says
ψ ⊥ P_2 for the weight t^d (1 − t)^n, so ψ is a multiple of the orthogonal cubic
`cub d` = lcm · π_d (Appendix A):

* `cub1 n t = 24 − 36(n+5)t + 12(n+5)(n+6)t² − (n+5)(n+6)(n+7)t³`,
* `cub2 n t = 60 − 60(n+6)t + 15(n+6)(n+7)t² − (n+6)(n+7)(n+8)t³`.

Chain: ψ = a3·cub/lc (S2), a3 ≠ 0 (S3), y is a root of cub and y ≠ 0 (S4), the overlap is
F(y)·Q0 with Q0 ≠ 0 (S5, S6), so y = 2x (d = 1) resp. 3y = 5x (d = 2) (S7). Then (R1): x is also a
root (S9), and the two-root resultant 192 f(n) resp. 960 e(n) (S10, Appendix A) is ≠ 0; (R2)/(R3):
a Bézout identity with right side 6(a+1)² resp. 144(a+1)² (S8). Row (R4) no longer exists
(interface fix 19), so S12 and "y ≠ 1" are dropped.

All statements were checked by `scripts/p2stub_e_check.py` (log `p2stub_e_check.log`, 0 failures).
Certificates: `scripts/p2e_sparse_certs.json` (S8: `R23_d*`, S9: `R1_d*`, S10: `res_d*`) and
`scripts/p2e_sparse.log` (S2). All are small: `linear_combination` (prototype 0.3 s).

Helper names in this file: prefix `sp_`.
-/

open Polynomial

noncomputable section

namespace RK.ThmA.Sp

open RK.ThmA

variable {K : Type*} [Field K]

/-- P_1(n, t) = 24·π_1(t), the orthogonal cubic for t(1−t)^n with value 24 at 0. -/
def cub1 (n t : K) : K :=
  24 - 36 * (n + 5) * t + 12 * (n + 5) * (n + 6) * t ^ 2 - (n + 5) * (n + 6) * (n + 7) * t ^ 3

/-- P_2(n, t) = 60·π_2(t), the orthogonal cubic for t²(1−t)^n with value 60 at 0. -/
def cub2 (n t : K) : K :=
  60 - 60 * (n + 6) * t + 15 * (n + 6) * (n + 7) * t ^ 2 - (n + 6) * (n + 7) * (n + 8) * t ^ 3

theorem cub1_zero (n : K) : cub1 n 0 = 24 := by simp [cub1]

theorem cub2_zero (n : K) : cub2 n 0 = 60 := by simp [cub2]

variable [CharZero K]

/-! ## Helpers (prefix `peS_`): moments as multiples of `catMom n 8` -/

theorem peS_cm (n j k N : ℕ) (h : j + k ≤ N) :
    (catMom (n + j) k : K) = catMom n N * ((k.factorial : K) / (N.factorial : K) *
      ∏ l ∈ Finset.Ico (j + k + 2) (N + 2), ((n : K) + l)) := by
  have hN : (n + N + 1).factorial =
      (n + j + k + 1).factorial * ∏ l ∈ Finset.Ico (j + k + 2) (N + 2), (n + l) := by
    induction N, h using Nat.le_induction with
    | base => simp [Nat.add_assoc]
    | succ N hN ih =>
      rw [Finset.prod_Ico_succ_top (by omega), show n + (N + 1) + 1 = (n + N + 1) + 1 by ring,
        Nat.factorial_succ, ih]
      ring
  have hP : (∏ l ∈ Finset.Ico (j + k + 2) (N + 2), ((n : K) + l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => by
      have : 0 < l := by simp at hl; omega
      exact_mod_cast (by omega : n + l ≠ 0)
  have hc : ((n + N + 1).factorial : K) =
      ((n + j + k + 1).factorial : K) * ∏ l ∈ Finset.Ico (j + k + 2) (N + 2), ((n : K) + l) := by
    rw [hN]; push_cast; rfl
  have hf1 : ((n + j + k + 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : ((N).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold catMom
  rw [hc]
  field_simp

theorem peS_cm0 (n k N : ℕ) (h : k ≤ N) :
    (catMom n k : K) = catMom n N * ((k.factorial : K) / (N.factorial : K) *
      ∏ l ∈ Finset.Ico (k + 2) (N + 2), ((n : K) + l)) := by
  simpa using peS_cm (K := K) n 0 k N (by omega)

omit [CharZero K] in
theorem peS_Ladd (N : ℕ) (p q : K[X]) : LmomA N (p + q) = LmomA N p + LmomA N q :=
  map_add _ _ _

theorem peS_W (n : ℕ) : (catMom n 8 : K) ≠ 0 := by
  unfold catMom
  exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
    (by exact_mod_cast Nat.factorial_ne_zero _)

theorem peS_c0 (n : ℕ) : (catMom n 0 : K) = catMom n 8 * (1 / 40320 * (((n : K) + 2) * ((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 0 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c1 (n : ℕ) : (catMom n 1 : K) = catMom n 8 * (1 / 40320 * (((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 1 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c2 (n : ℕ) : (catMom n 2 : K) = catMom n 8 * (2 / 40320 * (((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 2 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c3 (n : ℕ) : (catMom n 3 : K) = catMom n 8 * (6 / 40320 * (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 3 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c4 (n : ℕ) : (catMom n 4 : K) = catMom n 8 * (24 / 40320 * (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 4 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c5 (n : ℕ) : (catMom n 5 : K) = catMom n 8 * (120 / 40320 * (((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 5 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c6 (n : ℕ) : (catMom n 6 : K) = catMom n 8 * (720 / 40320 * (((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm0 n 6 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_c7 (n : ℕ) : (catMom n 7 : K) = catMom n 8 * (5040 / 40320 * (((n : K) + 9))) := by
  rw [peS_cm0 n 7 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d0 (n : ℕ) : (catMom (n + 1) 0 : K) = catMom n 8 * (1 / 40320 * (((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 0 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d1 (n : ℕ) : (catMom (n + 1) 1 : K) = catMom n 8 * (1 / 40320 * (((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 1 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d2 (n : ℕ) : (catMom (n + 1) 2 : K) = catMom n 8 * (2 / 40320 * (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 2 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d3 (n : ℕ) : (catMom (n + 1) 3 : K) = catMom n 8 * (6 / 40320 * (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 3 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d4 (n : ℕ) : (catMom (n + 1) 4 : K) = catMom n 8 * (24 / 40320 * (((n : K) + 7) * ((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 4 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d5 (n : ℕ) : (catMom (n + 1) 5 : K) = catMom n 8 * (120 / 40320 * (((n : K) + 8) * ((n : K) + 9))) := by
  rw [peS_cm n 1 5 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_d6 (n : ℕ) : (catMom (n + 1) 6 : K) = catMom n 8 * (720 / 40320 * (((n : K) + 9))) := by
  rw [peS_cm n 1 6 8 (by norm_num)]
  congr 1
  simp only [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  push_cast
  ring

theorem peS_rel_m4 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m4) :
    -(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a0 - a3 * (24) = 0 ∧ -(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a1 - a3 * (-36 * (n : K) - 180) = 0 ∧ -(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a2 - a3 * (12 * (n : K) ^ 2 + 132 * (n : K) + 360) = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hM
  rw [show (X * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 1 + C (a1) * X ^ 2 + C (a2) * X ^ 3 + C (a3) * X ^ 4 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h1
  rw [show (X ^ 2 * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 2 + C (a1) * X ^ 3 + C (a2) * X ^ 4 + C (a3) * X ^ 5 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h2
  rw [show (X ^ 3 * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 3 + C (a1) * X ^ 4 + C (a2) * X ^ 5 + C (a3) * X ^ 6 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h3
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h1 h2 h3
  have hW := peS_W (K := K) n
  refine ⟨?_, ?_, ?_⟩
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 8) * ((n : K) + 9)) * (-(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a0 - a3 * (24))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (-241920) * h1 + (161280 * m + 806400) * h2 + (-20160 * m ^ 2 - 221760 * m - 604800) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 8) * (n + 9) : ℕ) ≠ 0 by positivity))
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 8) * ((n : K) + 9)) * (-(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a1 - a3 * (-36 * (n : K) - 180))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (161280 * m + 806400) * h1 + (-141120 * m ^ 2 - 1310400 * m - 3024000) * h2 + (20160 * m ^ 3 + 302400 * m ^ 2 + 1491840 * m + 2419200) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 8) * (n + 9) : ℕ) ≠ 0 by positivity))
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 8) * ((n : K) + 9)) * (-(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a2 - a3 * (12 * (n : K) ^ 2 + 132 * (n : K) + 360))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (-20160 * m ^ 2 - 221760 * m - 604800) * h1 + (20160 * m ^ 3 + 302400 * m ^ 2 + 1491840 * m + 2419200) * h2 + (-3360 * m ^ 4 - 67200 * m ^ 3 - 500640 * m ^ 2 - 1646400 * m - 2016000) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 8) * (n + 9) : ℕ) ≠ 0 by positivity))

theorem peS_rel_m1 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m1) :
    -(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a0 - a3 * (60) = 0 ∧ -(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a1 - a3 * (-60 * (n : K) - 360) = 0 ∧ -(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a2 - a3 * (15 * (n : K) ^ 2 + 195 * (n : K) + 630) = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := hM
  rw [show (X ^ 2 * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 2 + C (a1) * X ^ 3 + C (a2) * X ^ 4 + C (a3) * X ^ 5 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h1
  rw [show (X ^ 3 * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 3 + C (a1) * X ^ 4 + C (a2) * X ^ 5 + C (a3) * X ^ 6 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h2
  rw [show (X ^ 4 * psiA a0 a1 a2 a3 : K[X]) = C (a0) * X ^ 4 + C (a1) * X ^ 5 + C (a2) * X ^ 6 + C (a3) * X ^ 7 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h3
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h1 h2 h3
  have hW := peS_W (K := K) n
  refine ⟨?_, ?_, ?_⟩
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 9)) * (-(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a0 - a3 * (60))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (-201600) * h1 + (100800 * m + 604800) * h2 + (-10080 * m ^ 2 - 131040 * m - 423360) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 9) : ℕ) ≠ 0 by positivity))
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 9)) * (-(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a1 - a3 * (-60 * (n : K) - 360))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (100800 * m + 604800) * h1 + (-60480 * m ^ 2 - 685440 * m - 1935360) * h2 + (6720 * m ^ 3 + 120960 * m ^ 2 + 719040 * m + 1411200) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 9) : ℕ) ≠ 0 by positivity))
  · have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 9)) * (-(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a2 - a3 * (15 * (n : K) ^ 2 + 195 * (n : K) + 630))) = 0 := by
      generalize (catMom n 8 : K) = W at h1 h2 h3 ⊢
      generalize (n : K) = m at h1 h2 h3 ⊢
      linear_combination (-10080 * m ^ 2 - 131040 * m - 423360) * h1 + (6720 * m ^ 3 + 120960 * m ^ 2 + 719040 * m + 1411200) * h2 + (-840 * m ^ 4 - 20160 * m ^ 3 - 180600 * m ^ 2 - 715680 * m - 1058400) * h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hW)).resolve_left
      (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 9) : ℕ) ≠ 0 by positivity))

/-! ## S1–S4: ψ is a multiple of the orthogonal cubic -/

/-- S1+S2 (d = 1): `lc_1 · ψ(t) = a3 · P_1(n, t)` for all t, lc_1 = −(n+5)(n+6)(n+7).
Proof: three cleared moment equations (E0.2) and `linear_combination` with the λ_ij of
`p2e_sparse.log` (denominator 12(n+1)(n+2)). -/
theorem psi_line_m4 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m4) (t : K) :
    -(((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) =
      a3 * cub1 (n : K) t := by
  obtain ⟨e0, e1, e2⟩ := peS_rel_m4 n x a0 a1 a2 a3 hM
  unfold cub1
  linear_combination e0 + t * e1 + t ^ 2 * e2

/-- S1+S2 (d = 2): `lc_2 · ψ(t) = a3 · P_2(n, t)`, lc_2 = −(n+6)(n+7)(n+8). -/
theorem psi_line_m1 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m1) (t : K) :
    -(((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) =
      a3 * cub2 (n : K) t := by
  obtain ⟨e0, e1, e2⟩ := peS_rel_m1 n x a0 a1 a2 a3 hM
  unfold cub2
  linear_combination e0 + t * e1 + t ^ 2 * e2

/-- S3 (d = 1): a3 ≠ 0 (otherwise ψ = 0 by S2, contradicting `LmomA n (X^4 ψ) = 1`). -/
theorem a3_ne_m4 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m4) :
    a3 ≠ 0 := by
  intro h3
  have hl : (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) ≠ 0 := by
    exact_mod_cast (show ((n + 5) * (n + 6) * (n + 7) : ℕ) ≠ 0 by positivity)
  obtain ⟨e0, e1, e2⟩ := peS_rel_m4 n x a0 a1 a2 a3 hM
  have h4 := hM.2.2.2
  subst h3
  have z0 : a0 = 0 := (mul_eq_zero.1 (show (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a0 = 0 by linear_combination -e0)).resolve_left hl
  have z1 : a1 = 0 := (mul_eq_zero.1 (show (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a1 = 0 by linear_combination -e1)).resolve_left hl
  have z2 : a2 = 0 := (mul_eq_zero.1 (show (((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)) * a2 = 0 by linear_combination -e2)).resolve_left hl
  subst z0 z1 z2
  simp [psiA] at h4

/-- S3 (d = 2): a3 ≠ 0 (otherwise ψ = 0, contradicting `LmomA n (X ψ) = 1`). -/
theorem a3_ne_m1 (n : ℕ) (x a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m1) :
    a3 ≠ 0 := by
  intro h3
  have hl : (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) ≠ 0 := by
    exact_mod_cast (show ((n + 6) * (n + 7) * (n + 8) : ℕ) ≠ 0 by positivity)
  obtain ⟨e0, e1, e2⟩ := peS_rel_m1 n x a0 a1 a2 a3 hM
  have h4 := hM.1
  subst h3
  have z0 : a0 = 0 := (mul_eq_zero.1 (show (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a0 = 0 by linear_combination -e0)).resolve_left hl
  have z1 : a1 = 0 := (mul_eq_zero.1 (show (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a1 = 0 by linear_combination -e1)).resolve_left hl
  have z2 : a2 = 0 := (mul_eq_zero.1 (show (((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)) * a2 = 0 by linear_combination -e2)).resolve_left hl
  subst z0 z1 z2
  simp [psiA] at h4

/-- S4 (d = 1): y is a root of P_1 and y ≠ 0 (P_1(n, 0) = 24). -/
theorem y_root_m4 (n : ℕ) (x y a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m4)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0) : cub1 (n : K) y = 0 ∧ y ≠ 0 := by
  have ha3 := a3_ne_m4 n x a0 a1 a2 a3 hM
  have hl := psi_line_m4 n x a0 a1 a2 a3 hM y
  rw [hy, mul_zero] at hl
  have hc : cub1 (n : K) y = 0 := (mul_eq_zero.1 hl.symm).resolve_left ha3
  refine ⟨hc, fun h0 => ?_⟩
  rw [h0, cub1_zero] at hc
  norm_num at hc

/-- S4 (d = 2): y is a root of P_2 and y ≠ 0 (P_2(n, 0) = 60). -/
theorem y_root_m1 (n : ℕ) (x y a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m1)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0) : cub2 (n : K) y = 0 ∧ y ≠ 0 := by
  have ha3 := a3_ne_m1 n x a0 a1 a2 a3 hM
  have hl := psi_line_m1 n x a0 a1 a2 a3 hM y
  rw [hy, mul_zero] at hl
  have hc : cub2 (n : K) y = 0 := (mul_eq_zero.1 hl.symm).resolve_left ha3
  refine ⟨hc, fun h0 => ?_⟩
  rw [h0, cub2_zero] at hc
  norm_num at hc

/-! ## S5–S7: eq:ratio -/

omit [CharZero K] in
/-- S6 (any d): if ψ ⊥ P_2 for t^d (1−t)^n and ψ(y) = 0, then for every cubic F,
`L_n(t^d q_y F) = F(y) · L_n(t^d q_y)`. Polynomial identity (blueprint erratum F3):
q_y (F − F(y)) = (ψ − ψ(y)) D_F with D_F = (F − F(y))/(t − y) ∈ P_2. -/
theorem divdiff (n d : ℕ) (a0 a1 a2 a3 y F0 F1 F2 F3 : K)
    (horth : ∀ j < 3, LmomA n (X ^ (d + j) * psiA a0 a1 a2 a3) = 0)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0) :
    LmomA n (X ^ d * qdivA a1 a2 a3 y * (C F0 + C F1 * X + C F2 * X ^ 2 + C F3 * X ^ 3)) =
      (F0 + F1 * y + F2 * y ^ 2 + F3 * y ^ 3) * LmomA n (X ^ d * qdivA a1 a2 a3 y) := by
  have ha0 : a0 = -(a1 * y + a2 * y ^ 2 + a3 * y ^ 3) := by linear_combination hy
  subst ha0
  have key : (X ^ d * qdivA a1 a2 a3 y * (C F0 + C F1 * X + C F2 * X ^ 2 + C F3 * X ^ 3) : K[X]) =
      C (F0 + F1 * y + F2 * y ^ 2 + F3 * y ^ 3) * (X ^ d * qdivA a1 a2 a3 y) +
      C (F1 + F2 * y + F3 * y ^ 2) *
        (X ^ (d + 0) * psiA (-(a1 * y + a2 * y ^ 2 + a3 * y ^ 3)) a1 a2 a3) +
      C (F2 + F3 * y) * (X ^ (d + 1) * psiA (-(a1 * y + a2 * y ^ 2 + a3 * y ^ 3)) a1 a2 a3) +
      C F3 * (X ^ (d + 2) * psiA (-(a1 * y + a2 * y ^ 2 + a3 * y ^ 3)) a1 a2 a3) := by
    simp only [qdivA, psiA, map_add, map_mul, map_neg, map_pow]; ring
  rw [key, map_add, map_add, map_add, LmomA_C_mul, LmomA_C_mul, LmomA_C_mul, LmomA_C_mul,
    horth 0 (by norm_num), horth 1 (by norm_num), horth 2 (by norm_num)]
  ring

/-- S5 (any d): Q0 = L_n(t^d q_y) ≠ 0. If Q0 = 0, S6 with F = 1, t, t² gives
L_n(t^(d+i) q_y) = 0 for i < 3, so q_y = 0 (`hank_vecMul_injective` with a = d, b = n, q = 3), so
a3 = 0. -/
theorem qmass_ne (n d : ℕ) (a0 a1 a2 a3 y : K)
    (horth : ∀ j < 3, LmomA n (X ^ (d + j) * psiA a0 a1 a2 a3) = 0)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0) (ha3 : a3 ≠ 0) :
    LmomA n (X ^ d * qdivA a1 a2 a3 y) ≠ 0 := by
  intro hQ
  have h0 := divdiff n d a0 a1 a2 a3 y 1 0 0 0 horth hy
  have h1 := divdiff n d a0 a1 a2 a3 y 0 1 0 0 horth hy
  have h2 := divdiff n d a0 a1 a2 a3 y 0 0 1 0 horth hy
  rw [hQ, mul_zero] at h0 h1 h2
  rw [show (X ^ d * qdivA a1 a2 a3 y * (C 1 + C 0 * X + C 0 * X ^ 2 + C 0 * X ^ 3) : K[X]) =
      C (a1 + a2 * y + a3 * y ^ 2) * X ^ (0 + 0 + d) + C (a2 + a3 * y) * X ^ (1 + 0 + d) +
        C a3 * X ^ (2 + 0 + d) by simp only [qdivA, map_zero, map_one]; ring] at h0
  rw [show (X ^ d * qdivA a1 a2 a3 y * (C 0 + C 1 * X + C 0 * X ^ 2 + C 0 * X ^ 3) : K[X]) =
      C (a1 + a2 * y + a3 * y ^ 2) * X ^ (0 + 1 + d) + C (a2 + a3 * y) * X ^ (1 + 1 + d) +
        C a3 * X ^ (2 + 1 + d) by simp only [qdivA, map_zero, map_one]; ring] at h1
  rw [show (X ^ d * qdivA a1 a2 a3 y * (C 0 + C 0 * X + C 1 * X ^ 2 + C 0 * X ^ 3) : K[X]) =
      C (a1 + a2 * y + a3 * y ^ 2) * X ^ (0 + 2 + d) + C (a2 + a3 * y) * X ^ (1 + 2 + d) +
        C a3 * X ^ (2 + 2 + d) by simp only [qdivA, map_zero, map_one]; ring] at h2
  simp only [peS_Ladd, LmomA_C_mul_X_pow] at h0 h1 h2
  have hα := RK.hank_vecMul_injective (K := K) d n 3 ![a1 + a2 * y + a3 * y ^ 2, a2 + a3 * y, a3]
    (fun j => by
      fin_cases j
      · simpa [Fin.sum_univ_three] using h0
      · simpa [Fin.sum_univ_three] using h1
      · simpa [Fin.sum_univ_three] using h2)
  exact ha3 (by simpa using congrFun hα 2)

/-- S7 (d = 1): eq:ratio, y = 2x. The overlap is F(y)·Q0 with J²h = t·F,
F(y) = −y²(2x − y)/12; Q0 ≠ 0 (S5) and y ≠ 0 (S4). -/
theorem ratio_m4 (n : ℕ) (x y a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m4)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0)
    (hov : LmomA n (qdivA a1 a2 a3 y * hJ2Fam x .m4) = 0) : y = 2 * x := by
  have ha3 := a3_ne_m4 n x a0 a1 a2 a3 hM
  have horth : ∀ j < 3, LmomA n (X ^ (1 + j) * psiA a0 a1 a2 a3) = 0 := by
    obtain ⟨h1, h2, h3, -⟩ := hM
    intro j hj
    interval_cases j
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hQ := qmass_ne n 1 a0 a1 a2 a3 y horth hy ha3
  rw [show (qdivA a1 a2 a3 y * hJ2Fam x .m4 : K[X]) = X ^ 1 * qdivA a1 a2 a3 y *
      (C 0 + C 0 * X + C (-(x / 6)) * X ^ 2 + C (1 / 12) * X ^ 3) by
    simp only [hJ2Fam, map_zero, map_neg]; ring,
    divdiff n 1 a0 a1 a2 a3 y _ _ _ _ horth hy] at hov
  have hF := (mul_eq_zero.1 hov).resolve_right hQ
  have hy0 := (y_root_m4 n x y a0 a1 a2 a3 hM hy).2
  have h2 : y ^ 2 * (y - 2 * x) = 0 := by linear_combination 12 * hF
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hy0)
  linear_combination h3

/-- S7 (d = 2): eq:ratio, 3y = 5x (F(y) = −y²(5x − 3y)/60, J²h = t²·F). -/
theorem ratio_m1 (n : ℕ) (x y a0 a1 a2 a3 : K) (hM : MomNorm n (psiA a0 a1 a2 a3) x .m1)
    (hy : a0 + a1 * y + a2 * y ^ 2 + a3 * y ^ 3 = 0)
    (hov : LmomA n (qdivA a1 a2 a3 y * hJ2Fam x .m1) = 0) : 3 * y = 5 * x := by
  have ha3 := a3_ne_m1 n x a0 a1 a2 a3 hM
  have horth : ∀ j < 3, LmomA n (X ^ (2 + j) * psiA a0 a1 a2 a3) = 0 := by
    obtain ⟨-, h2, h3, h4⟩ := hM
    intro j hj
    interval_cases j
    · simpa using h2
    · simpa using h3
    · simpa using h4
  have hQ := qmass_ne n 2 a0 a1 a2 a3 y horth hy ha3
  rw [show (qdivA a1 a2 a3 y * hJ2Fam x .m1 : K[X]) = X ^ 2 * qdivA a1 a2 a3 y *
      (C 0 + C 0 * X + C (-(x / 12)) * X ^ 2 + C (1 / 20) * X ^ 3) by
    simp only [hJ2Fam, map_zero, map_neg]; ring,
    divdiff n 2 a0 a1 a2 a3 y _ _ _ _ horth hy] at hov
  have hF := (mul_eq_zero.1 hov).resolve_right hQ
  have hy0 := (y_root_m1 n x y a0 a1 a2 a3 hM hy).2
  have h2 : y ^ 2 * (3 * y - 5 * x) = 0 := by linear_combination 60 * hF
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hy0)
  linear_combination h3

/-! ## S9, S10, S11: row (R1) -/

/-- S9 (d = 1, shared with rem:79): if (t − c)(t − s)·h_r ⊥ P_2 for (1−t)^n, h_r = t(t − r), i.e.
the monic cubic (t − c)(t − s)(t − r) is orthogonal to P_2 for t(1−t)^n, then P_1(n, r) = 0.
Certificate `R1_d1` of `p2e_sparse_certs.json`: D_1·P_1(n,r) = Σ_j λ''_j E''_j,
D_1 = 12(n+1)(n+2). -/
theorem orth_root_m4 (n : ℕ) (c r s : K)
    (h : ∀ i < 3, LmomA n (X ^ i * (X - C c) * ((X - C s) * hFam r .m4)) = 0) :
    cub1 (n : K) r = 0 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [show (X ^ 0 * (X - C c) * ((X - C s) * hFam r .m4) : K[X]) = C (-c * s * r) * X ^ 1 + C (c * s + c * r + s * r) * X ^ 2 + C (-c - s - r) * X ^ 3 + C (1) * X ^ 4 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h0
  rw [show (X ^ 1 * (X - C c) * ((X - C s) * hFam r .m4) : K[X]) = C (-c * s * r) * X ^ 2 + C (c * s + c * r + s * r) * X ^ 3 + C (-c - s - r) * X ^ 4 + C (1) * X ^ 5 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h1
  rw [show (X ^ 2 * (X - C c) * ((X - C s) * hFam r .m4) : K[X]) = C (-c * s * r) * X ^ 3 + C (c * s + c * r + s * r) * X ^ 4 + C (-c - s - r) * X ^ 5 + C (1) * X ^ 6 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h2
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h0 h1 h2
  have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 8) * ((n : K) + 9)) * cub1 (n : K) r) = 0 := by
    unfold cub1
    generalize (catMom n 8 : K) = W at h0 h1 h2 ⊢
    generalize (n : K) = m at h0 h1 h2 ⊢
    linear_combination (20160 * m ^ 2 * r ^ 2 + 221760 * m * r ^ 2 - 161280 * m * r + 604800 * r ^ 2 - 806400 * r + 241920) * h0 + (-20160 * m ^ 3 * r ^ 2 - 302400 * m ^ 2 * r ^ 2 + 141120 * m ^ 2 * r - 1491840 * m * r ^ 2 + 1310400 * m * r - 161280 * m - 2419200 * r ^ 2 + 3024000 * r - 806400) * h1 + (3360 * m ^ 4 * r ^ 2 + 67200 * m ^ 3 * r ^ 2 - 20160 * m ^ 3 * r + 500640 * m ^ 2 * r ^ 2 - 302400 * m ^ 2 * r + 20160 * m ^ 2 + 1646400 * m * r ^ 2 - 1491840 * m * r + 221760 * m + 2016000 * r ^ 2 - 2419200 * r + 604800) * h2
  exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (peS_W n))).resolve_left
    (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 8) * (n + 9) : ℕ) ≠ 0 by positivity))

/-- S9 (d = 2), h_r = t²(t − r); D_2 = 48(n+1)(n+2) (`R1_d2`). -/
theorem orth_root_m1 (n : ℕ) (c r s : K)
    (h : ∀ i < 3, LmomA n (X ^ i * (X - C c) * ((X - C s) * hFam r .m1)) = 0) :
    cub2 (n : K) r = 0 := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [show (X ^ 0 * (X - C c) * ((X - C s) * hFam r .m1) : K[X]) = C (-c * s * r) * X ^ 2 + C (c * s + c * r + s * r) * X ^ 3 + C (-c - s - r) * X ^ 4 + C (1) * X ^ 5 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h0
  rw [show (X ^ 1 * (X - C c) * ((X - C s) * hFam r .m1) : K[X]) = C (-c * s * r) * X ^ 3 + C (c * s + c * r + s * r) * X ^ 4 + C (-c - s - r) * X ^ 5 + C (1) * X ^ 6 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h1
  rw [show (X ^ 2 * (X - C c) * ((X - C s) * hFam r .m1) : K[X]) = C (-c * s * r) * X ^ 4 + C (c * s + c * r + s * r) * X ^ 5 + C (-c - s - r) * X ^ 6 + C (1) * X ^ 7 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h2
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h0 h1 h2
  have key : catMom n 8 * ((1 * ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 9)) * cub2 (n : K) r) = 0 := by
    unfold cub2
    generalize (catMom n 8 : K) = W at h0 h1 h2 ⊢
    generalize (n : K) = m at h0 h1 h2 ⊢
    linear_combination (10080 * m ^ 2 * r ^ 2 + 131040 * m * r ^ 2 - 100800 * m * r + 423360 * r ^ 2 - 604800 * r + 201600) * h0 + (-6720 * m ^ 3 * r ^ 2 - 120960 * m ^ 2 * r ^ 2 + 60480 * m ^ 2 * r - 719040 * m * r ^ 2 + 685440 * m * r - 100800 * m - 1411200 * r ^ 2 + 1935360 * r - 604800) * h1 + (840 * m ^ 4 * r ^ 2 + 20160 * m ^ 3 * r ^ 2 - 6720 * m ^ 3 * r + 180600 * m ^ 2 * r ^ 2 - 120960 * m ^ 2 * r + 10080 * m ^ 2 + 715680 * m * r ^ 2 - 719040 * m * r + 131040 * m + 1058400 * r ^ 2 - 1411200 * r + 423360) * h2
  exact (mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (peS_W n))).resolve_left
    (by exact_mod_cast (show (1 * (n + 1) * (n + 2) * (n + 9) : ℕ) ≠ 0 by positivity))

/-- S10 (d = 1, Appendix A "two roots of a Gaussian cubic"): U·P_1(n,x) + V·8P_1(n,2x) = 192 f(n)
(`res_d1`), and f(n) ≠ 0 (`RK.Cert.fK_ne`). -/
theorem cub1_two_roots (n : ℕ) (x : K) (h1 : cub1 (n : K) x = 0) (h2 : cub1 (n : K) (2 * x) = 0) :
    False := by
  unfold cub1 at h1 h2
  have key : (192 : K) * (17 * (n : K) ^ 3 - 56 * (n : K) ^ 2 - 619 * (n : K) - 942) = 0 := by
    generalize (n : K) = m at h1 h2 ⊢
    linear_combination (320 * m ^ 5 * x ^ 2 + 5888 * m ^ 4 * x ^ 2 - 1344 * m ^ 4 * x + 30976 * m ^ 3 * x ^ 2 - 12096 * m ^ 3 * x + 896 * m ^ 3 - 19328 * m ^ 2 * x ^ 2 + 18624 * m ^ 2 * x + 1216 * m ^ 2 - 568896 * m * x ^ 2 + 403776 * m * x - 34048 * m - 1169280 * x ^ 2 + 881280 * x - 101184) * h1 + 8 * (-5 * m ^ 5 * x ^ 2 - 92 * m ^ 4 * x ^ 2 + 51 * m ^ 4 * x - 484 * m ^ 3 * x ^ 2 + 531 * m ^ 3 * x - 95 * m ^ 3 + 302 * m ^ 2 * x ^ 2 + 219 * m ^ 2 * x - 208 * m ^ 2 + 8889 * m * x ^ 2 - 11691 * m * x + 3637 * m + 18270 * x ^ 2 - 29430 * x + 11706) * h2
  exact RK.Cert.fK_ne n ((mul_eq_zero.1 key).resolve_left (by norm_num))

/-- S10 (d = 2): U·P_2(n,x) + V·27P_2(n,5x/3) = 960 e(n) (`res_d2`), e(n) ≠ 0 (`RK.Cert.eK_ne`). -/
theorem cub2_two_roots (n : ℕ) (x : K) (h1 : cub2 (n : K) x = 0)
    (h2 : cub2 (n : K) (5 * x / 3) = 0) : False := by
  unfold cub2 at h1 h2
  have key : (960 : K) * (1019 * (n : K) ^ 3 + 1387 * (n : K) ^ 2 - 13031 * (n : K) - 25663) = 0 := by
    generalize (n : K) = m at h1 h2 ⊢
    linear_combination (28125 * m ^ 5 * x ^ 2 + 709375 * m ^ 4 * x ^ 2 - 180625 * m ^ 4 * x + 6453125 * m ^ 3 * x ^ 2 - 2819375 * m ^ 3 * x + 198500 * m ^ 3 + 23703125 * m ^ 2 * x ^ 2 - 12250625 * m ^ 2 * x + 1483000 * m ^ 2 + 18456250 * m * x ^ 2 - 788125 * m * x + 308500 * m - 49350000 * x ^ 2 + 61398750 * x - 11062000) * h1 + 27 * (-225 * m ^ 5 * x ^ 2 - 5675 * m ^ 4 * x ^ 2 + 2795 * m ^ 4 * x - 51625 * m ^ 3 * x ^ 2 + 45805 * m ^ 3 * x - 6748 * m ^ 3 - 189625 * m ^ 2 * x ^ 2 + 221755 * m ^ 2 * x - 54104 * m ^ 2 - 147650 * m * x ^ 2 + 154055 * m * x - 19148 * m + 394800 * x ^ 2 - 787290 * x + 394496) * h2
  exact RK.Cert.eK_ne n ((mul_eq_zero.1 key).resolve_left (by norm_num))

/-! ## S8: rows (R2), (R3) -/

/-- S8 (d = 1): with y = 2x, two consecutive moments ⟨g⟩_a, ⟨g⟩_{a+1} of g = (t − y)t(t − x)
cannot both vanish. Certificate `R23_d1`: U·E'_0 + V·E'_1 = 6(a+1)², E'_i = ⟨g⟩_{a+i} times a harmless
polynomial in a (Res_x = 144(a+1)(a+4)). Used with a = n+1 (R2) and a = n+2 (R3). -/
theorem R23_m4 (a : ℕ) (x y : K) (hyx : y = 2 * x)
    (h0 : LmomA a ((X - C y) * hFam x .m4) = 0) (h1 : LmomA (a + 1) ((X - C y) * hFam x .m4) = 0) :
    False := by
  rw [show ((X - C y) * hFam x .m4 : K[X]) = C (x * y) * X ^ 1 + C (-x - y) * X ^ 2 + C (1) * X ^ 3 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h0 h1
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h0
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_d0, peS_d1, peS_d2, peS_d3, peS_d4, peS_d5, peS_d6] at h1
  have key : catMom a 8 * (1 * ((a : K) + 5) * ((a : K) + 1) ^ 2 * ((a : K) + 6) ^ 2 * ((a : K) + 7) ^ 2 * ((a : K) + 8) ^ 2 * ((a : K) + 9) ^ 2) = 0 := by
    generalize (catMom a 8 : K) = W at h0 h1 hyx ⊢
    generalize (a : K) = m at h0 h1 hyx ⊢
    linear_combination (6720 * m ^ 8 * x + 302400 * m ^ 7 * x - 6720 * m ^ 7 + 5806080 * m ^ 6 * x - 288960 * m ^ 6 + 61891200 * m ^ 5 * x - 5187840 * m ^ 5 + 398422080 * m ^ 4 * x - 50064000 * m ^ 4 + 1572379200 * m ^ 3 * x - 277327680 * m ^ 3 + 3660021120 * m ^ 2 * x - 864104640 * m ^ 2 + 4461811200 * m * x - 1343180160 * m + 2032128000 * x - 711244800) * h0 + (-6720 * m ^ 9 * x - 322560 * m ^ 8 * x + 6720 * m ^ 8 - 6713280 * m ^ 7 * x + 329280 * m ^ 7 - 79309440 * m ^ 6 * x + 6881280 * m ^ 6 - 584095680 * m ^ 5 * x + 79739520 * m ^ 5 - 2767645440 * m ^ 4 * x + 556745280 * m ^ 4 - 8377158720 * m ^ 3 * x + 2374451520 * m ^ 3 - 15441874560 * m ^ 2 * x + 5939176320 * m ^ 2 - 15417561600 * m * x + 7706119680 * m - 6096384000 * x + 3657830400) * h1 + (-(1 / 6) * m ^ 13 * W * x - (40 / 3) * m ^ 12 * W * x + (2 / 3) * m ^ 12 * W - (1462 / 3) * m ^ 11 * W * x + 50 * m ^ 11 * W - (32300 / 3) * m ^ 10 * W * x + (5098 / 3) * m ^ 10 * W - 160263 * m ^ 9 * W * x + 34570 * m ^ 9 * W - 1695200 * m ^ 8 * W * x + 468202 * m ^ 8 * W - (39266836 / 3) * m ^ 7 * W * x + 4439790 * m ^ 7 * W - (223621220 / 3) * m ^ 6 * W * x + (90470494 / 3) * m ^ 6 * W - (1873373821 / 6) * m ^ 5 * W * x + 147377470 * m ^ 5 * W - (2838974560 / 3) * m ^ 4 * W * x + (1536085592 / 3) * m ^ 4 * W - 2005420534 * m ^ 3 * W * x + 1225156760 * m ^ 3 * W - 2787668760 * m ^ 2 * W * x + 1895898336 * m ^ 2 * W - 2241388800 * m * W * x + 1671183360 * m * W - 762048000 * W * x + 609638400 * W) * hyx
  exact mul_ne_zero (peS_W a)
    (by exact_mod_cast (show (1 * (a + 5) * (a + 1) ^ 2 * (a + 6) ^ 2 * (a + 7) ^ 2 * (a + 8) ^ 2 * (a + 9) ^ 2 : ℕ) ≠ 0 by positivity)) key

/-- S8 (d = 2): with 3y = 5x; certificate `R23_d2`, right side 144(a+1)²
(Res_x = 414720(a+1)(a+5)). -/
theorem R23_m1 (a : ℕ) (x y : K) (hyx : 3 * y = 5 * x)
    (h0 : LmomA a ((X - C y) * hFam x .m1) = 0) (h1 : LmomA (a + 1) ((X - C y) * hFam x .m1) = 0) :
    False := by
  rw [show ((X - C y) * hFam x .m1 : K[X]) = C (x * y) * X ^ 2 + C (-x - y) * X ^ 3 + C (1) * X ^ 4 by
    simp only [psiA, qdivA, hFam, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring] at h0 h1
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_c0, peS_c1, peS_c2, peS_c3, peS_c4, peS_c5, peS_c6, peS_c7] at h0
  simp only [peS_Ladd, LmomA_C_mul_X_pow, peS_d0, peS_d1, peS_d2, peS_d3, peS_d4, peS_d5, peS_d6] at h1
  have key : catMom a 8 * (1 * ((a : K) + 6) * ((a : K) + 1) ^ 2 * ((a : K) + 7) ^ 2 * ((a : K) + 8) ^ 2 * ((a : K) + 9) ^ 2) = 0 := by
    generalize (catMom a 8 : K) = W at h0 h1 hyx ⊢
    generalize (a : K) = m at h0 h1 hyx ⊢
    linear_combination (1400 * m ^ 7 * x + 58800 * m ^ 6 * x - 2520 * m ^ 6 + 1030400 * m ^ 5 * x - 97440 * m ^ 5 + 9702000 * m ^ 4 * x - 1518720 * m ^ 4 + 52442600 * m ^ 3 * x - 12054000 * m ^ 3 + 159583200 * m ^ 2 * x - 50128680 * m ^ 2 + 242877600 * m * x - 97922160 * m + 127008000 * x - 58423680) * h0 + (-1400 * m ^ 8 * x - 64400 * m ^ 7 * x + 2520 * m ^ 7 - 1265600 * m ^ 6 * x + 114240 * m ^ 6 - 13823600 * m ^ 5 * x + 2157120 * m ^ 5 - 91250600 * m ^ 4 * x + 21831600 * m ^ 4 - 369353600 * m ^ 3 * x + 126400680 * m ^ 3 - 881210400 * m ^ 2 * x + 409881360 * m ^ 2 - 1098518400 * m * x + 658889280 * m - 508032000 * x + 355622400) * h1 + (-(1 / 24) * m ^ 11 * W * x - 3 * m ^ 10 * W * x + (5 / 24) * m ^ 10 * W - (777 / 8) * m ^ 9 * W * x + (55 / 4) * m ^ 9 * W - (7455 / 4) * m ^ 8 * W * x + (3225 / 8) * m ^ 8 * W - (188081 / 8) * m ^ 7 * W * x + 6900 * m ^ 7 * W - (408393 / 2) * m ^ 6 * W * x + (609205 / 8) * m ^ 6 * W - (29802053 / 24) * m ^ 5 * W * x + (2256315 / 4) * m ^ 5 * W - (21040815 / 4) * m ^ 4 * W * x + (67782925 / 24) * m ^ 4 * W - (30182913 / 2) * m ^ 3 * W * x + (18710575 / 2) * m ^ 3 * W - 27555813 * m ^ 2 * W * x + (38651115 / 2) * m ^ 2 * W - 28095984 * m * W * x + 21825720 * m * W - 11430720 * W * x + 9525600 * W) * hyx
  exact mul_ne_zero (peS_W a)
    (by exact_mod_cast (show (1 * (a + 6) * (a + 1) ^ 2 * (a + 7) ^ 2 * (a + 8) ^ 2 * (a + 9) ^ 2 : ℕ) ≠ 0 by positivity)) key

/-! ## S13: assembly -/

/-- S13 (d = 1): `SystemA` has no solution in the family `m4`. -/
public theorem false_m4 (n : ℕ) (row : RowA) (x y c8 a0 a1 a2 a3 : K)
    (h : SystemA n .m4 row x y c8 a0 a1 a2 a3) : False := by
  obtain ⟨_, hM, hy, hov, hrow⟩ := h
  have hyx : y = 2 * x := ratio_m4 n x y a0 a1 a2 a3 hM hy hov
  cases row with
  | R1 =>
    obtain ⟨_, _, hR⟩ := hrow
    have h1 : cub1 (n : K) x = 0 := orth_root_m4 n c8 x y hR
    have h2 : cub1 (n : K) y = 0 := (y_root_m4 n x y a0 a1 a2 a3 hM hy).1
    rw [hyx] at h2
    exact cub1_two_roots n x h1 h2
  | R2 =>
    obtain ⟨_, h1, h2⟩ := hrow
    exact R23_m4 (n + 1) x y hyx h1 h2
  | R3 =>
    obtain ⟨h2, h3⟩ := hrow
    exact R23_m4 (n + 2) x y hyx h2 h3

/-- S13 (d = 2): `SystemA` has no solution in the family `m1`. -/
public theorem false_m1 (n : ℕ) (row : RowA) (x y c8 a0 a1 a2 a3 : K)
    (h : SystemA n .m1 row x y c8 a0 a1 a2 a3) : False := by
  obtain ⟨_, hM, hy, hov, hrow⟩ := h
  have hyx : 3 * y = 5 * x := ratio_m1 n x y a0 a1 a2 a3 hM hy hov
  cases row with
  | R1 =>
    obtain ⟨_, _, hR⟩ := hrow
    have h1 : cub2 (n : K) x = 0 := orth_root_m1 n c8 x y hR
    have h2 : cub2 (n : K) y = 0 := (y_root_m1 n x y a0 a1 a2 a3 hM hy).1
    have hy' : y = 5 * x / 3 := by
      rw [eq_div_iff (by norm_num : (3 : K) ≠ 0)]; linear_combination hyx
    rw [hy'] at h2
    exact cub2_two_roots n x h1 h2
  | R2 =>
    obtain ⟨_, h1, h2⟩ := hrow
    exact R23_m1 (n + 1) x y hyx h1 h2
  | R3 =>
    obtain ⟨h2, h3⟩ := hrow
    exact R23_m1 (n + 2) x y hyx h2 h3

end RK.ThmA.Sp
