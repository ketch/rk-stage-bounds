module

public import RKBound.P2.CalcJ

@[expose] public section

/-!
# Phase II, part a: polynomial weights `q·ω_ν` and their moments

Blueprint: `p2a_tools_blueprint.md` node 14 (`polyMom`, renamed `momR`, interface fix 1), the missing
interface lemma `momR_peel` (fix 4 = p2d's A0m, `peelPoly`), the identities of fixes 13–14 that belong to
part a (`Lmom_X_sub_C_mul`, `Lmom_one_sub_pow_mul`), p2d's A0l (`momR_shift`), and the bridge of fix 15
(`momR_eq_sum_coeff`: `momR ν q = momP ν d q.coeff` in part b's notation).

Normalization (fix 11): a polynomial weight is `q·ω_ν = q (1-t)^ν/ν!`, i.e. its moments are
`momR ν q k = Lmom ν (q * X^k)`. proof.tex writes `(1-t)^ν q`; the two differ by the nonzero
constant `ν!`, and every statement that uses them is homogeneous. Parts b, c, d all use `momR`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- Moments of the weight `q·ω_ν = q (1-t)^ν/ν!`: `momR ν q k = L_ν(q t^k)` (p2c/p2d `momR`). -/
def momR (ν : ℕ) (q : K[X]) : ℕ → K := fun k => Lmom ν (q * X ^ k)

/-- The polynomial `q'` with `J^*((1-t)^n q ω) = (1-t)^{n+1} q'` (p2d's `peelPoly`, A0m): writing
`q = ∑ β_j (1-t)^j`, `q' = ∑ β_j (n+1)/(n+j+1) (1-t)^j`. -/
def peelPoly (n : ℕ) (q : K[X]) : K[X] :=
  (∑ j ∈ range (q.natDegree + 1),
    C ((q.comp (1 - X)).coeff j * ((n : K) + 1) / ((n : K) + j + 1)) * X ^ j).comp (1 - X)

theorem momR_def (ν : ℕ) (q : K[X]) (k : ℕ) : momR ν q k = Lmom ν (q * X ^ k) := rfl

theorem momR_zero_poly (ν : ℕ) : momR ν (0 : K[X]) = 0 := by
  funext k; simp [momR]

theorem momR_add (ν : ℕ) (q q' : K[X]) : momR ν (q + q') = momR ν q + momR ν q' := by
  funext k; simp [momR, add_mul]

theorem momR_smul (ν : ℕ) (c : K) (q : K[X]) : momR ν (c • q) = c • momR ν q := by
  funext k; simp [momR]

theorem momR_sub (ν : ℕ) (q q' : K[X]) : momR ν (q - q') = momR ν q - momR ν q' := by
  funext k; simp [momR, sub_mul]

theorem momR_X_mul (ν : ℕ) (q : K[X]) (k : ℕ) : momR ν (X * q) k = momR ν q (k + 1) := by
  simp only [momR, pow_succ]
  congr 1
  ring

/-- `C^*` on a polynomial weight: `t·(q ω_ν) = (t q) ω_ν`. -/
theorem adjC_momR (ν : ℕ) (q : K[X]) : adjC (momR ν q) = momR ν (X * q) := by
  funext k; exact (momR_X_mul ν q k).symm

/-- p2d's A0l: the weight of `(C - y) u` is `(t - y) q ω_ν`. -/
theorem momR_shift (ν : ℕ) (q : K[X]) (y : K) (k : ℕ) :
    momR ν q (k + 1) - y * momR ν q k = momR ν ((X - C y) * q) k := by
  rw [← momR_X_mul]
  simp only [momR, sub_mul, map_sub, mul_assoc, Lmom_C_mul]

/-- `∫ (q ω_ν) h = L_ν(q h)`. -/
theorem pair_momR (ν : ℕ) (q h : K[X]) : pair (momR ν q) h = Lmom ν (q * h) := by
  induction h using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, hp, hp', mul_add, map_add]
  | monomial k c =>
    rw [pair_monomial, momR, ← C_mul_X_pow_eq_monomial, mul_left_comm, Lmom_C_mul, mul_comm]

/-- Bridge to part b's `momP ν d q k = ∑_{i ≤ d} q_i catMom ν (k+i)` (interface fix 15). -/
theorem momR_eq_sum_coeff (ν d : ℕ) (q : K[X]) (hq : q.natDegree ≤ d) (k : ℕ) :
    momR ν q k = ∑ i ∈ range (d + 1), q.coeff i * catMom ν (k + i) := by
  conv_lhs => rw [momR, as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Lmom_C_mul, ← pow_add, Lmom_X_pow, add_comm i k]

/-- `(t - c)` against `ω_N`: `L_N((t-c)h) = (1-c) L_N h - (N+1) L_{N+1} h` (fix 14; with `N = n+j`
this is `(1-c)H_j - (n+j+1)H_{j+1}` for `H_j = Lmom (n+j) h`). -/
theorem Lmom_X_sub_C_mul [CharZero K] (N : ℕ) (c : K) (h : K[X]) :
    Lmom N ((X - C c) * h) = (1 - c) * Lmom N h - ((N : K) + 1) * Lmom (N + 1) h := by
  rw [sub_mul, map_sub, Lmom_X_mul, Lmom_C_mul]
  ring

/-- `(1-t) ω_n = (n+1) ω_{n+1}` paired with `g`. -/
theorem Lmom_one_sub_mul [CharZero K] (n : ℕ) (g : K[X]) :
    Lmom n ((1 - X) * g) = ((n : K) + 1) * Lmom (n + 1) g := by
  rw [sub_mul, one_mul, map_sub, Lmom_X_mul]
  ring

/-- `L_n((1-t)^j g) = (n+j)!/n! · L_{n+j}(g)` (fix 14). -/
theorem Lmom_one_sub_pow_mul [CharZero K] (n j : ℕ) (g : K[X]) :
    Lmom n ((1 - X) ^ j * g) = (((n + j).factorial : K) / (n.factorial : K)) * Lmom (n + j) g := by
  induction j generalizing n with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : K) ≠ 0)]
  | succ j ih =>
    rw [pow_succ', mul_assoc, Lmom_one_sub_mul, ih, show n + 1 + j = n + (j + 1) by ring]
    have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ n]
    push_cast
    field_simp

/-- The weight `(1-t) q ω_ν` is `(ν+1) q ω_{ν+1}`. -/
theorem momR_one_sub [CharZero K] (ν : ℕ) (q : K[X]) :
    momR ν ((1 - X) * q) = ((ν : K) + 1) • momR (ν + 1) q := by
  funext k
  simp only [momR, Pi.smul_apply, smul_eq_mul, mul_assoc, Lmom_one_sub_mul]

/-! ## Helpers (prefix `paM_`) -/

theorem paM_one_sub_comp : ((1 - X : K[X])).comp (1 - X) = X := by
  simp [sub_comp]

theorem paM_comp_comp (q : K[X]) : (q.comp (1 - X)).comp (1 - X) = q := by
  rw [comp_assoc, paM_one_sub_comp, comp_X]

theorem paM_natDegree_comp_le (q : K[X]) : (q.comp (1 - X)).natDegree ≤ q.natDegree := by
  refine natDegree_comp_le.trans ?_
  have : (1 - X : K[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_; simp
  calc q.natDegree * (1 - X : K[X]).natDegree ≤ q.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = q.natDegree := mul_one _

theorem paM_sum_comp (N : ℕ) (f : ℕ → K) :
    (∑ j ∈ range N, C (f j) * X ^ j).comp (1 - X) = ∑ j ∈ range N, C (f j) * (1 - X) ^ j := by
  simp [Polynomial.sum_comp]

/-- `L_n((1-t)^j t^(k+1))/(k+1) = (n+1)/(n+j+1) · L_{n+1}((1-t)^j t^k)`. -/
theorem paM_key [CharZero K] (n j k : ℕ) :
    Lmom n ((1 - X) ^ j * X ^ (k + 1)) / ((k : K) + 1)
      = ((n : K) + 1) / ((n : K) + j + 1) * Lmom (n + 1) ((1 - X) ^ j * X ^ k) := by
  rw [Lmom_one_sub_pow_mul, Lmom_one_sub_pow_mul, Lmom_X_pow, Lmom_X_pow, mul_div_assoc,
    catMom_succ_div, show n + 1 + j = n + j + 1 by ring]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (n : K) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j)
  have h3 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [Nat.factorial_succ (n + j), Nat.factorial_succ n]
  push_cast
  field_simp

/-- p2d's A0m (interface fix 4), `J^*` on a polynomial weight: `J^*((1-t)^n q) = (1-t)^{n+1} q'`. -/
theorem momR_peel [CharZero K] (n : ℕ) (q : K[X]) (k : ℕ) :
    momR n q (k + 1) / ((k : K) + 1) = momR (n + 1) (peelPoly n q) k := by
  set p := q.comp (1 - X) with hp
  have hdeg : p.natDegree < q.natDegree + 1 := Nat.lt_succ_of_le (paM_natDegree_comp_le q)
  have hq : q = ∑ j ∈ range (q.natDegree + 1), C (p.coeff j) * (1 - X) ^ j := by
    have e := congrArg (fun r : K[X] => r.comp (1 - X)) (as_sum_range_C_mul_X_pow' p hdeg)
    simp only [paM_sum_comp] at e
    exact (paM_comp_comp q).symm.trans e
  unfold peelPoly
  rw [← hp, paM_sum_comp]
  conv_lhs => rw [momR, hq]
  rw [momR, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_assoc, Lmom_C_mul, Lmom_C_mul, mul_div_assoc, paM_key]
  ring

theorem adjA_momR [CharZero K] (n : ℕ) (q : K[X]) : adjA (momR n q) = momR (n + 1) (peelPoly n q) := by
  funext k; exact momR_peel n q k

theorem peelPoly_natDegree_le (n : ℕ) (q : K[X]) : (peelPoly n q).natDegree ≤ q.natDegree := by
  unfold peelPoly
  refine (paM_natDegree_comp_le _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.1 hj
  omega

theorem peelPoly_ne_zero [CharZero K] (n : ℕ) {q : K[X]} (hq : q ≠ 0) : peelPoly n q ≠ 0 := by
  set p := q.comp (1 - X) with hp
  have hp0 : p ≠ 0 := by
    intro h0; apply hq; rw [← paM_comp_comp q, ← hp, h0, zero_comp]
  have hdeg : p.natDegree < q.natDegree + 1 := Nat.lt_succ_of_le (paM_natDegree_comp_le q)
  intro h0
  unfold peelPoly at h0
  rw [← hp] at h0
  have h1 := congrArg (fun r : K[X] => r.comp (1 - X)) h0
  simp only [paM_comp_comp, zero_comp] at h1
  apply hp0
  ext j
  have h2 := congrArg (fun r : K[X] => r.coeff j) h1
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Finset.sum_ite_eq,
    Finset.mem_range] at h2
  rw [coeff_zero]
  by_cases hj : j < q.natDegree + 1
  · simp only [hj, ↓reduceIte] at h2
    have hn1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have hnj : (n : K) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j)
    rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right hnj) with h | h
    · exact h
    · exact absurd h hn1
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end RK

end
