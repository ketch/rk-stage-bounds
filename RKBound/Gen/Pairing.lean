module

public import RKBound.Gen.Basic
public import RKBound.Gen.Hankel

/-!
# WP7: the products `U_k V_k` of Butcher's Theorem 4.3

Blueprint `notes/butcher1975_blueprint.md` §2.4, §2.6, §8 WP7. The families `U1q, U1r, V1q, V1r`
(pair 1), `U2q, U2r, V2q, V2r` (pair 2), `U2q, U2r, V3q, V3r` (pair 3, corrected `V_3`) are
defined in `Gen/Defs.lean`. Stage sets (the `N - 1` stages used by each pair):

* pair 1: `range (N - 1)` (rows vanish at `N - 1`);
* pair 2: `(range N).erase 0` (columns vanish at `0`);
* pair 3: `(range N).erase 1` (columns vanish at `1` when `c 1 = 0`; not an interval).

Block evaluations (formal products, with the word-length hypotheses that make every entry a
`GOrd` condition): upper-left = scalar • Hankel (`gram K (fun i : Fin q => (i : ℕ)) a b` entries
`catMom b (i + j + a)`), off-diagonal = 0, lower-right entry `(t, t')` = 0 when `t + t' + 5 ≤ p`.
Pair 3's column `t' = 0` is `C δ d` (words of length `≤ t + 3` against row `γ A^t`), which the
uniform hypothesis `t + t' + 5 ≤ p` covers; its proof is a separate case.

Statements fixed by WP0; implementers may add auxiliary lemmas but must not change them.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## Pairing of row and column vectors -/


/-- `x^T A` has no entry at the last stage `N - 1`. -/
public theorem dotG_peelB (a : Tab K) (N : ℕ) (x u : Vec K) :
    dot N (peelB a N x) u = dot (N - 1) (peelB a N x) u := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dot]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, dot, Finset.sum_range_succ]
    have : peelB a (M + 1) x M = 0 := by
      unfold peelB
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exfalso; omega
    rw [this, zero_mul, add_zero]; rfl

/-- `(x^T w)^T v = x^T (w v)` over the first `N` stages. -/
public theorem dot_lactG (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) (x v : Vec K) :
    dot N (lactG a c N w x) v = dot N x (actG a c w v) := by
  induction w generalizing x v with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => rw [lactG_cons_A, ih, actG_cons_A, dot_mulA, dotG_peelB]
    | C =>
      rw [lactG_cons_C, ih, actG_cons_C]
      unfold dot
      exact Finset.sum_congr rfl fun i _ => by simp only [mulCv_apply]; ring

/-- A pairing over a set `S` of stages equals the full pairing when the product vanishes at the
other stages below `N` (arbitrary `S`, e.g. `(range N).erase 1`). -/
theorem sum_eq_dot_of_vanish {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) (x v : Vec K)
    (h : ∀ k ∈ range N, k ∉ S → x k * v k = 0) : ∑ k ∈ S, x k * v k = dot N x v := by
  exact Finset.sum_subset hS h

/-! ## Auxiliary lemmas (WP7) -/

theorem dotG_sub_right (N : ℕ) (x u v : Vec K) : dot N x (u - v) = dot N x u - dot N x v := by
  unfold dot; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem dotG_smul_right (N : ℕ) (x u : Vec K) (r : K) : dot N x (r • u) = r * dot N x u := by
  unfold dot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

public theorem dotG_sub_left (N : ℕ) (x y v : Vec K) : dot N (x - y) v = dot N x v - dot N y v := by
  unfold dot; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

public theorem dotG_smul_left (N : ℕ) (x v : Vec K) (r : K) : dot N (r • x) v = r * dot N x v := by
  unfold dot; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem actG_wC_apply (a : Tab K) (c : Vec K) (j : ℕ) (v : Vec K) (k : ℕ) :
    actG a c (wC j) v k = c k ^ j * v k := by
  induction j with
  | zero => simp
  | succ j ih =>
    show actG a c (Letter.C :: wC j) v k = _
    rw [actG_cons_C, mulCv_apply, ih, pow_succ]; ring

public theorem catMom_succ' [CharZero K] (n k : ℕ) :
    (catMom n (k + 1) : K) = catMom n k * ((k : K) + 1) / ((n : K) + k + 2) := by
  unfold catMom
  rw [Nat.factorial_succ k, show n + (k + 1) + 1 = (n + k + 1) + 1 by ring,
    Nat.factorial_succ (n + k + 1)]
  have h1 : ((n + k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (n : K) + k + 2 ≠ 0 := by exact_mod_cast (by omega : n + k + 2 ≠ 0)
  have h3 : (n : K) + k + 1 + 1 ≠ 0 := by exact_mod_cast (by omega : n + k + 1 + 1 ≠ 0)
  push_cast
  field_simp
  ring

theorem dot_betaRow (a : Tab K) (c : Vec K) (N n : ℕ) (b v : Vec K) :
    dot N (betaRow a c N n b) v = dot N b (actG a c [Letter.A] v)
      - dot N b (actG a c [Letter.A, Letter.C] v) - ((n : K) + 2) * dot N b (actG a c [Letter.A, Letter.A] v) := by
  unfold betaRow
  rw [dotG_sub_left, dotG_sub_left, dotG_smul_left, dot_lactG, dot_lactG, dot_lactG]

theorem dot_gammaRow (a : Tab K) (c : Vec K) (N n : ℕ) (b v : Vec K) :
    dot N (gammaRow a c N n b) v = dot N b v
      - dot N b (actG a c [Letter.C] v) - ((n : K) + 1) * dot N b (actG a c [Letter.A] v) := by
  unfold gammaRow
  rw [dotG_sub_left, dotG_sub_left, dotG_smul_left, dot_lactG, dot_lactG]

theorem dot_deltaV (a : Tab K) (c : Vec K) (N m : ℕ) (x d : Vec K) (w : Word) :
    dot N x (actG a c w (deltaV a c m d)) = dot N x (actG a c (w ++ [Letter.C]) d)
      - ((m : K) + 1) * dot N x (actG a c (w ++ [Letter.A]) d) := by
  unfold deltaV
  rw [actG_sub, actG_smul, dotG_sub_right, dotG_smul_right, actG_append, actG_append]
  rfl

theorem dot_epsV (a : Tab K) (c : Vec K) (N m : ℕ) (x d : Vec K) (w : Word) :
    dot N x (actG a c w (epsV a c m d)) = dot N x (actG a c (w ++ [Letter.C, Letter.A]) d)
      - ((m : K) + 2) * dot N x (actG a c (w ++ [Letter.A, Letter.A]) d) := by
  unfold epsV
  rw [actG_sub, actG_smul, dotG_sub_right, dotG_smul_right, actG_append, actG_append]

/-! ## Annihilation (blueprint §2.4: `β`, `γ`, `δ`, `ε` represent zero) -/

section Annihilation

variable [CharZero K] {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

theorem delta_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 3 ≤ p) :
    dot N b (actG a c w (deltaV a c m d)) = 0 := by
  rw [dot_deltaV, hG (w ++ [Letter.C]) (by simp; omega), hG (w ++ [Letter.A]) (by simp; omega),
    lamG_append_C, lamG_append_A]
  simp only [List.length_append, List.length_singleton]
  ring

theorem eps_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 4 ≤ p) :
    dot N b (actG a c w (epsV a c m d)) = 0 := by
  rw [dot_epsV, hG (w ++ [Letter.C, Letter.A]) (by simp; omega),
    hG (w ++ [Letter.A, Letter.A]) (by simp; omega),
    show w ++ [Letter.C, Letter.A] = (w ++ [Letter.C]) ++ [Letter.A] by simp,
    show w ++ [Letter.A, Letter.A] = (w ++ [Letter.A]) ++ [Letter.A] by simp,
    lamG_append_A, lamG_append_A, lamG_append_A, lamG_append_C]
  simp only [List.length_append, List.length_singleton]
  push_cast
  ring

theorem beta_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 4 ≤ p) :
    dot N (betaRow a c N n b) (actG a c w d) = 0 := by
  rw [dot_betaRow]
  have e1 : actG a c [Letter.A] (actG a c w d) = actG a c (Letter.A :: w) d := rfl
  have e2 : actG a c [Letter.A, Letter.C] (actG a c w d)
      = actG a c (Letter.A :: Letter.C :: w) d := rfl
  have e3 : actG a c [Letter.A, Letter.A] (actG a c w d)
      = actG a c (Letter.A :: Letter.A :: w) d := rfl
  rw [e1, e2, e3, hG (Letter.A :: w) (by simp; omega),
    hG (Letter.A :: Letter.C :: w) (by simp; omega), hG (Letter.A :: Letter.A :: w) (by simp; omega)]
  simp only [lamG_cons_A, lamG_cons_C, List.length_cons]
  rw [show w.length + 1 + m = (w.length + m) + 1 by omega,
    show w.length + 1 + 1 + m = (w.length + m) + 1 + 1 by omega]
  simp only [catMom_succ']
  have h1 : (w.length : K) + m + 1 ≠ 0 := by exact_mod_cast (by omega : w.length + m + 1 ≠ 0)
  have h2 : (w.length : K) + 1 + m + 1 ≠ 0 := by exact_mod_cast (by omega : w.length + 1 + m + 1 ≠ 0)
  have h3 : (n : K) + (w.length + m) + 2 ≠ 0 := by exact_mod_cast (by omega : n + (w.length + m) + 2 ≠ 0)
  have h4 : (n : K) + (w.length + m + 1) + 2 ≠ 0 := by
    exact_mod_cast (by omega : n + (w.length + m + 1) + 2 ≠ 0)
  push_cast
  field_simp
  ring

theorem gamma_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 3 ≤ p) :
    dot N (gammaRow a c N n b) (actG a c w d) = 0 := by
  rw [dot_gammaRow]
  have e1 : actG a c [Letter.C] (actG a c w d) = actG a c (Letter.C :: w) d := rfl
  have e2 : actG a c [Letter.A] (actG a c w d) = actG a c (Letter.A :: w) d := rfl
  rw [e1, e2, hG w (by omega), hG (Letter.C :: w) (by simp; omega),
    hG (Letter.A :: w) (by simp; omega)]
  simp only [lamG_cons_A, lamG_cons_C, List.length_cons]
  rw [show w.length + 1 + m = (w.length + m) + 1 by omega, catMom_succ']
  have h1 : (w.length : K) + m + 1 ≠ 0 := by exact_mod_cast (by omega : w.length + m + 1 ≠ 0)
  have h3 : (n : K) + (w.length + m) + 2 ≠ 0 := by exact_mod_cast (by omega : n + (w.length + m) + 2 ≠ 0)
  push_cast
  field_simp
  ring

theorem beta_delta_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 5 ≤ p) :
    dot N (betaRow a c N n b) (actG a c w (deltaV a c m d)) = 0 := by
  rw [dot_deltaV, beta_zero hG (by simp; omega), beta_zero hG (by simp; omega)]; ring

theorem gamma_eps_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 5 ≤ p) :
    dot N (gammaRow a c N n b) (actG a c w (epsV a c m d)) = 0 := by
  rw [dot_epsV, gamma_zero hG (by simp; omega), gamma_zero hG (by simp; omega)]; ring

theorem gamma_delta_zero (hG : GOrd m n p N c d a b) {w : Word} (hw : w.length + 4 ≤ p) :
    dot N (gammaRow a c N n b) (actG a c w (deltaV a c m d)) = 0 := by
  rw [dot_deltaV, gamma_zero hG (by simp; omega), gamma_zero hG (by simp; omega)]; ring

end Annihilation

/-! ## Omitted stages -/

theorem U1q_last (a : Tab K) (c : Vec K) (N : ℕ) (b : Vec K) (i : ℕ) :
    U1q a c N b i (N - 1) = 0 := by
  exact lactG_A_vanish a c N _ b (by omega)

theorem U1r_last (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) (t : ℕ) :
    U1r a c N n b t (N - 1) = 0 := by
  unfold U1r betaRow
  rw [lactG_sub, lactG_sub, lactG_smul, ← lactG_append, ← lactG_append, ← lactG_append]
  simp only [Pi.sub_apply, Pi.smul_apply, List.cons_append, List.nil_append]
  rw [lactG_A_vanish a c N _ _ (by omega : N ≤ N - 1 + 1),
    lactG_A_vanish a c N _ _ (by omega : N ≤ N - 1 + 1),
    lactG_A_vanish a c N _ _ (by omega : N ≤ N - 1 + 1)]
  simp

theorem V2q_zero (a : Tab K) (c d : Vec K) (j : ℕ) : V2q a c d j 0 = 0 := by
  unfold V2q
  rw [actG_append, actG_wC_apply]
  simp [mulA]

theorem V2r_zero (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) : V2r a c m d t 0 = 0 := by
  unfold V2r
  rw [actG_wA]
  cases t with
  | zero => simp [epsV, mulA]
  | succ t => rw [Function.iterate_succ_apply']; simp [mulA]

theorem V3q_one (a : Tab K) (c d : Vec K) (hc1 : c 1 = 0) (j : ℕ) : V3q a c d j 1 = 0 := by
  unfold V3q
  rw [actG_wC_apply, hc1]
  simp

theorem V3r_one (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (hc1 : c 1 = 0) (t : ℕ) :
    V3r a c m d t 1 = 0 := by
  cases t with
  | zero => rw [V3r_zero, mulCv_apply, hc1, zero_mul]
  | succ t =>
    rw [V3r_succ, actG_wA, Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp [mulA]

/-! ## Passing from the stage sets to full pairings -/

theorem sum_range_pred_eq_dot {N : ℕ} (x v : Vec K) (hx : x (N - 1) = 0) :
    ∑ k ∈ range (N - 1), x k * v k = dot N x v := by
  refine sum_eq_dot_of_vanish (Finset.range_mono (Nat.sub_le N 1)) x v fun k hk hkS => ?_
  simp only [Finset.mem_range] at hk hkS
  rw [show k = N - 1 by omega, hx, zero_mul]

theorem sum_erase_eq_dot {N : ℕ} (l : ℕ) (x v : Vec K) (hv : v l = 0) :
    ∑ k ∈ (range N).erase l, x k * v k = dot N x v := by
  refine sum_eq_dot_of_vanish (Finset.erase_subset _ _) x v fun k hk hkS => ?_
  rw [show k = l by by_contra hne; exact hkS (Finset.mem_erase.2 ⟨hne, hk⟩), hv, mul_zero]

/-! ## Blocks of `U_1 V_1` (stages `range (N - 1)`) -/

section Pair1

variable [CharZero K] {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

public theorem pair1_UL (hG : GOrd m n p N c d a b) {i j : ℕ} (h : i + j + 3 ≤ p) :
    ∑ k ∈ range (N - 1), U1q a c N b i k * V1q a c d j k
      = (m.factorial : K)⁻¹ * catMom (n + 1) (i + j + m) := by
  rw [sum_range_pred_eq_dot _ _ (U1q_last a c N b i)]
  unfold U1q V1q
  rw [dot_lactG, ← actG_append, List.cons_append, List.replicate_append_replicate,
    hG _ (by simp; omega)]
  simp only [lamG_cons_A, lamG_wC, List.length_cons, List.length_replicate]
  rw [show i + j + 1 + m = (i + j + m) + 1 by omega, ← catMom_succ_div]
  push_cast
  ring

public theorem pair1_UR (hG : GOrd m n p N c d a b) {i t : ℕ} (h : i + t + 4 ≤ p) :
    ∑ k ∈ range (N - 1), U1q a c N b i k * V1r a c m d t k = 0 := by
  rw [sum_range_pred_eq_dot _ _ (U1q_last a c N b i)]
  unfold U1q V1r
  rw [dot_lactG, ← actG_append]
  exact delta_zero hG (by simp; omega)

public theorem pair1_LL (hG : GOrd m n p N c d a b) {t j : ℕ} (h : t + j + 4 ≤ p) :
    ∑ k ∈ range (N - 1), U1r a c N n b t k * V1q a c d j k = 0 := by
  rw [sum_range_pred_eq_dot _ _ (U1r_last a c N n b t)]
  unfold U1r V1q
  rw [dot_lactG, ← actG_append]
  exact beta_zero hG (by simp; omega)

public theorem pair1_LR (hG : GOrd m n p N c d a b) {t t' : ℕ} (h : t + t' + 5 ≤ p) :
    ∑ k ∈ range (N - 1), U1r a c N n b t k * V1r a c m d t' k = 0 := by
  rw [sum_range_pred_eq_dot _ _ (U1r_last a c N n b t)]
  unfold U1r V1r
  rw [dot_lactG, ← actG_append]
  exact beta_delta_zero hG (by simp; omega)

end Pair1

/-! ## Blocks of `U_2 V_2` (stages `(range N).erase 0`) -/

section Pair2

variable [CharZero K] {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

omit [CharZero K] in
public theorem pair2_UL (hG : GOrd m n p N c d a b) {i j : ℕ} (h : i + j + 3 ≤ p) :
    ∑ k ∈ (range N).erase 0, U2q a c N b i k * V2q a c d j k
      = ((m + 1).factorial : K)⁻¹ * catMom n (i + j + (m + 1)) := by
  rw [sum_erase_eq_dot 0 _ _ (V2q_zero a c d j)]
  unfold U2q V2q
  rw [dot_lactG, ← actG_append, ← List.append_assoc, List.replicate_append_replicate,
    hG _ (by simp; omega), lamG_append_A, lamG_wC]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  rw [show i + j + 1 + m = i + j + (m + 1) by omega, one_div]

public theorem pair2_UR (hG : GOrd m n p N c d a b) {i t : ℕ} (h : i + t + 4 ≤ p) :
    ∑ k ∈ (range N).erase 0, U2q a c N b i k * V2r a c m d t k = 0 := by
  rw [sum_erase_eq_dot 0 _ _ (V2r_zero a c m d t)]
  unfold U2q V2r
  rw [dot_lactG, ← actG_append]
  exact eps_zero hG (by simp; omega)

public theorem pair2_LL (hG : GOrd m n p N c d a b) {t j : ℕ} (h : t + j + 4 ≤ p) :
    ∑ k ∈ (range N).erase 0, U2r a c N n b t k * V2q a c d j k = 0 := by
  rw [sum_erase_eq_dot 0 _ _ (V2q_zero a c d j)]
  unfold U2r V2q
  rw [dot_lactG, ← actG_append]
  exact gamma_zero hG (by simp; omega)

public theorem pair2_LR (hG : GOrd m n p N c d a b) {t t' : ℕ} (h : t + t' + 5 ≤ p) :
    ∑ k ∈ (range N).erase 0, U2r a c N n b t k * V2r a c m d t' k = 0 := by
  rw [sum_erase_eq_dot 0 _ _ (V2r_zero a c m d t')]
  unfold U2r V2r
  rw [dot_lactG, ← actG_append]
  exact gamma_eps_zero hG (by simp; omega)

end Pair2

/-! ## Blocks of `U_3 V_3` (stages `(range N).erase 1`, case `c 1 = 0`) -/

section Pair3

variable [CharZero K] {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

omit [CharZero K] in
public theorem pair3_UL (hG : GOrd m n p N c d a b) (hc1 : c 1 = 0) {i j : ℕ} (h : i + j + 3 ≤ p) :
    ∑ k ∈ (range N).erase 1, U2q a c N b i k * V3q a c d j k
      = (m.factorial : K)⁻¹ * catMom n (i + j + (m + 1)) := by
  rw [sum_erase_eq_dot 1 _ _ (V3q_one a c d hc1 j)]
  unfold U2q V3q
  rw [dot_lactG, ← actG_append, List.replicate_append_replicate, hG _ (by simp; omega), lamG_wC]
  simp only [List.length_replicate]
  rw [show i + (j + 1) + m = i + j + (m + 1) by omega, one_div]

public theorem pair3_UR (hG : GOrd m n p N c d a b) (hc1 : c 1 = 0) {i t : ℕ} (h : i + t + 4 ≤ p) :
    ∑ k ∈ (range N).erase 1, U2q a c N b i k * V3r a c m d t k = 0 := by
  rw [sum_erase_eq_dot 1 _ _ (V3r_one a c m d hc1 t)]
  unfold U2q
  rw [dot_lactG]
  cases t with
  | zero =>
    rw [V3r_zero]
    change dot N b (actG a c (wC i) (actG a c [Letter.C] (deltaV a c m d))) = 0
    rw [← actG_append]
    exact delta_zero hG (by simp; omega)
  | succ t =>
    rw [V3r_succ, ← actG_append]
    exact delta_zero hG (by simp; omega)

public theorem pair3_LL (hG : GOrd m n p N c d a b) (hc1 : c 1 = 0) {t j : ℕ} (h : t + j + 4 ≤ p) :
    ∑ k ∈ (range N).erase 1, U2r a c N n b t k * V3q a c d j k = 0 := by
  rw [sum_erase_eq_dot 1 _ _ (V3q_one a c d hc1 j)]
  unfold U2r V3q
  rw [dot_lactG, ← actG_append]
  exact gamma_zero hG (by simp; omega)

/-- Includes the `C δ` column `t' = 0` (words of length `≤ t + 3`), a separate case. -/
public theorem pair3_LR (hG : GOrd m n p N c d a b) (hc1 : c 1 = 0) {t t' : ℕ} (h : t + t' + 5 ≤ p) :
    ∑ k ∈ (range N).erase 1, U2r a c N n b t k * V3r a c m d t' k = 0 := by
  rw [sum_erase_eq_dot 1 _ _ (V3r_one a c m d hc1 t')]
  unfold U2r
  rw [dot_lactG]
  cases t' with
  | zero =>
    rw [V3r_zero]
    change dot N (gammaRow a c N n b) (actG a c (wA t) (actG a c [Letter.C] (deltaV a c m d))) = 0
    rw [← actG_append]
    exact gamma_delta_zero hG (by simp; omega)
  | succ t' =>
    rw [V3r_succ, ← actG_append]
    exact gamma_delta_zero hG (by simp; omega)

end Pair3

/-! ## The scaled Hankel blocks are nonsingular (WP5 interface; proved here) -/

/-- `x • hank(a, b)` with `x ≠ 0` has nonzero determinant (`hank(a,b) = gram K Fin.val a b`). -/
public theorem det_smul_hank_ne_zero [CharZero K] {x : K} (hx : x ≠ 0) (q a b : ℕ) :
    (x • gram K (fun i : Fin q => (i : ℕ)) a b).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hx) (gram_det_ne_zero _ Fin.val_injective a b)

public theorem factorial_inv_ne_zero [CharZero K] (m : ℕ) : ((m.factorial : K))⁻¹ ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

end RK

end
