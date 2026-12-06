module

public import RKBound.Gen.Pairing
public import RKBound.Gen.Reduce
public import RKBound.Gen.Rank

/-!
# WP8: staircases, pivots and the three alternatives of Butcher's Theorem 4.3

Blueprint `notes/butcher1975_blueprint.md` §2.4 (tables "Staircases" and "alternatives"), §2.6,
§8 WP8 and "How WP8/WP9 instantiate them". Butcher's text: the paragraphs after (4.1) in the
proof of Theorem 4.3 (pairs `U_1V_1`, `U_2V_2`, `U_3V_3`; [R] NOTES 6, 8, 9).

The consumers (WP9) use only `pair1`, `pair2`, `pair3`, whose statements are fixed. They are
proved here from the eleven pivot lemmas below (vanishing on the far side of the pivot, and
pivot values), the block lemmas of WP7, `rank_dichotomy_finset_lastRows` and `staircase` (WP6),
`det_smul_hank_ne_zero` (WP5), and the reductions of WP2.

Hypotheses of the pair lemmas: those of `thm43` (`5 ≤ p`, `p + 2 ≤ 2(N+1)`,
`2(N+1) + 5 ≤ 3p`), the induction hypothesis `hH : AllDegen K (N-1-r) (p-r)`, and its
consequence (H1) `NoGen K (N-r) (p-r+1)` (Thm 4.2 with `l = 1`), where `r = r43 N p`.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## Helpers (self-contained: they use only the definitions) -/

theorem pv_peelB_apply (a : Tab K) (N : ℕ) (x : Vec K) (j : ℕ) :
    peelB a N x j = ∑ i ∈ (range N).filter (fun i => j < i), x i * a i j := rfl

theorem pv_mulA_apply (a : Tab K) (v : Vec K) (i : ℕ) :
    mulA a v i = ∑ j ∈ range i, a i j * v j := rfl

theorem pv_peelB_vanish (a : Tab K) (N : ℕ) (x : Vec K) {k : ℕ} (hk : N ≤ k + 1) :
    peelB a N x k = 0 := by
  unfold peelB
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- If `x` vanishes at the stages `J < i < N`, then `x^T A` vanishes at the stages `k ≥ J`. -/
theorem pv_peelB_vanish_of (a : Tab K) (N : ℕ) {x : Vec K} {J : ℕ}
    (hx : ∀ i, J < i → i < N → x i = 0) {k : ℕ} (hk : J ≤ k) : peelB a N x k = 0 := by
  unfold peelB
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  rw [hx i (by omega) hi.1, zero_mul]

/-- `x^T A` at stage `j` when `x` vanishes beyond `j + 1`. -/
theorem pv_peelB_single (a : Tab K) (N : ℕ) {x : Vec K} {j : ℕ} (hj : j + 1 < N)
    (hx : ∀ i, j + 1 < i → i < N → x i = 0) : peelB a N x j = x (j + 1) * a (j + 1) j := by
  unfold peelB
  rw [Finset.sum_eq_single (j + 1)]
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [hx i (by omega) hi.1, zero_mul]
  · intro h
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at h
    exact absurd (Nat.lt_succ_self j) (h hj)

theorem pv_lactG_wA (a : Tab K) (c : Vec K) (N t : ℕ) (x : Vec K) :
    lactG a c N (wA t) x = (peelB a N)^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    show lactG a c N (Letter.A :: wA t) x = _
    rw [lactG_cons_A, ih, Function.iterate_succ_apply]

/-- Row vanishing: if `x` vanishes at the stages `i < N` with `N ≤ i + e`, then `x^T A^t`
vanishes at the stages `k < N` with `N ≤ k + t + e`. -/
theorem pv_iter_peelB_vanish (a : Tab K) (N e : ℕ) {x : Vec K}
    (hx : ∀ i, N ≤ i + e → i < N → x i = 0) (t : ℕ) :
    ∀ k, N ≤ k + t + e → k < N → (peelB a N)^[t] x k = 0 := by
  induction t with
  | zero => intro k hk hkN; exact hx k (by omega) hkN
  | succ t ih =>
    intro k hk _
    rw [Function.iterate_succ_apply', pv_peelB_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [ih i (by omega) hi.1, zero_mul]

/-- Row leading value: if `x` vanishes beyond `M + t` (below `N`), then
`(x^T A^t)_M = x_{M+t} ∏_{u<t} a_{M+u+1, M+u}`. -/
theorem pv_iter_peelB_lead (a : Tab K) (N M t : ℕ) (x : Vec K) (hN : M + t < N)
    (hx : ∀ i, M + t < i → i < N → x i = 0) :
    (peelB a N)^[t] x M = x (M + t) * ∏ u ∈ range t, a (M + u + 1) (M + u) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (peelB a N x) (by omega)
      (fun i hi _ => pv_peelB_vanish_of a N (J := M + t + 1)
        (fun i' hi' hi'N => hx i' (by omega) hi'N) (by omega)),
      pv_peelB_single a N (by omega) (fun i hi hiN => hx i (by omega) hiN),
      prod_range_succ, show M + (t + 1) = M + t + 1 by omega]
    ring

theorem pv_bPow_eq_iter (a : Tab K) (N : ℕ) (b : Vec K) (l : ℕ) :
    bPow a N b l = (peelB a N)^[l] b := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [bPow_succ, Function.iterate_succ_apply', ← ih]
    funext j
    rw [pv_peelB_apply, pv_peelB_apply]
    apply Finset.sum_subset
    · intro i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hi'
      have hiN : N - l ≤ i := by
        by_contra h; exact hi' (by omega) hi.2
      cases l with
      | zero => omega
      | succ l =>
        rw [bPow_succ, pv_peelB_vanish a _ _ (by omega), zero_mul]

theorem pv_actG_wA (a : Tab K) (c : Vec K) (t : ℕ) (v : Vec K) :
    actG a c (wA t) v = (mulA a)^[t] v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show actG a c (Letter.A :: wA t) v = _
    rw [actG_cons_A, ih, Function.iterate_succ_apply']

theorem pv_mulA_zero (a : Tab K) (v : Vec K) : mulA a v 0 = 0 := by
  simp [mulA]

theorem pv_mulA_one (a : Tab K) (v : Vec K) : mulA a v 1 = a 1 0 * v 0 := by
  simp [mulA]

theorem pv_mulA_iter_vanish (a : Tab K) {v : Vec K} {k : ℕ} (hv : ∀ j < k, v j = 0) (t : ℕ) :
    ∀ j < k + t, (mulA a)^[t] v j = 0 := by
  induction t with
  | zero => exact hv
  | succ t ih =>
    intro j hj
    rw [Function.iterate_succ_apply', pv_mulA_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), mul_zero]

theorem pv_mulA_iter_lead (a : Tab K) {v : Vec K} {k : ℕ} (hv : ∀ j < k, v j = 0) (t : ℕ) :
    (mulA a)^[t] v (k + t) = (∏ u ∈ range t, a (k + u + 1) (k + u)) * v k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', show k + (t + 1) = k + t + 1 by omega, pv_mulA_apply,
      Finset.sum_eq_single (k + t), ih, prod_range_succ]
    · ring
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [pv_mulA_iter_vanish a hv t i (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-! ## Pivots (blueprint §2.4, table "Staircases"; 0-based effective stages) -/

/-- Pair 1 rows `b^T β A^t` vanish beyond the pivot `N - 2 - t`. -/
theorem U1r_vanish (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) {t k : ℕ}
    (hk : N ≤ k + t + 1) (hkN : k < N) : U1r a c N n b t k = 0 := by
  have hβ : ∀ i, N ≤ i + 1 → i < N → betaRow a c N n b i = 0 := by
    intro i hi _
    simp only [betaRow, lactG_cons_A, lactG_cons_C, lactG_nil, Pi.sub_apply, Pi.smul_apply,
      mulCv_apply, smul_eq_mul, pv_peelB_vanish a N _ hi]
    ring
  rw [U1r, pv_lactG_wA]
  exact pv_iter_peelB_vanish a N 1 hβ t k (by omega) hkN

/-- Pair 1 row pivot: `(1 - c_{N-2}) b^{(t+1)}_{N-2-t}`, with `N = M + t + 2`. -/
theorem U1r_pivot (a : Tab K) (c : Vec K) (n : ℕ) (b : Vec K) {N M t : ℕ}
    (hN : N = M + t + 2) :
    U1r a c N n b t M = (1 - c (M + t)) * bPow a N b (t + 1) M := by
  subst hN
  have hβ : ∀ i, M + t < i → i < M + t + 2 → betaRow a c (M + t + 2) n b i = 0 := by
    intro i hi _
    simp only [betaRow, lactG_cons_A, lactG_cons_C, lactG_nil, Pi.sub_apply, Pi.smul_apply,
      mulCv_apply, smul_eq_mul, pv_peelB_vanish a (M + t + 2) _ (show M + t + 2 ≤ i + 1 by omega)]
    ring
  have h2 : peelB a (M + t + 2) (peelB a (M + t + 2) b) (M + t) = 0 :=
    pv_iter_peelB_vanish a (M + t + 2) 0 (x := b) (fun i hi hiN => by omega) 2 (M + t)
      (by omega) (by omega)
  rw [U1r, pv_lactG_wA, pv_iter_peelB_lead a _ M t _ (by omega) hβ, pv_bPow_eq_iter,
    Function.iterate_succ_apply,
    pv_iter_peelB_lead a _ M t _ (by omega)
      (fun i hi _ => pv_peelB_vanish a _ _ (by omega))]
  simp only [betaRow, lactG_cons_A, lactG_cons_C, lactG_nil, Pi.sub_apply, Pi.smul_apply,
    mulCv_apply, smul_eq_mul, h2]
  ring

/-- Pair 1 columns `A^t δ d` vanish before the pivot `t`. -/
theorem V1r_vanish (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) {t k : ℕ} (hk : k < t) :
    V1r a c m d t k = 0 := by
  rw [V1r, pv_actG_wA]
  exact pv_mulA_iter_vanish a (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) t k
    (by omega)

/-- Pair 1 column pivot: `c_0 (A^t d)_t`. -/
theorem V1r_pivot (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) :
    V1r a c m d t t = c 0 * (mulA a)^[t] d t := by
  have h1 := pv_mulA_iter_lead a (v := deltaV a c m d) (k := 0)
    (fun j hj => absurd hj (Nat.not_lt_zero _)) t
  have h2 := pv_mulA_iter_lead a (v := d) (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) t
  simp only [zero_add] at h1 h2
  rw [V1r, pv_actG_wA, h1, h2]
  simp only [deltaV, Pi.sub_apply, Pi.smul_apply, mulCv_apply, smul_eq_mul, pv_mulA_zero]
  ring

/-- Pair 2 (and 3) rows `b^T γ A^t` vanish beyond the pivot `N - 1 - t` (at stages `< N`). -/
theorem U2r_vanish (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) {t k : ℕ}
    (hk : N ≤ k + t) (hkN : k < N) : U2r a c N n b t k = 0 := by
  have hγ : ∀ i, N ≤ i + 0 → i < N → gammaRow a c N n b i = 0 := fun i hi hiN => by omega
  rw [U2r, pv_lactG_wA]
  exact pv_iter_peelB_vanish a N 0 hγ t k (by omega) hkN

/-- Pair 2 row pivot: `(1 - c_{N-1}) b^{(t)}_{N-1-t}`, with `N = M + t + 1`. -/
theorem U2r_pivot (a : Tab K) (c : Vec K) (n : ℕ) (b : Vec K) {N M t : ℕ}
    (hN : N = M + t + 1) :
    U2r a c N n b t M = (1 - c (M + t)) * bPow a N b t M := by
  subst hN
  rw [U2r, pv_lactG_wA, pv_iter_peelB_lead a _ M t _ (by omega) (fun i hi hiN => by omega),
    pv_bPow_eq_iter, pv_iter_peelB_lead a _ M t _ (by omega) (fun i hi hiN => by omega)]
  simp only [gammaRow, lactG_cons_A, lactG_cons_C, lactG_nil, Pi.sub_apply, Pi.smul_apply,
    mulCv_apply, smul_eq_mul, pv_peelB_vanish a (M + t + 1) b (show M + t + 1 ≤ M + t + 1 by omega)]
  ring

/-- Pair 2 columns `A^t ε d` vanish before the pivot `t + 1`. -/
theorem V2r_vanish (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) {t k : ℕ} (hk : k ≤ t) :
    V2r a c m d t k = 0 := by
  have hε : ∀ j < 1, epsV a c m d j = 0 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [epsV, pv_mulA_zero]
  rw [V2r, pv_actG_wA]
  exact pv_mulA_iter_vanish a hε t k (by omega)

/-- Pair 2 column pivot: `c_1 (A^{t+1} d)_{t+1}`. -/
theorem V2r_pivot (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) :
    V2r a c m d t (t + 1) = c 1 * (mulA a)^[t + 1] d (t + 1) := by
  have hε : ∀ j < 1, epsV a c m d j = 0 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [epsV, pv_mulA_zero]
  have hAd : ∀ j < 1, mulA a d j = 0 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact pv_mulA_zero a d
  have h1 := pv_mulA_iter_lead a hε t
  have h2 := pv_mulA_iter_lead a hAd t
  rw [Nat.add_comm 1 t] at h1 h2
  rw [V2r, pv_actG_wA, h1, Function.iterate_succ_apply, h2]
  simp only [epsV, actG_cons_A, actG_cons_C, actG_nil, Pi.sub_apply, Pi.smul_apply, mulCv_apply,
    smul_eq_mul, pv_mulA_one, pv_mulA_zero]
  ring

/-- Pair 3 columns vanish before their pivots `piv3 t` (`0, 2, 3, …`). -/
theorem V3r_vanish (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) {t k : ℕ} (hk : k < piv3 t) :
    V3r a c m d t k = 0 := by
  cases t with
  | zero => simp at hk
  | succ t =>
    rw [piv3_succ] at hk
    rw [V3r_succ, pv_actG_wA]
    exact pv_mulA_iter_vanish a (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) (t + 2) k
      (by omega)

/-- Pair 3 column pivot, `t = 0` (column `C δ d`): `c_0 (c_0 d_0)`. -/
theorem V3r_pivot_zero (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) :
    V3r a c m d 0 0 = c 0 * (c 0 * d 0) := by
  simp only [V3r_zero, deltaV, mulCv_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pv_mulA_zero]
  ring

/-- Pair 3 column pivot, `t ≥ 1` (column `A^{t+1} δ d`): `c_0 (A^{t+1} d)_{t+1}`. -/
theorem V3r_pivot_succ (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) :
    V3r a c m d (t + 1) (t + 2) = c 0 * (mulA a)^[t + 2] d (t + 2) := by
  rw [V3r_succ]
  exact V1r_pivot a c m d (t + 2)

/-! ## The three alternatives -/

section Pairs

variable [CharZero K] {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

/-- Common closing step of pairs 2 and 3 (columns): if `(A^r d)_r = 0`, then Lemma 3.5 applied
`r` times and deleting the first stage give a scheme with `N - 1 - r` stages and order `p - r`,
degenerate by `hH`; its last abscissa is `c_{N-1}`. -/
theorem c_last_of_diag_zero {r : ℕ} (hH : AllDegen K (N - 1 - r) (p - r))
    (hG : GOrd m n p N c d a b) (hrN : r + 2 ≤ N) (hd : (mulA a)^[r] d r = 0) :
    c (N - 1) = 1 := by
  have hS := (hG.shift_iter r).dropFirst (by simpa using hd)
  rw [show N - r - 1 = N - 1 - r by omega] at hS
  have := (hH _ _ _ _ ⟨_, _, hS⟩).2
  simp only [shV_apply] at this
  rwa [show N - 1 - r - 1 + 1 + r = N - 1 by omega] at this

/-- **Pair 1** (`U_1 V_1`): `c_2 = 0` or `c_{s-1} = 1`. -/
public theorem pair1 (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p))
    (hH1 : NoGen K (N - r43 N p) (p - r43 N p + 1))
    (hG : GOrd m n p N c d a b) : c 0 = 0 ∨ c (N - 2) = 1 := by
  have hr1 := r43_pos hp5 h1 h2
  have hq1 := q43_bound hp5
  have hqr := qr43_bound hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hcnt := count43 hp5 h1 h2
  have hdich := rank_dichotomy_finset_lastRows (K := K) (range (N - 1))
    (q := q43 p) (r := r43 N p) (e := e43 N p)
    (fun i k => U1q a c N b i k) (fun t k => U1r a c N n b t k)
    (fun j k => V1q a c d j k) (fun t k => V1r a c m d t k)
    (((m.factorial : K))⁻¹ • gram K (fun i : Fin (q43 p) => (i : ℕ)) m (n + 1))
    (det_smul_hank_ne_zero (factorial_inv_ne_zero m) _ m (n + 1))
    (fun i j => by
      rw [pair1_UL hG (by have := i.isLt; have := j.isLt; omega)]
      simp [gram])
    (fun i t => pair1_UR hG (by have := i.isLt; have := t.isLt; omega))
    (fun t j => pair1_LL hG (by have := t.isLt; have := j.isLt; omega))
    (fun t t' ht => pair1_LR hG (lowerRight43 hp5 h1 h2 ht t'.isLt))
    (by rw [card_range]; exact hcnt)
  rcases hdich with ⟨α, hα, hvan⟩ | ⟨β, hβ, hvan⟩
  · -- the last `r` rows are dependent: some row pivot vanishes
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => U1r a c N n b t k)
      (fun t => N - 2 - t)
      (fun t t' htt' => U1r_vanish a c N n b
        (by have := t'.isLt; have : (t : ℕ) < t' := htt'; omega) (by omega)) α hα
      (fun t => hvan _ (by simp only [mem_range]; have := t.isLt; omega))
    have ht := t.isLt
    rw [U1r_pivot a c n b (M := N - 2 - t) (t := t) (by omega)] at hpiv
    rcases mul_eq_zero.mp hpiv with hc | hb
    · right
      rw [show N - 2 - (t : ℕ) + t = N - 2 by omega] at hc
      exact (sub_eq_zero.mp hc).symm
    · left
      have hb' := bPow_lead_eq_zero_mono a b (N := N) (M := N - 1 - r43 N p)
        (j := r43 N p - 1 - t) (l := t + 1) (by omega)
        (by rw [show N - 1 - r43 N p + (r43 N p - 1 - t) = N - 2 - t by omega]; exact hb)
      rw [show (t : ℕ) + 1 + (r43 N p - 1 - t) = r43 N p by omega] at hb'
      have hP := (hG.peel_iter (r43 N p)).dropLast
        (by rw [show N - r43 N p - 1 = N - 1 - r43 N p by omega]; exact hb')
      rw [show N - r43 N p - 1 = N - 1 - r43 N p by omega] at hP
      exact (hH c d a _ ⟨m, n + r43 N p, hP⟩).1
  · -- the last `r` columns are dependent: some column pivot vanishes
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => V1r a c m d t k)
      (fun t => (t : ℕ)) (fun t t' htt' => V1r_vanish a c m d htt') β hβ
      (fun t => hvan _ (by simp only [mem_range]; have := t.isLt; omega))
    have ht := t.isLt
    rw [V1r_pivot] at hpiv
    rcases mul_eq_zero.mp hpiv with hc | hd
    · exact Or.inl hc
    · exfalso
      have hd' := mulA_iter_diag_eq_zero_of_le a d (t' := r43 N p - 1) (by omega) hd
      have hS := (hG.shift_iter (r43 N p - 1)).dropFirst (by simpa using hd')
      rw [show N - (r43 N p - 1) - 1 = N - r43 N p by omega,
        show p - (r43 N p - 1) = p - r43 N p + 1 by omega] at hS
      exact hH1 _ _ _ _ ⟨_, _, hS⟩

/-- **Pair 2** (`U_2 V_2`): `c_s = 1` or `c_3 = 0`. -/
public theorem pair2 (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p))
    (hH1 : NoGen K (N - r43 N p) (p - r43 N p + 1))
    (hG : GOrd m n p N c d a b) : c (N - 1) = 1 ∨ c 1 = 0 := by
  have hr1 := r43_pos hp5 h1 h2
  have hq1 := q43_bound hp5
  have hqr := qr43_bound hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hcnt := count43 hp5 h1 h2
  have hdich := rank_dichotomy_finset_lastRows (K := K) ((range N).erase 0)
    (q := q43 p) (r := r43 N p) (e := e43 N p)
    (fun i k => U2q a c N b i k) (fun t k => U2r a c N n b t k)
    (fun j k => V2q a c d j k) (fun t k => V2r a c m d t k)
    ((((m + 1).factorial : K))⁻¹ • gram K (fun i : Fin (q43 p) => (i : ℕ)) (m + 1) n)
    (det_smul_hank_ne_zero (factorial_inv_ne_zero (m + 1)) _ (m + 1) n)
    (fun i j => by
      rw [pair2_UL hG (by have := i.isLt; have := j.isLt; omega)]
      simp [gram])
    (fun i t => pair2_UR hG (by have := i.isLt; have := t.isLt; omega))
    (fun t j => pair2_LL hG (by have := t.isLt; have := j.isLt; omega))
    (fun t t' ht => pair2_LR hG (lowerRight43 hp5 h1 h2 ht t'.isLt))
    (by rw [card_erase_of_mem (by simp; omega), card_range]; exact hcnt)
  rcases hdich with ⟨α, hα, hvan⟩ | ⟨β, hβ, hvan⟩
  · -- rows `b^T γ A^t`
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => U2r a c N n b t k)
      (fun t => N - 1 - t)
      (fun t t' htt' => U2r_vanish a c N n b
        (by have := t'.isLt; have : (t : ℕ) < t' := htt'; omega) (by omega)) α hα
      (fun t => hvan _ (by simp only [mem_erase, mem_range]; have := t.isLt; omega))
    have ht := t.isLt
    rw [U2r_pivot a c n b (M := N - 1 - t) (t := t) (by omega)] at hpiv
    rcases mul_eq_zero.mp hpiv with hc | hb
    · left
      rw [show N - 1 - (t : ℕ) + t = N - 1 by omega] at hc
      exact (sub_eq_zero.mp hc).symm
    · exfalso
      have hb' := bPow_lead_eq_zero_mono a b (N := N) (M := N - r43 N p)
        (j := r43 N p - 1 - t) (l := t) (by omega)
        (by rw [show N - r43 N p + (r43 N p - 1 - t) = N - 1 - t by omega]; exact hb)
      rw [show (t : ℕ) + (r43 N p - 1 - t) = r43 N p - 1 by omega] at hb'
      have hP := (hG.peel_iter (r43 N p - 1)).dropLast
        (by rw [show N - (r43 N p - 1) - 1 = N - r43 N p by omega]; exact hb')
      rw [show N - (r43 N p - 1) - 1 = N - r43 N p by omega,
        show p - (r43 N p - 1) = p - r43 N p + 1 by omega] at hP
      exact hH1 _ _ _ _ ⟨_, _, hP⟩
  · -- columns `A^t ε d`
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => V2r a c m d t k)
      (fun t => (t : ℕ) + 1)
      (fun t t' htt' => V2r_vanish a c m d (by have : (t : ℕ) < t' := htt'; omega)) β hβ
      (fun t => hvan _ (by simp only [mem_erase, mem_range]; have := t.isLt; omega))
    have ht := t.isLt
    rw [V2r_pivot] at hpiv
    rcases mul_eq_zero.mp hpiv with hc | hd
    · exact Or.inr hc
    · left
      have hd' := mulA_iter_diag_eq_zero_of_le a d (t' := r43 N p) (by omega) hd
      exact c_last_of_diag_zero hH hG hrN hd'

/-- **Pair 3** (`U_3 V_3` with the corrected `V_3`, case `c_3 = 0`): `c_2 = 0` or `c_s = 1`. -/
public theorem pair3 (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p))
    (hH1 : NoGen K (N - r43 N p) (p - r43 N p + 1))
    (hG : GOrd m n p N c d a b) (hc1 : c 1 = 0) : c 0 = 0 ∨ c (N - 1) = 1 := by
  have hr1 := r43_pos hp5 h1 h2
  have hq1 := q43_bound hp5
  have hqr := qr43_bound hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hcnt := count43 hp5 h1 h2
  have hpiv3 : ∀ t : ℕ, piv3 t ≤ t + 1 ∧ piv3 t ≠ 1 := by
    intro t; unfold piv3; split_ifs <;> omega
  have hdich := rank_dichotomy_finset_lastRows (K := K) ((range N).erase 1)
    (q := q43 p) (r := r43 N p) (e := e43 N p)
    (fun i k => U2q a c N b i k) (fun t k => U2r a c N n b t k)
    (fun j k => V3q a c d j k) (fun t k => V3r a c m d t k)
    (((m.factorial : K))⁻¹ • gram K (fun i : Fin (q43 p) => (i : ℕ)) (m + 1) n)
    (det_smul_hank_ne_zero (factorial_inv_ne_zero m) _ (m + 1) n)
    (fun i j => by
      rw [pair3_UL hG hc1 (by have := i.isLt; have := j.isLt; omega)]
      simp [gram])
    (fun i t => pair3_UR hG hc1 (by have := i.isLt; have := t.isLt; omega))
    (fun t j => pair3_LL hG hc1 (by have := t.isLt; have := j.isLt; omega))
    (fun t t' ht => pair3_LR hG hc1 (lowerRight43 hp5 h1 h2 ht t'.isLt))
    (by rw [card_erase_of_mem (by simp; omega), card_range]; exact hcnt)
  rcases hdich with ⟨α, hα, hvan⟩ | ⟨β, hβ, hvan⟩
  · -- rows `b^T γ A^t` (as for pair 2; the pivots `N - 1 - t ≥ 2` avoid stage 1)
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => U2r a c N n b t k)
      (fun t => N - 1 - t)
      (fun t t' htt' => U2r_vanish a c N n b
        (by have := t'.isLt; have : (t : ℕ) < t' := htt'; omega) (by omega)) α hα
      (fun t => hvan _ (by simp only [mem_erase, mem_range]; have := t.isLt; omega))
    have ht := t.isLt
    rw [U2r_pivot a c n b (M := N - 1 - t) (t := t) (by omega)] at hpiv
    rcases mul_eq_zero.mp hpiv with hc | hb
    · right
      rw [show N - 1 - (t : ℕ) + t = N - 1 by omega] at hc
      exact (sub_eq_zero.mp hc).symm
    · exfalso
      have hb' := bPow_lead_eq_zero_mono a b (N := N) (M := N - r43 N p)
        (j := r43 N p - 1 - t) (l := t) (by omega)
        (by rw [show N - r43 N p + (r43 N p - 1 - t) = N - 1 - t by omega]; exact hb)
      rw [show (t : ℕ) + (r43 N p - 1 - t) = r43 N p - 1 by omega] at hb'
      have hP := (hG.peel_iter (r43 N p - 1)).dropLast
        (by rw [show N - (r43 N p - 1) - 1 = N - r43 N p by omega]; exact hb')
      rw [show N - (r43 N p - 1) - 1 = N - r43 N p by omega,
        show p - (r43 N p - 1) = p - r43 N p + 1 by omega] at hP
      exact hH1 _ _ _ _ ⟨_, _, hP⟩
  · -- columns `C δ d`, `A^{t+1} δ d` (pivots `0, 2, 3, …`)
    obtain ⟨t, -, -, hpiv⟩ := staircase (fun (t : Fin (r43 N p)) k => V3r a c m d t k)
      (fun t => piv3 t)
      (fun t t' htt' => V3r_vanish a c m d (by
        have : (t : ℕ) < t' := htt'
        unfold piv3; split_ifs <;> omega)) β hβ
      (fun t => hvan _ (by
        simp only [mem_erase, mem_range]; have := t.isLt; have := hpiv3 t; omega))
    have ht := t.isLt
    have key : c 0 = 0 ∨ (mulA a)^[r43 N p] d (r43 N p) = 0 := by
      generalize ht0 : (t : ℕ) = t0 at hpiv ht
      rcases t0 with _ | t0
      · rw [piv3_zero, V3r_pivot_zero] at hpiv
        rcases mul_eq_zero.mp hpiv with hc | hcd
        · exact Or.inl hc
        rcases mul_eq_zero.mp hcd with hc | hd
        · exact Or.inl hc
        · exact Or.inr (mulA_iter_diag_eq_zero_of_le a d (t := 0) (Nat.zero_le _) hd)
      · rw [piv3_succ, V3r_pivot_succ] at hpiv
        rcases mul_eq_zero.mp hpiv with hc | hd
        · exact Or.inl hc
        · exact Or.inr (mulA_iter_diag_eq_zero_of_le a d (by omega) hd)
    rcases key with hc | hd
    · exact Or.inl hc
    · exact Or.inr (c_last_of_diag_zero hH hG hrN hd)

end Pairs

end RK

end
