module

public import RKBound.Gen.Defs

public section

/-!
# WP1: basic calculus of `actG`, `lactG`, `bPow`, `lamG`

Blueprint `notes/butcher1975_blueprint.md` §1.3, §1.5 ("Structural lemmas", "Iterates"), §8 WP1.
These are the structural facts behind Butcher's Lemmas 3.4-3.8 and the staircases of
Theorem 4.3. Statements fixed by WP0; implementers may add auxiliary lemmas but must not change
the statements below.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]


/-! ## Auxiliary lemmas (WP1) -/

theorem mulA_add' (a : Tab K) (v v' : Vec K) : mulA a (v + v') = mulA a v + mulA a v' := by
  funext i; simp [mulA, mul_add, sum_add_distrib]

theorem mulA_smul' (a : Tab K) (x : K) (v : Vec K) : mulA a (x • v) = x • mulA a v := by
  funext i; simp only [mulA, Pi.smul_apply, smul_eq_mul, mul_sum]; congr 1; funext j; ring

theorem peelB_sub' (a : Tab K) (N : ℕ) (x y : Vec K) :
    peelB a N (x - y) = peelB a N x - peelB a N y := by
  funext j; simp [peelB, sub_mul, sum_sub_distrib]

theorem peelB_smul' (a : Tab K) (N : ℕ) (z : K) (x : Vec K) :
    peelB a N (z • x) = z • peelB a N x := by
  funext j; simp only [peelB, Pi.smul_apply, smul_eq_mul, mul_sum]; congr 1; funext i; ring

/-- Pointwise locality, for every `i' ≤ i`. -/
theorem actG_congr_aux {a a' : Tab K} {c c' v v' : Vec K} (w : Word) {i : ℕ}
    (ha : ∀ i' j', j' < i' → i' ≤ i → a i' j' = a' i' j')
    (hc : ∀ j ≤ i, c j = c' j) (hv : ∀ j ≤ i, v j = v' j) :
    ∀ i' ≤ i, actG a c w v i' = actG a' c' w v' i' := by
  induction w with
  | nil => exact hv
  | cons l w ih =>
    cases l with
    | A =>
      intro i' hi'
      simp only [actG_cons_A, mulA]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ha i' j hj hi', ih j (by omega)]
    | C =>
      intro i' hi'
      simp only [actG_cons_C, mulCv_apply]
      rw [hc i' hi', ih i' hi']

/-- `x^T A` vanishes at the stages `k ≥ N - 1`. -/
theorem peelB_high_vanish (a : Tab K) (N : ℕ) (x : Vec K) {k : ℕ} (hk : N ≤ k + 1) :
    peelB a N x k = 0 := by
  simp only [peelB]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- Row actions preserve vanishing at the stages `k ≥ N - 1`. -/
theorem lactG_high_vanish (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) {x : Vec K}
    (hx : ∀ k, N ≤ k + 1 → x k = 0) : ∀ k, N ≤ k + 1 → lactG a c N w x k = 0 := by
  induction w generalizing x with
  | nil => exact hx
  | cons l w ih =>
    cases l with
    | A => exact ih (fun k hk => peelB_high_vanish a N x hk)
    | C =>
      refine ih (fun k hk => ?_)
      rw [mulCv_apply, hx k hk, mul_zero]

/-- Vanishing for row vectors, with a `≤` threshold `L` (so that `L = 0` means "everywhere"). -/
theorem lactG_vanish_aux (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) :
    ∀ (L : ℕ) {x : Vec K}, (∀ k', L ≤ k' → k' < N → x k' = 0) →
      ∀ k, L ≤ k + w.count Letter.A → k < N → lactG a c N w x k = 0 := by
  induction w with
  | nil => intro L x hx k hk hkN; exact hx k (by simpa using hk) hkN
  | cons l w ih =>
    cases l with
    | A =>
      intro L x hx k hk hkN
      simp only [List.count_cons_self] at hk
      rw [lactG_cons_A]
      refine ih (L - 1) (fun k' hk' hk'N => ?_) k (by omega) hkN
      simp only [peelB]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [hx i (by omega) hi.1, zero_mul]
    | C =>
      intro L x hx k hk hkN
      rw [List.count_cons_of_ne (by decide)] at hk
      rw [lactG_cons_C]
      refine ih L (fun k' hk' hk'N => ?_) k hk hkN
      rw [mulCv_apply, hx k' hk' hk'N, mul_zero]

/-- One step of `bPow` at the stage below its last two: `b^{(k+1)}_M = b^{(k)}_{M+1} a_{M+1,M}`
when `N = M + k + 2`. -/
theorem bPow_step (a : Tab K) (b : Vec K) {N M k : ℕ} (hN : N = M + k + 2) :
    bPow a N b (k + 1) M = bPow a N b k (M + 1) * a (M + 1) M := by
  rw [bPow_succ]
  simp only [peelB]
  have hs : N - k = M + 2 := by omega
  rw [hs, Finset.sum_eq_single (M + 1)]
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · intro h; exact absurd (by simp) h

/-! ## Link to the existing API (blueprint §1.3 remark (iii)) -/

/-- `act` is `actG` with `c = nodes a`. -/
theorem act_eq_actG (a : Tab K) (w : Word) (v : Vec K) : act a w v = actG a (nodes a) w v := by
  induction w generalizing v with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => simp only [act, actG_cons_A, ih]
    | C => simp only [act, actG_cons_C, ih]; rfl

/-! ## Linearity and composition -/

theorem actG_add (a : Tab K) (c : Vec K) (w : Word) (v v' : Vec K) :
    actG a c w (v + v') = actG a c w v + actG a c w v' := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => rw [actG_cons_A, actG_cons_A, actG_cons_A, ih, mulA_add']
    | C =>
      rw [actG_cons_C, actG_cons_C, actG_cons_C, ih]
      funext i; simp [mul_add]

theorem actG_smul (a : Tab K) (c : Vec K) (w : Word) (x : K) (v : Vec K) :
    actG a c w (x • v) = x • actG a c w v := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => rw [actG_cons_A, actG_cons_A, ih, mulA_smul']
    | C =>
      rw [actG_cons_C, actG_cons_C, ih]
      funext i; simp only [mulCv_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem actG_sub (a : Tab K) (c : Vec K) (w : Word) (v v' : Vec K) :
    actG a c w (v - v') = actG a c w v - actG a c w v' := by
  have h := actG_add a c w (v - v') v'
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem actG_sum {ι : Type*} (a : Tab K) (c : Vec K) (w : Word) (s : Finset ι) (f : ι → Vec K) :
    actG a c w (∑ i ∈ s, f i) = ∑ i ∈ s, actG a c w (f i) := by
  let f : Vec K →+ Vec K :=
    { toFun := actG a c w, map_zero' := by
        have h := actG_smul a c w 0 0; simpa using h
      map_add' := actG_add a c w }
  exact map_sum f _ _

theorem actG_append (a : Tab K) (c : Vec K) (w w' : Word) (v : Vec K) :
    actG a c (w ++ w') v = actG a c w (actG a c w' v) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => simp only [List.cons_append, actG_cons_A, ih]
    | C => simp only [List.cons_append, actG_cons_C, ih]

theorem actG_wA (a : Tab K) (c : Vec K) (t : ℕ) (v : Vec K) :
    actG a c (wA t) v = (mulA a)^[t] v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show actG a c (Letter.A :: wA t) v = _
    rw [actG_cons_A, ih, Function.iterate_succ_apply']

theorem lactG_append (a : Tab K) (c : Vec K) (N : ℕ) (w w' : Word) (x : Vec K) :
    lactG a c N (w ++ w') x = lactG a c N w' (lactG a c N w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => simp only [List.cons_append, lactG_cons_A, ih]
    | C => simp only [List.cons_append, lactG_cons_C, ih]

theorem lactG_sub (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) (x y : Vec K) :
    lactG a c N w (x - y) = lactG a c N w x - lactG a c N w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => rw [lactG_cons_A, lactG_cons_A, lactG_cons_A, peelB_sub', ih]
    | C =>
      rw [lactG_cons_C, lactG_cons_C, lactG_cons_C, ← ih]
      congr 1; funext i; simp [mul_sub]

theorem lactG_smul (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) (z : K) (x : Vec K) :
    lactG a c N w (z • x) = z • lactG a c N w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | A => rw [lactG_cons_A, lactG_cons_A, peelB_smul', ih]
    | C =>
      rw [lactG_cons_C, lactG_cons_C, ← ih]
      congr 1; funext i; simp only [mulCv_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## Locality and vanishing -/

/-- **Locality.** `actG a c w v i` depends only on `c j`, `v j` (`j ≤ i`) and `a i' j'`
(`j' < i' ≤ i`). -/
theorem actG_congr {a a' : Tab K} {c c' v v' : Vec K} (w : Word) {i : ℕ}
    (ha : ∀ i' j', j' < i' → i' ≤ i → a i' j' = a' i' j')
    (hc : ∀ j ≤ i, c j = c' j) (hv : ∀ j ≤ i, v j = v' j) :
    actG a c w v i = actG a' c' w v' i := by
  exact actG_congr_aux w ha hc hv i le_rfl

/-- **Vanishing.** If `v` vanishes below `k`, then `w v` vanishes below `k + #A(w)`. -/
theorem actG_vanish (a : Tab K) (c : Vec K) (w : Word) {v : Vec K} {k : ℕ}
    (hv : ∀ j < k, v j = 0) : ∀ j < k + w.count Letter.A, actG a c w v j = 0 := by
  induction w with
  | nil => simpa using hv
  | cons l w ih =>
    cases l with
    | A =>
      intro j hj
      simp only [List.count_cons_self] at hj
      rw [actG_cons_A]
      simp only [mulA]
      refine Finset.sum_eq_zero fun j' hj' => ?_
      rw [Finset.mem_range] at hj'
      rw [ih j' (by omega), mul_zero]
    | C =>
      intro j hj
      rw [List.count_cons_of_ne (by decide)] at hj
      rw [actG_cons_C, mulCv_apply, ih j hj, mul_zero]

theorem mulA_iter_vanish (a : Tab K) {v : Vec K} {k : ℕ} (hv : ∀ j < k, v j = 0) (t : ℕ) :
    ∀ j < k + t, (mulA a)^[t] v j = 0 := by
  intro j hj
  have h := actG_vanish a (fun _ => 0) (wA t) hv j (by simpa using hj)
  rwa [actG_wA] at h

/-- **Leading value** of `A^t v` when `v` vanishes below `k`. -/
theorem mulA_iter_lead (a : Tab K) {v : Vec K} {k : ℕ} (hv : ∀ j < k, v j = 0) (t : ℕ) :
    (mulA a)^[t] v (k + t) = (∏ u ∈ range t, a (k + u + 1) (k + u)) * v k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', prod_range_succ]
    simp only [mulA]
    rw [Finset.sum_eq_single (k + t)]
    · rw [← add_assoc, ih]; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [mulA_iter_vanish a hv t j (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The diagonal values `(A^t d)_t = (∏_{u<t} a_{u+1,u}) d_0` (Butcher's `d^{(t)}` at its first
nonzero stage): if one vanishes, every later one does. -/
theorem mulA_iter_diag_eq_zero_of_le (a : Tab K) (d : Vec K) {t t' : ℕ} (htt' : t ≤ t')
    (h : (mulA a)^[t] d t = 0) : (mulA a)^[t'] d t' = 0 := by
  induction t', htt' using Nat.le_induction with
  | base => exact h
  | succ t' _ ih =>
    have e1 := mulA_iter_lead a (v := d) (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero _)) t'
    have e2 := mulA_iter_lead a (v := d) (k := 0) (fun j hj => absurd hj (Nat.not_lt_zero _))
      (t' + 1)
    simp only [zero_add] at e1 e2
    rw [e2, prod_range_succ, mul_right_comm, ← e1, ih, zero_mul]

/-- Row vectors starting with `A` vanish at the last stage `N - 1` (and beyond). -/
theorem lactG_A_vanish (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) (x : Vec K) {k : ℕ}
    (hk : N ≤ k + 1) : lactG a c N (Letter.A :: w) x k = 0 := by
  rw [lactG_cons_A]
  exact lactG_high_vanish a c N w (fun k' hk' => peelB_high_vanish a N x hk') k hk

/-- **Vanishing for row vectors.** If `x` vanishes at the stages `k'` with `M < k' < N`, then
`x^T w` vanishes at the stages `k < N` with `M < k + #A(w)` (each `A` moves the support down by
one stage). -/
theorem lactG_vanish (a : Tab K) (c : Vec K) (N : ℕ) (w : Word) {x : Vec K} {M : ℕ}
    (hx : ∀ k', M < k' → k' < N → x k' = 0) :
    ∀ k, M < k + w.count Letter.A → k < N → lactG a c N w x k = 0 := by
  intro k hk hkN
  exact lactG_vanish_aux a c N w (M + 1) (fun k' hk' hk'N => hx k' (by omega) hk'N) k
    (by omega) hkN

/-! ## Iterated peeling weights -/

/-- `b^{(l)}` vanishes at the stages `j` with `N ≤ j + l` (for `l ≥ 1`). -/
theorem bPow_vanish (a : Tab K) (N : ℕ) (b : Vec K) {l j : ℕ} (hl : 1 ≤ l) (hj : N ≤ j + l) :
    bPow a N b l j = 0 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [bPow_succ]
  simp only [peelB]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- Leading value: `b^{(l)}_{N-1-l} = b_{N-1} ∏ a_{…}`, written with `N = M + l + 1`. -/
theorem bPow_lead (a : Tab K) (b : Vec K) {N M l : ℕ} (hN : N = M + l + 1) :
    bPow a N b l M = b (M + l) * ∏ u ∈ range l, a (M + u + 1) (M + u) := by
  induction l generalizing M with
  | zero => simp
  | succ l ih =>
    rw [bPow_step a b (M := M) (k := l) (by omega), ih (M := M + 1) (by omega), prod_range_succ']
    have : M + 1 + l = M + (l + 1) := by omega
    rw [this]
    simp only [add_zero]
    have h3 : ∀ u, M + 1 + u = M + (u + 1) := fun u => by omega
    simp only [h3]
    ring

/-- If the leading value of `b^{(l)}` vanishes, so does that of `b^{(l+j)}` (same `N`). -/
theorem bPow_lead_eq_zero_mono (a : Tab K) (b : Vec K) {N M j l : ℕ} (hN : N = M + j + l + 1)
    (h : bPow a N b l (M + j) = 0) : bPow a N b (l + j) M = 0 := by
  induction j generalizing M with
  | zero => simpa using h
  | succ j ih =>
    rw [← add_assoc, bPow_step a b (M := M) (k := l + j) (by omega),
      ih (M := M + 1) (by omega) (by rw [show M + 1 + j = M + (j + 1) by omega]; exact h),
      zero_mul]

/-! ## `lamG` and `catMom` -/

theorem lamG_one (w : Word) : (lamG 1 w : K) = lam w := by
  induction w with
  | nil => simp [lam]
  | cons l w ih =>
    cases l with
    | A =>
      rw [lamG_cons_A, lam, ih]
      congr 1; push_cast; ring
    | C => rw [lamG_cons_C, lam, ih]

theorem lamG_append_A (m : ℕ) (w : Word) :
    (lamG m (w ++ [Letter.A]) : K) = lamG (m + 1) w := by
  induction w with
  | nil =>
    simp only [List.nil_append, lamG_cons_A, lamG_nil, List.length_nil, Nat.cast_zero, zero_add,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, one_div]
    rw [div_eq_mul_inv, mul_inv, mul_comm]
  | cons l w ih =>
    cases l with
    | A =>
      rw [List.cons_append, lamG_cons_A, lamG_cons_A, ih]
      congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
    | C => rw [List.cons_append, lamG_cons_C, lamG_cons_C, ih]

theorem lamG_append_C [CharZero K] (m : ℕ) (w : Word) :
    (lamG m (w ++ [Letter.C]) : K) = ((m : K) + 1) * lamG (m + 1) w := by
  induction w with
  | nil =>
    simp only [List.nil_append, lamG_cons_C, lamG_nil, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    have h1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
  | cons l w ih =>
    cases l with
    | A =>
      rw [List.cons_append, lamG_cons_A, lamG_cons_A, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]; push_cast
      rw [mul_div_assoc]; congr 2; ring
    | C => rw [List.cons_append, lamG_cons_C, lamG_cons_C, ih]

theorem lamG_wC (m j : ℕ) : (lamG m (wC j) : K) = 1 / (m.factorial : K) := by
  induction j with
  | zero => rfl
  | succ j ih => show lamG m (Letter.C :: wC j) = _; rw [lamG_cons_C, ih]

theorem lamG_ne_zero [CharZero K] (m : ℕ) (w : Word) : (lamG m w : K) ≠ 0 := by
  induction w with
  | nil => simp [Nat.factorial_ne_zero]
  | cons l w ih =>
    cases l with
    | A =>
      rw [lamG_cons_A]
      refine div_ne_zero ih ?_
      exact_mod_cast Nat.succ_ne_zero (w.length + m)
    | C => rwa [lamG_cons_C]

theorem catMom_ne_zero [CharZero K] (n k : ℕ) : (catMom n k : K) ≠ 0 := by
  unfold catMom
  exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
    (by exact_mod_cast Nat.factorial_ne_zero _)

end RK

end
