module

public import RKBound.Gen.Basic

public section

/-!
# WP2: stage reductions, Butcher's Lemmas 3.4, 3.5, 3.7, 3.8 and Theorem 3.6

Blueprint `notes/butcher1975_blueprint.md` §1.5, §1.6, §8 WP2. Statements fixed by WP0;
implementers may add auxiliary lemmas but must not change the statements below.
Proofs: each reduction is one `GOrd` condition plus a moment identity (`catMom_succ_div`,
`catMom_sub`, `lamG_append_A`, `lamG_append_C`), see the table in §1.5.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K] [CharZero K]
variable {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

/-! ## Auxiliary lemmas (self-contained: they do not use the lemmas of `Basic`) -/

omit [CharZero K] in
private theorem dot_smul_right' (N : ℕ) (b v : Vec K) (x : K) :
    dot N b (x • v) = x * dot N b v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [CharZero K] in
private theorem red_mulA_smul' (a : Tab K) (x : K) (v : Vec K) : mulA a (x • v) = x • mulA a v := by
  funext i
  simp only [mulA, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [CharZero K] in
private theorem actG_smul' (a : Tab K) (c : Vec K) (w : Word) (x : K) (v : Vec K) :
    actG a c w (x • v) = x • actG a c w v := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l
    · rw [actG_cons_A, actG_cons_A, ih, red_mulA_smul']
    · rw [actG_cons_C, actG_cons_C, ih]
      funext i
      simp only [mulCv_apply, Pi.smul_apply, smul_eq_mul]
      ring

omit [CharZero K] in
private theorem actG_append' (a : Tab K) (c : Vec K) (w w' : Word) (v : Vec K) :
    actG a c (w ++ w') v = actG a c w (actG a c w' v) := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [ih]

private theorem lamG_append_A' (m : ℕ) (w : Word) :
    (lamG m (w ++ [Letter.A]) : K) = lamG (m + 1) w := by
  induction w with
  | nil =>
    rw [List.nil_append, lamG_cons_A, lamG_nil, lamG_nil, Nat.factorial_succ, List.length_nil,
      Nat.cast_zero, zero_add]
    have h1 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    push_cast
    field_simp
  | cons l w ih =>
    cases l
    · rw [List.cons_append, lamG_cons_A, lamG_cons_A, ih, List.length_append,
        List.length_singleton]
      push_cast
      ring_nf
    · rw [List.cons_append, lamG_cons_C, lamG_cons_C, ih]

private theorem lamG_append_C' (m : ℕ) (w : Word) :
    (lamG m (w ++ [Letter.C]) : K) = ((m : K) + 1) * lamG (m + 1) w := by
  induction w with
  | nil =>
    rw [List.nil_append, lamG_cons_C, lamG_nil, lamG_nil, Nat.factorial_succ]
    have h1 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    push_cast
    field_simp
  | cons l w ih =>
    cases l
    · rw [List.cons_append, lamG_cons_A, lamG_cons_A, ih, List.length_append,
        List.length_singleton]
      push_cast
      ring_nf
    · rw [List.cons_append, lamG_cons_C, lamG_cons_C, ih]

private theorem lamG_ne_zero' (m : ℕ) (w : Word) : (lamG m w : K) ≠ 0 := by
  induction w with
  | nil => simp [Nat.factorial_ne_zero]
  | cons x w ih =>
    cases x
    · rw [lamG_cons_A]
      have : (w.length : K) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + m)
      exact div_ne_zero ih this
    · rwa [lamG_cons_C]

private theorem catMom_ne_zero' (n k : ℕ) : (catMom n k : K) ≠ 0 := by
  unfold catMom
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

omit [CharZero K] in
/-- Vanishing below `l` is kept by every word. -/
private theorem actG_vanish_lt (a : Tab K) (c : Vec K) (w : Word) {v : Vec K} {l : ℕ}
    (hv : ∀ j < l, v j = 0) : ∀ j < l, actG a c w v j = 0 := by
  induction w with
  | nil => exact hv
  | cons x w ih =>
    intro j hj
    cases x
    · simp only [actG_cons_A, mulA]
      exact Finset.sum_eq_zero fun k hk => by
        rw [ih k (by simp only [Finset.mem_range] at hk; omega), mul_zero]
    · simp only [actG_cons_C, mulCv_apply, ih j hj, mul_zero]

omit [CharZero K] in
/-- `A^l d` vanishes below `l`. -/
private theorem mulA_iter_vanish_lt (a : Tab K) (d : Vec K) (l : ℕ) :
    ∀ j < l, (mulA a)^[l] d j = 0 := by
  induction l with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ l ih =>
    intro j hj
    rw [Function.iterate_succ_apply']
    simp only [mulA]
    exact Finset.sum_eq_zero fun k hk => by
      rw [ih k (by simp only [Finset.mem_range] at hk; omega), mul_zero]

omit [CharZero K] in
/-- Deleting the first `l` stages commutes with `A` on vectors vanishing there. -/
private theorem mulA_shT_shV (a : Tab K) {u : Vec K} {l : ℕ} (hu : ∀ j < l, u j = 0) (i : ℕ) :
    mulA (shT l a) (shV l u) i = mulA a u (i + l) := by
  simp only [mulA, shT_apply, shV_apply]
  have h0 : ∑ j ∈ range l, a (l + i) j * u j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hu j (by simpa using hj), mul_zero]
  rw [add_comm i l, Finset.sum_range_add, h0, zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm l j]

omit [CharZero K] in
/-- Deleting the first `l` stages commutes with every word on vectors vanishing there. -/
private theorem actG_shift (a : Tab K) (c : Vec K) (w : Word) {v : Vec K} {l : ℕ}
    (hv : ∀ j < l, v j = 0) :
    actG (shT l a) (shV l c) w (shV l v) = shV l (actG a c w v) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    funext i
    cases x
    · rw [actG_cons_A, actG_cons_A, ih, shV_apply, mulA_shT_shV a (actG_vanish_lt a c w hv)]
    · simp only [actG_cons_C, ih, mulCv_apply, shV_apply]

omit [CharZero K] in
private theorem dot_shV_one {N : ℕ} {b v : Vec K} (hv : v 0 = 0) :
    dot N b v = dot (N - 1) (shV 1 b) (shV 1 v) := by
  cases N with
  | zero => simp [dot]
  | succ M =>
    simp only [dot, Finset.sum_range_succ', shV_apply, hv, mul_zero, add_zero,
      Nat.add_sub_cancel]

omit [CharZero K] in
/-- Locality in `c`: changing `c` at stages `≥ N` does not change `w v` below `N`. -/
private theorem actG_congr_c (a : Tab K) {c c' : Vec K} {N : ℕ} (hc : ∀ i < N, c' i = c i)
    (w : Word) (v : Vec K) : ∀ i < N, actG a c' w v i = actG a c w v i := by
  induction w with
  | nil => intro i _; rfl
  | cons x w ih =>
    intro i hi
    cases x
    · simp only [actG_cons_A, mulA]
      exact Finset.sum_congr rfl fun j hj => by
        rw [ih j (by simp only [Finset.mem_range] at hj; omega)]
    · simp only [actG_cons_C, mulCv_apply, hc i hi, ih i hi]

omit [CharZero K] in
/-- `GOrd.dropFirst`, stated here so that `GOrd.shift` (above it) can use it. -/
private theorem dropFirst_aux (hd : d 0 = 0) (h : GOrd m n p N c d a b) :
    GOrd m n p (N - 1) (shV 1 c) (shV 1 d) (shT 1 a) (shV 1 b) := by
  intro w hw
  have hv : ∀ j < 1, d j = 0 := fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hd
  rw [actG_shift a c w hv, ← dot_shV_one (actG_vanish_lt a c w hv 0 Nat.one_pos)]
  exact h w hw

/-! ## The four lemmas of Section 3 -/

/-- **Lemma 3.4** (peel): weights `b A`; `(m, n+1)`-order `p-1` on `N-1` stages. -/
theorem GOrd.peel (h : GOrd m n p N c d a b) :
    GOrd m (n + 1) (p - 1) (N - 1) c d a (peelB a N b) := by
  intro w hw
  have h1 := h (Letter.A :: w) (by simp only [List.length_cons]; omega)
  simp only [actG_cons_A, lamG_cons_A, List.length_cons] at h1
  rw [dot_mulA] at h1
  rw [h1, ← catMom_succ_div n (w.length + m), show w.length + 1 + m = w.length + m + 1 by omega]
  push_cast
  ring

/-- **Lemma 3.5** before deleting the first stage: `d ↦ A d`, `(m+1, n)`-order `p-1`. -/
theorem GOrd.shiftD (h : GOrd m n p N c d a b) :
    GOrd (m + 1) n (p - 1) N c (mulA a d) a b := by
  intro w hw
  have h1 := h (w ++ [Letter.A]) (by simp only [List.length_append, List.length_singleton]; omega)
  rw [actG_append', lamG_append_A'] at h1
  simp only [List.length_append, List.length_singleton, actG_cons_A, actG_nil] at h1
  rw [h1, show w.length + 1 + m = w.length + (m + 1) by omega]

/-- **Lemma 3.5** (shift): `d ↦ A d`, then delete the first stage (where `A d` vanishes). -/
theorem GOrd.shift (h : GOrd m n p N c d a b) :
    GOrd (m + 1) n (p - 1) (N - 1) (shV 1 c) (shV 1 (mulA a d)) (shT 1 a) (shV 1 b) := by
  exact dropFirst_aux (by simp [mulA]) h.shiftD

/-- **Lemma 3.7** (weight): weights `b (1 - c)/(n+1)`, `(m, n+1)`-order `p-1`. -/
theorem GOrd.weight (h : GOrd m n p N c d a b) :
    GOrd m (n + 1) (p - 1) N c d a (weightB c n b) := by
  intro w hw
  have h0 := h w (by omega)
  have h1 := h (Letter.C :: w) (by simp only [List.length_cons]; omega)
  simp only [actG_cons_C, lamG_cons_C, List.length_cons] at h1
  have key : dot N (weightB c n b) (actG a c w d) =
      (dot N b (actG a c w d) - dot N b (mulCv c (actG a c w d))) / ((n : K) + 1) := by
    unfold dot
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [weightB_apply, mulCv_apply]
    ring
  rw [key, h0, h1, ← mul_sub, show w.length + 1 + m = w.length + m + 1 by omega, catMom_sub]
  have : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp

/-- **Lemma 3.8** (scale): `d ↦ c d/(m+1)`, `(m+1, n)`-order `p-1`. -/
theorem GOrd.scale (h : GOrd m n p N c d a b) :
    GOrd (m + 1) n (p - 1) N c (scaleD c m d) a b := by
  intro w hw
  have h1 := h (w ++ [Letter.C]) (by simp only [List.length_append, List.length_singleton]; omega)
  rw [actG_append', lamG_append_C'] at h1
  simp only [List.length_append, List.length_singleton, actG_cons_C, actG_nil] at h1
  have hs : scaleD c m d = ((m : K) + 1)⁻¹ • mulCv c d := by
    funext i
    simp only [scaleD_apply, Pi.smul_apply, mulCv_apply, smul_eq_mul]
    ring
  rw [hs, actG_smul', dot_smul_right', h1, show w.length + 1 + m = w.length + (m + 1) by omega]
  have : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp

/-! ## Deleting and adding stages (blueprint §1.5, structural lemmas) -/

set_option linter.unusedSectionVars false in
/-- Delete the first stage when `d 0 = 0`. -/
theorem GOrd.dropFirst (hd : d 0 = 0) (h : GOrd m n p N c d a b) :
    GOrd m n p (N - 1) (shV 1 c) (shV 1 d) (shT 1 a) (shV 1 b) := by
  exact dropFirst_aux hd h

set_option linter.unusedSectionVars false in
/-- Delete the last stage when its weight vanishes. -/
theorem GOrd.dropLast (hb : b (N - 1) = 0) (h : GOrd m n p N c d a b) :
    GOrd m n p (N - 1) c d a b := by
  intro w hw
  rw [← h w hw]
  cases N with
  | zero => rfl
  | succ M =>
    simp only [Nat.add_sub_cancel] at hb ⊢
    simp [dot, Finset.sum_range_succ, hb]

set_option linter.unusedSectionVars false in
/-- Add a last stage with weight `0` and arbitrary abscissa (`c'` agrees with `c` below `N`). -/
theorem GOrd.pad {c' : Vec K} (h : GOrd m n p N c d a b) (hc : ∀ i < N, c' i = c i) :
    GOrd m n p (N + 1) c' d a (cut N b) := by
  intro w hw
  rw [dot_cut (Nat.le_succ N), ← h w hw]
  unfold dot
  exact Finset.sum_congr rfl fun i hi => by
    rw [actG_congr_c a hc w d i (by simpa using hi)]

/-! ## Iterates -/

/-- Lemma 3.4 applied `l` times. -/
theorem GOrd.peel_iter (l : ℕ) (h : GOrd m n p N c d a b) :
    GOrd m (n + l) (p - l) (N - l) c d a (bPow a N b l) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [show n + (l + 1) = n + l + 1 by omega, show p - (l + 1) = p - l - 1 by omega,
      show N - (l + 1) = N - l - 1 by omega, bPow_succ]
    exact ih.peel

/-- Lemma 3.5 applied `l` times (with the first `l` stages deleted). -/
theorem GOrd.shift_iter (l : ℕ) (h : GOrd m n p N c d a b) :
    GOrd (m + l) n (p - l) (N - l) (shV l c) (shV l ((mulA a)^[l] d)) (shT l a) (shV l b) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    have := ih.shift
    have e1 : ∀ v : Vec K, shV 1 (shV l v) = shV (l + 1) v := fun v => by
      funext i
      simp only [shV_apply]
      rw [show i + 1 + l = i + (l + 1) by omega]
    have e2 : shT 1 (shT l a) = shT (l + 1) a := by
      funext i j
      simp only [shT_apply]
      rw [show i + 1 + l = i + (l + 1) by omega, show j + 1 + l = j + (l + 1) by omega]
    have e3 : shV 1 (mulA (shT l a) (shV l ((mulA a)^[l] d))) =
        shV (l + 1) (mulA a ((mulA a)^[l] d)) := by
      funext i
      simp only [shV_apply]
      rw [mulA_shT_shV a (mulA_iter_vanish_lt a d l), show i + 1 + l = i + (l + 1) by omega]
    rw [e3, e1 c, e1 b, e2] at this
    rw [show m + (l + 1) = m + l + 1 by omega, show p - (l + 1) = p - l - 1 by omega,
      show N - (l + 1) = N - l - 1 by omega, Function.iterate_succ_apply']
    exact this

/-! ## Theorem 3.6 and the base fact (blueprint §1.6) -/

/-- **Theorem 3.6**: nonexistence propagates, `NoGen K N p → NoGen K (N+l) (p+l)`. -/
theorem noGen_shift (l : ℕ) (h : NoGen K N p) : NoGen K (N + l) (p + l) := by
  rintro c d a b ⟨m, n, hG⟩
  have h' := hG.peel_iter l
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h'
  exact h c d a (bPow a (N + l) b l) ⟨m, n + l, h'⟩

/-- Butcher's (s,p) = (3,4): no generalized scheme with 2 effective stages has order 4
(the word `AA` gives `0 = lamG m [A,A] * catMom n (m+2) ≠ 0`). -/
theorem noGen_2_4 : NoGen K 2 4 := by
  rintro c d a b ⟨m, n, h⟩
  have h1 := h [Letter.A, Letter.A] (by simp)
  have hl : dot 2 b (actG a c [Letter.A, Letter.A] d) = 0 := by
    simp [dot, mulA, Finset.sum_range_succ]
  rw [hl] at h1
  exact mul_ne_zero (lamG_ne_zero' m _) (catMom_ne_zero' n _) h1.symm

/-- Butcher's (S, S+1), `S ≥ 3`: `NoGen K N (N+2)` for `N ≥ 2`. -/
theorem noGen_succ_succ (hN : 2 ≤ N) : NoGen K N (N + 2) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hN
  have := noGen_shift (K := K) l noGen_2_4
  rwa [show 2 + l + 2 = 4 + l by omega]

end RK

end
