module

public import RKBound.Defs

@[expose] public section

/-!
# Lemma 0 / Lemma 1 (peeling), padding, and the moment identities for `catMom`
-/

open Finset BigOperators

namespace RK

variable {K : Type*} [Field K]

/-- `(A^T b)_j` over the first `s` stages: `∑_{j<i<s} b_i a_{ij}`. -/
def peelB (a : Tab K) (s : ℕ) (b : Vec K) : Vec K :=
  fun j => ∑ i ∈ (range s).filter (fun i => j < i), b i * a i j

/-- `b^T (A v) = (A^T b)^T v`; the last stage does not occur on the right. -/
theorem dot_mulA (a : Tab K) (s : ℕ) (b v : Vec K) :
    dot s b (mulA a v) = dot (s - 1) (peelB a s b) v := by
  unfold dot mulA peelB
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  -- ∑_{i<s} ∑_{j<i} b_i a_ij v_j = ∑_{j<s-1} ∑_{i<s, j<i} b_i a_ij v_j
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at h ⊢
    omega
  · rintro ⟨j, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at h ⊢
    omega
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨j, i⟩ _; rfl
  · rintro ⟨i, j⟩ _; ring

theorem wvec_cons_A (a : Tab K) (w : Word) : wvec a (Letter.A :: w) = mulA a (wvec a w) := rfl
theorem wvec_cons_C (a : Tab K) (w : Word) : wvec a (Letter.C :: w) = mulC a (wvec a w) := rfl

/-- Moments of `(1-t)^n/n!` after one `A^T`: `m_{k+1}/(k+1)` are the moments of
`(1-t)^(n+1)/(n+1)!`. -/
theorem catMom_succ_div [CharZero K] (n k : ℕ) :
    catMom n (k + 1) / ((k : K) + 1) = (catMom (n + 1) k : K) := by
  unfold catMom
  rw [Nat.factorial_succ k, show n + (k + 1) + 1 = n + 1 + k + 1 by ring]
  push_cast
  have : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h2 : ((n + 1 + k + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- `m_k - m_{k+1} = (n+1) m'_k`: moments of `(1-t)·(1-t)^n/n!`. -/
theorem catMom_sub [CharZero K] (n k : ℕ) :
    catMom n k - catMom n (k + 1) = ((n : K) + 1) * (catMom (n + 1) k : K) := by
  unfold catMom
  rw [Nat.factorial_succ k, show n + (k + 1) + 1 = n + 1 + k + 1 by ring,
    Nat.factorial_succ (n + 1 + k), show n + k + 1 = n + 1 + k by ring]
  have h1 : ((n + 1 + k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((n + 1 + k) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  push_cast at h2 ⊢
  field_simp
  ring

/-- **Lemma 1 (peeling).** Cat_n(p,s) ⇒ Cat_{n+1}(p-1,s-1), with weights `A^T b`. -/
theorem peel [CharZero K] {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b) :
    Cat (n + 1) (p - 1) (s - 1) a (peelB a s b) := by
  intro w hw
  have hw' : (Letter.A :: w).length + 2 ≤ p := by simp; omega
  have := h (Letter.A :: w) hw'
  rw [wvec_cons_A, dot_mulA] at this
  rw [this]
  simp only [lam, List.length_cons]
  rw [← catMom_succ_div]
  push_cast
  have : (w.length : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + 1)
  rw [show (w.length : K) + 2 = w.length + 1 + 1 by ring]
  field_simp

/-- Peeling keeps the order-1 condition: `(A^T b)^T 1 = b^T c = m_1 = m'_0` (needs `p ≥ 2`). -/
theorem peel1 [CharZero K] {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat1 n p s a b) (hp : 2 ≤ p) :
    Cat1 (n + 1) (p - 1) (s - 1) a (peelB a s b) := by
  refine ⟨peel h.1, ?_⟩
  have h0 := h.1 [] (by simpa using hp)
  rw [← dot_mulA]
  change dot s b (wvec a []) = _
  rw [h0]
  simp only [lam, List.length_nil, one_mul, zero_add]
  have := catMom_succ_div (K := K) n 0
  simpa using this

/-- Iterated peeling (with the order-1 condition). -/
theorem peel1_iter [CharZero K] (k : ℕ) : ∀ {n p s : ℕ} {a : Tab K} {b : Vec K}, k + 2 ≤ p → Cat1 n p s a b →
    ∃ b' : Vec K, Cat1 (n + k) (p - k) (s - k) a b' := by
  induction k with
  | zero => intro n p s a b _ h; exact ⟨b, by simpa using h⟩
  | succ k ih =>
    intro n p s a b hp h
    obtain ⟨b', h'⟩ := ih (by omega) h
    refine ⟨peelB a (s - k) b', ?_⟩
    have := peel1 h' (by omega)
    simpa [Nat.sub_sub, add_assoc] using this

/-- Weights cut off after stage `s`. -/
def cut (s : ℕ) (b : Vec K) : Vec K := fun i => if i < s then b i else 0

theorem dot_cut {s s' : ℕ} (hs : s ≤ s') (b v : Vec K) : dot s' (cut s b) v = dot s b v := by
  unfold dot cut
  rw [← Finset.sum_range_add_sum_Ico _ hs]
  have h2 : ∑ i ∈ Finset.Ico s s', (if i < s then b i else 0) * v i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_Ico] at hi
    simp [show ¬ i < s by omega]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [hi]

/-- Padding: a point of G(m;p,s) gives a point of G(m;p,s') for `s ≤ s'` (unused stages with
`b = 0`). -/
theorem IsG.pad {m : ℕ → K} {p s s' : ℕ} {a : Tab K} {b : Vec K} (h : IsG m p s a b) (hs : s ≤ s') :
    IsG m p s' a (cut s b) := by
  intro w hw
  rw [dot_cut hs]
  exact h w hw

theorem IsG1.pad {m : ℕ → K} {p s s' : ℕ} {a : Tab K} {b : Vec K} (h : IsG1 m p s a b)
    (hs : s ≤ s') : IsG1 m p s' a (cut s b) :=
  ⟨h.1.pad hs, by rw [dot_cut hs]; exact h.2⟩

end RK
