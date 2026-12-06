module

public import RKBound.P2.Calc
public import RKBound.Release
public import RKBound.Main

@[expose] public section

/-!
# Phase II, part a: `lem:trunc`, `lem:peel` (general weight), `eq:delta`, `eq:deltazero`, `cor:911`,
`prop:final` (word-only)

Blueprint: `p2a_tools_blueprint.md` nodes 20–29 (file `P2/Reductions.lean`); p2d's generic operations
A0d (`IsG.peelLeft`), A0e (`IsG.shiftC`), A0f (`IsG.trunc`), A0g (`IsG.add/smul/sub/mono`), p2c's B0a
(`IsG.dropLast`). Names fixed for all parts: `defect` (= p2b `deltaVec`, interface fix 18).

Conventions: 0-based stages; "`u` vanishes on stages `r+1..s`" is `∀ i, r ≤ i → i < s → u i = 0`
(bounded, interface fix 3). `peel_gamma` (node 22) is the case `y = γ` of `IsG.shiftC` and is not
stated separately.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## lem:trunc -/

/-- lem:trunc: `dot s u v = dot r u v` when `u` vanishes on the indices `r..s-1`. -/
theorem dot_trunc {r s : ℕ} (hrs : r ≤ s) {u : Vec K} (hu : ∀ i, r ≤ i → i < s → u i = 0)
    (v : Vec K) : dot s u v = dot r u v := by
  unfold dot
  rw [← Finset.sum_range_add_sum_Ico _ hrs]
  have h0 : ∑ i ∈ Finset.Ico r s, u i * v i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_Ico] at hi
      rw [hu i hi.1 hi.2, zero_mul]
  rw [h0, add_zero]

/-- lem:trunc (p2d's A0f). -/
theorem IsG.trunc {m : ℕ → K} {p r s : ℕ} {a : Tab K} {u : Vec K} (h : IsG m p s a u) (hrs : r ≤ s)
    (hu : ∀ i, r ≤ i → i < s → u i = 0) : IsG m p r a u := fun w hw => by
  rw [← dot_trunc hrs hu]; exact h w hw

/-- Converse of `IsG.trunc`. -/
theorem IsG.untrunc {m : ℕ → K} {p r s : ℕ} {a : Tab K} {u : Vec K} (h : IsG m p r a u) (hrs : r ≤ s)
    (hu : ∀ i, r ≤ i → i < s → u i = 0) : IsG m p s a u := fun w hw => by
  rw [dot_trunc hrs hu]; exact h w hw

/-- Deleting a last stage of weight 0 (p2c's B0a). -/
theorem IsG.dropLast {m : ℕ → K} {p s : ℕ} {a : Tab K} {b : Vec K} (h : IsG m p s a b)
    (hb : b (s - 1) = 0) : IsG m p (s - 1) a b :=
  h.trunc (Nat.sub_le s 1) fun i h1 h2 => by
    have : i = s - 1 := by omega
    subst this; exact hb

/-! ## Linearity and monotonicity of `IsG` (p2d's A0g) -/

theorem IsG.mono {m : ℕ → K} {p p' s : ℕ} {a : Tab K} {b : Vec K} (h : IsG m p s a b) (hp : p' ≤ p) :
    IsG m p' s a b := fun w hw => h w (by omega)

theorem IsG.add {m m' : ℕ → K} {p s : ℕ} {a : Tab K} {u u' : Vec K} (h : IsG m p s a u)
    (h' : IsG m' p s a u') : IsG (m + m') p s a (u + u') := fun w hw => by
  have e : dot s (u + u') (wvec a w) = dot s u (wvec a w) + dot s u' (wvec a w) := by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [e, h w hw, h' w hw, Pi.add_apply, mul_add]

theorem IsG.smul {m : ℕ → K} {p s : ℕ} {a : Tab K} {u : Vec K} (h : IsG m p s a u) (c : K) :
    IsG (c • m) p s a (c • u) := fun w hw => by
  rw [dotG_smul_left, h w hw, Pi.smul_apply, smul_eq_mul]; ring

theorem IsG.sub {m m' : ℕ → K} {p s : ℕ} {a : Tab K} {u u' : Vec K} (h : IsG m p s a u)
    (h' : IsG m' p s a u') : IsG (m - m') p s a (u - u') := fun w hw => by
  rw [dotG_sub_left, h w hw, h' w hw, Pi.sub_apply, mul_sub]

/-! ## lem:peel for a general weight -/

theorem peelB_last (a : Tab K) (s : ℕ) (b : Vec K) : peelB a s b (s - 1) = 0 := by
  unfold peelB
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  omega

/-- `(A^T b)^T v = b^T (A v)` over `s` stages. -/
theorem dot_peelB (a : Tab K) (s : ℕ) (b v : Vec K) : dot s (peelB a s b) v = dot s b (mulA a v) := by
  rw [dotG_peelB, dot_mulA]

/-- lem:peel (`A^T` half) for any weight (p2d's A0d): the weight of `A^T u` is `J^* ω`. -/
theorem IsG.peelLeft {m : ℕ → K} {p s : ℕ} {a : Tab K} {u : Vec K} (h : IsG m p s a u) :
    IsG (adjA m) (p - 1) s a (peelB a s u) := fun w hw => by
  have e := h (Letter.A :: w) (by simp; omega)
  rw [wvec_cons_A] at e
  rw [dot_peelB, e]
  simp only [lam, List.length_cons, adjA]
  push_cast
  rw [show (w.length : K) + 1 + 1 = w.length + 2 by ring, div_mul_eq_mul_div, mul_div_assoc]

/-- lem:peel (`(C - y)` half) for any weight (p2d's A0e; node 22 `peel_gamma` is `y = γ`, negated):
the weight of `(C - y) u` is `(t - y) ω`. -/
theorem IsG.shiftC {m : ℕ → K} {p s : ℕ} {a : Tab K} {u : Vec K} (h : IsG m p s a u) (y : K) :
    IsG (fun k => m (k + 1) - y * m k) (p - 1) s a (fun i => (nodes a i - y) * u i) := fun w hw => by
  have e1 := h w (by omega)
  have e2 := h (Letter.C :: w) (by simp; omega)
  rw [wvec_cons_C] at e2
  have split : dot s (fun i => (nodes a i - y) * u i) (wvec a w) =
      dot s u (mulC a (wvec a w)) - y * dot s u (wvec a w) := by
    simp only [dot, mulC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [split, e1, e2]
  simp only [lam, List.length_cons]
  ring

/-! ## eq:delta, eq:deltazero -/

/-- The defect vector (eq:delta, 0-based): `δ = A^T b - (I - C) b/(n+1)` (p2b's `deltaVec`). -/
def defect (a : Tab K) (s n : ℕ) (b : Vec K) : Vec K :=
  fun i => peelB a s b i - (1 - nodes a i) * b i / ((n : K) + 1)

theorem defect_last (a : Tab K) (s n : ℕ) (b : Vec K) :
    defect a s n b (s - 1) = -(1 - nodes a (s - 1)) * b (s - 1) / ((n : K) + 1) := by
  unfold defect; rw [peelB_last]; ring

/-- `δ_s ≠ 0` from `b_s ≠ 0` and `c_s ≠ 1` (interface fix 9). -/
theorem defect_last_ne [CharZero K] {a : Tab K} {s : ℕ} (n : ℕ) {b : Vec K} (hb : b (s - 1) ≠ 0)
    (hc : nodes a (s - 1) ≠ 1) : defect a s n b (s - 1) ≠ 0 := by
  rw [defect_last]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 (Ne.symm hc))) hb)
    (Nat.cast_add_one_ne_zero n)

/-- eq:deltazero: `δ^T w c = 0` for `|w| ≤ p - 3`. -/
theorem defect_zero [CharZero K] {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b) {w : Word}
    (hw : w.length + 3 ≤ p) : dot s (defect a s n b) (wvec a w) = 0 := by
  have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have e0 := h w (by omega)
  have eA := h (Letter.A :: w) (by simp; omega)
  have eC := h (Letter.C :: w) (by simp; omega)
  rw [wvec_cons_A, ← dot_peelB] at eA
  rw [wvec_cons_C] at eC
  have split : dot s (defect a s n b) (wvec a w) = dot s (peelB a s b) (wvec a w) -
      (dot s b (wvec a w) - dot s b (mulC a (wvec a w))) / ((n : K) + 1) := by
    simp only [dot, defect, mulC, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [split, eA, e0, eC]
  simp only [lam, List.length_cons]
  have h1 := catMom_succ_div (K := K) n (w.length + 1)
  have h2 := catMom_sub (K := K) n (w.length + 1)
  have hk : (w.length : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + 1)
  push_cast at h1 h2
  rw [show (w.length : K) + 1 + 1 = w.length + 2 by ring] at h1
  rw [← mul_sub, h2, mul_left_comm, mul_div_cancel_left₀ _ hn, div_mul_eq_mul_div, mul_div_assoc, h1,
    sub_self]

/-! ## cor:911, prop:final (word-only) -/

/-- cor:911: `Cat_n(9,s)` is empty for `s ≤ 11`. -/
theorem noCat9_le11 [CharZero K] {n s : ℕ} (hs : s ≤ 11) (a : Tab K) (b : Vec K) : ¬ Cat n 9 s a b :=
  fun h => by
    have := cat_stage_bound_85_weighted h (by norm_num)
    omega

/-- Butcher's Lemma 6 (word-only, first component of `two_ends`). -/
theorem two_ends_word [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b)
    (h10 : nodes a 10 = 1) (h11 : nodes a 11 = 1) : Cat (n + 1) 8 10 a (oneSubCB a n b) := by
  have hn : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  intro w hw
  rw [dot_oneSubCB a n b _ h10 h11]
  have e1 := h w (by omega)
  have e2 := h (Letter.C :: w) (by simp; omega)
  rw [wvec_cons_C] at e2
  rw [e1, e2]
  simp only [lam, List.length_cons]
  rw [← mul_sub, catMom_sub]
  field_simp

/-- prop:final (word-only): (A), (B) and Butcher (1985) give `Cat_n(9,12) = ∅`. -/
theorem noCat912 [CharZero K] (hA : StatementA K) (hB : StatementB K) (n : ℕ) (a : Tab K) (b : Vec K) :
    ¬ Cat n 9 12 a b := by
  intro h
  have h11 : nodes a 11 = 1 := hB n a b h
  have hp := peel h
  have h10 : nodes a 10 = 1 := hA (n + 1) a _ hp
  exact B85.not_cat_8_10 (n + 1) a _ (two_ends_word h h10 h11)

end RK

end
