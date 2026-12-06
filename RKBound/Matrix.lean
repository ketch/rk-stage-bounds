module

public import RKBound.Main
public import RKBound.Caterpillar

@[expose] public section

/-!
# Finite-matrix interface

An explicit `s`-stage method over a field `K` in matrix form: a strictly lower triangular
`M : Matrix (Fin s) (Fin s) K`, weights `b : Fin s → K`, and abscissae `c = M e` (row sums,
`mNodes`). This file defines the word vectors, elementary weights and order predicates in this
presentation and proves that they agree with the natural-index tableau (`Tab K`, sums over
`range i`) used for peeling:

* `toTab M`, `toVec b` (zero outside `Fin s`) and `ofTab s a`, `ofVec s v` (restriction);
  `ofTab_toTab`: `ofTab s (toTab M) = M` for strictly lower triangular `M`;
* `mWvec_eq`: word vectors agree on `Fin s`; `mEw_eq`: elementary weights agree on `Fin s`;
  `dotProduct_eq_dot`: finite dot products `b ⬝ᵥ v` agree with `dot s`;
* transfer of `Cat`, `Cat1`, `HasOrder`, `CaterpillarOrder`, and the stage bound in matrix form.
-/

open Finset BigOperators Matrix

noncomputable section

namespace RK

variable {K : Type*} [Field K] {s : ℕ}

/-! ## Presentations -/

/-- Strictly lower triangular (explicit method). -/
def StrictLower (M : Matrix (Fin s) (Fin s) K) : Prop := ∀ i j : Fin s, i ≤ j → M i j = 0

/-- Natural-index tableau of a matrix (zero outside `Fin s × Fin s`). -/
def toTab (M : Matrix (Fin s) (Fin s) K) : Tab K :=
  fun i j => if h : i < s ∧ j < s then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Natural-index vector of a finite vector (zero outside `Fin s`). -/
def toVec (b : Fin s → K) : Vec K := fun i => if h : i < s then b ⟨i, h⟩ else 0

/-- The `s × s` matrix of a natural-index tableau (only `a i j`, `j < i < s`, is kept). -/
def ofTab (s : ℕ) (a : Tab K) : Matrix (Fin s) (Fin s) K :=
  fun i j => if (j : ℕ) < i then a i j else 0

/-- Restriction of a natural-index vector to `Fin s`. -/
def ofVec (s : ℕ) (v : Vec K) : Fin s → K := fun i => v i

theorem toTab_apply (M : Matrix (Fin s) (Fin s) K) (i j : Fin s) : toTab M i j = M i j := by
  simp [toTab]

theorem toVec_apply (b : Fin s → K) (i : Fin s) : toVec b i = b i := by simp [toVec]

theorem ofVec_toVec (b : Fin s → K) : ofVec s (toVec b) = b := by
  funext i; simp [ofVec, toVec_apply]

theorem strictLower_ofTab (a : Tab K) : StrictLower (ofTab s a) := by
  intro i j h
  simp only [ofTab]
  split_ifs with h'
  · exact absurd h' (not_lt.mpr h)
  · rfl

theorem ofTab_toTab {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) : ofTab s (toTab M) = M := by
  funext i j
  simp only [ofTab, toTab_apply]
  split_ifs with h
  · rfl
  · exact (hM i j (by rw [not_lt] at h; exact h)).symm

/-- `toTab (ofTab s a)` agrees with `a` on every entry that is used (`j < i < s`). -/
theorem toTab_ofTab (a : Tab K) {i j : ℕ} (hji : j < i) (hi : i < s) :
    toTab (ofTab s a) i j = a i j := by
  simp [toTab, ofTab, hi, hji, hji.trans hi]

/-! ## Matrix-side word vectors and elementary weights -/

/-- Abscissae as row sums: `c = M e`. -/
def mNodes (M : Matrix (Fin s) (Fin s) K) : Fin s → K := M *ᵥ (fun _ => 1)

/-- Action of a word: `A ↦ M`, `C ↦ diag(c)`. -/
def mAct (M : Matrix (Fin s) (Fin s) K) : Word → (Fin s → K) → (Fin s → K)
  | [], v => v
  | Letter.A :: w, v => M *ᵥ mAct M w v
  | Letter.C :: w, v => fun i => mNodes M i * mAct M w v i

/-- The word vector `w c`. -/
def mWvec (M : Matrix (Fin s) (Fin s) K) (w : Word) : Fin s → K := mAct M w (mNodes M)

mutual
/-- Stage elementary weights `Φ(t)` in matrix form. -/
def mEw (M : Matrix (Fin s) (Fin s) K) : RTree → Fin s → K
  | .node ts => mEwL M ts
/-- `∏ⱼ (M Φ(tⱼ))`. -/
def mEwL (M : Matrix (Fin s) (Fin s) K) : List RTree → Fin s → K
  | [] => fun _ => 1
  | t :: ts => fun i => (M *ᵥ mEw M t) i * mEwL M ts i
end

/-- Word-only system Cat_n(p,s) in matrix form. -/
def MCat (n p : ℕ) (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) : Prop :=
  ∀ w : Word, w.length + 2 ≤ p → b ⬝ᵥ mWvec M w = lam w * catMom n (w.length + 1)

/-- Cat_n(p,s) with the order-1 condition, in matrix form. -/
def MCat1 (n p : ℕ) (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) : Prop :=
  MCat n p M b ∧ b ⬝ᵥ (fun _ => 1) = catMom n 0

/-- Order `p` (all rooted trees) in matrix form. -/
def MHasOrder (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p : ℕ) : Prop :=
  ∀ t : RTree, t.order ≤ p → b ⬝ᵥ mEw M t = 1 / (t.gamma : K)

/-- Caterpillar order `p` in matrix form. -/
def MCaterpillarOrder (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p : ℕ) : Prop :=
  ∀ t : RTree, t.IsCat → t.order ≤ p → b ⬝ᵥ mEw M t = 1 / (t.gamma : K)

/-! ## Agreement of the two presentations -/

/-- `M v` agrees with `mulA (toTab M) u` on `Fin s` whenever `u` agrees with `v` on `Fin s`. -/
theorem mulVec_eq_mulA {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) {u : Vec K}
    {v : Fin s → K} (huv : ∀ i : Fin s, u i = v i) (i : Fin s) :
    (M *ᵥ v) i = mulA (toTab M) u i := by
  simp only [Matrix.mulVec, dotProduct, mulA]
  have e : ∑ j : Fin s, M i j * v j = ∑ j ∈ range s, toTab M i j * u j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => toTab M i j * u j) s]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [toTab_apply, huv]
  rw [e, ← Finset.sum_range_add_sum_Ico _ (le_of_lt i.isLt)]
  have h2 : ∑ j ∈ Finset.Ico (i : ℕ) s, toTab M i j * u j = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    simp only [Finset.mem_Ico] at hj
    have : toTab M i j = M i ⟨j, hj.2⟩ := toTab_apply M i ⟨j, hj.2⟩
    rw [this, hM i ⟨j, hj.2⟩ (Fin.le_def.mpr hj.1), zero_mul]
  rw [h2, add_zero]

theorem mNodes_eq {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (i : Fin s) :
    mNodes M i = nodes (toTab M) i :=
  mulVec_eq_mulA hM (u := fun _ => 1) (v := fun _ => 1) (fun _ => rfl) i

theorem mAct_eq {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) :
    ∀ (w : Word) {u : Vec K} {v : Fin s → K}, (∀ i : Fin s, u i = v i) →
      ∀ i : Fin s, mAct M w v i = act (toTab M) w u i
  | [], _, _, huv, i => by simp only [mAct, act]; exact (huv i).symm
  | Letter.A :: w, _, _, huv, i => by
    simp only [mAct, act]
    exact mulVec_eq_mulA hM (fun j => (mAct_eq hM w huv j).symm) i
  | Letter.C :: w, _, _, huv, i => by
    simp only [mAct, act, mulC]
    rw [mNodes_eq hM, mAct_eq hM w huv i]

/-- **Word vectors agree** on `Fin s`. -/
theorem mWvec_eq {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (w : Word) (i : Fin s) :
    mWvec M w i = wvec (toTab M) w i :=
  mAct_eq hM w (fun j => (mNodes_eq hM j).symm) i

theorem mEwL_eq_prod (M : Matrix (Fin s) (Fin s) K) (i : Fin s) :
    ∀ ts : List RTree, mEwL M ts i = (ts.map (fun t => (M *ᵥ mEw M t) i)).prod
  | [] => rfl
  | t :: ts => by simp [mEwL, mEwL_eq_prod M i ts]

theorem lt_order_of_mem {t : RTree} {ts : List RTree} (h : t ∈ ts) :
    t.order < (RTree.node ts).order := by
  have : t.order ≤ (ts.map RTree.order).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  simp only [RTree.order, RTree.orderL_eq]
  omega

/-- **Elementary weights agree** on `Fin s`. -/
theorem mEw_eq {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) :
    ∀ (n : ℕ) (t : RTree), t.order ≤ n → ∀ i : Fin s, mEw M t i = RTree.ew (toTab M) t i := by
  intro n
  induction n with
  | zero => intro t ht; have := RTree.order_pos t; omega
  | succ n ih =>
    intro t ht i
    obtain ⟨ts⟩ := t
    simp only [mEw, RTree.ew, mEwL_eq_prod, RTree.ewL_eq]
    congr 1
    refine List.map_congr_left (fun u hu => ?_)
    have hu' : u.order ≤ n := by have := lt_order_of_mem hu; omega
    exact mulVec_eq_mulA hM (fun j => (ih u hu' j).symm) i

theorem mEw_eq' {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (t : RTree) (i : Fin s) :
    mEw M t i = RTree.ew (toTab M) t i := mEw_eq hM t.order t le_rfl i

/-- **Finite dot products agree.** -/
theorem dotProduct_eq_dot (b : Fin s → K) {u : Vec K} {v : Fin s → K}
    (huv : ∀ i : Fin s, u i = v i) : b ⬝ᵥ v = dot s (toVec b) u := by
  simp only [dotProduct, dot]
  rw [← Fin.sum_univ_eq_sum_range (fun i => toVec b i * u i) s]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [toVec_apply, huv]

/-- Dot products of natural-index vectors as finite dot products of their restrictions. -/
theorem dot_eq_dotProduct (b v : Vec K) : dot s b v = ofVec s b ⬝ᵥ ofVec s v := by
  simp only [dotProduct, dot, ofVec]
  exact (Fin.sum_univ_eq_sum_range (fun i => b i * v i) s).symm

/-! ## From a natural-index tableau to a matrix -/

/-- Only the entries `a i j`, `j < i < s`, and `u j`, `j < s`, enter `(A u)_i` for `i < s`. -/
theorem mulA_congr {a a' : Tab K} (ha : ∀ i j, j < i → i < s → a i j = a' i j) {u u' : Vec K}
    (hu : ∀ j < s, u j = u' j) {i : ℕ} (hi : i < s) : mulA a u i = mulA a' u' i :=
  Finset.sum_congr rfl (fun j hj => by
    rw [ha i j (mem_range.1 hj) hi, hu j ((mem_range.1 hj).trans hi)])

theorem act_congr {a a' : Tab K} (ha : ∀ i j, j < i → i < s → a i j = a' i j) :
    ∀ (w : Word) {u u' : Vec K}, (∀ j < s, u j = u' j) →
      ∀ i < s, act a w u i = act a' w u' i
  | [], _, _, hu, i, hi => hu i hi
  | Letter.A :: w, _, _, hu, i, hi => mulA_congr ha (fun j hj => act_congr ha w hu j hj) hi
  | Letter.C :: w, _, _, hu, i, hi => by
    simp only [act, mulC, nodes]
    rw [mulA_congr ha (u := fun _ => 1) (u' := fun _ => 1) (fun _ _ => rfl) hi,
      act_congr ha w hu i hi]

theorem wvec_congr {a a' : Tab K} (ha : ∀ i j, j < i → i < s → a i j = a' i j) (w : Word)
    {i : ℕ} (hi : i < s) : wvec a w i = wvec a' w i :=
  act_congr ha w (fun _ hj => mulA_congr ha (u := fun _ => 1) (u' := fun _ => 1)
    (fun _ _ => rfl) hj) i hi

/-- Word vectors of a natural-index tableau and of its `s × s` matrix agree on `Fin s`. -/
theorem mWvec_ofTab (a : Tab K) (w : Word) (i : Fin s) : mWvec (ofTab s a) w i = wvec a w i := by
  rw [mWvec_eq (strictLower_ofTab a)]
  exact wvec_congr (fun i j hji hi => toTab_ofTab a hji hi) w i.isLt

/-- Cat_n(p,s) of a natural-index tableau is Cat_n(p,s) of its `s × s` matrix. -/
theorem mCat_ofTab_iff (a : Tab K) (b : Vec K) (n p : ℕ) :
    MCat n p (ofTab s a) (ofVec s b) ↔ Cat n p s a b := by
  unfold MCat Cat IsG
  refine forall_congr' (fun w => imp_congr_right (fun _ => ?_))
  rw [dot_eq_dotProduct b (wvec a w)]
  have : ofVec s (wvec a w) = mWvec (ofTab s a) w := by
    funext i; exact (mWvec_ofTab a w i).symm
  rw [this]

theorem mCat1_ofTab_iff (a : Tab K) (b : Vec K) (n p : ℕ) :
    MCat1 n p (ofTab s a) (ofVec s b) ↔ Cat1 n p s a b := by
  unfold MCat1 Cat1 IsG1
  rw [← Cat, ← mCat_ofTab_iff, dot_eq_dotProduct b]
  rfl

/-! ## Zero first coordinate (matrix form) -/

/-- Every word vector vanishes at the first stage. -/
theorem mWvec_first {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (w : Word) (hs : 0 < s) :
    mWvec M w ⟨0, hs⟩ = 0 := by
  rw [mWvec_eq hM]; exact wvec_zero _ w

/-! ## Transfer of the order predicates -/

theorem mCat_iff {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K) (n p : ℕ) :
    MCat n p M b ↔ Cat n p s (toTab M) (toVec b) := by
  unfold MCat Cat IsG
  refine forall_congr' (fun w => imp_congr_right (fun _ => ?_))
  rw [dotProduct_eq_dot b (fun i => (mWvec_eq hM w i).symm)]

theorem mCat1_iff {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K) (n p : ℕ) :
    MCat1 n p M b ↔ Cat1 n p s (toTab M) (toVec b) := by
  unfold MCat1 Cat1 IsG1
  rw [← Cat, ← mCat_iff hM, dotProduct_eq_dot b (u := fun _ => 1) (fun _ => rfl)]

theorem mHasOrder_iff {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K)
    (p : ℕ) : MHasOrder M b p ↔ HasOrder (toTab M) (toVec b) s p := by
  unfold MHasOrder HasOrder
  refine forall_congr' (fun t => imp_congr_right (fun _ => ?_))
  rw [dotProduct_eq_dot b (fun i => (mEw_eq' hM t i).symm)]

theorem mCaterpillarOrder_iff {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M)
    (b : Fin s → K) (p : ℕ) :
    MCaterpillarOrder M b p ↔ CaterpillarOrder (toTab M) (toVec b) s p := by
  unfold MCaterpillarOrder CaterpillarOrder
  refine forall_congr' (fun t => imp_congr_right (fun _ => imp_congr_right (fun _ => ?_)))
  rw [dotProduct_eq_dot b (fun i => (mEw_eq' hM t i).symm)]

/-- Matrix form of the bridges: full order ⇒ caterpillar order ⇒ Cat_0(p,s) with mass. -/
theorem MHasOrder.mCaterpillarOrder {M : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {p : ℕ}
    (h : MHasOrder M b p) : MCaterpillarOrder M b p := fun t _ ht => h t ht

theorem MCaterpillarOrder.mCat1 [CharZero K] {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M)
    {b : Fin s → K} {p : ℕ} (h : MCaterpillarOrder M b p) (hp : 1 ≤ p) : MCat1 0 p M b :=
  (mCat1_iff hM b 0 p).mpr (((mCaterpillarOrder_iff hM b p).mp h).cat1 hp)

/-- **Stage bound, matrix form** (conditional on the same three hypotheses as `stage_bound`). -/
theorem stage_bound_matrix [CharZero K] (hB85 : Butcher1985 K) (hA : StatementA K)
    (hB : StatementB K) {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K)
    (p : ℕ) (hp : 9 ≤ p) (hord : MHasOrder M b p) : p + 4 ≤ s :=
  stage_bound hB85 hA hB (toTab M) (toVec b) s p hp ((mHasOrder_iff hM b p).mp hord)

end RK

end
