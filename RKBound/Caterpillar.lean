module

public import RKBound.Order

@[expose] public section

/-!
# Rooted caterpillars, caterpillar order, and the zero first coordinate

A *rooted caterpillar* (linear_spine.tex, Definition `def:spine`) is a rooted tree each of whose
vertices has at most one child that is not a leaf. `CaterpillarOrder` asks `b^T Φ(t) = 1/γ(t)`
for the rooted caterpillars with `|t| ≤ p` (linear_spine.tex, eq. `eq:spine`). For `p ≥ 1` it is
equivalent to Cat_0(p,s) with the order-1 (mass) condition (`caterpillarOrder_iff_cat1`); the mass
condition is the condition of the one-vertex tree.

Trees are planar here (lists of children), so "obtained from" statements hold up to the order of
children; `RTree.Same` records the invariants used (order, density, elementary weights over every
field in a fixed universe).
-/

open Finset BigOperators

noncomputable section

universe u

namespace RK

variable {K : Type*} [Field K]

/-! ## Zero first coordinate -/

/-- The first stage (index `0`) is explicit: `(A v)_0 = 0` for every `v`. -/
@[simp] theorem mulA_zero (a : Tab K) (v : Vec K) : mulA a v 0 = 0 := by simp [mulA]

@[simp] theorem nodes_zero (a : Tab K) : nodes a 0 = 0 := mulA_zero a _

/-- `act a w v` at stage `0`: the empty word gives `v 0`, any other word gives `0`. -/
theorem act_zero (a : Tab K) (w : Word) (v : Vec K) (hw : w ≠ []) : act a w v 0 = 0 := by
  match w, hw with
  | Letter.A :: w, _ => simp [act]
  | Letter.C :: w, _ => simp [act, mulC]

/-- **Zero first coordinate.** Every word vector `w c` vanishes at the first stage (index `0`),
because `c_1 = 0` and `(A v)_1 = 0`. (The vector `e = Φ(τ)` does not; it is not a word vector.) -/
@[simp] theorem wvec_zero (a : Tab K) (w : Word) : wvec a w 0 = 0 := by
  cases w with
  | nil => simp [wvec, act]
  | cons l w => exact act_zero a _ _ (List.cons_ne_nil _ _)

/-! ## The operations implementing the letters -/

open RTree

/-- Add a new root below `t` (corresponds to the letter `A`). -/
def addRoot (t : RTree) : RTree := node [t]

/-- The two-vertex tree `[τ]` (corresponds to the empty word, `Φ = c`). -/
def twoVertex : RTree := node [leaf]

theorem spine_nil : spine [] = twoVertex := rfl
theorem spine_A (w : Word) : spine (Letter.A :: w) = addRoot (spine w) := rfl
theorem spine_C (w : Word) : spine (Letter.C :: w) = addLeaf (spine w) := rfl

theorem order_addRoot (t : RTree) : (addRoot t).order = t.order + 1 := by
  simp [addRoot, order, orderL]; ring

theorem gamma_addRoot (t : RTree) : (addRoot t).gamma = (t.order + 1) * t.gamma := by
  simp only [addRoot, gamma, gammaL, mul_one]
  rw [show (node [t]).order = t.order + 1 from order_addRoot t]

/-- The new root implements the letter `A`: `Φ([t]) = A Φ(t)`. -/
theorem ew_addRoot (a : Tab K) (t : RTree) : ew a (addRoot t) = mulA a (ew a t) := by
  funext i; simp [addRoot, ew, ewL]

/-- The two-vertex tree has `Φ([τ]) = c`, the word vector of the empty word. -/
theorem ew_twoVertex (a : Tab K) : ew a twoVertex = nodes a := by
  funext i; simp [twoVertex, ew, ewL, leaf, nodes]

/-! ## Rooted caterpillars -/

namespace RTree

/-- `t` is the one-vertex tree `τ`. -/
def isLeaf : RTree → Bool
  | node [] => true
  | node (_ :: _) => false

theorem eq_leaf_of_isLeaf {t : RTree} (h : t.isLeaf = true) : t = leaf := by
  match t, h with
  | node [], _ => rfl

theorem isLeaf_leaf : leaf.isLeaf = true := rfl

mutual
/-- **Rooted caterpillar** (linear_spine.tex, Definition `def:spine`): every vertex has at most
one child that is not a leaf. At the root: at most one non-leaf child, and every child is a
rooted caterpillar. -/
def IsCat : RTree → Prop
  | node ts => ts.countP (fun u => !u.isLeaf) ≤ 1 ∧ AllCat ts
/-- Every tree of the list is a rooted caterpillar. -/
def AllCat : List RTree → Prop
  | [] => True
  | t :: ts => IsCat t ∧ AllCat ts
end

theorem allCat_iff : ∀ ts : List RTree, AllCat ts ↔ ∀ u ∈ ts, IsCat u
  | [] => by simp [AllCat]
  | t :: ts => by simp [AllCat, allCat_iff ts]

theorem isCat_node_iff (ts : List RTree) :
    IsCat (node ts) ↔ ts.countP (fun u => !u.isLeaf) ≤ 1 ∧ ∀ u ∈ ts, IsCat u := by
  rw [IsCat, allCat_iff]

theorem isCat_leaf : IsCat leaf := by simp [leaf, isCat_node_iff]

theorem isCat_twoVertex : IsCat twoVertex := by
  simp [twoVertex, isCat_node_iff, isLeaf_leaf, isCat_leaf]

theorem IsCat.addRoot {t : RTree} (h : IsCat t) : IsCat (addRoot t) := by
  rw [RK.addRoot, isCat_node_iff]
  refine ⟨?_, by simpa using h⟩
  simp only [List.countP_cons, List.countP_nil]
  split <;> omega

theorem IsCat.addLeaf {t : RTree} (h : IsCat t) : IsCat (addLeaf t) := by
  cases t with
  | node ts =>
    rw [isCat_node_iff] at h
    rw [RK.addLeaf, isCat_node_iff]
    refine ⟨?_, ?_⟩
    · simpa [List.countP_cons, isLeaf_leaf] using h.1
    · simpa [isCat_leaf] using h.2

/-- The tree of every word is a rooted caterpillar. -/
theorem isCat_spine (w : Word) : IsCat (spine w) := by
  induction w with
  | nil => exact isCat_twoVertex
  | cons l w ih =>
    cases l with
    | A => exact ih.addRoot
    | C => exact ih.addLeaf

theorem order_pos (t : RTree) : 1 ≤ t.order := by
  cases t with
  | node ts => simp [order]

/-! ### Invariants under the order of children -/

theorem orderL_eq : ∀ ts : List RTree, orderL ts = (ts.map order).sum
  | [] => rfl
  | t :: ts => by simp [orderL, orderL_eq ts]

theorem gammaL_eq : ∀ ts : List RTree, gammaL ts = (ts.map gamma).prod
  | [] => rfl
  | t :: ts => by simp [gammaL, gammaL_eq ts]

theorem ewL_eq (a : Tab K) (i : ℕ) :
    ∀ ts : List RTree, ewL a ts i = (ts.map (fun t => mulA a (ew a t) i)).prod
  | [] => rfl
  | t :: ts => by simp [ewL, ewL_eq a i ts]

/-- Two trees with the same order, density and elementary weights (over every field in universe
`u`). For rooted caterpillars this is what "equal up to the order of children" is used for. -/
def Same (t t' : RTree) : Prop :=
  t.order = t'.order ∧ t.gamma = t'.gamma ∧
    ∀ (L : Type u) [Field L] (a : Tab L), ew a t = ew a t'

theorem Same.refl (t : RTree) : Same.{u} t t := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem Same.symm {t t' : RTree} (h : Same.{u} t t') : Same.{u} t' t :=
  ⟨h.1.symm, h.2.1.symm, fun L _ a => (h.2.2 L a).symm⟩

theorem Same.trans {t t' t'' : RTree} (h : Same.{u} t t') (h' : Same.{u} t' t'') :
    Same.{u} t t'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun L _ a => (h.2.2 L a).trans (h'.2.2 L a)⟩

/-- Permuting the children of the root. -/
theorem same_of_perm {ts ts' : List RTree} (h : ts.Perm ts') : Same.{u} (node ts) (node ts') := by
  have ho : (node ts).order = (node ts').order := by
    simp only [order, orderL_eq, (h.map order).sum_eq]
  refine ⟨ho, ?_, ?_⟩
  · simp only [gamma, gammaL_eq, (h.map gamma).prod_eq, ho]
  · intro L _ a
    funext i
    simp only [ew, ewL_eq, (h.map (fun t => mulA a (ew a t) i)).prod_eq]

/-- Replacing the first child by a tree with the same invariants. -/
theorem same_cons {u u' : RTree} (h : Same.{u} u u') (ts : List RTree) :
    Same.{u} (node (u :: ts)) (node (u' :: ts)) := by
  have ho : (node (u :: ts)).order = (node (u' :: ts)).order := by
    simp only [order, orderL, h.1]
  refine ⟨ho, ?_, ?_⟩
  · simp only [gamma, gammaL, h.2.1, ho]
  · intro L _ a
    funext i
    simp only [ew, ewL, h.2.2 L a]

theorem addLeaf_iter_node (k : ℕ) (ts : List RTree) :
    RK.addLeaf^[k] (node ts) = node (List.replicate k leaf ++ ts) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem spine_replicate_append (k : ℕ) (w : Word) :
    spine (List.replicate k Letter.C ++ w) = RK.addLeaf^[k] (spine w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- **Decomposition of rooted caterpillars.** Every rooted caterpillar other than `τ` is, up to
the order of children, the tree `spine w` of a word: it is obtained from the two-vertex tree `[τ]`
by adding roots (letter `A`) and leaves at the root (letter `C`). -/
theorem IsCat.exists_word : ∀ (n : ℕ) (t : RTree), t.order ≤ n → IsCat t → t ≠ leaf →
    ∃ w : Word, Same.{u} (spine w) t := by
  intro n
  induction n with
  | zero => intro t ht; have := order_pos t; omega
  | succ n ih =>
    intro t ht hc hne
    obtain ⟨ts⟩ := t
    rw [isCat_node_iff] at hc
    -- split the children into non-leaves and leaves
    set P : RTree → Bool := fun u => !u.isLeaf with hP
    have hperm : (ts.filter P ++ ts.filter (fun u => !P u)).Perm ts := List.filter_append_perm P ts
    have hleaves : ts.filter (fun u => !P u) = List.replicate (ts.filter (fun u => !P u)).length leaf := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun u hu => ?_⟩
      have := (List.mem_filter.mp hu).2
      simp only [hP, Bool.not_not] at this
      exact eq_leaf_of_isLeaf this
    set k := (ts.filter (fun u => !P u)).length
    have hlen : (ts.filter P).length ≤ 1 := by
      rw [← List.countP_eq_length_filter]; exact hc.1
    rw [hleaves] at hperm
    match hF : ts.filter P, hlen with
    | [], _ =>
      rw [hF, List.nil_append] at hperm
      -- all children are leaves; there is at least one
      have hk : k ≠ 0 := by
        intro hk0
        rw [hk0, List.replicate_zero] at hperm
        exact hne (by rw [← List.Perm.nil_eq hperm]; rfl)
      refine ⟨List.replicate (k - 1) Letter.C, ?_⟩
      have : spine (List.replicate (k - 1) Letter.C) = node (List.replicate k leaf) := by
        have := spine_replicate_append (k - 1) []
        rw [List.append_nil] at this
        rw [this, spine, addLeaf_iter_node, ← List.replicate_succ']
        congr 2; omega
      rw [this]
      exact same_of_perm hperm
    | [u], _ =>
      rw [hF] at hperm
      have hu : u ∈ ts.filter P := by rw [hF]; simp
      have huts := (List.mem_filter.mp hu)
      have hcu : IsCat u := hc.2 u huts.1
      have hnu : u ≠ leaf := by
        intro h; have := huts.2; rw [h] at this; simp [hP, isLeaf_leaf] at this
      have hou : u.order ≤ n := by
        have h1 : (node ts).order = (node ([u] ++ List.replicate k leaf)).order :=
          (same_of_perm.{0} hperm).1.symm
        have h2 : (node ([u] ++ List.replicate k leaf)).order = 1 + u.order + k := by
          simp [order, orderL_eq, order_leaf]; ring
        omega
      obtain ⟨w', hw'⟩ := ih u hou hcu hnu
      refine ⟨List.replicate k Letter.C ++ Letter.A :: w', ?_⟩
      rw [spine_replicate_append, spine, addLeaf_iter_node]
      refine Same.trans (same_of_perm (List.perm_append_comm)) ?_
      refine Same.trans (same_cons hw' _) ?_
      exact same_of_perm hperm

end RTree

/-- **Caterpillar order `p`**: `b^T Φ(t) = 1/γ(t)` for every rooted caterpillar `t` with
`|t| ≤ p` (linear_spine.tex, eq. `eq:spine`). -/
def CaterpillarOrder (a : Tab K) (b : Vec K) (s p : ℕ) : Prop :=
  ∀ t : RTree, t.IsCat → t.order ≤ p → dot s b (ew a t) = 1 / (t.gamma : K)

/-- Full order implies caterpillar order. -/
theorem HasOrder.caterpillarOrder {a : Tab K} {b : Vec K} {s p : ℕ} (h : HasOrder a b s p) :
    CaterpillarOrder a b s p := fun t _ ht => h t ht

/-- **Bridge (word conditions).** Caterpillar order `p` implies the word-only system Cat_0(p,s). -/
theorem CaterpillarOrder.cat [CharZero K] {a : Tab K} {b : Vec K} {s p : ℕ}
    (h : CaterpillarOrder a b s p) : Cat 0 p s a b := by
  intro w hw
  exact (word_cond_iff a b s w).mp
    (h (spine w) (RTree.isCat_spine w) (by rw [order_spine]; exact hw))

/-- **Bridge (with the mass condition).** For `p ≥ 1`, caterpillar order `p` implies Cat_0(p,s)
together with the order-1 condition `b^T e = 1`. -/
theorem CaterpillarOrder.cat1 [CharZero K] {a : Tab K} {b : Vec K} {s p : ℕ}
    (h : CaterpillarOrder a b s p) (hp : 1 ≤ p) : Cat1 0 p s a b :=
  ⟨h.cat, (mass_iff a b s).mp (h leaf RTree.isCat_leaf (by rw [order_leaf]; exact hp))⟩

/-- Converse: Cat_0(p,s) with the order-1 condition implies caterpillar order `p`. -/
theorem Cat1.caterpillarOrder [CharZero K] {a : Tab K} {b : Vec K} {s p : ℕ}
    (h : Cat1 0 p s a b) : CaterpillarOrder a b s p := by
  intro t hc ht
  by_cases hl : t = leaf
  · subst hl; exact (mass_iff a b s).mpr h.2
  · obtain ⟨w, hw⟩ := RTree.IsCat.exists_word t.order t le_rfl hc hl
    have hlen : w.length + 2 ≤ p := by rw [← order_spine, hw.1]; exact ht
    have := (word_cond_iff a b s w).mpr (h.1 w hlen)
    rw [← hw.2.2 K a, ← hw.2.1]
    exact this

/-- For `p ≥ 1`, caterpillar order is exactly Cat_0(p,s) with the mass condition. -/
theorem caterpillarOrder_iff_cat1 [CharZero K] {a : Tab K} {b : Vec K} {s p : ℕ} (hp : 1 ≤ p) :
    CaterpillarOrder a b s p ↔ Cat1 0 p s a b :=
  ⟨fun h => h.cat1 hp, fun h => h.caterpillarOrder⟩

end RK

end
