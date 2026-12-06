module

public import RKBound.Peel

@[expose] public section

/-!
# Order of a Runge–Kutta method via rooted trees, and the word bridge

Standard definitions (Butcher): a rooted tree is `node [t₁, …, tₖ]` (children listed; the order
of the list does not matter for the quantities below). For the method `(a, b, s)`:

* order `|t|` = number of vertices;
* density `γ(node [t₁…tₖ]) = |t| · ∏ γ(tⱼ)`;
* stage elementary weights `Φᵢ(node [t₁…tₖ]) = ∏ⱼ (A Φ(tⱼ))ᵢ` (empty product = 1);
* order `p`: `b^T Φ(t) = 1/γ(t)` for every tree with `|t| ≤ p`.

Bridge: the word `w` corresponds to a tree `spine w` with `Φ(spine w) = w c` and
`γ(spine w) · lam w = |w| + 2` (`spine w` is a rooted caterpillar), so order `p` implies
Cat_0(p,s) with the order-1 condition (`HasOrder.cat1`). Rooted caterpillars as such, and
caterpillar order, are in `RKBound/Caterpillar.lean`.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- Rooted trees. -/
inductive RTree
  | node : List RTree → RTree

namespace RTree

mutual
/-- Number of vertices. -/
def order : RTree → ℕ
  | node ts => 1 + orderL ts
/-- Sum of the orders of a list of trees. -/
def orderL : List RTree → ℕ
  | [] => 0
  | t :: ts => order t + orderL ts
end

mutual
/-- Density `γ`. -/
def gamma : RTree → ℕ
  | node ts => order (node ts) * gammaL ts
/-- Product of densities. -/
def gammaL : List RTree → ℕ
  | [] => 1
  | t :: ts => gamma t * gammaL ts
end

mutual
/-- Stage elementary weights `Φᵢ(t)`. -/
def ew (a : Tab K) : RTree → Vec K
  | node ts => ewL a ts
/-- `∏ⱼ (A Φ(tⱼ))ᵢ`. -/
def ewL (a : Tab K) : List RTree → Vec K
  | [] => fun _ => 1
  | t :: ts => fun i => mulA a (ew a t) i * ewL a ts i
end

end RTree

open RTree

/-- The method `(a, b, s)` has order (at least) `p`. -/
def HasOrder (a : Tab K) (b : Vec K) (s p : ℕ) : Prop :=
  ∀ t : RTree, t.order ≤ p → dot s b (ew a t) = 1 / (t.gamma : K)

/-- The single vertex. -/
def leaf : RTree := node []

/-- Add a leaf child at the root (corresponds to the letter `C`). -/
def addLeaf : RTree → RTree
  | node ts => node (leaf :: ts)

/-- The spine tree of a word: `Φ(spine w) = w c`. -/
def spine : Word → RTree
  | [] => node [leaf]
  | Letter.A :: w => node [spine w]
  | Letter.C :: w => addLeaf (spine w)

theorem order_leaf : leaf.order = 1 := by simp [leaf, order, orderL]
theorem gamma_leaf : leaf.gamma = 1 := by simp [leaf, gamma, gammaL, order, orderL]

theorem order_addLeaf (t : RTree) : (addLeaf t).order = t.order + 1 := by
  cases t with
  | node ts => simp [addLeaf, order, orderL, order_leaf]; ring

theorem gamma_addLeaf (t : RTree) :
    (addLeaf t).gamma * t.order = (t.order + 1) * t.gamma := by
  cases t with
  | node ts =>
    simp only [addLeaf, gamma, gammaL, gamma_leaf]
    rw [show (node (leaf :: ts)).order = (node ts).order + 1 from order_addLeaf (node ts)]
    ring

theorem ew_addLeaf (a : Tab K) (t : RTree) : ew a (addLeaf t) = mulC a (ew a t) := by
  cases t with
  | node ts =>
    funext i
    simp only [addLeaf, ew, ewL, mulC, nodes, leaf]

theorem ew_spine (a : Tab K) (w : Word) : ew a (spine w) = wvec a w := by
  induction w with
  | nil => funext i; simp [spine, ew, ewL, leaf, wvec, act, nodes]
  | cons l w ih =>
    cases l with
    | A => funext i; simp [spine, ew, ewL, ih, wvec, act]
    | C => rw [spine, ew_addLeaf, ih]; rfl

theorem order_spine (w : Word) : (spine w).order = w.length + 2 := by
  induction w with
  | nil => simp [spine, order, orderL, order_leaf]
  | cons l w ih =>
    cases l with
    | A => simp [spine, order, orderL, ih]; ring
    | C => simp [spine, order_addLeaf, ih]

theorem ew_leaf (a : Tab K) : ew a leaf = fun _ => 1 := by
  funext i; simp [leaf, ew, ewL]

theorem gamma_spine [CharZero K] (w : Word) : ((spine w).gamma : K) * lam w = w.length + 2 := by
  induction w with
  | nil => simp [spine, gamma, gammaL, order, orderL, order_leaf, gamma_leaf, lam]
  | cons l w ih =>
    have hL : (w.length : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + 1)
    cases l with
    | A =>
      simp only [spine, lam, List.length_cons]
      rw [show (node [spine w]).gamma = ((spine w).order + 1) * (spine w).gamma by
        simp only [gamma, gammaL, order, orderL]; ring, order_spine]
      push_cast
      rw [show ((w.length : K) + 2 + 1) * ((spine w).gamma : K) * (lam w / ((w.length : K) + 2))
          = ((w.length : K) + 2 + 1) * (((spine w).gamma : K) * lam w) / ((w.length : K) + 2) by
            ring, ih]
      field_simp
      ring
    | C =>
      simp only [spine, lam, List.length_cons]
      have h1 := gamma_addLeaf (spine w)
      rw [order_spine] at h1
      have h2 : ((addLeaf (spine w)).gamma : K) * (w.length + 2) =
          (w.length + 2 + 1) * (spine w).gamma := by exact_mod_cast h1
      have h3 : ((addLeaf (spine w)).gamma : K) * lam w * (w.length + 2) =
          ((w.length : K) + 1 + 2) * (w.length + 2) := by
        linear_combination lam w * h2 + ((w.length : K) + 2 + 1) * ih
      push_cast
      exact mul_right_cancel₀ hL h3

theorem catMom_zero [CharZero K] (k : ℕ) : catMom 0 k = 1 / ((k : K) + 1) := by
  unfold catMom
  rw [zero_add, Nat.factorial_succ]
  push_cast
  have : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The condition of the word tree `spine w` is the word condition of Cat_0. -/
theorem word_cond_iff [CharZero K] (a : Tab K) (b : Vec K) (s : ℕ) (w : Word) :
    dot s b (ew a (spine w)) = 1 / ((spine w).gamma : K) ↔
      dot s b (wvec a w) = lam w * catMom 0 (w.length + 1) := by
  rw [ew_spine, catMom_zero]
  have hg := gamma_spine (K := K) w
  have hL : (w.length : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + 1)
  have hγ : ((spine w).gamma : K) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hg; exact hL hg.symm
  have e : 1 / ((spine w).gamma : K) = lam w * (1 / (((w.length + 1 : ℕ) : K) + 1)) := by
    push_cast
    rw [show (w.length : K) + 1 + 1 = w.length + 2 by ring]
    field_simp
    linear_combination -hg
  rw [e]

/-- The mass condition `b^T e = 1` is the condition of the one-vertex tree `τ`. -/
theorem mass_iff (a : Tab K) (b : Vec K) (s : ℕ) :
    dot s b (ew a leaf) = 1 / (leaf.gamma : K) ↔ dot s b (fun _ => 1) = catMom 0 0 := by
  rw [ew_leaf, gamma_leaf]; simp [catMom]

/-- **Bridge.** A method of order `p` (`p ≥ 1`) satisfies Cat_0(p,s) with the order-1 condition
(`spine w` gives the word conditions, the one-vertex tree the mass condition). -/
theorem HasOrder.cat1 [CharZero K] {a : Tab K} {b : Vec K} {s p : ℕ} (h : HasOrder a b s p)
    (hp : 1 ≤ p) : Cat1 0 p s a b :=
  ⟨fun w hw => (word_cond_iff a b s w).mp (h (spine w) (by rw [order_spine]; exact hw)),
    (mass_iff a b s).mp (h leaf (by rw [order_leaf]; exact hp))⟩

end RK

end
