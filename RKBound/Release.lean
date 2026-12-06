module

public import RKBound.Gen.Butcher1975
public import RKBound.B85.Main
public import RKBound.Matrix

public section

/-!
# First release: the stage bounds of `cor:bounds` (linear_spine.tex)

FORMALIZATION_PLAN.md, steps I.2 and I.4.

* I.2 (`cat_stage_bound_of`, `cat_stage_bound_85`): from the ten-stage obstruction
  `∀ n a b, ¬ Cat n 8 10 a b` (Butcher 1985), every tableau satisfying the word conditions
  `Cat n p s` with `8 ≤ p` has `p + 3 ≤ s`. Proof: if `s ≤ p + 2`, pad to `p + 2` stages and peel
  `p - 8` times, which gives a point of `Cat (n + (p - 8)) 8 10`. The obstruction enters as the
  hypothesis `h85`, so the reduction is checked independently of the 1985 proof; it is then
  instantiated with `RK.B85.not_cat_8_10`.
* I.4 (`caterpillar_stage_barriers` and its matrix and full-order forms): the 1975 bound
  `u n ≤ p → p + n < s` together with the 1985 bound `8 ≤ p → p + 3 ≤ s`.

Only the word conditions are used (no mass condition `bᵀ1 = 1`), so the bridge
`CaterpillarOrder.cat` applies for every `p`, including `p = 0`, and no case split on small `p`
is needed: both conclusions have hypotheses `u n ≤ p` (with `u n ≥ 5`) or `8 ≤ p`.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K] [CharZero K]

/-! ## I.2: the 1985 stage bound -/

/-- Iterated peeling of the word-only system: `Cat n p s` gives `Cat (n+k) (p-k) (s-k)`
(with weights `(Aᵀ)ᵏ b`). -/
theorem cat_peel_iter (k : ℕ) : ∀ {n p s : ℕ} {a : Tab K} {b : Vec K}, Cat n p s a b →
    ∃ b' : Vec K, Cat (n + k) (p - k) (s - k) a b' := by
  induction k with
  | zero => intro n p s a b h; exact ⟨b, by simpa using h⟩
  | succ k ih =>
    intro n p s a b h
    obtain ⟨b', h'⟩ := ih h
    refine ⟨peelB a (s - k) b', ?_⟩
    have := peel h'
    simpa [Nat.sub_sub, add_assoc] using this

/-- **I.2, weighted form, from the ten-stage obstruction as a hypothesis.** If no tableau lies in
`Cat m 8 10` for any `m`, then every tableau in `Cat n p s` with `8 ≤ p` has `p + 3 ≤ s`. -/
theorem cat_stage_bound_of (h85 : ∀ (m : ℕ) (a : Tab K) (b : Vec K), ¬ Cat m 8 10 a b)
    {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b) (hp : 8 ≤ p) : p + 3 ≤ s := by
  by_contra hs
  have hs' : s ≤ p + 2 := by omega
  -- pad to `p + 2` stages
  have hpad : Cat n p (p + 2) a (cut s b) := IsG.pad h hs'
  -- peel `p - 8` times
  obtain ⟨b', h'⟩ := cat_peel_iter (p - 8) hpad
  rw [show p - (p - 8) = 8 by omega, show p + 2 - (p - 8) = 10 by omega] at h'
  exact h85 _ _ _ h'

/-- **I.2, weighted form** (`Cat n p s`, any `n`), with the 1985 obstruction instantiated. -/
theorem cat_stage_bound_85_weighted {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat n p s a b)
    (hp : 8 ≤ p) : p + 3 ≤ s :=
  cat_stage_bound_of (fun m a b => B85.not_cat_8_10 m a b) h hp

/-- **I.2, unweighted form** (`Cat 0 p s`): order `p ≥ 8` needs at least `p + 3` stages. -/
theorem cat_stage_bound_85 {p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat 0 p s a b)
    (hp : 8 ≤ p) : p + 3 ≤ s :=
  cat_stage_bound_85_weighted h hp

/-! ## I.4: the released corollary -/

/-- **Stage barriers, generic form from the two obstructions as hypotheses** (`Cat 0 p s`). -/
theorem cat_stage_barriers_of (h85 : ∀ (m : ℕ) (a : Tab K) (b : Vec K), ¬ Cat m 8 10 a b)
    {p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat 0 p s a b) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  ⟨fun _ hn => butcher1975 h hn, fun hp => cat_stage_bound_of h85 h hp⟩

/-- Caterpillar-order form with the 1985 obstruction as a hypothesis (for the axiom audit: the
released theorem below is this one applied to `B85.not_cat_8_10`). -/
theorem caterpillar_stage_barriers_of
    (h85 : ∀ (m : ℕ) (a : Tab K) (b : Vec K), ¬ Cat m 8 10 a b)
    {p s : ℕ} {a : Tab K} {b : Vec K} (h : CaterpillarOrder a b s p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  cat_stage_barriers_of h85 h.cat

/-- **Stage barriers, word-condition form.** -/
theorem cat_stage_barriers {p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat 0 p s a b) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  cat_stage_barriers_of (fun m a b => B85.not_cat_8_10 m a b) h

/-- **Corollary `cor:bounds` (linear_spine.tex).** Over any field of characteristic 0, an explicit
tableau with caterpillar order `p` (all rooted caterpillars with at most `p` vertices) has
`s > p + n` whenever `p ≥ u n`, and `s ≥ p + 3` whenever `p ≥ 8`. -/
theorem caterpillar_stage_barriers {K : Type*} [Field K] [CharZero K]
    {p s : ℕ} (a : Tab K) (b : Vec K) (h : CaterpillarOrder a b s p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  caterpillar_stage_barriers_of (fun m a b => B85.not_cat_8_10 m a b) h

/-- Full-order version. -/
theorem hasOrder_stage_barriers {K : Type*} [Field K] [CharZero K]
    {p s : ℕ} (a : Tab K) (b : Vec K) (h : HasOrder a b s p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  caterpillar_stage_barriers a b h.caterpillarOrder

/-- Matrix version: `M` is a strictly lower-triangular `s × s` matrix, the abscissas are its row
sums `c = M 1` (`mNodes`), and `b : Fin s → K`. -/
theorem matrix_caterpillar_stage_barriers {K : Type*} [Field K] [CharZero K]
    {p s : ℕ} {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K)
    (h : MCaterpillarOrder M b p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  caterpillar_stage_barriers _ _ ((mCaterpillarOrder_iff hM b p).mp h)

/-- Matrix version, full order. -/
theorem matrix_hasOrder_stage_barriers {K : Type*} [Field K] [CharZero K]
    {p s : ℕ} {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M) (b : Fin s → K)
    (h : MHasOrder M b p) :
    (∀ n : ℕ, u n ≤ p → p + n < s) ∧ (8 ≤ p → p + 3 ≤ s) :=
  matrix_caterpillar_stage_barriers hM b h.mCaterpillarOrder

/-! ## Regression examples over `ℝ` and `ℂ`: 6, 7, 9, 11 stages at orders 5, 6, 7, 8 -/

/-- `u 0 = 5`, `u 1 = 7` (indexing check). -/
example : u 0 = 5 ∧ u 1 = 7 ∧ u 2 = 11 ∧ u 3 = 17 := by decide

/-- Order 5 needs at least 6 stages. -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : CaterpillarOrder a b s 5) : 6 ≤ s := by
  have := (caterpillar_stage_barriers a b h).1 0 (by decide); omega

/-- Order 6 needs at least 7 stages. -/
example {a : Tab ℂ} {b : Vec ℂ} {s : ℕ} (h : HasOrder a b s 6) : 7 ≤ s := by
  have := (hasOrder_stage_barriers a b h).1 0 (by decide); omega

/-- Order 7 needs at least 9 stages (`u 1 = 7`). -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : CaterpillarOrder a b s 7) : 9 ≤ s := by
  have := (caterpillar_stage_barriers a b h).1 1 (by decide); omega

/-- Order 8 needs at least 11 stages (Butcher 1985). -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : CaterpillarOrder a b s 8) : 11 ≤ s := by
  have := (caterpillar_stage_barriers a b h).2 le_rfl; omega

example {a : Tab ℂ} {b : Vec ℂ} {s : ℕ} (h : HasOrder a b s 8) : 11 ≤ s := by
  have := (hasOrder_stage_barriers a b h).2 le_rfl; omega

/-- Matrix forms (`c` = row sums of `M`). -/
example {s : ℕ} {M : Matrix (Fin s) (Fin s) ℂ} (hM : StrictLower M) (b : Fin s → ℂ)
    (h : MCaterpillarOrder M b 7) : 9 ≤ s := by
  have := (matrix_caterpillar_stage_barriers hM b h).1 1 (by decide); omega

example {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ} (hM : StrictLower M) (b : Fin s → ℝ)
    (h : MHasOrder M b 8) : 11 ≤ s := by
  have := (matrix_hasOrder_stage_barriers hM b h).2 le_rfl; omega

/-- Order 11 needs at least 14 stages (`u 2 = 11`). -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : CaterpillarOrder a b s 11) : 14 ≤ s := by
  have := (caterpillar_stage_barriers a b h).1 2 (by decide); omega

end RK

end

/-! ## Axiom audit -/

#print axioms RK.cat_peel_iter
#print axioms RK.cat_stage_bound_of
#print axioms RK.cat_stage_barriers_of
#print axioms RK.caterpillar_stage_barriers_of
#print axioms RK.cat_stage_bound_85
#print axioms RK.caterpillar_stage_barriers
#print axioms RK.matrix_hasOrder_stage_barriers
#print axioms RK.B85.not_cat_8_10
#print axioms RK.butcher1975
