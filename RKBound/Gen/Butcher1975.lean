module

public import RKBound.Gen.Thm43
public import RKBound.Gen.Bridge
public import RKBound.Matrix

public section

/-!
# WP10: Butcher (1975), Section 5, and the stage bound for caterpillar order

Blueprint `notes/butcher1975_blueprint.md` §4, §8 WP10. Main result (`butcher1975`): over any
field of characteristic zero, if an explicit `s`-stage tableau satisfies the word conditions
`Cat 0 p s` (in particular, if it has caterpillar order `p`, or order `p`) and `u n ≤ p`, then
`p + n < s`. Butcher's Theorem 1.1 (proved in his §5) in the form "`s ≥ p + n + 1` for `p ≥ u_n`".

Proved from WP2 (`noGen_succ_succ`, `GOrd.dropFirst`), WP3 (`Cat.toGen`), WP4
(`noGen_of_allDegen_succ`) and WP9 (`thm43`). The whole chain is proved: `#print axioms` for
`butcher1975` and its corollaries gives only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset BigOperators

noncomputable section

namespace RK

/-! ## The sequence `u` (blueprint §4.1-4.3) -/

theorem u_ge (n : ℕ) : 2 * n + 5 ≤ u n := by
  induction n with
  | zero => simp [u]
  | succ n ih => rw [u_succ]; omega

/-- **Lemma 5.1**: the side conditions of Theorem 4.3 for `s = p + n` (Lean: `N = p + n - 1`). -/
theorem lemma51 {n p : ℕ} (hp : u n ≤ p) :
    5 ≤ p ∧ p + 2 ≤ 2 * (p + n - 1 + 1) ∧ 2 * (p + n - 1 + 1) + 5 ≤ 3 * p := by
  have := u_ge n
  omega

/-- **Lemma 5.2**: with `s = p + n + 1` (Lean: `N = p + n`) and `r = r43 N p`,
`u_n ≤ p - r` whenever `u_{n+1} ≤ p`. -/
theorem lemma52 {n p : ℕ} (hp : u (n + 1) ≤ p) : u n ≤ p - r43 (p + n) p := by
  rw [u_succ] at hp
  unfold r43 q43
  omega

variable {K : Type*} [Field K] [CharZero K]

/-! ## The induction (blueprint §4.4) -/

/-- Base case `D 0` for every `p ≥ 5` (the paper treats only `p = 5`): every scheme with `p`
stages (Lean: `p - 1` effective stages) and order `p` is degenerate. -/
theorem D_zero {p : ℕ} (hp : 5 ≤ p) : AllDegen K (p - 1) p := by
  have h1 : p + 2 ≤ 2 * (p - 1 + 1) := by omega
  have h2 : 2 * (p - 1 + 1) + 5 ≤ 3 * p := by omega
  have hr := r43_le hp h1 h2
  refine thm43 hp h1 h2 (allDegen_of_noGen ?_)
  have hN : 2 ≤ p - 1 - 1 - r43 (p - 1) p := by unfold r43 q43; omega
  have := noGen_succ_succ (K := K) hN
  rwa [show p - 1 - 1 - r43 (p - 1) p + 2 = p - r43 (p - 1) p by omega] at this

/-- Induction step `D n → D (n+1)` ([R] NOTE 12): the hypothesis of Theorem 4.3 is `D n` at the
smaller order `p - r`. -/
theorem D_succ {n : ℕ} (ih : ∀ p, u n ≤ p → AllDegen K (p + n - 1) p) :
    ∀ p, u (n + 1) ≤ p → AllDegen K (p + (n + 1) - 1) p := by
  intro p hp
  obtain ⟨hp5, h1, h2⟩ := lemma51 hp
  rw [show p + (n + 1) - 1 = p + n by omega] at h1 h2 ⊢
  have hr := r43_le hp5 h1 h2
  have hqr := qr43_bound hp5 h1 h2
  refine thm43 hp5 h1 h2 ?_
  have := ih (p - r43 (p + n) p) (lemma52 hp)
  rwa [show p - r43 (p + n) p + n - 1 = p + n - 1 - r43 (p + n) p by omega] at this

/-- `D n` for every `n`: every scheme with `s = p + n` stages (Lean: `p + n - 1` effective
stages) and order `p ≥ u n` is degenerate. -/
theorem D_all (n : ℕ) : ∀ p, u n ≤ p → AllDegen K (p + n - 1) p := by
  induction n with
  | zero => intro p hp; simpa using D_zero (K := K) (by simpa [u] using hp)
  | succ n ih => exact D_succ ih

/-! ## Final step (blueprint §4.5, [R] NOTE 13) -/

/-- **Butcher (1975), stage bound** (word conditions only): if an explicit tableau satisfies
`Cat 0 p s` and `u n ≤ p`, then `p + n < s`. -/
theorem butcher1975 {n p s : ℕ} {a : Tab K} {b : Vec K} (h : Cat 0 p s a b) (hp : u n ≤ p) :
    p + n < s := by
  by_contra hs
  push Not at hs
  have hp5 := (lemma51 hp).1
  -- pad to `p + n` stages
  have hpad : Cat 0 p (p + n) a (cut s b) := IsG.pad h hs
  -- specialize to a generalized scheme with `p + n - 1` effective stages, `d = c`
  have hG := Cat.toGen hpad
  -- degenerate by `D n`, so `c' 0 = 0 = d' 0`
  have hdeg := D_all (K := K) n p hp _ _ _ _ ⟨1, 0, hG⟩
  -- delete the first stage and contradict Lemma 4.1
  have hG' := hG.dropFirst hdeg.1
  have hA : AllDegen K (p + n - 1 - 1 + 1) p := by
    rw [show p + n - 1 - 1 + 1 = p + n - 1 by omega]; exact D_all n p hp
  exact noGen_of_allDegen_succ hA _ _ _ _ ⟨1, 0, hG'⟩

/-- Caterpillar-order version. -/
theorem butcher1975_cat {n p s : ℕ} {a : Tab K} {b : Vec K} (h : CaterpillarOrder a b s p)
    (hp : u n ≤ p) : p + n < s :=
  butcher1975 h.cat hp

/-- Full-order version. -/
theorem butcher1975_hasOrder {n p s : ℕ} {a : Tab K} {b : Vec K} (h : HasOrder a b s p)
    (hp : u n ≤ p) : p + n < s :=
  butcher1975_cat h.caterpillarOrder hp

/-- Matrix version (caterpillar order). -/
theorem butcher1975_matrix {n p s : ℕ} {M : Matrix (Fin s) (Fin s) K} (hM : StrictLower M)
    (b : Fin s → K) (h : MCaterpillarOrder M b p) (hp : u n ≤ p) : p + n < s :=
  butcher1975_cat ((mCaterpillarOrder_iff hM b p).mp h) hp

/-- Matrix version (full order). -/
theorem butcher1975_matrix_hasOrder {n p s : ℕ} {M : Matrix (Fin s) (Fin s) K}
    (hM : StrictLower M) (b : Fin s → K) (h : MHasOrder M b p) (hp : u n ≤ p) : p + n < s :=
  butcher1975_matrix hM b h.mCaterpillarOrder hp

/-! ## Examples over `ℝ` and `ℂ` (no order on the field is used) -/

/-- Order 5 needs at least 6 stages. -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : CaterpillarOrder a b s 5) : 6 ≤ s := by
  have := butcher1975_cat (n := 0) h (by decide); omega

/-- Order 6 needs at least 7 stages. -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : HasOrder a b s 6) : 7 ≤ s := by
  have := butcher1975_hasOrder (n := 0) h (by decide); omega

/-- Order 7 needs at least 9 stages (`u 1 = 7`). -/
example {a : Tab ℝ} {b : Vec ℝ} {s : ℕ} (h : HasOrder a b s 7) : 9 ≤ s := by
  have := butcher1975_hasOrder (n := 1) h (by decide); omega

example {a : Tab ℂ} {b : Vec ℂ} {s : ℕ} (h : Cat 0 7 s a b) : 9 ≤ s := by
  have := butcher1975 (n := 1) h (by decide); omega

example {s : ℕ} {M : Matrix (Fin s) (Fin s) ℂ} (hM : StrictLower M) (b : Fin s → ℂ)
    (h : MCaterpillarOrder M b 6) : 7 ≤ s := by
  have := butcher1975_matrix (n := 0) hM b h (by decide); omega

end RK

end
