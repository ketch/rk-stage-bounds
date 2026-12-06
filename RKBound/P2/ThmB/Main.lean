module

public import RKBound.P2.ThmB.Step0
public import RKBound.P2.LeftCut
public import RKBound.P2.RightCut
public import RKBound.P2.Blocks.Weights
public import RKBound.P2.Blocks.Tail5

/-!
# Phase II, part c: thm:B (proof.tex §6), `StatementB K : ∀ n, F K n 9 12`

Blueprint: `notes/p2c_thmB_blueprint.md` §3 (nodes B1–B4), with
* lem:rightcut at r = 7 (`rightcut_B`, part a): a right combination `v = rcomb a y 3`, vanishing on
  indices `0..6`, with `h = rpoly y 3 ≠ 0`;
* `∫ r J h = 0` is not used (blueprint §0, simplification 2);
* E5 (interface fix 19): Step 4 uses `T5_poly` (H4 = 0 → H3 = 0) with no condition on a_{12,11}.

Instances: `leftcut_B` (part a, T-left), `weights_b` (part b, T-wts = eq:Bsupp),
`rightcut_B` (part a, T-right), `T5_poly` (part b, T-T5 with the eq:pair bridge inside).
Helper lemmas added by proof agents must carry the prefix `thmB_`.
-/

open Finset BigOperators Polynomial

noncomputable section

namespace RK

namespace ThmB

variable {K : Type*} [Field K] [CharZero K]

/-- eq:Bsupp for the moments `m` of the left weight (the conclusion of prop:weights(b)). -/
def Bsupp (m : ℕ → K) : Prop :=
  (m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 ∧ m 2 ≠ 0) ∨
    (m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 1 ≠ 0 ∧ m 5 ≠ 0)

/-- B1 (Step 1): the left cut gives a 6-stage block with weight `momR n q`, `deg q ≤ 3`, `q ≠ 0`,
and eq:Bsupp. -/
theorem left_cut {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 9 12 a b) (hc : nodes a 11 ≠ 1) :
    ∃ (u : Vec K) (q : K[X]), q.natDegree ≤ 3 ∧ q ≠ 0 ∧ IsG (momR n q) 6 6 a u ∧
      Bsupp (momR n q) := by
  obtain ⟨u, q, hq, hq0, hI6, hG⟩ := leftcut_B h (irred_of_cat_9_12 h) (b_ne h) hc
  exact ⟨u, q, hq, hq0, hG, weights_b hI6 hq hq0 hG⟩

omit [CharZero K] in
/-- B2c (Step 2, first display without `∫ r J h`): `∫ r h = ∫ r t h = 0` in pairing form.
Only indices `0..5` of `v` are read (`dot 6`). -/
theorem moment_conditions {n : ℕ} {q : K[X]} {a : Tab K} {u v : Vec K} {h : K[X]}
    (hG : IsG (momR n q) 6 6 a u) (hR : IsRight a 3 v h) (hv : ∀ i, i ≤ 5 → v i = 0) :
    pair (momR n q) h = 0 ∧ pair (momR n q) (X * h) = 0 := by
  have hd : ∀ w : Vec K, (∀ i, i ≤ 5 → w i = 0) → dot 6 u w = 0 := by
    intro w hw
    unfold dot
    exact Finset.sum_eq_zero fun i hi => by
      rw [hw i (by simp at hi; omega), mul_zero]
  refine ⟨?_, ?_⟩
  · rw [pair_momR, ← pair_right_momR hG hR (by norm_num)]
    exact hd v hv
  · rw [pair_momR, ← pair_right_momR hG hR.mulC (by norm_num)]
    exact hd _ fun i hi => by simp [RK.mulC, hv i hi]

omit [CharZero K] in
/-- B2c/B2d in coefficients: for `h` with `coeff 0 = 0`, `deg h ≤ 4`, the two pairings are the
4-term sums `∑_{i=1}^4 h_i m_i` and `∑_{i=1}^4 h_i m_{i+1}`. -/
theorem moment_coeffs (m : ℕ → K) {h : K[X]} (h0 : h.coeff 0 = 0) (hd : h.natDegree ≤ 4)
    (e1 : pair m h = 0) (e2 : pair m (X * h) = 0) :
    h.coeff 1 * m 1 + h.coeff 2 * m 2 + h.coeff 3 * m 3 + h.coeff 4 * m 4 = 0 ∧
      h.coeff 1 * m 2 + h.coeff 2 * m 3 + h.coeff 3 * m 4 + h.coeff 4 * m 5 = 0 := by
  have hdX : (X * h).natDegree < 6 :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X]; omega)
  have s1 := pair_apply m h
  rw [Polynomial.sum_over_range' h (f := fun k c => c * m k) (fun k => zero_mul _) 5
    (by omega)] at s1
  have s2 := pair_apply m (X * h)
  rw [Polynomial.sum_over_range' (X * h) (f := fun k c => c * m k) (fun k => zero_mul _) 6
    hdX] at s2
  have c0 : (X * h).coeff 0 = 0 := by simp
  have c1 : (X * h).coeff 1 = h.coeff 0 := coeff_X_mul h 0
  have c2 : (X * h).coeff 2 = h.coeff 1 := coeff_X_mul h 1
  have c3 : (X * h).coeff 3 = h.coeff 2 := coeff_X_mul h 2
  have c4 : (X * h).coeff 4 = h.coeff 3 := coeff_X_mul h 3
  have c5 : (X * h).coeff 5 = h.coeff 4 := coeff_X_mul h 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, h0]
    at s1 s2
  constructor
  · rw [← e1, s1]; ring
  · rw [← e2, s2]; ring

omit [CharZero K] in
/-- B2f (Step 2): under eq:Bsupp the two conditions leave only two consecutive monomials:
`h = α t^d + β t^(d+1)` (d = 3 in case (i), d = 2 in case (ii)). -/
theorem two_monomials {m : ℕ → K} (hS : Bsupp m) {h : K[X]} (h0 : h.coeff 0 = 0)
    (hd : h.natDegree ≤ 4)
    (e1 : h.coeff 1 * m 1 + h.coeff 2 * m 2 + h.coeff 3 * m 3 + h.coeff 4 * m 4 = 0)
    (e2 : h.coeff 1 * m 2 + h.coeff 2 * m 3 + h.coeff 3 * m 4 + h.coeff 4 * m 5 = 0) :
    ∃ d : ℕ, ∀ i, i ≠ d → i ≠ d + 1 → h.coeff i = 0 := by
  have hhi : ∀ i, 4 < i → h.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  rcases hS with ⟨hm3, hm4, hm5, hm2⟩ | ⟨hm2, hm3, hm4, hm1, hm5⟩
  · have h1 : h.coeff 1 = 0 := by
      have : h.coeff 1 * m 2 = 0 := by rw [hm3, hm4, hm5] at e2; linear_combination e2
      exact (mul_eq_zero.1 this).resolve_right hm2
    have h2 : h.coeff 2 = 0 := by
      have : h.coeff 2 * m 2 = 0 := by rw [h1, hm3, hm4] at e1; linear_combination e1
      exact (mul_eq_zero.1 this).resolve_right hm2
    refine ⟨3, fun i hi3 hi4 => ?_⟩
    by_cases hi : 4 < i
    · exact hhi i hi
    · interval_cases i <;> first | assumption | omega
  · have h1 : h.coeff 1 = 0 := by
      have : h.coeff 1 * m 1 = 0 := by rw [hm2, hm3, hm4] at e1; linear_combination e1
      exact (mul_eq_zero.1 this).resolve_right hm1
    have h4 : h.coeff 4 = 0 := by
      have : h.coeff 4 * m 5 = 0 := by rw [hm2, hm3, hm4] at e2; linear_combination e2
      exact (mul_eq_zero.1 this).resolve_right hm5
    refine ⟨2, fun i hi2 hi3 => ?_⟩
    by_cases hi : 4 < i
    · exact hhi i hi
    · interval_cases i <;> first | assumption | omega

omit [CharZero K] in
/-- B3a: `L_N` of a two-term polynomial `α t^d + β t^(d+1)`. -/
theorem Lmom_two (N : ℕ) {h : K[X]} {d : ℕ} (hz : ∀ i, i ≠ d → i ≠ d + 1 → h.coeff i = 0) :
    Lmom N h = h.coeff d * catMom N d + h.coeff (d + 1) * catMom N (d + 1) := by
  have he : h = C (h.coeff d) * X ^ d + C (h.coeff (d + 1)) * X ^ (d + 1) := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    by_cases h1 : i = d
    · subst h1; simp
    by_cases h2 : i = d + 1
    · subst h2; simp
    simp [h1, h2, hz i h1 h2]
  conv_lhs => rw [he]
  rw [map_add, Lmom_C_mul, Lmom_C_mul, Lmom_X_pow, Lmom_X_pow]

/-- B3b: `catMom N (d+1) (N+d+2) = catMom N d (d+1)`. -/
theorem catMom_succ_right (N d : ℕ) :
    (catMom N (d + 1) : K) * ((N : K) + d + 2) = catMom N d * ((d : K) + 1) := by
  unfold catMom
  rw [show N + (d + 1) + 1 = (N + d + 1) + 1 by ring, Nat.factorial_succ (N + d + 1),
    Nat.factorial_succ d]
  have hf1 : ((N + d + 1).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : (d.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : ((N : K) + d + 1 + 1) ≠ 0 := by
    have : ((N + d + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  push_cast
  field_simp
  ring

/-- B3c (Step 3): for `j ≠ k` and `(α, β) ≠ 0`, `H_j` and `H_k` do not both vanish, where
`H_i = α catMom (n+i) d + β catMom (n+i) (d+1)`. -/
theorem two_H_not_zero (n d : ℕ) {j k : ℕ} (hjk : j ≠ k) {α β : K} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    ¬ (α * catMom (n + j) d + β * catMom (n + j) (d + 1) = 0 ∧
      α * catMom (n + k) d + β * catMom (n + k) (d + 1) = 0) := by
  rintro ⟨hj, hk⟩
  have key : ∀ i, α * catMom (n + i) d + β * catMom (n + i) (d + 1) = 0 →
      α * ((n : K) + d + i + 2) + β * ((d : K) + 1) = 0 := by
    intro i hi
    have e := catMom_succ_right (K := K) (n + i) d
    have hc := catMom_ne_zero (K := K) (n + i) d
    have h0 : catMom (n + i) d * (α * ((n : K) + d + i + 2) + β * ((d : K) + 1)) = 0 := by
      have t : (α * catMom (n + i) d + β * catMom (n + i) (d + 1)) *
          (((n + i : ℕ) : K) + d + 2) = 0 := by rw [hi, zero_mul]
      push_cast at t e
      linear_combination t - β * e
    exact (mul_eq_zero.1 h0).resolve_left hc
  have gj := key j hj
  have gk := key k hk
  have hjk' : ((j : K) - k) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hjk)
  have hα : α = 0 := by
    have t : α * ((j : K) - k) = 0 := by linear_combination gj - gk
    exact (mul_eq_zero.1 t).resolve_right hjk'
  have hd1 : ((d : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
  have hβ : β = 0 := by
    have t : β * ((d : K) + 1) = 0 := by rw [hα] at gj; linear_combination gj
    exact (mul_eq_zero.1 t).resolve_right hd1
  rcases hαβ with h | h <;> contradiction

omit [CharZero K] in
/-- A nonzero two-term polynomial has a nonzero coefficient at `d` or `d+1`. -/
theorem coeff_pair_ne {h : K[X]} (hh : h ≠ 0) {d : ℕ}
    (hz : ∀ i, i ≠ d → i ≠ d + 1 → h.coeff i = 0) : h.coeff d ≠ 0 ∨ h.coeff (d + 1) ≠ 0 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply hh
  ext i
  by_cases h1 : i = d
  · subst h1; simp [hc.1]
  by_cases h2 : i = d + 1
  · subst h2; simp [hc.2]
  simp [hz i h1 h2]

/-- B3d (Step 3 assembled): no two of `L_{n+j} h` vanish. -/
theorem H_pattern {h : K[X]} (hh : h ≠ 0) {d : ℕ} (hz : ∀ i, i ≠ d → i ≠ d + 1 → h.coeff i = 0)
    (n : ℕ) {j k : ℕ} (hjk : j ≠ k) : ¬ (Lmom (n + j) h = 0 ∧ Lmom (n + k) h = 0) := by
  rw [Lmom_two (n + j) hz, Lmom_two (n + k) hz]
  exact two_H_not_zero n d hjk (coeff_pair_ne hh hz)

end ThmB

/-- **thm:B** (B4, Step 4 and assembly): F(n, 9, 12) for every `n`. -/
public theorem statementB_holds {K : Type*} [Field K] [CharZero K] : StatementB K := by
  intro n a b h
  by_contra hc
  have hI := ThmB.irred_of_cat_9_12 h
  obtain ⟨u, q, -, -, hG, hS⟩ := ThmB.left_cut h hc
  obtain ⟨y, hy, hh⟩ := rightcut_B hI
  have hR : IsRight a 3 (rcomb a y 3) (rpoly y 3) := ⟨y, rfl, rfl⟩
  obtain ⟨e1, e2⟩ := ThmB.moment_conditions hG hR (fun i hi => hy i (by omega))
  obtain ⟨f1, f2⟩ := ThmB.moment_coeffs _ hR.coeff_zero hR.natDegree_le e1 e2
  obtain ⟨d, hz⟩ := ThmB.two_monomials hS hR.coeff_zero hR.natDegree_le f1 f2
  have hT := T5_poly (e := 7) h (ThmB.b_ne h) hc hR (fun i hi => hy i (by omega)) rfl
    (by norm_num)
  by_cases h4 : Lmom (n + 4) (rpoly y 3) = 0
  · exact ThmB.H_pattern hh hz n (j := 3) (k := 4) (by norm_num) ⟨hT.2 h4, h4⟩
  · obtain ⟨h1, h2, -⟩ := hT.1 h4
    exact ThmB.H_pattern hh hz n (j := 1) (k := 2) (by norm_num) ⟨h1, h2⟩

end RK

end
