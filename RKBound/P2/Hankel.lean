module

public import RKBound.P2.Moments
public import RKBound.Gen.Hankel

@[expose] public section

/-!
# Phase II, part a: `cor:hankel` in polynomial form, `P_ν`, and the real-root transfer

Blueprint: `p2a_tools_blueprint.md` nodes 31–36 (file `P2/Hankel.lean`); `lem:hankel` itself is
`Gen/Hankel.lean` (`hank_mulVec_injective`, `gram_det_ne_zero`).

Scope decisions (stub agent S-a, 2026-12-05):
* `cor:hankel` (a), (b) in `momR` form (`hankel_a`, `hankel_b`, `hankel_b_ne`), plus the two forms the
  callers state: p2d's T-hankel(a) (`hankel_a_Lmom`) and T-hankel(b) with `a = 1` (`hankel_one`).
* `cor:hankel` (c) (existence of the monic orthogonal polynomial over ℚ, node 33) is **not** stated:
  no consumer uses it (p2b's W7 uses the identity `Pnu_momR` instead (part b check, E3); p2d uses
  explicit 2×2/3×3 systems and `hankel_a`).
* `P_ν` (proof.tex §5.5) is `Pnu ν x` (a `K`-valued expression, as parts b/d write it) with the
  orthogonality relations `Pnu_orth` (catMom form, = p2b's W3) and `Pnu_momR` (moment form).
* Interface fix 10: `root_transfer` is proved here (proof from `scripts/check_p2a_lean.lean`). The
  three-real-roots lemma for `P_ν` (node 35) is **not** stated: p2d replaces the real-embedding
  argument of Step 2(e) by Bézout certificates, and with E5 (fix 19) and part e's exact identities no
  remaining use needs a real embedding.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- cor:hankel (a): a polynomial of degree `< k` whose weight `q ω_ν` has `k` consecutive vanishing
moments `m_a, …, m_{a+k-1}` is zero. -/
theorem hankel_a [CharZero K] (ν a k : ℕ) {q : K[X]} (hq : q.natDegree < k)
    (h : ∀ i < k, momR ν q (a + i) = 0) : q = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hα := hank_mulVec_injective (K := K) a ν (d + 1) (fun j => q.coeff (j : ℕ)) fun i => by
    have e := h i i.isLt
    rw [momR_eq_sum_coeff ν d q (by omega), ← Fin.sum_univ_eq_sum_range] at e
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, show (i : ℕ) + j + a = a + i + j by ring]
  ext j
  rw [coeff_zero]
  by_cases hj : j < d + 1
  · exact congrFun hα ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- cor:hankel (a) in p2d's form (T-hankel(a)). -/
theorem hankel_a_Lmom [CharZero K] (N a k : ℕ) {f : K[X]} (hf : f.natDegree < k)
    (h : ∀ i < k, Lmom N (X ^ a * X ^ i * f) = 0) : f = 0 := by
  refine hankel_a N a k hf fun i hi => ?_
  rw [momR_def, ← h i hi, pow_add]
  congr 1
  ring

/-- cor:hankel (b): a weight `q ω_ν` with `deg q ≤ d` is determined by `d+1` consecutive moments. -/
theorem hankel_b [CharZero K] (ν a d : ℕ) {q q' : K[X]} (hq : q.natDegree ≤ d) (hq' : q'.natDegree ≤ d)
    (h : ∀ i ≤ d, momR ν q (a + i) = momR ν q' (a + i)) : q = q' := by
  refine sub_eq_zero.1 (hankel_a ν a (d + 1) ?_ fun i hi => ?_)
  · exact lt_of_le_of_lt ((natDegree_sub_le q q').trans (max_le hq hq')) (Nat.lt_succ_self d)
  · rw [momR_sub, Pi.sub_apply, h i (by omega), sub_self]

/-- cor:hankel (b): a nonzero weight `q ω_ν`, `deg q ≤ d`, has a nonzero moment among
`m_a, …, m_{a+d}`. -/
theorem hankel_b_ne [CharZero K] (ν a d : ℕ) {q : K[X]} (hq : q.natDegree ≤ d) (hq0 : q ≠ 0) :
    ∃ i ≤ d, momR ν q (a + i) ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hq0 (hankel_a ν a (d + 1) (by omega) fun i hi => hc i (by omega))

/-- cor:hankel (b) with `a = 1` in p2d's form (T-hankel(b)): `m_1 = ⋯ = m_{d+1} = 0` forces `q = 0`. -/
theorem hankel_one [CharZero K] (ν d : ℕ) {q : K[X]} (hq : q.natDegree ≤ d)
    (h : ∀ j, 1 ≤ j → j ≤ d + 1 → momR ν q j = 0) : q = 0 := by
  refine hankel_a ν 1 (d + 1) (by omega) fun i hi => ?_
  exact h (1 + i) (by omega) (by omega)

/-- proof.tex's `P_ν(x) = (ν+5)(ν+6)(ν+7)x³ - 12(ν+5)(ν+6)x² + 36(ν+5)x - 24`, the orthogonal cubic of
`t(1-t)^ν` (parts b and d write `Pnu ν x` / `Pν ν x`). -/
def Pnu (ν : ℕ) (x : K) : K :=
  ((ν : K) + 5) * ((ν : K) + 6) * ((ν : K) + 7) * x ^ 3 - 12 * ((ν : K) + 5) * ((ν : K) + 6) * x ^ 2
    + 36 * ((ν : K) + 5) * x - 24

/-- Orthogonality of `P_ν` to `1, t, t²` for `t(1-t)^ν` (p2b's W3), in `catMom` form. -/
theorem Pnu_orth [CharZero K] (ν i : ℕ) (hi : i < 3) :
    (-24 : K) * catMom ν (i + 1) + 36 * ((ν : K) + 5) * catMom ν (i + 2)
      - 12 * ((ν : K) + 5) * ((ν : K) + 6) * catMom ν (i + 3)
      + ((ν : K) + 5) * ((ν : K) + 6) * ((ν : K) + 7) * catMom ν (i + 4) = 0 := by
  have e2 := catMom_succ' (K := K) ν (i + 1)
  have e3 := catMom_succ' (K := K) ν (i + 2)
  have e4 := catMom_succ' (K := K) ν (i + 3)
  rw [show i + 1 + 1 = i + 2 by ring] at e2
  rw [show i + 2 + 1 = i + 3 by ring] at e3
  rw [show i + 3 + 1 = i + 4 by ring] at e4
  rw [e4, e3, e2]
  have h2 : (ν : K) + ((i + 1 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : ν + (i + 1) + 2 ≠ 0)
  have h3 : (ν : K) + ((i + 2 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : ν + (i + 2) + 2 ≠ 0)
  have h4 : (ν : K) + ((i + 3 : ℕ) : K) + 2 ≠ 0 := by exact_mod_cast (by omega : ν + (i + 3) + 2 ≠ 0)
  field_simp
  interval_cases i <;> push_cast <;> ring

/-- `∑_k P_k m_{k+1} = 0` for every weight `q ω_ν` with `deg q ≤ 2` (the identity behind
`prop:weights`(d)(iii), part b check E3: with `m_{k+1} = m_1 x^k` it reads `m_1 P_ν(x) = 0`). -/
theorem Pnu_momR [CharZero K] (ν : ℕ) {q : K[X]} (hq : q.natDegree ≤ 2) :
    (-24 : K) * momR ν q 1 + 36 * ((ν : K) + 5) * momR ν q 2
      - 12 * ((ν : K) + 5) * ((ν : K) + 6) * momR ν q 3
      + ((ν : K) + 5) * ((ν : K) + 6) * ((ν : K) + 7) * momR ν q 4 = 0 := by
  have e : ∀ k, momR ν q k = q.coeff 0 * catMom ν k + q.coeff 1 * catMom ν (k + 1)
      + q.coeff 2 * catMom ν (k + 2) := by
    intro k; rw [momR_eq_sum_coeff ν 2 q hq k]; simp [Finset.sum_range_succ]
  have h0 := Pnu_orth (K := K) ν 0 (by norm_num)
  have h1 := Pnu_orth (K := K) ν 1 (by norm_num)
  have h2 := Pnu_orth (K := K) ν 2 (by norm_num)
  rw [e 1, e 2, e 3, e 4]
  norm_num at h0 h1 h2 ⊢
  linear_combination q.coeff 0 * h0 + q.coeff 1 * h1 + q.coeff 2 * h2

/-- Real-root transfer (node 36, interface fix 10): if every real root of `π` (which splits over ℝ)
is a non-root of `G`, then `G(x) ≠ 0` at every root `x ∈ K` of `π`. No ordering on `K`.
(Currently unused by parts b–e; kept because it is proved.) -/
theorem root_transfer [CharZero K] (π G : ℚ[X]) (hπ : π ≠ 0)
    (hs : Splits (π.map (algebraMap ℚ ℝ))) (x : K) (hx : aeval x π = 0)
    (hG : ∀ ξ : ℝ, aeval ξ π = 0 → aeval ξ G ≠ 0) : aeval x G ≠ 0 := by
  intro hxG
  have halg : IsAlgebraic ℚ x := ⟨π, hπ, hx⟩
  have hint : IsIntegral ℚ x := halg.isIntegral
  have h1 : minpoly ℚ x ∣ π := minpoly.dvd ℚ x hx
  have h2 : minpoly ℚ x ∣ G := minpoly.dvd ℚ x hxG
  have hsμ : Splits ((minpoly ℚ x).map (algebraMap ℚ ℝ)) :=
    hs.of_dvd (Polynomial.map_ne_zero hπ) (Polynomial.map_dvd _ h1)
  have hdeg : degree ((minpoly ℚ x).map (algebraMap ℚ ℝ)) ≠ 0 := by
    rw [degree_map]; exact (minpoly.degree_pos hint).ne'
  obtain ⟨ξ, hξ⟩ := hsμ.exists_eval_eq_zero hdeg
  have hξμ : aeval ξ (minpoly ℚ x) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; exact hξ
  apply hG ξ
  · obtain ⟨r, hr⟩ := h1; rw [hr, map_mul, hξμ, zero_mul]
  · obtain ⟨r, hr⟩ := h2; rw [hr, map_mul, hξμ, zero_mul]

end RK

end
