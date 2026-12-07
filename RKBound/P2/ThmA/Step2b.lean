module

public import RKBound.P2.ThmA.Step1

/-!
# Thm A (part d), Step 2(b): the left vector u with u_7 = 1, u_8 = … = u_11 = 0

Blueprint §3, file `LeftS2.lean` (A2b1–A2b6). The 7 words of length ≤ 2 and their weights q_w
are part a's `LComb K 2`, `lvecL a 11 b 2` (x ↦ u_x) and `rhoL (catMom n) 2` (x ↦ r_x), with
`range_rhoL`/`mem_Rspace_iff` (r_x = momR n q, deg q ≤ 2) replacing the explicit q_w of A2b1, and
`leftid_isG` replacing A2b1/A2b2. A2b5 (dim ≥ 2) is part a's `orbit_A2b` through
`Uk_two` and `Uk_delta_le_Dk`.

0-based: proof.tex stages 7..11 are Lean 6..10.
Helper lemmas added by proof agents must carry the prefix `d2b_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.D2b

variable {K : Type*} [Field K] [CharZero K]

/-- The weight `r_x` is `q ω_n` with `deg q ≤ 2`. -/
theorem d2b_weight_poly {n : ℕ} (x : LComb K 2) :
    ∃ q : K[X], q.natDegree ≤ 2 ∧ rhoL (catMom n : ℕ → K) 2 x = momR n q := by
  have hmem : rhoL (catMom n : ℕ → K) 2 x ∈ Rspace K n 2 := by
    rw [← range_rhoL]; exact LinearMap.mem_range_self _ x
  exact (mem_Rspace_iff n 2 _).1 hmem

omit [CharZero K] in
/-- eq:leftid for `x ∈ K^{Λ_2}`: `(A, u_x)` is a point of `G(r_x; 6, 11)`. -/
theorem d2b_isG {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (x : LComb K 2) :
    IsG (rhoL (catMom n : ℕ → K) 2 x) 6 11 a (lvecL a 11 b 2 x) := by
  have hG := leftid_isG h x.toFun 2
  rw [← rhoL_apply, ← lvecL_apply] at hG
  exact hG

/-- **A2b3** (Step 2(b), first bullet): u_x vanishing on stages 7..11 vanishes on 2..11
(T-wts(a) on A_{1:6}, then lem:irr(c) with r = 6). -/
theorem S2_inj {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (_hc : nodes a 10 ≠ 1)
    (x : LComb K 2) (hz : ∀ i, 6 ≤ i → i ≤ 10 → lvecL a 11 b 2 x i = 0) :
    ∀ i, 1 ≤ i → i ≤ 10 → lvecL a 11 b 2 x i = 0 := by
  obtain ⟨q, hq, hqe⟩ := d2b_weight_poly (n := n) x
  have hG := d2b_isG h x
  rw [hqe] at hG
  have hG6 : IsG (momR n q) 6 6 a (lvecL a 11 b 2 x) :=
    hG.trunc (by norm_num) fun i h1 h2 => hz i h1 (by omega)
  have hq0 : q = 0 := weights_a ((D0.irred_11 h).mono (by norm_num)) hq hG6
  subst hq0
  have hu := irr_c ((D0.irred_11 h).mono (by norm_num : 6 ≤ 11)) (u := lvecL a 11 b 2 x)
    fun w hw => by rw [hG6 w (by omega), momR_zero_poly, Pi.zero_apply, mul_zero]
  intro i h1 h2
  rcases Nat.lt_or_ge i 6 with hi | hi
  · exact hu i h1 hi
  · exact hz i hi h2

/-- **A2b4** (Step 2(b), second bullet): u_x vanishing on stages 2..11 has weight r_x = 0
(the words C^{k−1}, then cor:hankel(b) with d = 2). -/
theorem S2_weight {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (x : LComb K 2)
    (hz : ∀ i, 1 ≤ i → i ≤ 10 → lvecL a 11 b 2 x i = 0) : rhoL (catMom n : ℕ → K) 2 x = 0 := by
  obtain ⟨q, hq, hqe⟩ := d2b_weight_poly (n := n) x
  have hG := d2b_isG h x
  rw [hqe] at hG ⊢
  have hdot : ∀ w : Word, dot 11 (lvecL a 11 b 2 x) (wvec a w) = 0 := fun w => by
    unfold dot
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [wvec_zero, mul_zero]
    · rw [hz i hi0 (by simp at hi; omega), zero_mul]
  have e1 := hG [] (by simp)
  have e2 := hG [Letter.C] (by simp)
  have e3 := hG [Letter.C, Letter.C] (by simp)
  rw [hdot] at e1 e2 e3
  simp only [lam, List.length_nil, List.length_cons, one_mul] at e1 e2 e3
  have hq0 : q = 0 := hankel_one n 2 hq fun j hj1 hj3 => by
    interval_cases j
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
  rw [hq0, momR_zero_poly]

/-- **A2b5**: dim D_2 ≥ 2 (lem:orbit(b) with d = δ, through U_2(δ) ≤ D_2). -/
theorem D2_two {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    2 ≤ Module.finrank K (Dk a 11 (catMom n) b 2) := by
  calc 2 ≤ Module.finrank K (Submodule.span K {projP 11 (defect a 11 n b),
          projP 11 (peelB a 11 (defect a 11 n b)),
          projP 11 (mulCv (nodes a) (defect a 11 n b))}) :=
        orbit_A2b h (D0.irred_11 h) (D0.b10_ne_zero h) hc
    _ = Module.finrank K (Uk a 11 (defect a 11 n b) 2) := by rw [Uk_two]
    _ ≤ Module.finrank K (Dk a 11 (catMom n) b 2) :=
        Submodule.finrank_mono (Uk_delta_le_Dk a 11 n b 2)

/-- **A2b6** (the bijection S_2 → K^5, rank–nullity): some u_x has u_7 = 1 and u_8..u_11 = 0. -/
theorem exists_u7 {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    ∃ x : LComb K 2, lvecL a 11 b 2 x 6 = 1 ∧ ∀ i, 7 ≤ i → i ≤ 10 → lvecL a 11 b 2 x i = 0 := by
  set ρ := rhoL (catMom n : ℕ → K) 2
  set π := piL a 11 b 2
  set Φ := tauL a 11 b 2 5
  -- ker Φ ≤ ker π ≤ ker ρ
  have hΦπ : LinearMap.ker Φ ≤ LinearMap.ker π := by
    intro x hx
    have ht := tauL_ker_vanish hx
    have h0 := S2_inj h hc x fun i h1 h2 => by
      rw [lvecL_apply]; exact ht i (by omega) (by omega)
    rw [LinearMap.mem_ker]
    funext i
    have hi := i.2
    simp only [π, piL, LinearMap.coe_comp, Function.comp_apply, projP_apply, Pi.zero_apply]
    exact h0 _ (by omega) (by omega)
  have hπρ : LinearMap.ker π ≤ LinearMap.ker ρ := by
    intro x hx
    rw [LinearMap.mem_ker]
    refine S2_weight h x fun i h1 h2 => ?_
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨i - 1, by omega⟩
    simp only [π, piL, LinearMap.coe_comp, Function.comp_apply, projP_apply, Pi.zero_apply] at this
    rwa [show i - 1 + 1 = i by omega] at this
  -- rank–nullity
  have e1 := paC_finrank_map_add π (LinearMap.ker ρ)
  have e3 := LinearMap.finrank_range_add_finrank_ker ρ
  have e4 := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank K (LinearMap.range ρ) = 3 := by
    rw [range_rhoL, Rspace_finrank]
  have hD : 2 ≤ Module.finrank K (Dk a 11 (catMom n) b 2) := D2_two h hc
  have hDk : Dk a 11 (catMom n) b 2 = (LinearMap.ker ρ).map π := rfl
  rw [hDk] at hD
  have e6 : Module.finrank K (LinearMap.ker Φ) ≤
      Module.finrank K (LinearMap.ker ρ ⊓ LinearMap.ker π : Submodule K (LComb K 2)) :=
    Submodule.finrank_mono fun x hx => ⟨hπρ (hΦπ hx), hΦπ hx⟩
  have e5 : Module.finrank K (LinearMap.range Φ) ≤ 5 := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa using this
  have htop : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨x, hx⟩ : Pi.single (0 : Fin 5) (1 : K) ∈ LinearMap.range Φ := by
    rw [htop]; exact Submodule.mem_top
  have hxi : ∀ i : Fin 5, lvecL a 11 b 2 x (6 + i.1) = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) i := by
    intro i
    rw [← hx]
    simp only [Φ, tauL, LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply,
      LinearMap.proj_apply]
  refine ⟨x, ?_, fun i h1 h2 => ?_⟩
  · simpa using hxi 0
  · have := hxi ⟨i - 6, by omega⟩
    rw [show 6 + (i - 6) = i by omega] at this
    rw [this]
    refine Pi.single_eq_of_ne ?_ _
    intro h0
    have := congrArg Fin.val h0
    simp at this
    omega

/-- **Output of Step 2(b).** A left vector u of order 6 with polynomial weight q ω_n,
deg q ≤ 2, u_7 = 1 and u_8 = … = u_11 = 0. -/
public theorem step2b {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b) (hc : nodes a 10 ≠ 1) :
    ∃ (u : Vec K) (q : K[X]), q.natDegree ≤ 2 ∧ IsG (momR n q) 6 11 a u ∧ u 6 = 1 ∧
      ∀ i, 7 ≤ i → i ≤ 10 → u i = 0 := by
  obtain ⟨x, hx6, hx⟩ := exists_u7 h hc
  have hmem : rhoL (catMom n : ℕ → K) 2 x ∈ Rspace K n 2 := by
    rw [← range_rhoL]; exact LinearMap.mem_range_self _ x
  obtain ⟨q, hq, hqe⟩ := (mem_Rspace_iff n 2 _).1 hmem
  refine ⟨lvecL a 11 b 2 x, q, hq, ?_, hx6, hx⟩
  have hG := leftid_isG h x.toFun 2
  rw [← rhoL_apply, hqe, ← lvecL_apply] at hG
  exact hG

end RK.ThmA.D2b
