module

public import RKBound.P2.Weight
public import RKBound.P2.Right

/-!
# Phase II, part a: `lem:rightcut` (proof.tex §5.3)

Blueprint: `p2a_tools_blueprint.md` nodes 67–69; interface fix 5 / p2c (the `r = 7` instance).
* `Tsp K k = T_k = span{t, …, t^{k+1}}`;
* `Esp a r k = E = {h_y : |y| ≤ k, v_y vanishes on stages 2..r}` (a span; `mem_Esp` says the set is
  already a subspace);
* `rightcut`: `dim T_k - dim E ≤ dim P W_{k+2}(A_{1:r})`; with `Wdim`, `rightcut_dim`:
  `dim E ≥ k + 1 - (r - k - 1)`; `rightcut_exists` gives a nonzero element when `r ≤ 2k + 1`.
Instances: `rightcut_B` (thm:B, `k = 3`, `r = 7`, p2c's T-right) and `rightcut_A` (thm:A Step 2(a),
`k = 2`, `r = 5`, p2d's T-rightcut). Supports are bounded (`i ≤ 6`, `i ≤ 4`), fix 3.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- `T_k = span{t^{i+1} : i ≤ k}`. -/
public def Tsp (K : Type*) [Field K] (k : ℕ) : Submodule K K[X] :=
  Submodule.span K (Set.range fun i : Fin (k + 1) => (X : K[X]) ^ (i.1 + 1))

/-- `E`: polynomials of right combinations of length `≤ k` that vanish on stages `2..r`. -/
public def Esp (a : Tab K) (r k : ℕ) : Submodule K K[X] :=
  Submodule.span K {h | ∃ v : Vec K, IsRight a k v h ∧ ∀ i, 1 ≤ i → i < r → v i = 0}

/-! ### Helpers (prefix `paX_`) -/

theorem paX_X_pow_mem (k j : ℕ) (hj : j ≤ k) : (X : K[X]) ^ (j + 1) ∈ Tsp K k :=
  Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩

theorem paX_rpoly_mem (y : Word → K) (k : ℕ) : rpoly y k ∈ Tsp K k := by
  unfold rpoly
  refine Submodule.sum_mem _ fun w hw => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (paX_X_pow_mem k w.length (mem_wordsLe.1 hw))

theorem paX_rpoly_add (y y' : Word → K) (k : ℕ) : rpoly (y + y') k = rpoly y k + rpoly y' k := by
  unfold rpoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.add_apply, add_mul, map_add, add_mul]

theorem paX_rpoly_smul (c : K) (y : Word → K) (k : ℕ) : rpoly (c • y) k = c • rpoly y k := by
  unfold rpoly
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, C_mul, smul_eq_C_mul, mul_assoc]

theorem paX_rcomb_add (a : Tab K) (y y' : Word → K) (k : ℕ) :
    rcomb a (y + y') k = rcomb a y k + rcomb a y' k := by
  unfold rcomb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.add_apply, add_smul]

theorem paX_rcomb_smul (a : Tab K) (c : K) (y : Word → K) (k : ℕ) :
    rcomb a (c • y) k = c • rcomb a y k := by
  unfold rcomb
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem paX_rpoly_single {k : ℕ} (w : Word) (hw : w.length ≤ k) :
    rpoly (fun w' => if w' = w then (1 : K) else 0) k = C (lam w) * X ^ (w.length + 1) := by
  unfold rpoly
  rw [Finset.sum_eq_single w]
  · simp
  · intro w' _ hne; simp [hne]
  · intro h; exact absurd (mem_wordsLe.2 hw) h

theorem paX_rcomb_single (a : Tab K) {k : ℕ} (w : Word) (hw : w.length ≤ k) :
    rcomb a (fun w' => if w' = w then (1 : K) else 0) k = wvec a w := by
  unfold rcomb
  rw [Finset.sum_eq_single w]
  · simp
  · intro w' _ hne; simp [hne]
  · intro h; exact absurd (mem_wordsLe.2 hw) h

/-- `dot r u x` as a sum over stages `2..r` when `x` vanishes at stage 1. -/
theorem paX_dot_fin (r : ℕ) (u x : Vec K) (hx : x 0 = 0) :
    dot r u x = ∑ i : Fin (r - 1), u (i.1 + 1) * x (i.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u (i + 1) * x (i + 1)) (r - 1)]
  unfold dot
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rfl
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ', hx, mul_zero, add_zero, Nat.add_sub_cancel]

theorem paX_lam_wC (j : ℕ) : lam (wC j) = (1 : K) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem paX_wvec_wC (a : Tab K) (j i : ℕ) : wvec a (wC j) i = nodes a i ^ (j + 1) := by
  induction j with
  | zero => simp [wvec, act]
  | succ j ih =>
    show nodes a i * wvec a (wC j) i = _
    rw [ih, pow_succ' (nodes a i) (j + 1)]

theorem Tsp_finrank (k : ℕ) : Module.finrank K (Tsp K k) = k + 1 := by
  unfold Tsp
  have hli : LinearIndependent K (fun i : Fin (k + 1) => (X : K[X]) ^ (i.1 + 1)) := by
    have := (Polynomial.basisMonomials K).linearIndependent.comp (fun i : Fin (k + 1) => i.1 + 1)
      (fun i j h => Fin.ext (by simpa using h))
    convert this using 1
    funext i
    simp [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
  rw [finrank_span_eq_card hli]
  simp

theorem mem_Esp (a : Tab K) (r k : ℕ) (h : K[X]) :
    h ∈ Esp a r k ↔ ∃ v : Vec K, IsRight a k v h ∧ ∀ i, 1 ≤ i → i < r → v i = 0 := by
  constructor
  · intro hh
    unfold Esp at hh
    induction hh using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      refine ⟨rcomb a 0 k, ⟨0, rfl, ?_⟩, fun i _ _ => ?_⟩
      · simp [rpoly]
      · simp [rcomb]
    | add x x' _ _ hx hx' =>
      obtain ⟨v, ⟨y, rfl, rfl⟩, hv⟩ := hx
      obtain ⟨v', ⟨y', rfl, rfl⟩, hv'⟩ := hx'
      refine ⟨rcomb a (y + y') k, ⟨y + y', rfl, (paX_rpoly_add y y' k).symm⟩, fun i h1 h2 => ?_⟩
      rw [paX_rcomb_add, Pi.add_apply, hv i h1 h2, hv' i h1 h2, add_zero]
    | smul c x _ hx =>
      obtain ⟨v, ⟨y, rfl, rfl⟩, hv⟩ := hx
      refine ⟨rcomb a (c • y) k, ⟨c • y, rfl, (paX_rpoly_smul c y k).symm⟩, fun i h1 h2 => ?_⟩
      rw [paX_rcomb_smul, Pi.smul_apply, hv i h1 h2, smul_zero]
  · intro hh
    exact Submodule.subset_span hh

theorem Esp_le_Tsp (a : Tab K) (r k : ℕ) : Esp a r k ≤ Tsp K k := by
  unfold Esp
  rw [Submodule.span_le]
  rintro h ⟨v, ⟨y, rfl, rfl⟩, -⟩
  exact paX_rpoly_mem y k

/-- lem:rightcut: `dim T_k - dim E ≤ dim P W_{k+2}(A_{1:r})` (node 68). -/
public theorem rightcut {a : Tab K} {r k : ℕ} (_hI : Irred a r) (hk : k + 2 ≤ r) :
    Module.finrank K (Tsp K k) ≤ Module.finrank K (Esp a r k) + Module.finrank K (PW a r (k + 2)) := by
  classical
  have : FiniteDimensional K (Tsp K k) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  -- `E` as a subspace of `T_k`
  let E' : Submodule K (Tsp K k) := (Esp a r k).comap (Tsp K k).subtype
  have hE' : Module.finrank K E' = Module.finrank K (Esp a r k) :=
    (Submodule.comapSubtypeEquivOfLe (Esp_le_Tsp a r k)).finrank_eq
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq E'
  -- `Ψ z (h) = ∑ i, z i * h(c_{i+1})`
  let ev : Fin (r - 1) → Module.Dual K (Tsp K k) := fun i =>
    (Polynomial.leval (nodes a (i.1 + 1))).comp (Tsp K k).subtype
  let Ψ : (Fin (r - 1) → K) →ₗ[K] Module.Dual K (Tsp K k) :=
    ∑ i, (LinearMap.proj i : (Fin (r - 1) → K) →ₗ[K] K).smulRight (ev i)
  have hΨ : ∀ (z : Fin (r - 1) → K) (h : Tsp K k),
      Ψ z h = ∑ i, z i * (h : K[X]).eval (nodes a (i.1 + 1)) := by
    intro z h
    simp [Ψ, ev, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hann : E'.dualAnnihilator ≤ (PW a r (k + 2)).map Ψ := by
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let R : (Word → K) →ₗ[K] Tsp K k :=
      { toFun := fun y => ⟨rpoly y k, paX_rpoly_mem y k⟩
        map_add' := fun y y' => Subtype.ext (paX_rpoly_add y y' k)
        map_smul' := fun c y => Subtype.ext (paX_rpoly_smul c y k) }
    let V : (Word → K) →ₗ[K] (Fin (r - 1) → K) :=
      { toFun := fun y i => rcomb a y k (i.1 + 1)
        map_add' := fun y y' => by funext i; simp [paX_rcomb_add]
        map_smul' := fun c y => by funext i; simp [paX_rcomb_smul] }
    have hf : φ.comp R ∈ (LinearMap.ker V).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hv : ∀ i, 1 ≤ i → i < r → rcomb a y k i = 0 := by
        intro i h1 h2
        have := congr_fun hy ⟨i - 1, by omega⟩
        simp only [V, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rwa [Nat.sub_add_cancel h1] at this
      have hmem : R y ∈ E' :=
        (mem_Esp a r k (rpoly y k)).2 ⟨rcomb a y k, ⟨y, rfl, rfl⟩, hv⟩
      exact hφ _ hmem
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
    obtain ⟨g, hg⟩ := hf
    have hgy : ∀ y, g (V y) = φ (R y) := fun y => LinearMap.congr_fun hg y
    let z : Fin (r - 1) → K := fun i => g (fun j => if i = j then 1 else 0)
    have hgz : ∀ v, g v = ∑ i, z i * v i := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let u : Vec K := fun j => if hj : 1 ≤ j ∧ j < r then z ⟨j - 1, by omega⟩ else 0
    have hu0 : u 0 = 0 := by simp [u]
    have hPu : projP r u = z := by
      funext i
      rw [projP_apply]
      simp only [u]
      rw [dite_eq_left ⟨by omega, by omega⟩]
      congr 1
    have hdot : ∀ x : Vec K, x 0 = 0 → dot r u x = ∑ i, z i * x (i.1 + 1) := by
      intro x hx
      rw [paX_dot_fin r u x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hPu, projP_apply]
    -- `Q p = φ p` on `T_k`
    let Q : K[X] → K := fun p => if hp : p ∈ Tsp K k then φ ⟨p, hp⟩ else 0
    have hstar : ∀ w : Word, w.length ≤ k →
        dot r u (wvec a w) = lam w * Q (X ^ (w.length + 1)) := by
      intro w hw
      have e1 := hgy (fun w' => if w' = w then 1 else 0)
      have eV : V (fun w' => if w' = w then 1 else 0) = fun i => wvec a w (i.1 + 1) := by
        funext i
        simp only [V, LinearMap.coe_mk, AddHom.coe_mk]
        rw [paX_rcomb_single a w hw]
      have eR : R (fun w' => if w' = w then 1 else 0)
          = (lam w : K) • (⟨X ^ (w.length + 1), paX_X_pow_mem (K := K) k _ hw⟩ : Tsp K k) := by
        apply Subtype.ext
        simp only [R, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul]
        rw [paX_rpoly_single w hw, smul_eq_C_mul]
      rw [eV, eR, map_smul, hgz, smul_eq_mul] at e1
      rw [hdot _ (wvec_zero a w), e1]
      simp only [Q, dite_eq_left (paX_X_pow_mem k _ hw)]
    have hmom : ∀ j, j ≤ k → dot r u (fun i => nodes a i ^ (j + 1)) = Q (X ^ (j + 1)) := by
      intro j hj
      have := hstar (wC j) (by simp [hj])
      rw [paX_lam_wC, one_mul, List.length_replicate] at this
      rw [← this]
      congr 1
      funext i
      rw [paX_wvec_wC]
    have hWt : Wt a r (k + 2) u := by
      intro w hw
      have hw' : w.length ≤ k := by omega
      rw [hstar w hw']
      congr 1
      unfold momV
      rw [hmom _ hw']
    have hzPW : z ∈ PW a r (k + 2) := by
      rw [← hPu]
      exact Submodule.subset_span ⟨u, hWt, rfl⟩
    refine ⟨z, hzPW, ?_⟩
    ext ⟨p, hp⟩
    have key : ∀ (q : K[X]) (hq : q ∈ Tsp K k), Ψ z ⟨q, hq⟩ = φ ⟨q, hq⟩ := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨j, hj⟩, rfl⟩ := hx
        rw [hΨ]
        have h1 := hmom j (by omega)
        rw [hdot _ (by simp [nodes, mulA])] at h1
        simp only [eval_pow, eval_X]
        rw [h1]
        simp only [Q, dite_eq_left (paX_X_pow_mem k j (by omega))]
      | zero =>
        have : (⟨0, Submodule.zero_mem _⟩ : Tsp K k) = 0 := rfl
        rw [this, map_zero, map_zero]
      | add x x' hx hx' ihx ihx' =>
        have : (⟨x + x', Submodule.add_mem _ hx hx'⟩ : Tsp K k) = ⟨x, hx⟩ + ⟨x', hx'⟩ := rfl
        rw [this, map_add, map_add, ihx, ihx']
      | smul c x hx ihx =>
        have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : Tsp K k) = c • ⟨x, hx⟩ := rfl
        rw [this, map_smul, map_smul, ihx]
    exact key p hp
  have h1 : Module.finrank K E'.dualAnnihilator ≤ Module.finrank K (PW a r (k + 2)) :=
    (Submodule.finrank_mono hann).trans (Submodule.finrank_map_le _ _)
  omega

/-- lem:rightcut with cor:Wdim: `k + 1 ≤ dim E + (r - k - 1)`. -/
theorem rightcut_dim [CharZero K] {a : Tab K} {r k : ℕ} (hI : Irred a r) (hk : k + 2 ≤ r) :
    k + 1 ≤ Module.finrank K (Esp a r k) + (r - k - 1) := by
  have h1 := rightcut hI hk
  have h2 := Wdim hI hk
  rw [Tsp_finrank] at h1
  omega

/-- A nonzero `h ∈ E` when `dim T_k > r - k - 1`. -/
theorem rightcut_exists [CharZero K] {a : Tab K} {r k : ℕ} (hI : Irred a r) (hk : k + 2 ≤ r) (hr : r ≤ 2 * k + 1) :
    ∃ (v : Vec K) (h : K[X]), IsRight a k v h ∧ h ≠ 0 ∧ ∀ i, i < r → v i = 0 := by
  have hd := rightcut_dim hI hk
  have hne : Esp a r k ≠ ⊥ := by
    intro h0
    rw [h0] at hd
    simp only [finrank_bot] at hd
    omega
  obtain ⟨h, hh, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨v, hR, hv⟩ := (mem_Esp a r k h).1 hh
  refine ⟨v, h, hR, h0, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hR.zero_at
  · exact hv i hi0 hi

/-- lem:rightcut at thm:B (p2c's T-right, `k' = 3`, `r = 7`). -/
public theorem rightcut_B [CharZero K] {a : Tab K} (hI : Irred a 12) :
    ∃ y : Word → K, (∀ i, i ≤ 6 → rcomb a y 3 i = 0) ∧ rpoly y 3 ≠ 0 := by
  obtain ⟨v, h, ⟨y, rfl, rfl⟩, h0, hv⟩ :=
    rightcut_exists (r := 7) (k := 3) (hI.mono (by norm_num)) (by norm_num) (by norm_num)
  exact ⟨y, fun i hi => hv i (by omega), h0⟩

/-- lem:rightcut at thm:A Step 2(a) (p2d's T-rightcut, `k' = 2`, `r = 5`). -/
public theorem rightcut_A [CharZero K] {a : Tab K} (hI : Irred a 11) :
    ∃ (v : Vec K) (h : K[X]), IsRight a 2 v h ∧ h ≠ 0 ∧ ∀ i, i ≤ 4 → v i = 0 := by
  obtain ⟨v, h, hR, h0, hv⟩ :=
    rightcut_exists (r := 5) (k := 2) (hI.mono (by norm_num)) (by norm_num) (by norm_num)
  exact ⟨v, h, hR, h0, fun i hi => hv i (by omega)⟩

end RK

end
