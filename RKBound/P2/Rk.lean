module

public import RKBound.P2.Hankel

@[expose] public section

/-!
# Phase II, part a: `lem:Rk` (the weights of left combinations of length ≤ k)

Blueprint: `p2a_tools_blueprint.md` nodes 15–19. `Rspace K n k` is proof.tex's `R_k`, the span of the
weights `w^* ω_n`, `|w| ≤ k`. lem:Rk: `R_k = span{ω_{n+j} : j ≤ k} = (1-t)^n P_k`, of dimension `k+1`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- proof.tex `R_k`: the span of `w^* ω_n` over the words with `|w| ≤ k`. -/
def Rspace (K : Type*) [Field K] (n k : ℕ) : Submodule K (ℕ → K) :=
  Submodule.span K {m | ∃ w : Word, w.length ≤ k ∧ m = adjW w (catMom n)}

theorem adjW_mem_Rspace (n k : ℕ) (w : Word) (hw : w.length ≤ k) :
    adjW w (catMom n : ℕ → K) ∈ Rspace K n k :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-! ## Helpers (prefix `paR_`) -/

/-- `J^*` maps `span{ω_{n+j} : j ≤ d}` into `span{ω_{n+j} : j ≤ d+1}`. -/
theorem paR_adjA_mem [CharZero K] (n d : ℕ) {m : ℕ → K}
    (hm : m ∈ Submodule.span K {m | ∃ j, j ≤ d ∧ m = catMom (n + j)}) :
    adjA m ∈ Submodule.span K {m | ∃ j, j ≤ d + 1 ∧ m = catMom (n + j)} := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine Submodule.subset_span ⟨j + 1, by omega, ?_⟩
    rw [adjA_catMom, add_assoc]
  | zero => convert Submodule.zero_mem _; funext k; simp [adjA]
  | add x y _ _ hx hy =>
    convert Submodule.add_mem _ hx hy using 1; funext k; simp [adjA, add_div]
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1; funext k; simp [adjA, mul_div_assoc]

theorem paR_adjC_mem [CharZero K] (n d : ℕ) {m : ℕ → K}
    (hm : m ∈ Submodule.span K {m | ∃ j, j ≤ d ∧ m = catMom (n + j)}) :
    adjC m ∈ Submodule.span K {m | ∃ j, j ≤ d + 1 ∧ m = catMom (n + j)} := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [adjC_catMom]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, by omega, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 1, by omega, by rw [add_assoc]⟩))
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

theorem paR_adjW_mem [CharZero K] (n : ℕ) (w : Word) : ∀ (d : ℕ) {m : ℕ → K},
    m ∈ Submodule.span K {m | ∃ j, j ≤ d ∧ m = catMom (n + j)} →
    adjW w m ∈ Submodule.span K {m | ∃ j, j ≤ d + w.length ∧ m = catMom (n + j)} := by
  induction w with
  | nil => intro d m hm; simpa [adjW] using hm
  | cons l w ih =>
    intro d m hm
    cases l with
    | A =>
      have := ih (d + 1) (paR_adjA_mem n d hm)
      simpa [adjW, List.length_cons, add_comm, add_left_comm, add_assoc] using this
    | C =>
      have := ih (d + 1) (paR_adjC_mem n d hm)
      simpa [adjW, List.length_cons, add_comm, add_left_comm, add_assoc] using this

theorem paR_adjW_replicate [CharZero K] (j : ℕ) : ∀ n : ℕ,
    adjW (List.replicate j Letter.A) (catMom n : ℕ → K) = catMom (n + j) := by
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    rw [List.replicate_succ]
    show adjW (List.replicate j Letter.A) (adjA (catMom n)) = _
    rw [adjA_catMom, ih, add_assoc, add_comm 1 j]

theorem paR_momR_one (ν : ℕ) : momR ν (1 : K[X]) = catMom ν := by
  funext k; rw [momR_def, one_mul, Lmom_X_pow]

theorem paR_momR_C (ν : ℕ) (e : K) : momR ν (C e) = e • (catMom ν : ℕ → K) := by
  rw [← paR_momR_one, ← momR_smul, smul_eq_C_mul, mul_one]

/-- Every `ω_{ν+j}` is a weight `q ω_ν` with `deg q ≤ deg q₀ + j` (moving `(1-t)` factors down). -/
theorem paR_up [CharZero K] (ν j : ℕ) : ∀ q : K[X],
    ∃ q' : K[X], q'.natDegree ≤ q.natDegree + j ∧ momR (ν + j) q = momR ν q' := by
  induction j with
  | zero => intro q; exact ⟨q, by simp, rfl⟩
  | succ j ih =>
    intro q
    have hne : ((ν + j : ℕ) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    have e := momR_one_sub (K := K) (ν + j) q
    have e2 : momR (ν + (j + 1)) q = momR (ν + j) (C (((ν + j : ℕ) : K) + 1)⁻¹ * ((1 - X) * q)) := by
      rw [← smul_eq_C_mul, momR_smul, e, smul_smul, inv_mul_cancel₀ hne, one_smul, add_assoc]
    obtain ⟨q', hq', hq'e⟩ := ih (C (((ν + j : ℕ) : K) + 1)⁻¹ * ((1 - X) * q))
    refine ⟨q', le_trans hq' ?_, e2.trans hq'e⟩
    have h1 : (1 - X : K[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have := (natDegree_C_mul_le (((ν + j : ℕ) : K) + 1)⁻¹ ((1 - X) * q)).trans
      ((natDegree_mul_le (p := 1 - X) (q := q)).trans (Nat.add_le_add_right h1 _))
    omega

/-- Every weight `q ω_ν` with `deg q ≤ k` lies in `span{ω_{ν+j} : j ≤ k}` (Taylor expansion at 1). -/
theorem paR_momR_mem [CharZero K] (k : ℕ) : ∀ (ν : ℕ) (q : K[X]), q.natDegree ≤ k →
    momR ν q ∈ Submodule.span K {m | ∃ j, j ≤ k ∧ m = catMom (ν + j)} := by
  induction k with
  | zero =>
    intro ν q hq
    rw [eq_C_of_natDegree_le_zero hq, paR_momR_C]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, le_rfl, rfl⟩)
  | succ k ih =>
    intro ν q hq
    set e := q.eval 1
    set r := (q - C e) /ₘ (X - C 1)
    have hroot : (X - C 1) * r = q - C e :=
      (mul_divByMonic_eq_iff_isRoot).2 (by simp [e])
    have hr : r.natDegree ≤ k := by
      rw [natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_sub_C, natDegree_X_sub_C]
      omega
    have hq' : q = C e + (1 - X) * (-r) := by
      rw [show (1 - X) * (-r) = (X - C 1) * r by simp only [map_one]; ring, hroot]; ring
    rw [hq', momR_add, paR_momR_C, momR_one_sub]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by omega, rfl⟩))
      (Submodule.smul_mem _ _ ?_)
    have hmem := ih (ν + 1) (-r) (by rw [natDegree_neg]; exact hr)
    refine Submodule.span_mono ?_ hmem
    rintro m ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by rw [add_assoc, add_comm 1 j]⟩

/-- The linear map `q ↦ q ω_n` (moments). -/
def paR_momL (n : ℕ) : K[X] →ₗ[K] (ℕ → K) where
  toFun := momR n
  map_add' := momR_add n
  map_smul' := momR_smul n

theorem paR_momL_injective [CharZero K] (n : ℕ) : Function.Injective (paR_momL (K := K) n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  refine hankel_a n 0 (q.natDegree + 1) (Nat.lt_succ_self _) fun i _ => ?_
  have : momR n q = 0 := hq
  rw [this]; rfl

/-- lem:Rk, first form: `R_k = span{ω_{n+j} : j ≤ k}` (nodes 16, 17). -/
theorem Rspace_eq [CharZero K] (n k : ℕ) :
    Rspace K n k = Submodule.span K {m | ∃ j, j ≤ k ∧ m = catMom (n + j)} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro m ⟨w, hw, rfl⟩
    have := paR_adjW_mem (K := K) n w 0 (Submodule.subset_span ⟨0, le_rfl, rfl⟩)
    refine Submodule.span_mono ?_ this
    rintro m ⟨j, hj, rfl⟩
    exact ⟨j, by omega, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro m ⟨j, hj, rfl⟩
    rw [← paR_adjW_replicate]
    exact adjW_mem_Rspace n k _ (by simpa using hj)

/-- lem:Rk, polynomial form: the elements of `R_k` are the weights `q ω_n` with `deg q ≤ k`
(node 18). -/
theorem mem_Rspace_iff [CharZero K] (n k : ℕ) (m : ℕ → K) :
    m ∈ Rspace K n k ↔ ∃ q : K[X], q.natDegree ≤ k ∧ m = momR n q := by
  rw [Rspace_eq]
  constructor
  · intro hm
    have hle : Submodule.span K {m | ∃ j, j ≤ k ∧ m = catMom (n + j)} ≤
        Submodule.map (paR_momL (K := K) n) (degreeLE K k) := by
      refine Submodule.span_le.2 ?_
      rintro m ⟨j, hj, rfl⟩
      obtain ⟨q', hq', e⟩ := paR_up (K := K) n j 1
      refine ⟨q', mem_degreeLE.2 (natDegree_le_iff_degree_le.1 ?_), ?_⟩
      · rw [natDegree_one] at hq'; omega
      · show momR n q' = catMom (n + j)
        rw [← e, paR_momR_one]
    obtain ⟨q, hq, e⟩ := Submodule.mem_map.1 (hle hm)
    exact ⟨q, natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hq), e.symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact paR_momR_mem k n q hq

/-- lem:Rk: `dim R_k = k + 1` (node 19; uses `hankel_a`). -/
theorem Rspace_finrank [CharZero K] (n k : ℕ) : Module.finrank K (Rspace K n k) = k + 1 := by
  have e : Rspace K n k = Submodule.map (paR_momL (K := K) n) (degreeLE K k) := by
    ext m
    rw [mem_Rspace_iff, Submodule.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, mem_degreeLE.2 (natDegree_le_iff_degree_le.1 hq), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hq), rfl⟩
  rw [e, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (paR_momL_injective n) _),
    ← degreeLT_succ_eq_degreeLE, LinearEquiv.finrank_eq (degreeLTEquiv K (k + 1)),
    Module.finrank_fin_fun]

end RK

end
