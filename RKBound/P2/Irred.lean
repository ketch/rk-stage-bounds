module

public import RKBound.P2.Reductions

@[expose] public section

/-!
# Phase II, part a: irreducibility (proof.tex def. "irreducible", `lem:irr`)

Blueprint: `p2a_tools_blueprint.md` D5, nodes 37–46 (file `P2/Irred.lean`); interface fixes 1, 2, 6.
* `projP s : Vec K →ₗ (Fin (s-1) → K)` is proof.tex's `P` (drop stage 1, keep stages 2..s);
  `(projP s v) i = v (i+1)`.
* `Irred a s` (dual form, D5): every `x ∈ K^{s-1}` orthogonal to all `P(w c)` is zero.
  `irred_iff_span` (fix 2) gives the span form `Mspan a s = ⊤` used by parts c, d.
* `Vk a s k = span{P(w c) : |w| ≤ k}` (proof.tex `V_k`, p2d's `V r k`); `Vk_finrank` is lem:irr(a)
  in the strong form "strict increase until stabilization" (fix 6), `Vk_eq_top_of_stable` p2d's chain form.
* `hatA`, `hatC`, `hatAT` are `Â`, `Ĉ`, `Â^T` on `K^{s-1}` (stages 2..s).

`Irred.mono` (lem:irr(b)) needs no hypothesis `1 ≤ r` (for `r ≤ 1` the space is `K^0`); `irr_c`
(lem:irr(c)) holds for every `r` (for `r ≤ 1` the conclusion is vacuous), which settles the
`r = s - j = 1` imprecision of lem:rank(b).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- proof.tex `P`: `(projP s v) i = v (i+1)` (stages 2..s). -/
def projP (s : ℕ) : Vec K →ₗ[K] (Fin (s - 1) → K) :=
  LinearMap.pi fun i => LinearMap.proj (i.1 + 1)

/-- Irreducibility, dual form: `x ⟂ P(w c)` for all words `w` implies `x = 0`. -/
def Irred (a : Tab K) (s : ℕ) : Prop :=
  ∀ x : Fin (s - 1) → K, (∀ w : Word, ∑ i : Fin (s - 1), x i * wvec a w (i.1 + 1) = 0) → x = 0

/-- `Â` on stages 2..s: `(Â y)_i = ∑_{j < i} a_{i+1,j+1} y_j` (0-based in `Fin (s-1)`). -/
def hatA (a : Tab K) (s : ℕ) : (Fin (s - 1) → K) →ₗ[K] (Fin (s - 1) → K) :=
  LinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin (s - 1) => j < i),
    a (i.1 + 1) (j.1 + 1) • LinearMap.proj j

/-- `Ĉ` on stages 2..s: `(Ĉ y)_i = c_{i+1} y_i`. -/
def hatC (a : Tab K) (s : ℕ) : (Fin (s - 1) → K) →ₗ[K] (Fin (s - 1) → K) :=
  LinearMap.pi fun i => nodes a (i.1 + 1) • LinearMap.proj i

/-- `Â^T` on stages 2..s: `(Â^T y)_j = ∑_{j < i} a_{i+1,j+1} y_i`. -/
def hatAT (a : Tab K) (s : ℕ) : (Fin (s - 1) → K) →ₗ[K] (Fin (s - 1) → K) :=
  LinearMap.pi fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin (s - 1) => j < i),
    a (i.1 + 1) (j.1 + 1) • LinearMap.proj i

/-- proof.tex `V_k = span{P(w c) : |w| ≤ k}`. -/
def Vk (a : Tab K) (s k : ℕ) : Submodule K (Fin (s - 1) → K) :=
  Submodule.span K {y | ∃ w : Word, w.length ≤ k ∧ y = projP s (wvec a w)}

/-- proof.tex `M(A) = span{P(w c)}` over all words. -/
def Mspan (a : Tab K) (s : ℕ) : Submodule K (Fin (s - 1) → K) :=
  Submodule.span K (Set.range fun w : Word => projP s (wvec a w))

theorem projP_apply (s : ℕ) (v : Vec K) (i : Fin (s - 1)) : projP s v i = v (i.1 + 1) := rfl

/-! ### Helpers (prefix `paI_`) -/

/-- The functional `y ↦ ∑ i, x i * y i` on `Fin n → K`. -/
def paI_dotL {n : ℕ} (x : Fin n → K) : (Fin n → K) →ₗ[K] K where
  toFun y := ∑ i, x i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem paI_dotL_apply {n : ℕ} (x y : Fin n → K) : paI_dotL x y = ∑ i, x i * y i := rfl

theorem paI_hatA_apply (a : Tab K) (s : ℕ) (y : Fin (s - 1) → K) (i : Fin (s - 1)) :
    hatA a s y i = ∑ j ∈ Finset.univ.filter (fun j : Fin (s - 1) => j < i),
      a (i.1 + 1) (j.1 + 1) * y j := by
  simp [hatA, LinearMap.sum_apply]

theorem paI_hatAT_apply (a : Tab K) (s : ℕ) (y : Fin (s - 1) → K) (j : Fin (s - 1)) :
    hatAT a s y j = ∑ i ∈ Finset.univ.filter (fun i : Fin (s - 1) => j < i),
      a (i.1 + 1) (j.1 + 1) * y i := by
  simp [hatAT, LinearMap.sum_apply]

theorem paI_sum_filter_lt {n : ℕ} (i : Fin n) (g : ℕ → K) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), g j.1 = ∑ j ∈ range i.1, g j := by
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.1 then g j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem paI_sum_filter_gt {n : ℕ} (j : Fin n) (g : ℕ → K) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), g i.1
      = ∑ i ∈ (range n).filter (fun i => j.1 < i), g i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Fin.lt_def]
  exact Fin.sum_univ_eq_sum_range (fun i => if j.1 < i then g i else 0) n

/-- Sums over `Fin n` of a function of the value, as sums over `range n`. -/
theorem paI_sum_fin {n : ℕ} (g : ℕ → K) : ∑ i : Fin n, g i.1 = ∑ i ∈ range n, g i :=
  Fin.sum_univ_eq_sum_range g n

/-- `dot s u v` through `P` when `v` vanishes at stage 1. -/
theorem dot_eq_sum_projP {s : ℕ} (u v : Vec K) (hv : v 0 = 0) :
    dot s u v = ∑ i : Fin (s - 1), projP s u i * projP s v i := by
  simp only [projP_apply]
  rw [paI_sum_fin (fun i => u (i + 1) * v (i + 1))]
  unfold dot
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    rw [Finset.sum_range_succ', hv, mul_zero, add_zero]
    simp

theorem projP_mulA (a : Tab K) (s : ℕ) {v : Vec K} (hv : v 0 = 0) :
    projP s (mulA a v) = hatA a s (projP s v) := by
  funext i
  rw [paI_hatA_apply, projP_apply]
  simp only [projP_apply]
  rw [paI_sum_filter_lt i (fun j => a (i.1 + 1) (j + 1) * v (j + 1))]
  simp only [mulA]
  rw [Finset.sum_range_succ', hv, mul_zero, add_zero]

theorem projP_mulC (a : Tab K) (s : ℕ) (v : Vec K) : projP s (mulC a v) = hatC a s (projP s v) := by
  funext i; simp [projP, hatC, mulC]

theorem projP_mulCv (a : Tab K) (s : ℕ) (v : Vec K) :
    projP s (mulCv (nodes a) v) = hatC a s (projP s v) := by
  funext i; simp [projP, hatC, mulCv]

theorem projP_peelB (a : Tab K) (s : ℕ) (x : Vec K) : projP s (peelB a s x) = hatAT a s (projP s x) := by
  funext j
  rw [paI_hatAT_apply, projP_apply]
  simp only [projP_apply]
  rw [paI_sum_filter_gt j (fun i => a (i + 1) (j.1 + 1) * x (i + 1))]
  have hs : range s = range ((s - 1) + 1) := by congr 1; have := j.2; omega
  simp only [peelB]
  rw [Finset.sum_filter, Finset.sum_filter, hs, Finset.sum_range_succ']
  simp only [Nat.not_lt_zero, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j.1 < i
  · simp only [show j.1 + 1 < i + 1 by omega, h, ite_true, mul_comm]
  · simp only [show ¬ (j.1 + 1 < i + 1) by omega, h, ite_false]

/-! ## lem:irr (b), (c), (d) -/

/-- lem:irr (b): leading blocks of irreducible tableaux are irreducible. -/
theorem Irred.mono {a : Tab K} {r s : ℕ} (h : Irred a s) (hrs : r ≤ s) : Irred a r := by
  intro x hx
  let X : ℕ → K := fun i => if hi : i < r - 1 then x ⟨i, hi⟩ else 0
  have hX : ∀ i : Fin (r - 1), x i = X i.1 := fun i => by simp [X, i.2]
  have hx' : (fun i : Fin (s - 1) => X i.1) = 0 := by
    refine h _ fun w => ?_
    rw [paI_sum_fin (fun i => X i * wvec a w (i + 1))]
    have := hx w
    simp only [hX] at this
    rw [paI_sum_fin (fun i => X i * wvec a w (i + 1))] at this
    rw [← this]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hrs 1)) fun i _ hi => ?_
    simp only [Finset.mem_range] at hi
    simp [X, hi]
  funext i
  rw [hX]
  have := congrFun hx' (⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hrs 1)⟩ : Fin (s - 1))
  simpa using this

/-- lem:irr (d): `c_2 ≠ 0`. -/
theorem irr_d {a : Tab K} {s : ℕ} (h : Irred a s) (hs : 2 ≤ s) : nodes a 1 ≠ 0 := by
  intro hc
  have hw : ∀ w : Word, wvec a w 1 = 0 := by
    intro w
    induction w with
    | nil => exact hc
    | cons l w ih =>
      cases l with
      | A => rw [wvec_cons_A]; simp [mulA, wvec_zero]
      | C => rw [wvec_cons_C]; simp [mulC, hc]
  have h0 := h (Pi.single (⟨0, by omega⟩ : Fin (s - 1)) 1) fun w => by
    simp [Pi.single_apply, hw]
  have := congrFun h0 ⟨0, by omega⟩
  simp at this

/-! ## lem:irr (a): the chain `V_0 ⊆ V_1 ⊆ ⋯` -/

theorem Vk_mono (a : Tab K) (s : ℕ) {k k' : ℕ} (hk : k ≤ k') : Vk a s k ≤ Vk a s k' := by
  refine Submodule.span_mono ?_
  rintro y ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hk, rfl⟩

theorem Vk_le_Mspan (a : Tab K) (s k : ℕ) : Vk a s k ≤ Mspan a s := by
  refine Submodule.span_mono ?_
  rintro y ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

/-- The recursion `V_{k+1} = span{Pc} + Â V_k + Ĉ V_k`. -/
theorem Vk_succ (a : Tab K) (s k : ℕ) :
    Vk a s (k + 1) = Submodule.span K {projP s (nodes a)} ⊔ (Vk a s k).map (hatA a s)
      ⊔ (Vk a s k).map (hatC a s) := by
  have hgen : ∀ w : Word, w.length ≤ k → projP s (wvec a w) ∈ Vk a s k :=
    fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
  apply le_antisymm
  · rw [Vk, Submodule.span_le]
    rintro y ⟨w, hw, rfl⟩
    rcases w with _ | ⟨l, w⟩
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    · simp only [List.length_cons] at hw
      cases l with
      | A =>
        refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
        rw [wvec_cons_A, projP_mulA a s (wvec_zero a w)]
        exact Submodule.mem_map_of_mem (hgen w (by omega))
      | C =>
        refine Submodule.mem_sup_right ?_
        rw [wvec_cons_C, projP_mulC]
        exact Submodule.mem_map_of_mem (hgen w (by omega))
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨[], by simp, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, Vk, Submodule.span_le]
      rintro y ⟨w, hw, rfl⟩
      show hatA a s (projP s (wvec a w)) ∈ Vk a s (k + 1)
      rw [← projP_mulA a s (wvec_zero a w), ← wvec_cons_A]
      exact Submodule.subset_span ⟨_, by simp; omega, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, Vk, Submodule.span_le]
      rintro y ⟨w, hw, rfl⟩
      show hatC a s (projP s (wvec a w)) ∈ Vk a s (k + 1)
      rw [← projP_mulC, ← wvec_cons_C]
      exact Submodule.subset_span ⟨_, by simp; omega, rfl⟩

/-- Once the chain stops growing it is constant. -/
theorem Vk_stable (a : Tab K) (s k : ℕ) (h : Vk a s (k + 1) = Vk a s k) :
    ∀ j, k ≤ j → Vk a s j = Vk a s k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [Vk_succ, ih, ← Vk_succ, h]

theorem Vk_eq_Mspan_of_stable (a : Tab K) (s k : ℕ) (h : Vk a s (k + 1) = Vk a s k) :
    Vk a s k = Mspan a s := by
  refine le_antisymm (Vk_le_Mspan a s k) ?_
  rw [Mspan, Submodule.span_le]
  rintro y ⟨w, rfl⟩
  rw [SetLike.mem_coe, ← Vk_stable a s k h (max k w.length) (le_max_left _ _)]
  exact Submodule.subset_span ⟨w, le_max_right _ _, rfl⟩

/-- lem:irr (a), strong form (node 41, fix 6): `dim V_k ≥ min(dim V_{k₀} + (k - k₀), dim M)`. -/
theorem Vk_finrank (a : Tab K) (s : ℕ) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    min (Module.finrank K (Vk a s k₀) + (k - k₀)) (Module.finrank K (Mspan a s))
      ≤ Module.finrank K (Vk a s k) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    by_cases hst : Vk a s (k + 1) = Vk a s k
    · rw [hst, Vk_eq_Mspan_of_stable a s k hst]
      exact min_le_right _ _
    · have hlt : Vk a s k < Vk a s (k + 1) :=
        lt_of_le_of_ne (Vk_mono a s (Nat.le_succ k)) (Ne.symm hst)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

/-- lem:irr (a): `V_{s-2} = M(A)`. -/
theorem Vk_eq_Mspan (a : Tab K) {s : ℕ} (hs : 2 ≤ s) : Vk a s (s - 2) = Mspan a s := by
  by_contra hne
  have hlt : Vk a s (s - 2) < Mspan a s := lt_of_le_of_ne (Vk_le_Mspan a s _) hne
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Vk_finrank a s (Nat.zero_le (s - 2))
  have h3 : Module.finrank K (Mspan a s) ≤ s - 1 := by
    have := Submodule.finrank_le (Mspan a s)
    simpa using this
  have h0 : Module.finrank K (Vk a s 0) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  -- `V_0 = ⊥` makes the chain stable at `0`, so `V_0 = M ≤ V_{s-2}`.
  have hst : Vk a s (0 + 1) = Vk a s 0 := by
    have hc : projP s (nodes a) ∈ Vk a s 0 := Submodule.subset_span ⟨[], le_refl _, rfl⟩
    rw [h0, Submodule.mem_bot] at hc
    rw [Vk_succ, h0, hc]
    simp
  have := Vk_eq_Mspan_of_stable a s 0 hst
  exact hne (le_antisymm (Vk_le_Mspan a s _) (this ▸ Vk_mono a s (Nat.zero_le _)))

/-- lem:irr (c): if `u ⟂ w c` for all `|w| ≤ r - 2` on an irreducible `r`-stage block, then `Pu = 0`. -/
theorem irr_c {a : Tab K} {r : ℕ} (h : Irred a r) {u : Vec K}
    (hu : ∀ w : Word, w.length + 2 ≤ r → dot r u (wvec a w) = 0) : ∀ i, 1 ≤ i → i < r → u i = 0 := by
  intro i hi1 hir
  have hr : 2 ≤ r := by omega
  have hV : Vk a r (r - 2) ≤ LinearMap.ker (paI_dotL (projP r u)) := by
    rw [Vk, Submodule.span_le]
    rintro y ⟨w, hw, rfl⟩
    show paI_dotL (projP r u) (projP r (wvec a w)) = 0
    rw [paI_dotL_apply, ← dot_eq_sum_projP u _ (wvec_zero a w)]
    exact hu w (by omega)
  rw [Vk_eq_Mspan a hr] at hV
  have hx0 : projP r u = 0 := h _ fun w => by
    have := hV (Submodule.subset_span ⟨w, rfl⟩)
    simpa [paI_dotL_apply, projP_apply] using this
  have := congrFun hx0 ⟨i - 1, by omega⟩
  rw [projP_apply] at this
  have hi : i - 1 + 1 = i := by omega
  simpa [hi] using this

/-- The span form of irreducibility (interface fix 2). -/
theorem irred_iff_span (a : Tab K) (s : ℕ) : Irred a s ↔ Mspan a s = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let x : Fin (s - 1) → K := fun i => f (fun j => if i = j then 1 else 0)
    have hfx : ∀ y, f y = paI_dotL x y := fun y => by
      rw [LinearMap.pi_apply_eq_sum_univ f y, paI_dotL_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [x, smul_eq_mul, mul_comm]
    have hx : x = 0 := h x fun w => by
      have := hf (Submodule.subset_span ⟨w, rfl⟩)
      simp only [LinearMap.mem_ker] at this
      rw [hfx, paI_dotL_apply] at this
      simpa [projP_apply] using this
    apply hf0
    refine LinearMap.ext fun y => ?_
    rw [hfx, hx]
    simp [paI_dotL_apply]
  · intro h x hx
    have hker : Mspan a s ≤ LinearMap.ker (paI_dotL x) := by
      rw [Mspan, Submodule.span_le]
      rintro y ⟨w, rfl⟩
      show paI_dotL x (projP s (wvec a w)) = 0
      simpa [paI_dotL_apply, projP_apply] using hx w
    rw [h] at hker
    funext i
    have := hker (Submodule.mem_top (x := Pi.single i 1))
    rw [LinearMap.mem_ker, paI_dotL_apply] at this
    simpa [Pi.single_apply] using this

/-- p2d's chain form of lem:irr (a): for irreducible `A`, a stable `V_k` is everything. -/
theorem Vk_eq_top_of_stable {a : Tab K} {s : ℕ} (h : Irred a s) {k : ℕ}
    (hk : Vk a s (k + 1) = Vk a s k) : Vk a s k = ⊤ := by
  rw [Vk_eq_Mspan_of_stable a s k hk]; exact (irred_iff_span a s).1 h

theorem Vk_eq_top {a : Tab K} {s : ℕ} (h : Irred a s) (hs : 2 ≤ s) : Vk a s (s - 2) = ⊤ := by
  rw [Vk_eq_Mspan a hs]; exact (irred_iff_span a s).1 h

end RK

end
