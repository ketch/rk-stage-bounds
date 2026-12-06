module

public import RKBound.P2.Moments

@[expose] public section

/-!
# Phase II, part a: right combinations (proof.tex §5.3, "Right combinations")

Blueprint: `p2a_tools_blueprint.md` D4, D7, node 51; names fixed by interface fix 1 (the p2c/p2d forms):
* `wordsLe k`: the words of length `≤ k` (proof.tex `Λ_k`);
* `rcomb a y k = ∑_{|w| ≤ k} y_w · w c` (`v_y`), with `y : Word → K` (entries outside `wordsLe k` unused);
* `rpoly y k = ∑_{|w| ≤ k} y_w lam_w t^{|w|+1}` (`h_y = ∑ y_w · w·t`, see `rpoly_eq_sum_wpoly`);
* `IsRight a k v h`: `v` is a right combination of length `≤ k` with polynomial `h` (p2d's form;
  = p2a's `HasRight`).

Vectors are global (`Vec K = ℕ → K`): `rcomb a y k i` may be nonzero for `i ≥ s`; supports are always
stated with an upper bound or read through `dot s` (interface fix 3).
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- The words of length `≤ k` (proof.tex `Λ_k`). -/
def wordsLe : ℕ → Finset Word
  | 0 => {[]}
  | k + 1 => insert [] ((wordsLe k).image (List.cons Letter.A) ∪ (wordsLe k).image (List.cons Letter.C))

theorem mem_wordsLe {k : ℕ} {w : Word} : w ∈ wordsLe k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => cases w <;> simp [wordsLe]
  | succ k ih =>
    cases w with
    | nil => simp [wordsLe]
    | cons Z w => cases Z <;> simp [wordsLe, ih]

/-- `v_y = ∑_{|w| ≤ k} y_w · w c`. -/
def rcomb (a : Tab K) (y : Word → K) (k : ℕ) : Vec K := ∑ w ∈ wordsLe k, y w • wvec a w

/-- `h_y = ∑_{|w| ≤ k} y_w lam_w t^{|w|+1}` (an element of `T_k = span{t, …, t^{k+1}}`). -/
def rpoly (y : Word → K) (k : ℕ) : K[X] := ∑ w ∈ wordsLe k, C (y w * lam w) * X ^ (w.length + 1)

/-- `v` is a right combination of length `≤ k` with polynomial `h` (proof.tex: "`v` has right
length `≤ k` and polynomial `h`"). -/
def IsRight (a : Tab K) (k : ℕ) (v : Vec K) (h : K[X]) : Prop :=
  ∃ y : Word → K, v = rcomb a y k ∧ h = rpoly y k

theorem rcomb_apply (a : Tab K) (y : Word → K) (k i : ℕ) :
    rcomb a y k i = ∑ w ∈ wordsLe k, y w * wvec a w i := by
  simp [rcomb, Finset.sum_apply]

/-- The two forms of `h_y` (`wpoly_X`). -/
theorem rpoly_eq_sum_wpoly (y : Word → K) (k : ℕ) :
    rpoly y k = ∑ w ∈ wordsLe k, y w • wpoly w (X : K[X]) := by
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wpoly_X, smul_monomial, ← C_mul_X_pow_eq_monomial, smul_eq_mul]

/-! ## Reindexing helpers (prefix `paL_`) -/

theorem paL_wordsLe_mono {k k' : ℕ} (hk : k ≤ k') : wordsLe k ⊆ wordsLe k' := fun w hw => by
  rw [mem_wordsLe] at hw ⊢; omega

/-- A sum over `wordsLe k'` of terms vanishing on words longer than `k` is a sum over `wordsLe k`. -/
theorem paL_sum_mono {M : Type*} [AddCommMonoid M] {k k' : ℕ} (hk : k ≤ k') (F : Word → M)
    (hF : ∀ w, k < w.length → F w = 0) :
    ∑ w ∈ wordsLe k', F w = ∑ w ∈ wordsLe k, F w := by
  symm
  apply Finset.sum_subset (paL_wordsLe_mono hk)
  intro w _ hw
  rw [mem_wordsLe] at hw
  exact hF w (by omega)

/-- Reindexing a sum over `wordsLe (k+1)` along an injective map raising the length by one. -/
theorem paL_sum_reindex {M : Type*} [AddCommMonoid M] (k : ℕ) (g : Word → Word)
    (hg : Function.Injective g) (hlen : ∀ v, (g v).length = v.length + 1) (F : Word → M)
    (hF : ∀ w ∈ wordsLe (k + 1), (∀ v ∈ wordsLe k, g v ≠ w) → F w = 0) :
    ∑ w ∈ wordsLe (k + 1), F w = ∑ v ∈ wordsLe k, F (g v) := by
  rw [← Finset.sum_image (fun x _ y _ hxy => hg hxy)]
  symm
  apply Finset.sum_subset
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [mem_wordsLe] at hv ⊢; rw [hlen]; omega
  · intro w hw hni
    exact hF w hw fun v hv hvw => hni (Finset.mem_image.2 ⟨v, hv, hvw⟩)

/-- Coefficients shifted along `w ↦ Z :: w`. -/
theorem paL_sum_cons {M : Type*} [AddCommGroup M] [Module K M] (k : ℕ) (Z : Letter) (y : Word → K)
    (F : Word → M) :
    ∑ w ∈ wordsLe (k + 1), (if w.head? = some Z then y w.tail else 0) • F w =
      ∑ v ∈ wordsLe k, y v • F (Z :: v) := by
  rw [paL_sum_reindex k (List.cons Z) (List.cons_injective) (fun v => by simp)]
  · exact Finset.sum_congr rfl fun v _ => by simp
  · intro w hw hni
    split_ifs with h
    · exfalso
      cases w with
      | nil => simp at h
      | cons Z' w' =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        rw [mem_wordsLe, List.length_cons] at hw
        exact hni w' (mem_wordsLe.2 (by omega)) rfl
    · exact zero_smul K _

/-- Coefficients shifted along `w ↦ w ++ [Z]`. -/
theorem paL_sum_snoc {M : Type*} [AddCommGroup M] [Module K M] (k : ℕ) (Z : Letter) (x : Word → K)
    (F : Word → M) :
    ∑ w ∈ wordsLe (k + 1), (if w.getLast? = some Z then x w.dropLast else 0) • F w =
      ∑ v ∈ wordsLe k, x v • F (v ++ [Z]) := by
  rw [paL_sum_reindex k (fun v => v ++ [Z]) (List.append_left_injective [Z]) (fun v => by simp)]
  · exact Finset.sum_congr rfl fun v _ => by simp
  · intro w hw hni
    split_ifs with h
    · exfalso
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
      have e : ys ++ [Z] = ys ++ [Z] := rfl
      rw [mem_wordsLe] at hw
      refine hni ys (mem_wordsLe.2 ?_) e
      simp at hw; omega
    · exact zero_smul K _

theorem paL_mulA_sum (a : Tab K) (S : Finset Word) (y : Word → K) (V : Word → Vec K) :
    RK.mulA a (∑ w ∈ S, y w • V w) = ∑ w ∈ S, y w • RK.mulA a (V w) := by
  funext i
  simp only [RK.mulA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => by ring

theorem paL_mulC_sum (a : Tab K) (S : Finset Word) (y : Word → K) (V : Word → Vec K) :
    RK.mulC a (∑ w ∈ S, y w • V w) = ∑ w ∈ S, y w • RK.mulC a (V w) := by
  funext i
  simp only [RK.mulC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- Right vectors vanish at stage 1 (p2c's B2a, p2d's A0i). -/
theorem rcomb_zero_at (a : Tab K) (y : Word → K) (k : ℕ) : rcomb a y k 0 = 0 := by
  rw [rcomb_apply]; simp

theorem IsRight.zero_at {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) : v 0 = 0 := by
  obtain ⟨y, rfl, -⟩ := hR; exact rcomb_zero_at a y k

/-- `h_y ∈ T_k`: no constant term (p2c's B2d). -/
theorem rpoly_coeff_zero (y : Word → K) (k : ℕ) : (rpoly y k).coeff 0 = 0 := by
  simp only [rpoly, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun w _ => by simp

/-- `h_y ∈ T_k`: degree `≤ k+1` (p2c's B2d). -/
theorem rpoly_natDegree_le (y : Word → K) (k : ℕ) : (rpoly y k).natDegree ≤ k + 1 := by
  unfold rpoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun w hw => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_wordsLe.1 hw
  omega

theorem IsRight.coeff_zero {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) :
    h.coeff 0 = 0 := by
  obtain ⟨y, -, rfl⟩ := hR; exact rpoly_coeff_zero y k

theorem IsRight.natDegree_le {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) :
    h.natDegree ≤ k + 1 := by
  obtain ⟨y, -, rfl⟩ := hR; exact rpoly_natDegree_le y k

/-! ## Closure (p2d's A0j) -/

theorem isRight_zero (a : Tab K) (k : ℕ) : IsRight a k 0 0 :=
  ⟨0, by simp [rcomb], by simp [rpoly]⟩

theorem IsRight.add {a : Tab K} {k : ℕ} {v v' : Vec K} {h h' : K[X]} (hR : IsRight a k v h)
    (hR' : IsRight a k v' h') : IsRight a k (v + v') (h + h') := by
  obtain ⟨y, rfl, rfl⟩ := hR
  obtain ⟨y', rfl, rfl⟩ := hR'
  exact ⟨y + y', by simp [rcomb, add_smul, Finset.sum_add_distrib],
    by simp [rpoly, add_mul, Finset.sum_add_distrib]⟩

theorem IsRight.smul {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) (c : K) :
    IsRight a k (c • v) (c • h) := by
  obtain ⟨y, rfl, rfl⟩ := hR
  refine ⟨c • y, ?_, ?_⟩
  · simp [rcomb, Finset.smul_sum, smul_smul]
  · simp only [rpoly, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, C_mul, mul_assoc]

theorem IsRight.sub {a : Tab K} {k : ℕ} {v v' : Vec K} {h h' : K[X]} (hR : IsRight a k v h)
    (hR' : IsRight a k v' h') : IsRight a k (v - v') (h - h') := by
  have := hR.add (hR'.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem IsRight.mono {a : Tab K} {k k' : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h)
    (hk : k ≤ k') : IsRight a k' v h := by
  obtain ⟨y, rfl, rfl⟩ := hR
  refine ⟨fun w => if w.length ≤ k then y w else 0, ?_, ?_⟩
  · unfold rcomb
    symm
    refine (paL_sum_mono hk _ fun w hw => by simp [show ¬ w.length ≤ k by omega]).trans ?_
    exact Finset.sum_congr rfl fun w hw => by simp [mem_wordsLe.1 hw]
  · unfold rpoly
    symm
    refine (paL_sum_mono hk _ fun w hw => by simp [show ¬ w.length ≤ k by omega]).trans ?_
    exact Finset.sum_congr rfl fun w hw => by simp [mem_wordsLe.1 hw]

/-- `A v` has right length `≤ k+1` and polynomial `J h`. -/
theorem IsRight.mulA {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) :
    IsRight a (k + 1) (RK.mulA a v) (polyJ h) := by
  obtain ⟨y, rfl, rfl⟩ := hR
  refine ⟨fun w => if w.head? = some Letter.A then y w.tail else 0, ?_, ?_⟩
  · unfold rcomb
    rw [paL_sum_cons, paL_mulA_sum]
    simp only [wvec_cons_A]
  · rw [rpoly_eq_sum_wpoly, rpoly_eq_sum_wpoly, paL_sum_cons, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul]; rfl

/-- `C v` has right length `≤ k+1` and polynomial `t h`. -/
theorem IsRight.mulC {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) :
    IsRight a (k + 1) (RK.mulC a v) (X * h) := by
  obtain ⟨y, rfl, rfl⟩ := hR
  refine ⟨fun w => if w.head? = some Letter.C then y w.tail else 0, ?_, ?_⟩
  · unfold rcomb
    rw [paL_sum_cons, paL_mulC_sum]
    simp only [wvec_cons_C]
  · rw [rpoly_eq_sum_wpoly, rpoly_eq_sum_wpoly, paL_sum_cons, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [mul_smul_comm]; rfl

/-- `(C - y) v` has right length `≤ k+1` and polynomial `(t - y) h`. -/
theorem IsRight.shift {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) (y : K) :
    IsRight a (k + 1) (fun i => (nodes a i - y) * v i) ((X - C y) * h) := by
  have e1 : (fun i => (nodes a i - y) * v i) = RK.mulC a v - y • v := by
    funext i; simp only [RK.mulC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : (X - C y) * h = X * h - y • h := by rw [sub_mul, smul_eq_C_mul]
  rw [e1, e2]
  exact hR.mulC.sub ((hR.mono (Nat.le_succ k)).smul y)

/-- `A^j v` has right length `≤ k+j` and polynomial `J^j h`. -/
theorem IsRight.mulA_iter {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) (j : ℕ) :
    IsRight a (k + j) ((RK.mulA a)^[j] v) (polyJ^[j] h) := by
  induction j with
  | zero => simpa using hR
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.mulA

/-- A single word: `w c` has right length `|w|` and polynomial `w·t`. -/
theorem isRight_word (a : Tab K) (w : Word) : IsRight a w.length (wvec a w) (wpoly w X) := by
  refine ⟨fun w' => if w' = w then 1 else 0, ?_, ?_⟩
  · simp [rcomb, ite_smul, mem_wordsLe]
  · rw [rpoly_eq_sum_wpoly]
    simp [ite_smul, mem_wordsLe]

end RK

end
