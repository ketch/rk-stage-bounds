module

public import RKBound.P2.Blocks.Tail4

/-!
# Phase II, part b: `lem:T5` (proof.tex §5.6, `eq:rec5`)

Blueprint: `notes/p2b_blocks_tails_blueprint.md` §4.4 (T5a–T5c), with interface fixes
* 19 (E5): T5(c) is dropped; T5(b′) is `H4 = 0 → H3 = 0` with no condition on `a_{s,s-1}`.
  It is T4(d′) (`tail4_d`) applied to `A v`: `A v` vanishes below `e+1`, so it is supported on
  the last four stages; its tail data have `J - 1 ≥ 3` pairings and moments `H' j = H (j+1)`
  (`t5_tailData_mulA`). Hence `H4 = 0 ⇒ H'3 = 0 ⇒ H'2 = 0 ⇒ H3 = 0`;
* 13: the wrapper `T5_poly` in the callers' form (`Cat`, `IsRight`, `H j = Lmom (n+j) h`).

0-based: the tail is `e, …, e+4`, `s = e+5`. Helper lemmas added by proof agents must carry the
prefix `t5_`.
-/

open Finset BigOperators Polynomial

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ### Helpers (prefix `t5_`) -/

/-- Linearity of `A^t`. -/
theorem t5_iter_lin (a : Tab K) (α β : K) (x y : Vec K) (t : ℕ) :
    (mulA a)^[t] (fun i => α * x i + β * y i) =
      fun i => α * (mulA a)^[t] x i + β * (mulA a)^[t] y i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext i
    simp only [mulA, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Linearity of `dot`. -/
theorem t5_dot_lin (s : ℕ) (u : Vec K) (α β : K) (x y : Vec K) :
    dot s u (fun i => α * x i + β * y i) = α * dot s u x + β * dot s u y := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The word `A^r C A^i` acting on `v`. -/
theorem t5_act_ACA (a : Tab K) (r i : ℕ) (v : Vec K) :
    act a (wA r ++ Letter.C :: wA i) v = (mulA a)^[r] (mulC a ((mulA a)^[i] v)) := by
  rw [act_eq_actG, actG_append, actG_cons_C, actG_wA, actG_wA]; rfl

/-- `eq:rec4`/`eq:rec5` from an expansion `C A^i v = α A^i v + θ A^{i+1} v` on the tail. -/
theorem t5_rec {a : Tab K} {b d v : Vec K} {n s J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n s J H) {i j : ℕ} {α θ : K}
    (hexp : ∀ k < s, mulC a ((mulA a)^[i] v) k =
      α * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k)
    (hij : i + j + 1 ≤ J) :
    (1 - α) * H (i + j) = (θ + (n : K) + (j : K) + 1) * H (i + j + 1) := by
  have h1 := hT.hC i j hij
  have h2 := tail_dot_congr b (tail_iter_congr a (x := mulC a ((mulA a)^[i] v))
    (y := fun k => α * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k) hexp j)
  rw [h2, t5_iter_lin, t5_dot_lin, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    hT.hb (j + i) (by omega), hT.hb (j + (i + 1)) (by omega), Nat.add_comm j i,
    show j + (i + 1) = i + j + 1 by omega] at h1
  linear_combination -h1

/-- TS3 + TS4: on a tail of length `m` with nonzero leads, `C A^i v = c_{e+i} A^i v + θ A^{i+1} v`
on the stages `< e+m` (the coefficients of `A^l v`, `l ≥ i+2`, are killed by `hd`). -/
theorem t5_expC {a : Tab K} {b d v : Vec K} {n e m J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n (e + m) J H) (hJ : m ≤ J + 1) (hv : ∀ i < e, v i = 0)
    (hlead : ∀ l < m, (mulA a)^[l] v (e + l) ≠ 0)
    (hδ : dot (e + m) d ((mulA a)^[m - 1] v) ≠ 0) {i : ℕ} (hi : i + 1 < m) :
    ∃ θ : K, ∀ k < e + m, mulC a ((mulA a)^[i] v) k =
      nodes a (e + i) * (mulA a)^[i] v k + θ * (mulA a)^[i + 1] v k := by
  have hx : ∀ k < e + i, mulC a ((mulA a)^[i] v) k = 0 := fun k hk => by
    show nodes a k * _ = 0
    rw [mulA_iter_vanish a hv i k hk, mul_zero]
  obtain ⟨κ, hκ, hκi⟩ := tail_tri_expand a hv hlead (by omega : i < m) hx
  have hz : ∀ l ∈ Finset.Ico (i + 1 + 1) m, κ l = 0 := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have h1 := tail_dexp hT hJ hv hκ (r := m - 1 - l) (by omega)
    have h0 : dot (e + m) d ((mulA a)^[m - 1 - l] (mulC a ((mulA a)^[i] v))) = 0 := by
      rw [← t5_act_ACA]
      exact hT.hd _ (by simp; omega)
    rw [h0, show m - 1 - (m - 1 - l) = l by omega] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hδ
  refine ⟨κ (i + 1), fun k hk => ?_⟩
  rw [hκ k hk, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < m),
    Finset.sum_eq_zero (fun l hl => by rw [hz l hl, zero_mul]), add_zero, hκi]
  have hl0 := hlead i (by omega)
  have : mulC a ((mulA a)^[i] v) (e + i) = nodes a (e + i) * (mulA a)^[i] v (e + i) := rfl
  rw [this, mul_div_cancel_right₀ _ hl0]

/-- `A v` vanishes below `e + 1` when `v` vanishes below `e`. -/
theorem t5_mulA_vanish (a : Tab K) {v : Vec K} {e : ℕ} (hv : ∀ i < e, v i = 0) :
    ∀ i < e + 1, mulA a v i = 0 :=
  mulA_iter_vanish a hv 1

/-- A word acting on `A v` is the word followed by `A` acting on `v`. -/
theorem t5_act_mulA (a : Tab K) (w : Word) (v : Vec K) :
    act a w (mulA a v) = act a (w ++ [Letter.A]) v := by
  rw [act_eq_actG, act_eq_actG, actG_append, actG_cons_A, actG_nil]

/-- Tail data for `v` with `J` pairings give tail data for `A v` with `J - 1` pairings and the
shifted moments `H' j = H (j + 1)` (`1 ≤ J` because `J - 1` is truncated subtraction). -/
theorem t5_tailData_mulA {a : Tab K} {b d v : Vec K} {n s J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n s J H) (hJ : 1 ≤ J) :
    TailData a b d (mulA a v) n s (J - 1) (fun j => H (j + 1)) := by
  refine ⟨fun j hj => ?_, fun i j hij => ?_, fun w hw => ?_⟩
  · rw [← Function.iterate_succ_apply]
    exact hT.hb (j + 1) (by omega)
  · rw [← Function.iterate_succ_apply (mulA a) i v]
    have h := hT.hC (i + 1) j (by omega)
    rw [show i + 1 + j = i + j + 1 by omega] at h
    exact h
  · rw [t5_act_mulA]
    exact hT.hd _ (by simp; omega)

section TailLevel

variable [CharZero K] {a : Tab K} {b d v : Vec K} {n e J : ℕ} {H : ℕ → K}

/-- **T5(a)**: `H4 ≠ 0` ⇒ `H1 = H2 = H3 = 0`. -/
theorem tail5_a (hT : TailData a b d v n (e + 5) J H) (hJ : 4 ≤ J) (hv : ∀ i < e, v i = 0)
    (hds : d (e + 4) ≠ 0) (_hbs : b (e + 4) ≠ 0) (_hcs : nodes a (e + 4) ≠ 1) (h4 : H 4 ≠ 0) :
    H 1 = 0 ∧ H 2 = 0 ∧ H 3 = 0 := by
  have hH4 : dot (e + 5) b ((mulA a)^[4] v) ≠ 0 := by rw [hT.hb 4 hJ]; exact h4
  have hlead : ∀ l < 5, (mulA a)^[l] v (e + l) ≠ 0 :=
    tail_leads_ne a hv (m := 5) (by norm_num) hH4
  have hδ : dot (e + 5) d ((mulA a)^[5 - 1] v) ≠ 0 := by
    have h := tail_dot_last d ((mulA a)^[4] v) (e + 4) (mulA_iter_vanish a hv 4)
    show dot (e + 4 + 1) d ((mulA a)^[4] v) ≠ 0
    rw [h]; exact mul_ne_zero hds (hlead 4 (by norm_num))
  obtain ⟨θ0, hθ0⟩ := t5_expC hT (by omega) hv hlead hδ (i := 0) (by norm_num)
  obtain ⟨θ1, hθ1⟩ := t5_expC hT (by omega) hv hlead hδ (i := 1) (by norm_num)
  obtain ⟨θ2, hθ2⟩ := t5_expC hT (by omega) hv hlead hδ (i := 2) (by norm_num)
  have a0 : (1 - nodes a e) * H 0 = (θ0 + (n : K) + ((0 : ℕ) : K) + 1) * H 1 :=
    t5_rec hT hθ0 (j := 0) (by omega)
  have a1 : (1 - nodes a e) * H 1 = (θ0 + (n : K) + ((1 : ℕ) : K) + 1) * H 2 :=
    t5_rec hT hθ0 (j := 1) (by omega)
  have a2 : (1 - nodes a e) * H 2 = (θ0 + (n : K) + ((2 : ℕ) : K) + 1) * H 3 :=
    t5_rec hT hθ0 (j := 2) (by omega)
  have a3 : (1 - nodes a e) * H 3 = (θ0 + (n : K) + ((3 : ℕ) : K) + 1) * H 4 :=
    t5_rec hT hθ0 (j := 3) (by omega)
  have b1 : (1 - nodes a (e + 1)) * H 2 = (θ1 + (n : K) + ((1 : ℕ) : K) + 1) * H 3 :=
    t5_rec hT hθ1 (j := 1) (by omega)
  have b2 : (1 - nodes a (e + 1)) * H 3 = (θ1 + (n : K) + ((2 : ℕ) : K) + 1) * H 4 :=
    t5_rec hT hθ1 (j := 2) (by omega)
  have g0 : (1 - nodes a (e + 2)) * H 2 = (θ2 + (n : K) + ((0 : ℕ) : K) + 1) * H 3 :=
    t5_rec hT hθ2 (j := 0) (by omega)
  have g1 : (1 - nodes a (e + 2)) * H 3 = (θ2 + (n : K) + ((1 : ℕ) : K) + 1) * H 4 :=
    t5_rec hT hθ2 (j := 1) (by omega)
  push_cast at a0 a1 a2 a3 b1 b2 g0 g1
  -- Step 1: `H 3 = 0`.
  have h3 : H 3 = 0 := by
    by_contra h3
    have hD0 : (1 - nodes a e) * (H 3 ^ 2 - H 2 * H 4) = H 3 * H 4 := by
      linear_combination H 3 * a3 - H 4 * a2
    have hD1 : (1 - nodes a (e + 1)) * (H 3 ^ 2 - H 2 * H 4) = H 3 * H 4 := by
      linear_combination H 3 * b2 - H 4 * b1
    have hD2 : (1 - nodes a (e + 2)) * (H 3 ^ 2 - H 2 * H 4) = H 3 * H 4 := by
      linear_combination H 3 * g1 - H 4 * g0
    have hDne : H 3 ^ 2 - H 2 * H 4 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hD0; exact mul_ne_zero h3 h4 hD0.symm
    have hc01 : nodes a e = nodes a (e + 1) := by
      have : (nodes a (e + 1) - nodes a e) * (H 3 ^ 2 - H 2 * H 4) = 0 := by
        linear_combination hD0 - hD1
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hDne)).symm
    have hc12 : nodes a (e + 1) = nodes a (e + 2) := by
      have : (nodes a (e + 2) - nodes a (e + 1)) * (H 3 ^ 2 - H 2 * H 4) = 0 := by
        linear_combination hD1 - hD2
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hDne)).symm
    have hθ0z : θ0 = 0 := by
      have hl1 : mulA a v (e + 1) ≠ 0 := hlead 1 (by norm_num)
      have h' : nodes a (e + 1) * v (e + 1) = nodes a e * v (e + 1) + θ0 * mulA a v (e + 1) :=
        hθ0 (e + 1) (by omega)
      have : θ0 * mulA a v (e + 1) = 0 := by
        rw [← hc01] at h'; linear_combination -h'
      exact (mul_eq_zero.1 this).resolve_right hl1
    have hθ1z : θ1 = 0 := by
      have hl2 : (mulA a)^[2] v (e + 2) ≠ 0 := hlead 2 (by norm_num)
      have h' : nodes a (e + 2) * (mulA a)^[1] v (e + 2) =
          nodes a (e + 1) * (mulA a)^[1] v (e + 2) + θ1 * (mulA a)^[2] v (e + 2) :=
        hθ1 (e + 2) (by omega)
      have : θ1 * (mulA a)^[2] v (e + 2) = 0 := by
        rw [← hc12] at h'; linear_combination -h'
      exact (mul_eq_zero.1 this).resolve_right hl2
    have : H 4 = 0 := by
      linear_combination b2 - a3 - H 3 * hc01 - H 4 * hθ0z + H 4 * hθ1z
    exact h4 this
  -- Step 2: `H 2 = H 1 = 0`.
  have hθ : θ0 + (n : K) + 3 + 1 = 0 := by
    rw [h3, mul_zero] at a3; exact (mul_eq_zero.1 a3.symm).resolve_right h4
  rw [h3, mul_zero] at a2
  by_cases hc : 1 - nodes a e = 0
  · have e2 : (2 : K) * H 2 = 0 := by
      rw [hc, zero_mul] at a1; linear_combination a1 + H 2 * hθ
    have hH2 : H 2 = 0 := (mul_eq_zero.1 e2).resolve_left two_ne_zero
    have e1 : (3 : K) * H 1 = 0 := by
      rw [hc, zero_mul] at a0; linear_combination a0 + H 1 * hθ
    have hH1 : H 1 = 0 := (mul_eq_zero.1 e1).resolve_left three_ne_zero
    exact ⟨hH1, hH2, h3⟩
  · have hH2 : H 2 = 0 := (mul_eq_zero.1 a2).resolve_left hc
    rw [hH2, mul_zero] at a1
    exact ⟨(mul_eq_zero.1 a1).resolve_left hc, hH2, h3⟩

/-- **T5(b′)** (E5): `H4 = 0` ⇒ `H3 = 0`, by T4(d′) applied to `A v`. -/
theorem tail5_b (hT : TailData a b d v n (e + 5) J H) (hJ : 4 ≤ J) (hv : ∀ i < e, v i = 0)
    (hds : d (e + 4) ≠ 0) (hbs : b (e + 4) ≠ 0) (hcs : nodes a (e + 4) ≠ 1) (h4 : H 4 = 0) :
    H 3 = 0 := by
  have hT' : TailData a b d (mulA a v) n (e + 1 + 4) (J - 1) (fun j => H (j + 1)) :=
    t5_tailData_mulA hT (by omega)
  exact tail4_d (e := e + 1) hT' (by omega) (t5_mulA_vanish a hv) hds hbs hcs h4

end TailLevel

/-- **`lem:T5`** in the callers' form (fixes 13, 19): (a) and (b′) with `H j = Lmom (n+j) h`. -/
public theorem T5_poly [CharZero K] {n p s k e : ℕ} {a : Tab K} {b v : Vec K} {h : K[X]}
    (hG : Cat n p s a b) (hb : b (s - 1) ≠ 0) (hc : nodes a (s - 1) ≠ 1) (hR : IsRight a k v h)
    (hv : ∀ i < e, v i = 0) (hs : e + 5 = s) (hk : k + 6 ≤ p) :
    (Lmom (n + 4) h ≠ 0 → Lmom (n + 1) h = 0 ∧ Lmom (n + 2) h = 0 ∧ Lmom (n + 3) h = 0) ∧
    (Lmom (n + 4) h = 0 → Lmom (n + 3) h = 0) := by
  subst hs
  have hT := tailData_of_cat hG hR (by omega)
  have hJ : 4 ≤ p - 2 - k := by omega
  have hb' : b (e + 4) ≠ 0 := hb
  have hc' : nodes a (e + 4) ≠ 1 := hc
  have hd' : defect a (e + 5) n b (e + 4) ≠ 0 := defect_last_ne n hb hc
  exact ⟨fun h4 => tail5_a hT hJ hv hd' hb' hc' h4, fun h4 => tail5_b hT hJ hv hd' hb' hc' h4⟩

end RK
