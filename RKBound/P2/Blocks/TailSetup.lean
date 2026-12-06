module

public import RKBound.P2.Left

public section

/-!
# Phase II, part b: the tail setting (proof.tex §5.6, `eq:pair`, `eq:pairC`, `eq:deltazero`)

Blueprint: `notes/p2b_blocks_tails_blueprint.md` §4.1–4.2 (`TailData`, T0, TS1–TS5).
Interface fixes 13, 18: right combinations are part a's `IsRight a k v h` (`rcomb`/`rpoly`), the
defect vector is part a's `defect a s n b`, and the pairings are `H j = Lmom (n+j) h` (the eq:pair
bridge `Lmom n (polyJ^[j] h) = Lmom (n+j) h` is part a's `Lmom_polyJ_iter`, used inside
`tailData_of_cat`).

A tail is the stages `e, …, e+m-1` of an `s = e+m`-stage method; `v` vanishes below `e`.
`J` is proof.tex's `p-2-k'`. `TailData` records the finitely many pairings the tail lemmas use;
`lem:T4` needs `3 ≤ J`, `lem:T5` needs `4 ≤ J`.

Helper lemmas added by proof agents must carry the prefix `ts_`.
-/

open Finset BigOperators Polynomial

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- The scalar tail interface: `hb` is eq:pair, `hC` is eq:pairC, `hd` is eq:deltazero applied
to `v` (`d` plays the role of `δ`). -/
structure TailData (a : Tab K) (b d v : Vec K) (n s J : ℕ) (H : ℕ → K) : Prop where
  hb : ∀ j, j ≤ J → dot s b ((mulA a)^[j] v) = H j
  hC : ∀ i j, i + j + 1 ≤ J →
    dot s b ((mulA a)^[j] (mulC a ((mulA a)^[i] v))) = H (i + j) - ((n : K) + j + 1) * H (i + j + 1)
  hd : ∀ w : Word, w.length + 1 ≤ J → dot s d (act a w v) = 0

/-- Every word applied to a right combination gives a right combination (helper). -/
theorem ts_isRight_act {a : Tab K} {k : ℕ} {v : Vec K} {h : K[X]} (hR : IsRight a k v h) :
    ∀ w : Word, ∃ h' : K[X], IsRight a (k + w.length) (act a w v) h'
  | [] => ⟨h, hR⟩
  | Letter.A :: w => by
      obtain ⟨h', hh⟩ := ts_isRight_act hR w
      exact ⟨_, hh.mulA⟩
  | Letter.C :: w => by
      obtain ⟨h', hh⟩ := ts_isRight_act hR w
      exact ⟨_, hh.mulC⟩

/-- **T0** (`eq:pair`, `eq:pairC`, `eq:deltazero`): a right combination of length `≤ k` paired with
a point of `Cat_n(p,s)` gives tail data with `J = p-2-k` and `H j = Lmom (n+j) h`. -/
theorem tailData_of_cat [CharZero K] {n p s k : ℕ} {a : Tab K} {b v : Vec K} {h : K[X]}
    (hG : Cat n p s a b) (hR : IsRight a k v h) (hk : k + 2 ≤ p) :
    TailData a b (defect a s n b) v n s (p - 2 - k) (fun j => Lmom (n + j) h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact cat_pair_iter hG hR j (by omega)
  · intro i j hij
    have hR' := (hR.mulA_iter i).mulC
    rw [cat_pair_iter hG hR' j (by omega), Lmom_X_mul, Lmom_polyJ_iter, Lmom_polyJ_iter,
      show n + j + i = n + (i + j) by omega, show n + j + 1 + i = n + (i + j + 1) by omega]
    push_cast
    ring
  · intro w hw
    obtain ⟨h', hR'⟩ := ts_isRight_act hR w
    rw [leftid_right hG (defect_isLeft a s n b) hR' (by omega), pair_zero_left]

/-- `act` by `A^t` is `(mulA a)^[t]`. -/
theorem act_wA_eq (a : Tab K) (t : ℕ) (v : Vec K) : act a (wA t) v = (mulA a)^[t] v := by
  rw [act_eq_actG, actG_wA]

/-- **TS2.** Pairing with a vector that vanishes below `k` over `k+1` stages. -/
theorem tail_dot_last (x y : Vec K) (k : ℕ) (hy : ∀ i < k, y i = 0) :
    dot (k + 1) x y = x k * y k := by
  unfold dot
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
    rw [hy i (Finset.mem_range.1 hi), mul_zero]), zero_add]

/-- `dot N` sees only indices `< N`. -/
theorem tail_dot_congr {N : ℕ} {x y : Vec K} (u : Vec K) (h : ∀ i < N, x i = y i) :
    dot N u x = dot N u y := by
  unfold dot
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- `mulA` at an index `< N` sees only indices `< N`. -/
theorem tail_iter_congr (a : Tab K) {N : ℕ} {x y : Vec K} (h : ∀ i < N, x i = y i) (t : ℕ) :
    ∀ i < N, (mulA a)^[t] x i = (mulA a)^[t] y i := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [mulA]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ih j (by have := Finset.mem_range.1 hj; omega)]

/-- **TS1/TS2.** A nonzero pairing with `A^{m-1} v` forces all leading entries
`ℓ_l = (A^l v)_{e+l}`, `l < m`, to be nonzero. -/
theorem tail_leads_ne (a : Tab K) {v x : Vec K} {e m : ℕ} (hv : ∀ i < e, v i = 0) (hm : 1 ≤ m)
    (h : dot (e + m) x ((mulA a)^[m - 1] v) ≠ 0) : ∀ l < m, (mulA a)^[l] v (e + l) ≠ 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← add_assoc, tail_dot_last x _ (e + m') (mulA_iter_vanish a hv m'),
    mulA_iter_lead a hv m'] at h
  have hp : (∏ u ∈ range m', a (e + u + 1) (e + u)) * v e ≠ 0 := right_ne_zero_of_mul h
  have hve : v e ≠ 0 := right_ne_zero_of_mul hp
  have hpr := left_ne_zero_of_mul hp
  rw [Finset.prod_ne_zero_iff] at hpr
  intro l hl
  rw [mulA_iter_lead a hv l]
  refine mul_ne_zero ?_ hve
  rw [Finset.prod_ne_zero_iff]
  intro u hu
  exact hpr u (Finset.mem_range.2 (by have := Finset.mem_range.1 hu; omega))

/-- TS3 by induction on `m - 1 - k` (helper). -/
theorem ts_tri_aux (a : Tab K) {v : Vec K} {e m : ℕ} (hv : ∀ i < e, v i = 0)
    (hlead : ∀ l < m, (mulA a)^[l] v (e + l) ≠ 0) :
    ∀ dd k, k + dd + 1 = m → ∀ x : Vec K, (∀ i < e + k, x i = 0) →
    ∃ κ : ℕ → K, (∀ i < e + m, x i = ∑ l ∈ Finset.Ico k m, κ l * (mulA a)^[l] v i) ∧
      κ k = x (e + k) / (mulA a)^[k] v (e + k) := by
  intro dd
  induction dd with
  | zero =>
    intro k hk x hx
    refine ⟨fun _ => x (e + k) / (mulA a)^[k] v (e + k), ?_, rfl⟩
    intro i hi
    have hI : Finset.Ico k m = {k} := by
      rw [← hk, add_zero]; exact Nat.Ico_succ_singleton k
    rw [hI, Finset.sum_singleton]
    have hl := hlead k (by omega)
    rcases Nat.lt_or_ge i (e + k) with h1 | h1
    · rw [hx i h1, mulA_iter_vanish a hv k i h1, mul_zero]
    · have : i = e + k := by omega
      subst this
      rw [div_mul_cancel₀ _ hl]
  | succ dd ih =>
    intro k hk x hx
    have hl := hlead k (by omega)
    obtain ⟨κ, hκ, -⟩ := ih (k + 1) (by omega)
      (fun i => x i - x (e + k) / (mulA a)^[k] v (e + k) * (mulA a)^[k] v i) (by
        intro i hi
        rcases Nat.lt_or_ge i (e + k) with h1 | h1
        · rw [hx i h1, mulA_iter_vanish a hv k i h1]; ring
        · have : i = e + k := by omega
          subst this
          rw [div_mul_cancel₀ _ hl, sub_self])
    refine ⟨Function.update κ k (x (e + k) / (mulA a)^[k] v (e + k)), ?_, by simp⟩
    intro i hi
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < m), Function.update_self]
    have hs : ∑ l ∈ Finset.Ico (k + 1) m,
        Function.update κ k (x (e + k) / (mulA a)^[k] v (e + k)) l * (mulA a)^[l] v i =
        ∑ l ∈ Finset.Ico (k + 1) m, κ l * (mulA a)^[l] v i :=
      Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (by have := (Finset.mem_Ico.1 hl).1; omega)]
    rw [hs, ← hκ i hi]
    ring

/-- **TS3** (triangular expansion): if the leads are nonzero and `x` vanishes below `e+k`, then on
stages `< e+m`, `x = ∑_{k ≤ l < m} κ_l A^l v` with `κ_k = x_{e+k} / ℓ_k`. -/
theorem tail_tri_expand (a : Tab K) {v x : Vec K} {e m k : ℕ} (hv : ∀ i < e, v i = 0)
    (hlead : ∀ l < m, (mulA a)^[l] v (e + l) ≠ 0) (hk : k < m) (hx : ∀ i < e + k, x i = 0) :
    ∃ κ : ℕ → K, (∀ i < e + m, x i = ∑ l ∈ Finset.Ico k m, κ l * (mulA a)^[l] v i) ∧
      κ k = x (e + k) / (mulA a)^[k] v (e + k) :=
  ts_tri_aux a hv hlead (m - k - 1) k (by omega) x hx

/-- `A^r` is linear (helper). -/
theorem ts_iter_sum (a : Tab K) (S : Finset ℕ) (κ : ℕ → K) (f : ℕ → Vec K) (r : ℕ) :
    (mulA a)^[r] (fun i => ∑ l ∈ S, κ l * f l i) =
      fun i => ∑ l ∈ S, κ l * (mulA a)^[r] (f l) i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [Function.iterate_succ_apply', mulA, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- **TS4.** Pairing `d` with `A^r x` for an expanded `x`: only the coefficient `κ_{m-1-r}`
survives (`hd` kills `l + r ≤ m-2`; `A^{l+r} v` vanishes below `e+m` for `l + r ≥ m`). -/
theorem tail_dexp {a : Tab K} {b d v : Vec K} {n e m J : ℕ} {H : ℕ → K}
    (hT : TailData a b d v n (e + m) J H) (hJ : m ≤ J + 1) (hv : ∀ i < e, v i = 0)
    {x : Vec K} {κ : ℕ → K} {k : ℕ}
    (hx : ∀ i < e + m, x i = ∑ l ∈ Finset.Ico k m, κ l * (mulA a)^[l] v i)
    {r : ℕ} (hr : r + k + 1 ≤ m) :
    dot (e + m) d ((mulA a)^[r] x) = κ (m - 1 - r) * dot (e + m) d ((mulA a)^[m - 1] v) := by
  have e1 : dot (e + m) d ((mulA a)^[r] x) = dot (e + m) d ((mulA a)^[r]
      (fun i => ∑ l ∈ Finset.Ico k m, κ l * (mulA a)^[l] v i)) :=
    tail_dot_congr d (tail_iter_congr a hx r)
  have e2 : dot (e + m) d (fun i => ∑ l ∈ Finset.Ico k m, κ l * (mulA a)^[r] ((mulA a)^[l] v) i) =
      ∑ l ∈ Finset.Ico k m, κ l * dot (e + m) d ((mulA a)^[r + l] v) := by
    unfold dot
    simp only [Finset.mul_sum, Function.iterate_add_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1, ts_iter_sum, e2, Finset.sum_eq_single (m - 1 - r)]
  · rw [show r + (m - 1 - r) = m - 1 by omega]
  · intro l hl hne
    have hl' := Finset.mem_Ico.1 hl
    rcases Nat.lt_or_ge (r + l) (m - 1) with h1 | h1
    · rw [← act_wA_eq, hT.hd (wA (r + l)) (by simp; omega), mul_zero]
    · have h2 : m ≤ r + l := by omega
      have hz : dot (e + m) d ((mulA a)^[r + l] v) = 0 := by
        unfold dot
        exact Finset.sum_eq_zero fun i hi => by
          rw [mulA_iter_vanish a hv (r + l) i (by have := Finset.mem_range.1 hi; omega), mul_zero]
      rw [hz, mul_zero]
  · intro h; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h

/-- **TS5** (last edge): `b^T A y` over `k+2` stages for `y` vanishing below `k`. -/
theorem tail_dot_mulA_last (a : Tab K) (b y : Vec K) (k : ℕ) (hy : ∀ i < k, y i = 0) :
    dot (k + 2) b (mulA a y) = b (k + 1) * a (k + 1) k * y k := by
  have hv1 : ∀ j < k + 1, mulA a y j = 0 := mulA_iter_vanish a hy 1
  have hl : mulA a y (k + 1) = (∏ u ∈ range 1, a (k + u + 1) (k + u)) * y k :=
    mulA_iter_lead a hy 1
  rw [Finset.prod_range_one, add_zero] at hl
  show dot (k + 1 + 1) b (mulA a y) = _
  rw [tail_dot_last b _ (k + 1) hv1, hl]
  ring

/-- **TS5** (`b^T C y - c_s b^T y`) over `k+2` stages for `y` vanishing below `k`. -/
theorem tail_dot_mulC_last (a : Tab K) (b y : Vec K) (k : ℕ) (hy : ∀ i < k, y i = 0) :
    dot (k + 2) b (mulC a y) - nodes a (k + 1) * dot (k + 2) b y =
      b k * (nodes a k - nodes a (k + 1)) * y k := by
  unfold dot mulC
  rw [show k + 2 = k + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have z1 : ∑ i ∈ range k, b i * (nodes a i * y i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hy i (Finset.mem_range.1 hi)]; ring
  have z2 : ∑ i ∈ range k, b i * y i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hy i (Finset.mem_range.1 hi)]; ring
  rw [z1, z2]
  ring

/-- **TS5** (paths through a vanishing last edge): if `y` vanishes below `j0`, `t ≥ 1`, and
`a_{j0+t, j0+t-1} = 0`, then `A^t y` vanishes on the first `j0+t+1` stages. -/
theorem tail_iter_last_zero (a : Tab K) (x y : Vec K) {j0 t : ℕ} (hy : ∀ i < j0, y i = 0)
    (ht : 1 ≤ t) (ha : a (j0 + t) (j0 + t - 1) = 0) :
    dot (j0 + t + 1) x ((mulA a)^[t] y) = 0 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [tail_dot_last x _ (j0 + (t' + 1)) (mulA_iter_vanish a hy (t' + 1)), mulA_iter_lead a hy,
    Finset.prod_range_succ]
  have h0 : a (j0 + t' + 1) (j0 + t') = 0 := by
    rw [show j0 + (t' + 1) - 1 = j0 + t' by omega, ← add_assoc] at ha
    exact ha
  rw [h0]
  ring

end RK
