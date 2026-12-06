module

public import RKBound.Peel

@[expose] public section

/-!
# Butcher (1985): formal operators and the word-expansion evaluator

Infrastructure for the formalization of Butcher's theorem that no tableau satisfies `Cat n 8 10`
(J. C. Butcher, BIT 25 (1985) 521-540; blueprint `notes/butcher1985_blueprint.md`, §1 and §7 items
1-4). Cleaned-up version of the evaluator part of `RKBound/B85/Proto.lean`.

Stages are 0-based: Butcher's stage `i` (1..10) is index `i-1` (0..9).

## Contents

* `Op K := List (K × Word)`: formal operators, i.e. noncommutative polynomials in `A` and `C` with
  coefficients in `K`, written as a list of (coefficient, word); product `L ⋆ M` (concatenation of
  words, scoped notation in `RK.B85`). Basic operators `oA`, `oC`, `osc x` (`x I`), `osh x`
  (`C - x I`), `osh' x` (`x I - C`), `oscale`.
* Two evaluations of an operator:
  - `vec a L v`: the action of `L` on a vector (the *index layer*);
  - `mom n L`: the *moment value*, `∑ coeff * mu n w` with `mu n w = lam w * catMom n (|w|+1)`,
    which is the value of `b^T w c` for a point of `Cat n` (the *moment layer*).
* `cat_eval`: under `Cat n 8 10 a b`, `b^T (L c) = mom n L` whenever every word of `L` has length
  `≤ 6` (`Short 6 L`).
* The moment calculus: `mu_A` (`b^T A` of a point of `Cat n` is a point of `Cat (n+1)`), `mu_C`
  (`b^T (I - C) = (n+1) b^T A`), `mu_append_C` (`C c = 2 A c` at the right end), `mu_append_CC`
  (`C² c = 6 A² c` at the right end); their operator forms for `momW n u M` (`= b^T u M c`).
* Left vectors `leftVec a s b L` (`= b^T L` as a vector) with `dot_leftVec`.
* Factorial normal form: `ifac n j = 1/(n+j)!`, `ifac_succ`, `ifac_0` … `ifac_7` (everything in
  terms of `ifac n 8`), `mu_ifac`, and the tactic `b85_mu_eval`.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-! ## Formal operators -/

/-- A formal operator: a list of (coefficient, word); it stands for `∑ coeff • word`.
Different lists may stand for the same operator; all evaluations are linear in the list. -/
abbrev Op (K : Type*) := List (K × Word)

/-- `x • u • M`: prefix every word of `M` by `u` and multiply every coefficient by `x`. -/
def smulW (x : K) (u : Word) (M : Op K) : Op K := M.map (fun q => (x * q.1, u ++ q.2))

/-- Product of formal operators: `(∑ x_i u_i)(∑ y_j v_j) = ∑ x_i y_j (u_i v_j)`. -/
def omul : Op K → Op K → Op K
  | [], _ => []
  | p :: L, M => smulW p.1 p.2 M ++ omul L M

@[inherit_doc] scoped infixl:70 " ⋆ " => omul

/-- The operator `A`. -/
def oA : Op K := [(1, [Letter.A])]
/-- The operator `C`. -/
def oC : Op K := [(1, [Letter.C])]
/-- The scalar operator `x I`. -/
def osc (x : K) : Op K := [(x, [])]
/-- The shift `C - x I`. -/
def osh (x : K) : Op K := [(1, [Letter.C]), (-x, [])]
/-- The shift `x I - C`. -/
def osh' (x : K) : Op K := [(x, []), (-1, [Letter.C])]
/-- Multiply all coefficients by `x`. -/
def oscale (x : K) (L : Op K) : Op K := L.map (fun q => (x * q.1, q.2))

/-- All words of `L` have length `≤ k`. -/
def Short (k : ℕ) (L : Op K) : Prop := ∀ q ∈ L, q.2.length ≤ k

/-! ## The two evaluations -/

/-- Action of an operator on a vector: `(L v)_i = ∑ coeff * (w v)_i` (index layer). -/
def vec (a : Tab K) (L : Op K) (v : Vec K) : Vec K :=
  fun i => (L.map fun q => q.1 * act a q.2 v i).sum

/-- Moment value of a word: `lam w * catMom n (|w|+1)`, the value of `b^T w c` for a point of
`Cat n`. -/
def mu (n : ℕ) (w : Word) : K := lam w * catMom n (w.length + 1)

/-- Moment value of an operator: `∑ coeff * mu n w` (moment layer). -/
def mom (n : ℕ) (L : Op K) : K := (L.map fun q => q.1 * mu n q.2).sum

/-! ### Algebra of `smulW` and `⋆` -/

@[simp] theorem omul_nil (M : Op K) : ([] : Op K) ⋆ M = [] := rfl
@[simp] theorem omul_cons (p : K × Word) (L M : Op K) : (p :: L) ⋆ M = smulW p.1 p.2 M ++ L ⋆ M :=
  rfl

theorem omul_append (L L' M : Op K) : (L ++ L') ⋆ M = L ⋆ M ++ L' ⋆ M := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ih]

@[simp] theorem smulW_nil (x : K) (u : Word) : smulW x u ([] : Op K) = [] := rfl
@[simp] theorem smulW_cons (x : K) (u : Word) (q : K × Word) (M : Op K) :
    smulW x u (q :: M) = (x * q.1, u ++ q.2) :: smulW x u M := rfl
@[simp] theorem smulW_append (x : K) (u : Word) (M M' : Op K) :
    smulW x u (M ++ M') = smulW x u M ++ smulW x u M' := by simp [smulW]
@[simp] theorem smulW_smulW (x y : K) (u v : Word) (M : Op K) :
    smulW x u (smulW y v M) = smulW (x * y) (u ++ v) M := by
  simp [smulW, Function.comp_def, mul_assoc]

theorem smulW_omul (x : K) (u : Word) (M N : Op K) : smulW x u M ⋆ N = smulW x u (M ⋆ N) := by
  induction M with
  | nil => rfl
  | cons q M ih =>
    simp only [smulW_cons, omul_cons, smulW_append, smulW_smulW, ← ih]

/-- `⋆` is associative. -/
theorem omul_assoc (L M N : Op K) : L ⋆ M ⋆ N = L ⋆ (M ⋆ N) := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [omul_append, smulW_omul, ih]

/-! ### Moment values: linearity -/

@[simp] theorem mom_nil (n : ℕ) : mom n ([] : Op K) = 0 := rfl
@[simp] theorem mom_cons (n : ℕ) (q : K × Word) (L : Op K) :
    mom n (q :: L) = q.1 * mu n q.2 + mom n L := by simp [mom]
@[simp] theorem mom_append (n : ℕ) (L L' : Op K) : mom n (L ++ L') = mom n L + mom n L' := by
  simp [mom]

/-- Pull a scalar out of `smulW`. -/
theorem mom_smulW (n : ℕ) (x : K) (u : Word) (M : Op K) :
    mom n (smulW x u M) = x * mom n (smulW 1 u M) := by
  induction M with
  | nil => simp
  | cons q M ih => simp [ih]; ring

/-! ## The moment identities -/

/-- `b^T A` of a point of `Cat n` is a point of `Cat (n+1)` (moment form). -/
theorem mu_A [CharZero K] (n : ℕ) (w : Word) : mu n (Letter.A :: w) = (mu (n + 1) w : K) := by
  unfold mu
  simp only [lam, List.length_cons]
  rw [← catMom_succ_div]
  push_cast
  have : (w.length : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w.length + 1)
  rw [show (w.length : K) + 2 = w.length + 1 + 1 by ring]
  field_simp

/-- `b^T (I - C) = (n+1) b^T A` (moment form). -/
theorem mu_C [CharZero K] (n : ℕ) (w : Word) :
    mu n (Letter.C :: w) = mu n w - ((n : K) + 1) * mu n (Letter.A :: w) := by
  rw [mu_A]
  unfold mu
  simp only [lam, List.length_cons]
  have := catMom_sub (K := K) n (w.length + 1)
  rw [mul_left_comm, ← this]
  ring

/-- `lam (v C) = 2 lam (v A)`: `C c = 2 A c` for the exact images. -/
theorem lam_append_C [CharZero K] (v : Word) :
    (lam (v ++ [Letter.C]) : K) = 2 * lam (v ++ [Letter.A]) := by
  induction v with
  | nil => simp [lam]
  | cons z v ih =>
    cases z <;> simp [lam, ih]; ring

/-- `lam (v C A) = 3 lam (v A A)`: `C A c = 3 A² c` for the exact images. -/
theorem lam_append_CA [CharZero K] (v : Word) :
    (lam (v ++ [Letter.C, Letter.A]) : K) = 3 * lam (v ++ [Letter.A, Letter.A]) := by
  induction v with
  | nil => simp [lam]; norm_num
  | cons z v ih =>
    cases z <;> simp [lam, ih]; ring

/-- `C c = 2 A c` (moment form, at the right end). -/
theorem mu_append_C [CharZero K] (n : ℕ) (v : Word) :
    (mu n (v ++ [Letter.C]) : K) = 2 * mu n (v ++ [Letter.A]) := by
  unfold mu
  rw [lam_append_C]
  simp only [List.length_append, List.length_singleton]
  ring

/-- `C² c = 6 A² c` (moment form, at the right end). -/
theorem mu_append_CC [CharZero K] (n : ℕ) (v : Word) :
    (mu n (v ++ [Letter.C, Letter.C]) : K) = 6 * mu n (v ++ [Letter.A, Letter.A]) := by
  have h1 : v ++ [Letter.C, Letter.C] = (v ++ [Letter.C]) ++ [Letter.C] := by simp
  have h2 : (v ++ [Letter.C]) ++ [Letter.A] = v ++ [Letter.C, Letter.A] := by simp
  rw [h1, mu_append_C, h2]
  unfold mu
  rw [lam_append_CA]
  simp only [List.length_append, List.length_cons, List.length_nil]
  ring

/-! ### The moment identities for operators: `momW n u M = b^T u M c` -/

/-- `b^T u M c` at the moment level. A separate name (rather than `mom n (smulW 1 u M)`) keeps
rewriting with `momW_A`, `momW_C` terminating. -/
def momW (n : ℕ) (u : Word) (M : Op K) : K := mom n (smulW 1 u M)

theorem mom_smulW' (n : ℕ) (x : K) (u : Word) (M : Op K) :
    mom n (smulW x u M) = x * momW n u M := mom_smulW n x u M

theorem momW_A [CharZero K] (n : ℕ) (u : Word) (M : Op K) :
    momW n (Letter.A :: u) M = momW (n + 1) u M := by
  unfold momW
  induction M with
  | nil => simp
  | cons q M ih => simp [ih, mu_A]

theorem momW_C [CharZero K] (n : ℕ) (u : Word) (M : Op K) :
    momW n (Letter.C :: u) M = momW n u M - ((n : K) + 1) * momW n (Letter.A :: u) M := by
  unfold momW
  induction M with
  | nil => simp
  | cons q M ih =>
    simp only [smulW_cons, mom_cons, ih, List.cons_append]
    rw [mu_C]; ring

@[simp] theorem momW_nil (n : ℕ) (u : Word) : momW n u ([] : Op K) = 0 := rfl

theorem momW_cons (n : ℕ) (u : Word) (q : K × Word) (M : Op K) :
    momW n u (q :: M) = q.1 * mu n (u ++ q.2) + momW n u M := by
  simp [momW]

theorem momW_append (n : ℕ) (u : Word) (M M' : Op K) :
    momW n u (M ++ M') = momW n u M + momW n u M' := by
  unfold momW; rw [smulW_append, mom_append]

theorem momW_smulW (n : ℕ) (u v : Word) (x : K) (M : Op K) :
    momW n u (smulW x v M) = x * momW n (u ++ v) M := by
  unfold momW; rw [smulW_smulW, one_mul, mom_smulW]

/-- `momW n [] M = mom n M`. -/
theorem momW_empty (n : ℕ) (M : Op K) : momW n [] M = mom n M := by
  unfold momW
  induction M with
  | nil => rfl
  | cons q M ih => simp [ih]

/-! ## The vector side (index layer) -/

theorem mulA_add (a : Tab K) (v v' : Vec K) : mulA a (v + v') = mulA a v + mulA a v' := by
  funext i; simp [mulA, mul_add, sum_add_distrib]

theorem mulA_smul (a : Tab K) (x : K) (v : Vec K) : mulA a (x • v) = x • mulA a v := by
  funext i; simp [mulA, mul_sum, mul_left_comm]

theorem act_add (a : Tab K) (w : Word) (v v' : Vec K) :
    act a w (v + v') = act a w v + act a w v' := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    cases z
    · simp [act, ih, mulA_add]
    · funext i; simp [act, ih, mulC, mul_add]

theorem act_smul (a : Tab K) (w : Word) (x : K) (v : Vec K) : act a w (x • v) = x • act a w v := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    cases z
    · simp [act, ih, mulA_smul]
    · funext i; simp [act, ih, mulC, mul_left_comm]

theorem act_zero' (a : Tab K) (w : Word) : act a w (0 : Vec K) = 0 := by
  simpa using act_smul a w 0 0

theorem act_append (a : Tab K) (u w : Word) (v : Vec K) :
    act a (u ++ w) v = act a u (act a w v) := by
  induction u with
  | nil => rfl
  | cons z u ih => cases z <;> simp [act, ih]

@[simp] theorem vec_nil (a : Tab K) (v : Vec K) : vec a ([] : Op K) v = 0 := by
  funext i; simp [vec]

theorem vec_cons (a : Tab K) (q : K × Word) (L : Op K) (v : Vec K) :
    vec a (q :: L) v = q.1 • act a q.2 v + vec a L v := by
  funext i; simp [vec]

theorem vec_append (a : Tab K) (L L' : Op K) (v : Vec K) :
    vec a (L ++ L') v = vec a L v + vec a L' v := by
  funext i; simp [vec]

theorem act_vec (a : Tab K) (u : Word) (M : Op K) (v : Vec K) :
    act a u (vec a M v) = vec a (smulW 1 u M) v := by
  induction M with
  | nil => simp [act_zero']
  | cons q M ih =>
    rw [vec_cons, act_add, act_smul, ih, smulW_cons, vec_cons, act_append, one_mul]

theorem vec_smulW (a : Tab K) (x : K) (u : Word) (M : Op K) (v : Vec K) :
    vec a (smulW x u M) v = x • vec a (smulW 1 u M) v := by
  induction M with
  | nil => simp
  | cons q M ih =>
    rw [smulW_cons, vec_cons, ih, smulW_cons, vec_cons, smul_add, smul_smul]; simp

/-- The action of a product is the composition of the actions. -/
theorem vec_omul (a : Tab K) (L M : Op K) (v : Vec K) : vec a (L ⋆ M) v = vec a L (vec a M v) := by
  induction L with
  | nil => simp
  | cons p L ih => rw [omul_cons, vec_append, ih, vec_cons, vec_smulW, act_vec]

/-! ### Linearity of `dot` -/

theorem dot_add (s : ℕ) (b v v' : Vec K) : dot s b (v + v') = dot s b v + dot s b v' := by
  simp [dot, mul_add, sum_add_distrib]
theorem dot_smul (s : ℕ) (b : Vec K) (x : K) (v : Vec K) : dot s b (x • v) = x * dot s b v := by
  simp [dot, mul_sum, mul_left_comm]
theorem dot_zero' (s : ℕ) (b : Vec K) : dot s b (0 : Vec K) = 0 := by simp [dot]
theorem dot_add_left (s : ℕ) (b b' v : Vec K) : dot s (b + b') v = dot s b v + dot s b' v := by
  simp [dot, add_mul, sum_add_distrib]

/-! ### `Short` -/

theorem Short.nil (k : ℕ) : Short k ([] : Op K) := fun _ h => by simp at h

theorem Short.cons {k : ℕ} {q : K × Word} {L : Op K} (hq : q.2.length ≤ k) (hL : Short k L) :
    Short k (q :: L) := by
  intro r hr; rcases List.mem_cons.mp hr with h | h
  · subst h; exact hq
  · exact hL r h

theorem Short.append {k : ℕ} {L L' : Op K} (hL : Short k L) (hL' : Short k L') :
    Short k (L ++ L') := by
  intro r hr; rcases List.mem_append.mp hr with h | h
  · exact hL r h
  · exact hL' r h

/-- The words of `L ⋆ M` have length at most the sum of the bounds. -/
theorem Short.omul {k l : ℕ} {L M : Op K} (hL : Short k L) (hM : Short l M) :
    Short (k + l) (L ⋆ M) := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons p L ih =>
    intro r hr
    rw [omul_cons, List.mem_append] at hr
    rcases hr with h | h
    · simp only [smulW, List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp only [List.length_append]
      have := hL p (by simp); have := hM q hq; omega
    · exact ih (fun r hr => hL r (by simp [hr])) r h

theorem Short.mono {k l : ℕ} {L : Op K} (h : Short k L) (hkl : k ≤ l) : Short l L :=
  fun r hr => (h r hr).trans hkl

/-! ## `cat_eval`: from `Cat n 8 10` to moment values -/

/-- **Word-expansion evaluator.** Under `Cat n 8 10`, `b^T L c` is the moment value of `L` when
every word of `L` has length `≤ 6` (Butcher's conditions (1.3), `m ≤ 8`). -/
theorem cat_eval [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b) :
    ∀ (L : Op K), Short 6 L → dot 10 b (vec a L (nodes a)) = mom n L := by
  intro L hL
  induction L with
  | nil => simp [dot_zero']
  | cons q L ih =>
    rw [vec_cons, dot_add, dot_smul, mom_cons, ih (fun r hr => hL r (by simp [hr]))]
    have hq := hL q (by simp)
    have := h q.2 (by omega)
    rw [show act a q.2 (nodes a) = wvec a q.2 from rfl, this, mu]

/-! ## Left vectors `b^T L` (index layer) -/

/-- `b^T w` over `s` stages, the letters of `w` applied from the left. -/
def leftAct (a : Tab K) (s : ℕ) : Word → Vec K → Vec K
  | [], b => b
  | Letter.A :: w, b => leftAct a s w (peelB a s b)
  | Letter.C :: w, b => leftAct a s w (fun i => b i * nodes a i)

/-- `b^T A v` as a full `s`-stage dot product (`peelB` is the adjoint of `A`). -/
theorem dot_peelB (a : Tab K) (s : ℕ) (b v : Vec K) :
    dot s (peelB a s b) v = dot s b (mulA a v) := by
  rw [dot_mulA]
  cases s with
  | zero => simp [dot]
  | succ s =>
    simp only [dot, Nat.add_sub_cancel, sum_range_succ]
    have : peelB a (s + 1) b s = 0 := by
      unfold peelB
      apply Finset.sum_eq_zero
      intro i hi; simp at hi; omega
    rw [this]; ring

theorem dot_leftAct (a : Tab K) (s : ℕ) (w : Word) (b v : Vec K) :
    dot s (leftAct a s w b) v = dot s b (act a w v) := by
  induction w generalizing b with
  | nil => rfl
  | cons z w ih =>
    cases z
    · simp only [leftAct, act]; rw [ih, dot_peelB]
    · simp only [leftAct, act]; rw [ih]; simp [dot, mulC, mul_comm, mul_left_comm]

/-- The left vector `b^T L` over `s` stages. -/
def leftVec (a : Tab K) (s : ℕ) (b : Vec K) (L : Op K) : Vec K :=
  (L.map fun q => q.1 • leftAct a s q.2 b).sum

/-- `(b^T L) v = b^T (L v)`. -/
theorem dot_leftVec (a : Tab K) (s : ℕ) (b : Vec K) (L : Op K) (v : Vec K) :
    dot s (leftVec a s b L) v = dot s b (vec a L v) := by
  induction L with
  | nil => simp [leftVec, dot]
  | cons q L ih =>
    simp only [leftVec, List.map_cons, List.sum_cons] at ih ⊢
    rw [dot_add_left, ih, vec_cons, dot_add, dot_smul]
    congr 1
    rw [← dot_leftAct]; simp [dot, mul_sum, mul_assoc]

/-- `c_1 = 0` (0-based: `nodes a 0 = 0`). -/
theorem nodes_zero' (a : Tab K) : nodes a 0 = 0 := by simp [nodes, mulA]

/-! ## Factorial normal form -/

/-- `ifac n j = 1/(n+j)!`. Butcher's identities are polynomial after multiplication by
`(n+8)!`; the lemmas `ifac_0` … `ifac_7` express `ifac n j` through `ifac n 8`. -/
def ifac (n j : ℕ) : K := 1 / ((n + j).factorial : K)

theorem ifac_succ [CharZero K] (n j : ℕ) : (ifac n j : K) = ((n : K) + j + 1) * ifac n (j + 1) := by
  unfold ifac
  rw [show n + (j + 1) = (n + j) + 1 by ring, Nat.factorial_succ]
  have h1 : ((n + j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n : K) + j + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + j)
  push_cast
  field_simp

theorem ifac_ne_zero [CharZero K] (n j : ℕ) : (ifac n j : K) ≠ 0 := by
  unfold ifac
  have : ((n + j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simpa using this

section ifac
variable [CharZero K]

theorem ifac_7 (n : ℕ) : (ifac n 7 : K) = ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (7:ℕ) + 1 = 8 from rfl]; push_cast; ring
theorem ifac_6 (n : ℕ) : (ifac n 6 : K) = ((n : K) + 7) * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (6:ℕ) + 1 = 7 from rfl, ifac_7]; push_cast; ring
theorem ifac_5 (n : ℕ) :
    (ifac n 5 : K) = ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (5:ℕ) + 1 = 6 from rfl, ifac_6]; push_cast; ring
theorem ifac_4 (n : ℕ) : (ifac n 4 : K) =
    ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (4:ℕ) + 1 = 5 from rfl, ifac_5]; push_cast; ring
theorem ifac_3 (n : ℕ) : (ifac n 3 : K) =
    ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (3:ℕ) + 1 = 4 from rfl, ifac_4]; push_cast; ring
theorem ifac_2 (n : ℕ) : (ifac n 2 : K) =
    ((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7) * ((n : K) + 8)
      * ifac n 8 := by
  rw [ifac_succ, show (2:ℕ) + 1 = 3 from rfl, ifac_3]; push_cast; ring
theorem ifac_1 (n : ℕ) : (ifac n 1 : K) =
    ((n : K) + 2) * ((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6) * ((n : K) + 7)
      * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (1:ℕ) + 1 = 2 from rfl, ifac_2]; push_cast; ring
theorem ifac_0 (n : ℕ) : (ifac n 0 : K) =
    ((n : K) + 1) * ((n : K) + 2) * ((n : K) + 3) * ((n : K) + 4) * ((n : K) + 5) * ((n : K) + 6)
      * ((n : K) + 7) * ((n : K) + 8) * ifac n 8 := by
  rw [ifac_succ, show (0:ℕ) + 1 = 1 from rfl, ifac_1]; push_cast; ring

/-- `mu n w = lam w * (|w|+1)! / (n+|w|+2)!`. -/
theorem mu_ifac (n : ℕ) (w : Word) :
    (mu n w : K) = lam w * ((w.length + 1).factorial : K) * ifac n (w.length + 2) := by
  unfold mu catMom ifac
  rw [show n + (w.length + 1) + 1 = n + (w.length + 2) by ring]
  ring

end ifac

/-- Evaluate concrete moment values `mu n w` (and `ifac` terms) in the normal form
`(polynomial in n) * ifac n 8`. -/
macro "b85_mu_eval" : tactic => `(tactic| (
  simp only [mu_ifac, lam, List.length_cons, List.length_nil, List.cons_append, List.nil_append,
    ifac_7, ifac_6, ifac_5, ifac_4, ifac_3, ifac_2, ifac_1, ifac_0]
  norm_num [Nat.factorial, ifac_7, ifac_6, ifac_5, ifac_4, ifac_3, ifac_2, ifac_1, ifac_0]))

end RK.B85
