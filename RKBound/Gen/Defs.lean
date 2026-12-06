module

public import RKBound.Peel

@[expose] public section

/-!
# Generalized schemes of Butcher (1975), Section 3: definitions (WP0)

Blueprint: `notes/butcher1975_blueprint.md` (§1.1, §1.3, §1.5, §2.3, §2.4, §4.1); interface table:
`notes/gen_interfaces.md`.

## Correspondence with Butcher's notation

Butcher's generalized scheme (3.1) "with s stages" has stages `2, …, s` only. Here the
**effective** stages are `0, …, N-1` with `N = s - 1`: Butcher's stage `i` is index `i - 2`.

| Butcher | Lean |
|---|---|
| `s` stages, order `p` | `N = s - 1` effective stages, `p` |
| `c_i`, `d_i`, `b_i` (`2 ≤ i ≤ s`) | `c (i-2)`, `d (i-2)`, `b (i-2)` (free vectors, `c` need not be `A 1`) |
| `a_{ij}` (`2 ≤ j < i ≤ s`) | `a (i-2) (j-2)`; only `j < i` is used (`mulA`) |
| `(m,n)`-order `p` (Def. 3.1) | `GOrd m n p N c d a b` |
| `Φ(t)` for `t = spine w ∈ T'` | `dot N b (actG a c w d)` (`b^T (w d)`) |
| `1/γ_{m,n}(spine w)` | `lamG m w * catMom n (|w| + m)` |
| `b^{(l)} = b a^l` | `bPow a N b l` |
| `d^{(l)} = a^l d` | `(mulA a)^[l] d` |
| row vector `b^T X` (`X` a word) | `lactG a c N X b` |
| degenerate (`c_2 = 0`, `c_s = 1`) | `Degen N c` |

A word `Z₁ ⋯ Zₗ` acts on column vectors as `Z₁ (Z₂ (⋯ (Zₗ v)))` (letter `A` = the matrix `a`,
letter `C` = multiplication by the free vector `c`), and on row vectors from the left:
`b^T Z₁ ⋯ Zₗ` = `lactG a c N (Z₁ :: ⋯) b` applies `Z₁` first.

Butcher requires `m ≥ 1`; here `m ∈ ℕ` (blueprint §1.3 remark (i), §7 item 8: this only
strengthens the statements, and the final theorem uses `m = 1`).

No `sorry` in this file.
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-! ## Words acting with a free vector `c` -/

/-- Componentwise product `(c ∘ v)_i = c_i v_i` (Butcher's `c d`, `c d^{(l)}`). -/
def mulCv (c v : Vec K) : Vec K := fun i => c i * v i

/-- Action of a word on a column vector, with the letter `C` acting by the **free** vector `c`
(not `nodes a`): `actG a c (A :: w) v = A (w v)`, `actG a c (C :: w) v = c ∘ (w v)`.
For `t = spine w ∈ T'`, Butcher's `Φ(t)` (recursion (3.2)-(3.5)) is `b^T (actG a c w d)`. -/
def actG (a : Tab K) (c : Vec K) : Word → Vec K → Vec K
  | [], v => v
  | Letter.A :: w, v => mulA a (actG a c w v)
  | Letter.C :: w, v => mulCv c (actG a c w v)

/-- Action of a word on a row vector over the first `N` stages: `lactG a c N w x = x^T w`,
read left to right (`x^T A = peelB a N x`, `x^T C = c ∘ x`). Used for Butcher's rows `b^T X`
of the matrices `U_1, U_2, U_3` (blueprint §2.4). -/
def lactG (a : Tab K) (c : Vec K) (N : ℕ) : Word → Vec K → Vec K
  | [], x => x
  | Letter.A :: w, x => lactG a c N w (peelB a N x)
  | Letter.C :: w, x => lactG a c N w (mulCv c x)

/-- `lamG m w`: the exact image of `d ↔ x^m/m!` under the word `w` is `lamG m w * x^(|w|+m)`
(`A` ↔ `∫₀ˣ`, `C` ↔ multiplication by `x`). With `catMom`, Butcher's (3.6) reads
`1/γ_{m,n}(spine w) = lamG m w * catMom n (|w| + m)` (blueprint §1.3, [checked]). -/
def lamG (m : ℕ) : Word → K
  | [] => 1 / (m.factorial : K)
  | Letter.A :: w => lamG m w / ((w.length : K) + m + 1)
  | Letter.C :: w => lamG m w

/-- **Butcher's Definition 3.1** (`(m,n)`-order `p`) for the generalized scheme with `N`
effective stages, free abscissae `c`, free starting vector `d`, coefficients `a`, weights `b`:
`b^T (w d) = lamG m w * catMom n (|w|+m)` for every word with `|w| + 2 ≤ p` (the trees of `T'`
of order `≤ p`; there is no condition for the one-vertex tree). -/
def GOrd (m n p N : ℕ) (c d : Vec K) (a : Tab K) (b : Vec K) : Prop :=
  ∀ w : Word, w.length + 2 ≤ p → dot N b (actG a c w d) = lamG m w * catMom n (w.length + m)

/-- Butcher's "generalized scheme of order `p`": `(m,n)`-order `p` for some `m, n ∈ ℕ`. -/
def GenOrder (p N : ℕ) (c d : Vec K) (a : Tab K) (b : Vec K) : Prop :=
  ∃ m n : ℕ, GOrd m n p N c d a b

/-- Degenerate scheme (Butcher §4): `c_2 = 0` and `c_s = 1`, i.e. `c 0 = 0` and `c (N-1) = 1`. -/
def Degen (N : ℕ) (c : Vec K) : Prop := c 0 = 0 ∧ c (N - 1) = 1

/-- Every generalized scheme with `N` effective stages (Butcher: `N+1` stages) and order `p`,
over `K`, is degenerate. -/
def AllDegen (K : Type*) [Field K] (N p : ℕ) : Prop :=
  ∀ (c d : Vec K) (a : Tab K) (b : Vec K), GenOrder p N c d a b → Degen N c

/-- No generalized scheme with `N` effective stages (Butcher: `N+1` stages) has order `p`. -/
def NoGen (K : Type*) [Field K] (N p : ℕ) : Prop :=
  ∀ (c d : Vec K) (a : Tab K) (b : Vec K), ¬ GenOrder p N c d a b

/-! ## Data transformations used by the reduction lemmas (blueprint §1.5) -/

/-- Shift a vector: `shV k v i = v (i + k)` (delete the first `k` stages). -/
def shV (k : ℕ) (v : Vec K) : Vec K := fun i => v (i + k)

/-- Shift a tableau: `shT k a i j = a (i + k) (j + k)` (delete the first `k` stages). -/
def shT (k : ℕ) (a : Tab K) : Tab K := fun i j => a (i + k) (j + k)

/-- Lemma 3.7 weights: `b (1 - c) / (n+1)`. -/
def weightB (c : Vec K) (n : ℕ) (b : Vec K) : Vec K := fun i => b i * (1 - c i) / ((n : K) + 1)

/-- Lemma 3.8 starting vector: `c d / (m+1)`. -/
def scaleD (c : Vec K) (m : ℕ) (d : Vec K) : Vec K := fun i => c i * d i / ((m : K) + 1)

/-- Iterated peeling weights `b^{(l)} = b a^l` (Lemma 3.4 applied `l` times to a scheme with `N`
effective stages): `bPow 0 = b`, `bPow (l+1) = peelB a (N-l) (bPow l)`. -/
def bPow (a : Tab K) (N : ℕ) (b : Vec K) : ℕ → Vec K
  | 0 => b
  | l + 1 => peelB a (N - l) (bPow a N b l)

/-- Abscissae of the generalized scheme obtained from an ordinary tableau by dropping its first
stage (Theorem 3.3, blueprint §1.4): `genC a i = nodes a (i+1)`; also used as `d`. The tableau
and weights are `shT 1 a`, `shV 1 b`. -/
def genC (a : Tab K) : Vec K := shV 1 (nodes a)

/-! ## Words `A^t`, `C^j` -/

/-- The word `A^t`. -/
abbrev wA (t : ℕ) : Word := List.replicate t Letter.A

/-- The word `C^j`. -/
abbrev wC (j : ℕ) : Word := List.replicate j Letter.C

/-! ## Butcher's matrices `U_k`, `V_k` (Theorem 4.3, blueprint §2.4, §2.6)

Rows of `U` are row vectors (`lactG`), columns of `V` are column vectors (`actG`); rows/columns
are split into the first `q` (suffix `q`, index `i` or `j`) and the last `r` (suffix `r`, index
`t`). All indices are 0-based. -/

/-- `δ d = c d - (m+1) A d` (Butcher's `c d - (m+1) d^{(1)}`). -/
def deltaV (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) : Vec K :=
  mulCv c d - ((m : K) + 1) • mulA a d

/-- `ε d = C A d - (m+2) A A d`. -/
def epsV (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) : Vec K :=
  actG a c [Letter.C, Letter.A] d - ((m : K) + 2) • actG a c [Letter.A, Letter.A] d

/-- `b^T β` with `β = A - A C - (n+2) A A`. -/
def betaRow (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) : Vec K :=
  lactG a c N [Letter.A] b - lactG a c N [Letter.A, Letter.C] b
    - ((n : K) + 2) • lactG a c N [Letter.A, Letter.A] b

/-- `b^T γ` with `γ = 1 - C - (n+1) A`. -/
def gammaRow (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) : Vec K :=
  b - lactG a c N [Letter.C] b - ((n : K) + 1) • lactG a c N [Letter.A] b

/-- Pair 1, row `i < q` of `U_1`: `b^T A C^i`. -/
def U1q (a : Tab K) (c : Vec K) (N : ℕ) (b : Vec K) (i : ℕ) : Vec K :=
  lactG a c N (Letter.A :: wC i) b

/-- Pair 1, row `q + t` of `U_1`: `b^T β A^t`. -/
def U1r (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) (t : ℕ) : Vec K :=
  lactG a c N (wA t) (betaRow a c N n b)

/-- Pair 1, column `j < q` of `V_1`: `C^j d`. -/
def V1q (a : Tab K) (c d : Vec K) (j : ℕ) : Vec K := actG a c (wC j) d

/-- Pair 1, column `q + t` of `V_1`: `A^t δ d`. -/
def V1r (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) : Vec K :=
  actG a c (wA t) (deltaV a c m d)

/-- Pairs 2 and 3, row `i < q` of `U_2 = U_3`: `b^T C^i`. -/
def U2q (a : Tab K) (c : Vec K) (N : ℕ) (b : Vec K) (i : ℕ) : Vec K := lactG a c N (wC i) b

/-- Pairs 2 and 3, row `q + t` of `U_2 = U_3`: `b^T γ A^t`. -/
def U2r (a : Tab K) (c : Vec K) (N n : ℕ) (b : Vec K) (t : ℕ) : Vec K :=
  lactG a c N (wA t) (gammaRow a c N n b)

/-- Pair 2, column `j < q` of `V_2`: `C^j A d`. -/
def V2q (a : Tab K) (c d : Vec K) (j : ℕ) : Vec K := actG a c (wC j ++ [Letter.A]) d

/-- Pair 2, column `q + t` of `V_2`: `A^t ε d`. -/
def V2r (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) : Vec K :=
  actG a c (wA t) (epsV a c m d)

/-- Pair 3, column `j < q` of `V_3`: `C^{j+1} d` (Butcher's `c^j d`, 1-based `j`). -/
def V3q (a : Tab K) (c d : Vec K) (j : ℕ) : Vec K := actG a c (wC (j + 1)) d

/-- Pair 3, column `q + t` of the **corrected** `V_3` (blueprint §2.6): `C δ d` for `t = 0`,
`A^{t+1} δ d` for `t ≥ 1` (Butcher printed `A^t δ d`, which does not work). -/
def V3r (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) : Vec K :=
  if t = 0 then mulCv c (deltaV a c m d) else actG a c (wA (t + 1)) (deltaV a c m d)

/-- Pivot positions of the columns `V3r t`: `0` for `t = 0`, `t + 1` for `t ≥ 1`. -/
def piv3 (t : ℕ) : ℕ := if t = 0 then 0 else t + 1

/-! ## Indices of Theorem 4.3 (blueprint §2.3)

With Butcher's `s = N + 1`: `q = ⌊(p-1)/2⌋`, `r = ⌊(s-q)/2⌋`, `e = (2r+3) - p` (truncated). -/

/-- `q = ⌊(p-1)/2⌋`. -/
def q43 (p : ℕ) : ℕ := (p - 1) / 2

/-- `r = ⌊(s-q)/2⌋` with `s = N + 1`. -/
def r43 (N p : ℕ) : ℕ := (N + 1 - q43 p) / 2

/-- `e = (2r+3) - p` (truncated); the rank of the undetermined part of the lower-right block. -/
def e43 (N p : ℕ) : ℕ := 2 * r43 N p + 3 - p

/-! ## The sequence `u` of Section 5 (blueprint §4.1) -/

/-- Butcher's `u_n`: `u 0 = 5`, `u (n+1) = ⌊(4 u_n + 2n + 3)/3⌋`. -/
def u : ℕ → ℕ
  | 0 => 5
  | n + 1 => (4 * u n + 2 * n + 3) / 3

/-! ## Definitional lemmas -/

@[simp] theorem mulCv_apply (c v : Vec K) (i : ℕ) : mulCv c v i = c i * v i := rfl
@[simp] theorem actG_nil (a : Tab K) (c v : Vec K) : actG a c [] v = v := rfl
@[simp] theorem actG_cons_A (a : Tab K) (c v : Vec K) (w : Word) :
    actG a c (Letter.A :: w) v = mulA a (actG a c w v) := rfl
@[simp] theorem actG_cons_C (a : Tab K) (c v : Vec K) (w : Word) :
    actG a c (Letter.C :: w) v = mulCv c (actG a c w v) := rfl
@[simp] theorem lactG_nil (a : Tab K) (c : Vec K) (N : ℕ) (x : Vec K) : lactG a c N [] x = x := rfl
@[simp] theorem lactG_cons_A (a : Tab K) (c : Vec K) (N : ℕ) (x : Vec K) (w : Word) :
    lactG a c N (Letter.A :: w) x = lactG a c N w (peelB a N x) := rfl
@[simp] theorem lactG_cons_C (a : Tab K) (c : Vec K) (N : ℕ) (x : Vec K) (w : Word) :
    lactG a c N (Letter.C :: w) x = lactG a c N w (mulCv c x) := rfl
@[simp] theorem lamG_nil (m : ℕ) : (lamG m [] : K) = 1 / (m.factorial : K) := rfl
@[simp] theorem lamG_cons_A (m : ℕ) (w : Word) :
    (lamG m (Letter.A :: w) : K) = lamG m w / ((w.length : K) + m + 1) := rfl
@[simp] theorem lamG_cons_C (m : ℕ) (w : Word) : (lamG m (Letter.C :: w) : K) = lamG m w := rfl
omit [Field K] in
@[simp] theorem shV_apply (k : ℕ) (v : Vec K) (i : ℕ) : shV k v i = v (i + k) := rfl
omit [Field K] in
@[simp] theorem shT_apply (k : ℕ) (a : Tab K) (i j : ℕ) : shT k a i j = a (i + k) (j + k) := rfl
@[simp] theorem weightB_apply (c : Vec K) (n : ℕ) (b : Vec K) (i : ℕ) :
    weightB c n b i = b i * (1 - c i) / ((n : K) + 1) := rfl
@[simp] theorem scaleD_apply (c : Vec K) (m : ℕ) (d : Vec K) (i : ℕ) :
    scaleD c m d i = c i * d i / ((m : K) + 1) := rfl
@[simp] theorem bPow_zero (a : Tab K) (N : ℕ) (b : Vec K) : bPow a N b 0 = b := rfl
@[simp] theorem bPow_succ (a : Tab K) (N : ℕ) (b : Vec K) (l : ℕ) :
    bPow a N b (l + 1) = peelB a (N - l) (bPow a N b l) := rfl
@[simp] theorem piv3_zero : piv3 0 = 0 := rfl
@[simp] theorem piv3_succ (t : ℕ) : piv3 (t + 1) = t + 2 := rfl
theorem V3r_zero (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) :
    V3r a c m d 0 = mulCv c (deltaV a c m d) := rfl
theorem V3r_succ (a : Tab K) (c : Vec K) (m : ℕ) (d : Vec K) (t : ℕ) :
    V3r a c m d (t + 1) = actG a c (wA (t + 2)) (deltaV a c m d) := rfl

theorem u_zero : u 0 = 5 := rfl
theorem u_one : u 1 = 7 := rfl
theorem u_two : u 2 = 11 := rfl
theorem u_three : u 3 = 17 := rfl
theorem u_succ (n : ℕ) : u (n + 1) = (4 * u n + 2 * n + 3) / 3 := rfl

/-- Lowering the order keeps `GOrd`. -/
theorem GOrd.mono {m n p p' N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}
    (h : GOrd m n p N c d a b) (hp : p' ≤ p) : GOrd m n p' N c d a b :=
  fun w hw => h w (hw.trans hp)

/-- Nonexistence implies (vacuous) degeneracy. -/
theorem allDegen_of_noGen {N p : ℕ} (h : NoGen K N p) : AllDegen K N p :=
  fun c d a b hG => absurd hG (h c d a b)

/-! ## Index facts of Theorem 4.3 (blueprint §2.3; all `omega`)

Hypotheses as in `thm43`: `5 ≤ p`, `p + 2 ≤ 2 (N+1)`, `2 (N+1) + 5 ≤ 3 p`. -/

section Index

variable {N p : ℕ}

theorem r43_pos (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (_h2 : 2 * (N + 1) + 5 ≤ 3 * p) :
    1 ≤ r43 N p := by
  unfold r43 q43; omega

theorem q43_bound (hp5 : 5 ≤ p) : 2 * q43 p + 1 ≤ p := by
  unfold q43; omega

theorem q43_pos (hp5 : 5 ≤ p) : 2 ≤ q43 p := by
  unfold q43; omega

theorem qr43_bound (hp5 : 5 ≤ p) (_h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p) :
    q43 p + r43 N p + 2 ≤ p := by
  unfold r43 q43; omega

theorem r43_le (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (_h2 : 2 * (N + 1) + 5 ≤ 3 * p) :
    r43 N p + 2 ≤ N := by
  unfold r43 q43; omega

theorem e43_le (hp5 : 5 ≤ p) (_h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p) :
    e43 N p ≤ 1 := by
  unfold e43 r43 q43; omega

theorem count43 (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p) :
    N - 1 + q43 p + e43 N p < 2 * (q43 p + r43 N p) := by
  unfold e43 r43 q43; omega

/-- The rows `t` of the lower-right block with `t + e < r` have all their entries determined:
`t + t' + 5 ≤ p` for every `t' < r`. -/
theorem lowerRight43 (_hp5 : 5 ≤ p) (_h1 : p + 2 ≤ 2 * (N + 1)) (_h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    {t t' : ℕ} (ht : t + e43 N p < r43 N p) (ht' : t' < r43 N p) : t + t' + 5 ≤ p := by
  unfold e43 at ht; unfold r43 q43 at *; omega

end Index

end RK

end
