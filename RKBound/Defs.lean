module

public import Mathlib

@[expose] public section

/-!
# Explicit Runge–Kutta tableaux, words, rooted caterpillar conditions

Conventions (0-based stages; the notes use 1-based stages):

* The coefficients lie in a field `K` (characteristic zero where divisions by integers occur);
  words and trees do not depend on `K`.
* A tableau is a function `a : ℕ → ℕ → K`. Only the entries `a i j` with `j < i` are ever used, so
  every tableau is explicit (strictly lower triangular) by construction, and the vectors `A v`,
  `c`, `w c` do not depend on the number of stages: `(A v) i = ∑ j < i, a i j * v j`.
* A method with `s` stages is a tableau together with weights `b : ℕ → K`; only `b i` with
  `i < s` is used (`∑ i ∈ range s`).
* A word is a list of letters `A`, `C`. The word `Z₁ ⋯ Zₗ` acts on `c` as `Z₁ (Z₂ (⋯ (Zₗ c)))`.
* The exact image `w·t` of a word (A ↦ integration from 0, C ↦ multiplication by t, applied to
  the polynomial `t`) is the monomial `lam w * t ^ (|w|+1)`.
* `IsG m p s a b` is the weighted rooted caterpillar system G(ω;p,s) in moment form, where `m k = ∫₀¹ ω t^k dt`:
  `b^T w c = lam w * m (|w|+1)` for every word with `|w| ≤ p - 2`.
* `catMom n k = k! / (n+k+1)!` are the moments of `ω = (1-t)^n / n!`, so `Cat n p s` is
  Cat_n(p,s) of the manuscripts (Sp_n(p,s) in `analysis/proof/NOTES.md`).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K]

/-- Letters of a word. -/
inductive Letter
  | A
  | C
  deriving DecidableEq, Repr

/-- Words in the letters `A`, `C`. -/
abbrev Word := List Letter

/-- A (strictly lower triangular) tableau: only `a i j` with `j < i` is used. -/
abbrev Tab (K : Type*) := ℕ → ℕ → K

/-- Vectors indexed by stages. -/
abbrev Vec (K : Type*) := ℕ → K

/-- `(A v)_i = ∑_{j<i} a_{ij} v_j`. -/
def mulA (a : Tab K) (v : Vec K) : Vec K := fun i => ∑ j ∈ range i, a i j * v j

/-- Abscissae `c_i = ∑_{j<i} a_{ij}` (`c = A 1`). -/
def nodes (a : Tab K) : Vec K := mulA a (fun _ => 1)

/-- `(C v)_i = c_i v_i`. -/
def mulC (a : Tab K) (v : Vec K) : Vec K := fun i => nodes a i * v i

/-- Action of a word on a vector. -/
def act (a : Tab K) : Word → Vec K → Vec K
  | [], v => v
  | Letter.A :: w, v => mulA a (act a w v)
  | Letter.C :: w, v => mulC a (act a w v)

/-- The vector `w c`. -/
def wvec (a : Tab K) (w : Word) : Vec K := act a w (nodes a)

/-- `w·t = lam w * t^(|w|+1)`. -/
def lam : Word → K
  | [] => 1
  | Letter.A :: w => lam w / (w.length + 2)
  | Letter.C :: w => lam w

/-- `b^T v` over the first `s` stages. -/
def dot (s : ℕ) (b v : Vec K) : K := ∑ i ∈ range s, b i * v i

/-- The weighted rooted caterpillar system G(ω;p,s) in moment form (`m k = ∫₀¹ ω t^k`). -/
def IsG (m : ℕ → K) (p s : ℕ) (a : Tab K) (b : Vec K) : Prop :=
  ∀ w : Word, w.length + 2 ≤ p → dot s b (wvec a w) = lam w * m (w.length + 1)

/-- Moments of `(1-t)^n / n!`: `∫₀¹ (1-t)^n/n! t^k dt = k!/(n+k+1)!`. -/
def catMom (n k : ℕ) : K := (k.factorial : K) / ((n + k + 1).factorial : K)

/-- Cat_n(p,s) (word conditions only). -/
def Cat (n p s : ℕ) (a : Tab K) (b : Vec K) : Prop := IsG (catMom n) p s a b

/-- F(n,p,s) over `K`: every point of Cat_n(p,s) has last node `c_s = 1` (0-based:
`nodes a (s-1) = 1`). -/
def F (K : Type*) [Field K] (n p s : ℕ) : Prop :=
  ∀ (a : Tab K) (b : Vec K), Cat n p s a b → nodes a (s - 1) = 1

/-! The notes' G(ω;p,s) (Sec. 0) contains only the word conditions `|w| ≤ p-2` (trees of order
2..p), not the order-1 condition `b^T 1 = ∫ ω`. Lemma Red does not preserve `b^T 1`, so the proofs
of (A), (B) work with the word-only system. The variants below add the order-1 condition; they
define *smaller* sets, so hypotheses stated with them are *weaker*. The main theorem is proved
from the weaker (`1`) versions. -/

/-- G(ω;p,s) together with the order-1 condition `b^T 1 = m 0`. -/
def IsG1 (m : ℕ → K) (p s : ℕ) (a : Tab K) (b : Vec K) : Prop :=
  IsG m p s a b ∧ dot s b (fun _ => 1) = m 0

/-- Cat_n(p,s) with the order-1 (mass) condition. -/
def Cat1 (n p s : ℕ) (a : Tab K) (b : Vec K) : Prop := IsG1 (catMom n) p s a b

/-- F(n,p,s) for the system with the order-1 condition (implied by `F n p s`). -/
def F1 (K : Type*) [Field K] (n p s : ℕ) : Prop :=
  ∀ (a : Tab K) (b : Vec K), Cat1 n p s a b → nodes a (s - 1) = 1

theorem F.toF1 {n p s : ℕ} (h : F K n p s) : F1 K n p s := fun a b hab => h a b hab.1

end RK

end
