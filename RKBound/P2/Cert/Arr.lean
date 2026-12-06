module

public import Mathlib

@[expose] public section

/-!
# Phase II part e: dense integer coefficient arrays with a verified evaluator

Polynomials with integer coefficients in up to three variables are nested lists (low degree
first): `P1 = List ℤ` (variable `n`), `P2 = List P1` (variable `x` over `P1`), `P3 = List P2`
(variable `y` over `P2`). `add`, `mul`, `neg` are computable; `eval` maps into any commutative ring
and is a ring homomorphism on these operations (`eval*_add`, `eval*_mul`). A certificate
`U*A + V*B = D` is checked by the kernel (`decide +kernel`) as `check2 U A V B D = true` (resp.
`check3`); `cert2`/`cert3` turn it into an identity in the target ring.

Copied from the prototype `lean/scripts/p2e_proto_arr_lib.lean` (blueprint
`notes/p2e_thmA_steps45_blueprint.md` E0.1), plus `eval1_cast` and `singleton_of_length`.
Used by the certificate files `RKBound/P2/ThmA/GeoCert*.lean` (generated, see `GeoElim.lean`).
-/

namespace RK.Cert


variable {R : Type*} [CommRing R]

/-! ## One variable -/

abbrev P1 := List ℤ

def add1 : P1 → P1 → P1
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q

def smul1 (a : ℤ) : P1 → P1
  | [] => []
  | b :: q => (a * b) :: smul1 a q

def mul1 : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)

def neg1 : P1 → P1
  | [] => []
  | a :: p => (-a) :: neg1 p

def isZero1 : P1 → Bool
  | [] => true
  | a :: p => a == 0 && isZero1 p

def eval1 (n : R) : P1 → R
  | [] => 0
  | a :: p => (a : R) + n * eval1 n p

@[simp] theorem eval1_nil (n : R) : eval1 n [] = 0 := rfl
@[simp] theorem eval1_cons (n : R) (a : ℤ) (p : P1) : eval1 n (a :: p) = (a : R) + n * eval1 n p := rfl

theorem eval1_add (n : R) : ∀ p q : P1, eval1 n (add1 p q) = eval1 n p + eval1 n q
  | [], q => by simp [add1]
  | a :: p, [] => by simp [add1]
  | a :: p, b :: q => by simp only [add1, eval1_cons, eval1_add n p q]; push_cast; ring

theorem eval1_smul (n : R) (a : ℤ) : ∀ q : P1, eval1 n (smul1 a q) = a * eval1 n q
  | [] => by simp [smul1]
  | b :: q => by simp only [smul1, eval1_cons, eval1_smul n a q]; push_cast; ring

theorem eval1_mul (n : R) : ∀ p q : P1, eval1 n (mul1 p q) = eval1 n p * eval1 n q
  | [], q => by simp [mul1]
  | a :: p, q => by
    simp only [mul1, eval1_add, eval1_smul, eval1_cons, eval1_mul n p q]; push_cast; ring

theorem eval1_neg (n : R) : ∀ p : P1, eval1 n (neg1 p) = - eval1 n p
  | [] => by simp [neg1]
  | a :: p => by simp only [neg1, eval1_cons, eval1_neg n p]; push_cast; ring

theorem eval1_of_isZero (n : R) : ∀ p : P1, isZero1 p = true → eval1 n p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZero1, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, eval1_of_isZero n p h.2]

/-! ## Two variables (`x` over `P1`) -/

abbrev P2 := List P1

def add2 : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q

def smul2 (a : P1) : P2 → P2
  | [] => []
  | b :: q => mul1 a b :: smul2 a q

def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add2 (smul2 a q) ([] :: mul2 p q)

def neg2 : P2 → P2
  | [] => []
  | a :: p => neg1 a :: neg2 p

def isZero2 : P2 → Bool
  | [] => true
  | a :: p => isZero1 a && isZero2 p

def eval2 (n x : R) : P2 → R
  | [] => 0
  | a :: p => eval1 n a + x * eval2 n x p

@[simp] theorem eval2_nil (n x : R) : eval2 n x [] = 0 := rfl
@[simp] theorem eval2_cons (n x : R) (a : P1) (p : P2) :
    eval2 n x (a :: p) = eval1 n a + x * eval2 n x p := rfl

theorem eval2_add (n x : R) : ∀ p q : P2, eval2 n x (add2 p q) = eval2 n x p + eval2 n x q
  | [], q => by simp [add2]
  | a :: p, [] => by simp [add2]
  | a :: p, b :: q => by simp only [add2, eval2_cons, eval1_add, eval2_add n x p q]; ring

theorem eval2_smul (n x : R) (a : P1) : ∀ q : P2, eval2 n x (smul2 a q) = eval1 n a * eval2 n x q
  | [] => by simp [smul2]
  | b :: q => by simp only [smul2, eval2_cons, eval1_mul, eval2_smul n x a q]; ring

theorem eval2_mul (n x : R) : ∀ p q : P2, eval2 n x (mul2 p q) = eval2 n x p * eval2 n x q
  | [], q => by simp [mul2]
  | a :: p, q => by
    simp only [mul2, eval2_add, eval2_smul, eval2_cons, eval1_nil, eval2_mul n x p q]; ring

theorem eval2_neg (n x : R) : ∀ p : P2, eval2 n x (neg2 p) = - eval2 n x p
  | [] => by simp [neg2]
  | a :: p => by simp only [neg2, eval2_cons, eval1_neg, eval2_neg n x p]; ring

theorem eval2_of_isZero (n x : R) : ∀ p : P2, isZero2 p = true → eval2 n x p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZero2, Bool.and_eq_true] at h
    simp [eval1_of_isZero n a h.1, eval2_of_isZero n x p h.2]

/-- A Bezout certificate `U*A + V*B = D` checked by evaluation of the arrays. -/
def check2 (U A V B D : P2) : Bool := isZero2 (add2 (add2 (mul2 U A) (mul2 V B)) (neg2 D))

theorem cert2 (n x : R) (U A V B D : P2) (h : check2 U A V B D = true) :
    eval2 n x U * eval2 n x A + eval2 n x V * eval2 n x B = eval2 n x D := by
  have := eval2_of_isZero n x _ h
  rw [eval2_add, eval2_add, eval2_mul, eval2_mul, eval2_neg] at this
  linear_combination this

/-- The usual consequence: if `A = B = 0` then `D = 0`. -/
theorem cert2_zero (n x : R) (U A V B D : P2) (h : check2 U A V B D = true)
    (hA : eval2 n x A = 0) (hB : eval2 n x B = 0) : eval2 n x D = 0 := by
  rw [← cert2 n x U A V B D h, hA, hB]; ring

/-! ## Three variables (`y` over `P2`) -/

abbrev P3 := List P2

def add3 : P3 → P3 → P3
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add2 a b :: add3 p q

def smul3 (a : P2) : P3 → P3
  | [] => []
  | b :: q => mul2 a b :: smul3 a q

def mul3 : P3 → P3 → P3
  | [], _ => []
  | a :: p, q => add3 (smul3 a q) ([] :: mul3 p q)

def neg3 : P3 → P3
  | [] => []
  | a :: p => neg2 a :: neg3 p

def isZero3 : P3 → Bool
  | [] => true
  | a :: p => isZero2 a && isZero3 p

def eval3 (n x y : R) : P3 → R
  | [] => 0
  | a :: p => eval2 n x a + y * eval3 n x y p

@[simp] theorem eval3_nil (n x y : R) : eval3 n x y [] = 0 := rfl
@[simp] theorem eval3_cons (n x y : R) (a : P2) (p : P3) :
    eval3 n x y (a :: p) = eval2 n x a + y * eval3 n x y p := rfl

theorem eval3_add (n x y : R) : ∀ p q : P3, eval3 n x y (add3 p q) = eval3 n x y p + eval3 n x y q
  | [], q => by simp [add3]
  | a :: p, [] => by simp [add3]
  | a :: p, b :: q => by simp only [add3, eval3_cons, eval2_add, eval3_add n x y p q]; ring

theorem eval3_smul (n x y : R) (a : P2) : ∀ q : P3, eval3 n x y (smul3 a q) = eval2 n x a * eval3 n x y q
  | [] => by simp [smul3]
  | b :: q => by simp only [smul3, eval3_cons, eval2_mul, eval3_smul n x y a q]; ring

theorem eval3_mul (n x y : R) : ∀ p q : P3, eval3 n x y (mul3 p q) = eval3 n x y p * eval3 n x y q
  | [], q => by simp [mul3]
  | a :: p, q => by
    simp only [mul3, eval3_add, eval3_smul, eval3_cons, eval2_nil, eval3_mul n x y p q]; ring

theorem eval3_neg (n x y : R) : ∀ p : P3, eval3 n x y (neg3 p) = - eval3 n x y p
  | [] => by simp [neg3]
  | a :: p => by simp only [neg3, eval3_cons, eval2_neg, eval3_neg n x y p]; ring

theorem eval3_of_isZero (n x y : R) : ∀ p : P3, isZero3 p = true → eval3 n x y p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [isZero3, Bool.and_eq_true] at h
    simp [eval2_of_isZero n x a h.1, eval3_of_isZero n x y p h.2]

def check3 (U A V B D : P3) : Bool := isZero3 (add3 (add3 (mul3 U A) (mul3 V B)) (neg3 D))

theorem cert3 (n x y : R) (U A V B D : P3) (h : check3 U A V B D = true) :
    eval3 n x y U * eval3 n x y A + eval3 n x y V * eval3 n x y B = eval3 n x y D := by
  have := eval3_of_isZero n x y _ h
  rw [eval3_add, eval3_add, eval3_mul, eval3_mul, eval3_neg] at this
  linear_combination this

/-- A polynomial in `n, x` viewed as a polynomial in `n, x, y` of degree 0 in `y`. -/
theorem eval3_const (n x y : R) (a : P2) : eval3 n x y [a] = eval2 n x a := by simp


/-- Evaluation at a natural number commutes with the cast from `ℤ`. -/
theorem eval1_cast (n : ℕ) (p : P1) : eval1 (n : R) p = ((eval1 (n : ℤ) p : ℤ) : R) := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]

/-- A list of length one is a singleton (used to read off a `P2` that is constant in `x`). -/
theorem singleton_of_length (l : P2) (h : l.length = 1) : l = [l.headD []] := by
  match l, h with
  | [_], _ => rfl

end RK.Cert
