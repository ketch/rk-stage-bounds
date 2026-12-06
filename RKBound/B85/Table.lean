module

public import RKBound.B85.CaseData

@[expose] public section

/-!
# Butcher (1985): Table 2.1 and the case hypotheses (shared definitions)

Interfaces for the parallel formalization of `¬ Cat n 8 10` (blueprint
`notes/butcher1985_blueprint.md`, §3-§4; interface notes `notes/b85_interfaces.md`).
Stages are 0-based in Lean; docstrings use Butcher's 1-based names (`c4 = nodes a 3`,
`B7 = Bv 6`, `a76 = a 6 5`, `D4 = Dv 3`, ...).

## Contents

* `mid1` … `mid28`: the middle operators `M` of the rows `W_m = B^T M D` of Table 2.1 (with the
  corrected readings of rows 13, 16, 18, 20, 21, blueprint §3). Shift parameters are free scalars;
  the index layer uses them at the nodes.
* `Y1` … `Y28`: the column `Y_m`, as functions of a moment sequence `U : ℕ → K` (`uu`, `ubar` or
  `util` of the left vector) and `R, S` (or `R̄, S̄`); rows with `b` on the left (9, 13, 18) take
  `n` and use `ifac n j = 1/(n+j)!`.
* `X1` … `X8`, `X20` … `X28`: the column `X_m` (index layer) for the rows where it is not `0`,
  after the zero patterns `B_8 = B_9 = B_10 = 0`, `D_1 = D_2 = D_3 = 0` (and `B̄_7 = 0`,
  `D̄_4 = 0` where stated).
* `Mbil`: Butcher's matrix `M` of (3.1)-(3.3) as a bilinear form, and `Y_bil1` … `Y_bil3`
  (proved): `Y1Y2 - Y3Y4`, `Y1Y5 - Y3Y6`, `Y1Y7 - Y6Y8` are values of `Mbil` (any `U`).
* `Pt K`: a point of `Cat n 8 10` with its B-case and D-case; abbreviations `x.P`, `x.Q`, `x.R`,
  `x.S`, `x.u k`, `x.c4` … `x.c10`, `x.Bv`, `x.Dv`, `x.dl` (Butcher's `D = u1² - u0u2`),
  `x.NP` (`N`), `x.KR` (`K`), `x.V`, `x.W2`.
* `Pt.Hyp0` … `Pt.Hyp16`: the hypotheses of Butcher's cases 0-16 (blueprint §4).
* `Pt.kB_eq_F` (proved): if `PQ = 0` and none of `c8, c9, c10` is `1`, the B-case is F.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-! ## Middle operators of Table 2.1 -/

section mids

/-- Row 1: `A³`. -/
def mid1 : Op K := oA ⋆ oA ⋆ oA
/-- Row 2: `A (C - c6)(C - c4)`. -/
def mid2 (c4 c6 : K) : Op K := oA ⋆ osh c6 ⋆ osh c4
/-- Row 3: `A² (C - c4)`. -/
def mid3 (c4 : K) : Op K := oA ⋆ oA ⋆ osh c4
/-- Row 4: `A (C - c6) A`. -/
def mid4 (c6 : K) : Op K := oA ⋆ osh c6 ⋆ oA
/-- Row 5: `(C - c7) A (C - c4)`. -/
def mid5 (c4 c7 : K) : Op K := osh c7 ⋆ oA ⋆ osh c4
/-- Row 6: `(C - c7) A²`. -/
def mid6 (c7 : K) : Op K := osh c7 ⋆ oA ⋆ oA
/-- Row 7: `(C - c7)(C - c5) A`. -/
def mid7 (c5 c7 : K) : Op K := osh c7 ⋆ osh c5 ⋆ oA
/-- Row 8: `A (C - c5) A`. -/
def mid8 (c5 : K) : Op K := oA ⋆ osh c5 ⋆ oA
/-- Row 9 (left vector `b`): `A³ (C - c6)(C - c4)`. -/
def mid9 (c4 c6 : K) : Op K := oA ⋆ oA ⋆ oA ⋆ osh c6 ⋆ osh c4
/-- Row 10: `(C - c6)(C - c4)`. -/
def mid10 (c4 c6 : K) : Op K := osh c6 ⋆ osh c4
/-- Row 11 (right vector `c`): `(C - c6)(C - c4) A²`. -/
def mid11 (c4 c6 : K) : Op K := osh c6 ⋆ osh c4 ⋆ oA ⋆ oA
/-- Row 12 (right vector `c`): `(C - c6) A³`. -/
def mid12 (c6 : K) : Op K := osh c6 ⋆ oA ⋆ oA ⋆ oA
/-- Row 13 (left vector `b`, corrected reading): `A³ (C - c6) A`. -/
def mid13 (c6 : K) : Op K := oA ⋆ oA ⋆ oA ⋆ osh c6 ⋆ oA
/-- Row 14: `A (C - c6)(C - c5)`. -/
def mid14 (c5 c6 : K) : Op K := oA ⋆ osh c6 ⋆ osh c5
/-- Row 15: `A (C - c5)`. -/
def mid15 (c5 : K) : Op K := oA ⋆ osh c5
/-- Row 16 (left vector `B`, corrected reading): `(C - c5) A`. -/
def mid16 (c5 : K) : Op K := osh c5 ⋆ oA
/-- Row 17 (right vector `c`): `A (C - c4) A²`. -/
def mid17 (c4 : K) : Op K := oA ⋆ osh c4 ⋆ oA ⋆ oA
/-- Row 18 (left vector `b`, corrected reading `A⁴`): `A⁴ (C - c4)`. -/
def mid18 (c4 : K) : Op K := oA ⋆ oA ⋆ oA ⋆ oA ⋆ osh c4
/-- Row 19: `(C - c6)(C - c4) A`. -/
def mid19 (c4 c6 : K) : Op K := osh c6 ⋆ osh c4 ⋆ oA
/-- Row 20 (left vector `B̃`): `A³`. -/
def mid20 : Op K := oA ⋆ oA ⋆ oA
/-- Row 21 (left vector `B̃`): `A (C - c5) A`. -/
def mid21 (c5 : K) : Op K := oA ⋆ osh c5 ⋆ oA
/-- Row 22 (left vector `B̄`): `A²`. -/
def mid22 : Op K := oA ⋆ oA
/-- Row 23 (left vector `B̄`): `A (C - c4)`. -/
def mid23 (c4 : K) : Op K := oA ⋆ osh c4
/-- Row 24 (right vector `D̄`): `A²`. -/
def mid24 : Op K := oA ⋆ oA
/-- Row 25 (right vector `D̄`): `(C - c7) A`. -/
def mid25 (c7 : K) : Op K := osh c7 ⋆ oA
/-- Row 26 (left vector `B̄`): `(C - c5) A`. -/
def mid26 (c5 : K) : Op K := osh c5 ⋆ oA
/-- Row 27 (right vector `D̄`): `A (C - c6)`. -/
def mid27 (c6 : K) : Op K := oA ⋆ osh c6
/-- Row 28 (left `B̄`, right `D̄`): `A`. -/
def mid28 : Op K := oA

end mids

/-! ## The column `Y` (moment layer, p. 527)

`U` is the moment sequence of the left vector (`U k = u_k`, `ū_k` or `ũ_k`), `R, S` (or `R̄, S̄`)
the scalars of the right vector. -/

section Ycol
variable (U : ℕ → K)

/-- `Y1 = u0 R + u1 S`. -/
def Y1 (R S : K) : K := U 0 * R + U 1 * S
/-- `Y2 = (12u0R+6u1S) - (c4+c6)(3u1R+2u2S) + c4c6(u2R+u3S)`. -/
def Y2 (R S c4 c6 : K) : K :=
  (12 * U 0 * R + 6 * U 1 * S) - (c4 + c6) * (3 * U 1 * R + 2 * U 2 * S)
    + c4 * c6 * (U 2 * R + U 3 * S)
/-- `Y3 = (3u0R+2u1S) - c4(u1R+u2S)`. -/
def Y3 (R S c4 : K) : K := (3 * U 0 * R + 2 * U 1 * S) - c4 * (U 1 * R + U 2 * S)
/-- `Y4 = (4u0R+3u1S) - c6(u1R+u2S)`. -/
def Y4 (R S c6 : K) : K := (4 * U 0 * R + 3 * U 1 * S) - c6 * (U 1 * R + U 2 * S)
/-- `Y5 = (15u0R+8u1S) - c4(4u1R+3u2S) - c7(3u1R+2u2S) + c4c7(u2R+u3S)`. -/
def Y5 (R S c4 c7 : K) : K :=
  (15 * U 0 * R + 8 * U 1 * S) - c4 * (4 * U 1 * R + 3 * U 2 * S)
    - c7 * (3 * U 1 * R + 2 * U 2 * S) + c4 * c7 * (U 2 * R + U 3 * S)
/-- `Y6 = (5u0R+4u1S) - c7(u1R+u2S)`. -/
def Y6 (R S c7 : K) : K := (5 * U 0 * R + 4 * U 1 * S) - c7 * (U 1 * R + U 2 * S)
/-- `Y7 = (20u0R+12u1S) - (c5+c7)(4u1R+3u2S) + c5c7(u2R+u3S)`. -/
def Y7 (R S c5 c7 : K) : K :=
  (20 * U 0 * R + 12 * U 1 * S) - (c5 + c7) * (4 * U 1 * R + 3 * U 2 * S)
    + c5 * c7 * (U 2 * R + U 3 * S)
/-- `Y8 = (4u0R+3u1S) - c5(u1R+u2S)`. -/
def Y8 (R S c5 : K) : K := (4 * U 0 * R + 3 * U 1 * S) - c5 * (U 1 * R + U 2 * S)
/-- `Y10 = (12u1R+6u2S) - (c4+c6)(3u2R+2u3S) + c4c6(u3R+u4S)`. -/
def Y10 (R S c4 c6 : K) : K :=
  (12 * U 1 * R + 6 * U 2 * S) - (c4 + c6) * (3 * U 2 * R + 2 * U 3 * S)
    + c4 * c6 * (U 3 * R + U 4 * S)
/-- `Y11 = 20u0 - 4(c4+c6)u1 + c4c6u2` (right vector `c`). -/
def Y11 (c4 c6 : K) : K := 20 * U 0 - (c4 + c6) * 4 * U 1 + c4 * c6 * U 2
/-- `Y12 = 5u0 - c6u1` (right vector `c`). -/
def Y12 (c6 : K) : K := 5 * U 0 - c6 * U 1
/-- `Y14 = (12u0R+6u1S) - (c5+c6)(3u1R+2u2S) + c5c6(u2R+u3S)`. -/
def Y14 (R S c5 c6 : K) : K :=
  (12 * U 0 * R + 6 * U 1 * S) - (c5 + c6) * (3 * U 1 * R + 2 * U 2 * S)
    + c5 * c6 * (U 2 * R + U 3 * S)
/-- `Y15 = (3u1R+2u2S) - c5(u2R+u3S)`. -/
def Y15 (R S c5 : K) : K := (3 * U 1 * R + 2 * U 2 * S) - c5 * (U 2 * R + U 3 * S)
/-- `Y16 = (4u1R+3u2S) - c5(u2R+u3S)`. -/
def Y16 (R S c5 : K) : K := (4 * U 1 * R + 3 * U 2 * S) - c5 * (U 2 * R + U 3 * S)
/-- `Y17 = 4u0 - c4u1` (right vector `c`). -/
def Y17 (c4 : K) : K := 4 * U 0 - c4 * U 1
/-- `Y19 = (20u0R+12u1S) - (c4+c6)(4u1R+3u2S) + c4c6(u2R+u3S)`. -/
def Y19 (R S c4 c6 : K) : K :=
  (20 * U 0 * R + 12 * U 1 * S) - (c4 + c6) * (4 * U 1 * R + 3 * U 2 * S)
    + c4 * c6 * (U 2 * R + U 3 * S)
/-- `Y20 = ũ0R + ũ1S` (same formula as `Y1`; `U = util`). -/
def Y20 (R S : K) : K := U 0 * R + U 1 * S
/-- `Y21 = (4ũ0R+3ũ1S) - c5(ũ1R+ũ2S)` (formula of `Y8`; `U = util`). -/
def Y21 (R S c5 : K) : K := (4 * U 0 * R + 3 * U 1 * S) - c5 * (U 1 * R + U 2 * S)
/-- `Y22 = ū0R + ū1S` (formula of `Y1`; `U = ubar`). -/
def Y22 (R S : K) : K := U 0 * R + U 1 * S
/-- `Y23 = (3ū0R+2ū1S) - c4(ū1R+ū2S)` (formula of `Y3`; `U = ubar`). -/
def Y23 (R S c4 : K) : K := (3 * U 0 * R + 2 * U 1 * S) - c4 * (U 1 * R + U 2 * S)
/-- `Y24 = u0 + u1R̄ + u2S̄` (right vector `D̄`). -/
def Y24 (Rb Sb : K) : K := U 0 + U 1 * Rb + U 2 * Sb
/-- `Y25 = (5u0+4u1R̄+3u2S̄) - c7(u1+u2R̄+u3S̄)`. -/
def Y25 (Rb Sb c7 : K) : K :=
  (5 * U 0 + 4 * U 1 * Rb + 3 * U 2 * Sb) - c7 * (U 1 + U 2 * Rb + U 3 * Sb)
/-- `Y26 = (4ū0R+3ū1S) - c5(ū1R+ū2S)` (formula of `Y8`; `U = ubar`). -/
def Y26 (R S c5 : K) : K := (4 * U 0 * R + 3 * U 1 * S) - c5 * (U 1 * R + U 2 * S)
/-- `Y27 = (4u0+3u1R̄+2u2S̄) - c6(u1+u2R̄+u3S̄)`. -/
def Y27 (Rb Sb c6 : K) : K :=
  (4 * U 0 + 3 * U 1 * Rb + 2 * U 2 * Sb) - c6 * (U 1 + U 2 * Rb + U 3 * Sb)
/-- `Y28 = ū0 + ū1R̄ + ū2S̄` (`U = ubar`, right vector `D̄`). -/
def Y28 (Rb Sb : K) : K := U 0 + U 1 * Rb + U 2 * Sb

end Ycol

/-- `Y9 = 12R/(8+n)! + 6S/(7+n)! - (c4+c6)(3R/(7+n)! + 2S/(6+n)!) + c4c6(R/(6+n)! + S/(5+n)!)`
(left vector `b`). -/
def Y9 (n : ℕ) (R S c4 c6 : K) : K :=
  (12 * R * ifac n 8 + 6 * S * ifac n 7) - (c4 + c6) * (3 * R * ifac n 7 + 2 * S * ifac n 6)
    + c4 * c6 * (R * ifac n 6 + S * ifac n 5)
/-- `Y13 = 4R/(8+n)! + 3S/(7+n)! - c6(R/(7+n)! + S/(6+n)!)` (left vector `b`). -/
def Y13 (n : ℕ) (R S c6 : K) : K :=
  (4 * R * ifac n 8 + 3 * S * ifac n 7) - c6 * (R * ifac n 7 + S * ifac n 6)
/-- `Y18 = 3R/(8+n)! + 2S/(7+n)! - c4(R/(7+n)! + S/(6+n)!)` (left vector `b`). -/
def Y18 (n : ℕ) (R S c4 : K) : K :=
  (3 * R * ifac n 8 + 2 * S * ifac n 7) - c4 * (R * ifac n 7 + S * ifac n 6)

/-! ## The column `X` (index layer, p. 526)

0-based: `B6 = Bv 5`, `B7 = Bv 6`, `a76 = a 6 5`, `a65 = a 5 4`, `a54 = a 4 3`, `a_i5 = a i 4`,
`D4 = Dv 3`, `D5 = Dv 4`, `c_k = nodes a (k-1)`. `Σ_j a6j Dj = a 5 3 * Dv 3 + a 5 4 * Dv 4`
(as `D_1 = D_2 = D_3 = 0`). -/

section Xcol
variable (a : Tab K) (Bv Dv : Vec K)

/-- `X1 = B7 a76 a65 a54 D4`. -/
def X1 : K := Bv 6 * a 6 5 * a 5 4 * a 4 3 * Dv 3
/-- `X2 = (B6 a65 + B7 a75)(c5-c4)(c5-c6) D5`. -/
def X2 : K :=
  (Bv 5 * a 5 4 + Bv 6 * a 6 4) * (nodes a 4 - nodes a 3) * (nodes a 4 - nodes a 5) * Dv 4
/-- `X3 = B7 a76 a65 (c5-c4) D5`. -/
def X3 : K := Bv 6 * a 6 5 * a 5 4 * (nodes a 4 - nodes a 3) * Dv 4
/-- `X4 = (B6 a65 + B7 a75)(c5-c6) a54 D4`. -/
def X4 : K := (Bv 5 * a 5 4 + Bv 6 * a 6 4) * (nodes a 4 - nodes a 5) * a 4 3 * Dv 3
/-- `X5 = B6 (c6-c7) a65 (c5-c4) D5`. -/
def X5 : K := Bv 5 * (nodes a 5 - nodes a 6) * a 5 4 * (nodes a 4 - nodes a 3) * Dv 4
/-- `X6 = B6 (c6-c7) a65 a54 D4`. -/
def X6 : K := Bv 5 * (nodes a 5 - nodes a 6) * a 5 4 * a 4 3 * Dv 3
/-- `X7 = B6 (c6-c7)(c6-c5) Σ_j a6j Dj`. -/
def X7 : K :=
  Bv 5 * (nodes a 5 - nodes a 6) * (nodes a 5 - nodes a 4) * (a 5 3 * Dv 3 + a 5 4 * Dv 4)
/-- `X8 = B7 a76 (c6-c5) Σ_j a6j Dj`. -/
def X8 : K := Bv 6 * a 6 5 * (nodes a 5 - nodes a 4) * (a 5 3 * Dv 3 + a 5 4 * Dv 4)
/-- `X20 = B̃7 a76 a65 a54 D4` (formula of `X1`). -/
def X20 : K := Bv 6 * a 6 5 * a 5 4 * a 4 3 * Dv 3
/-- `X21 = B̃7 a76 (c6-c5) Σ_j a6j Dj` (formula of `X8`). -/
def X21 : K := Bv 6 * a 6 5 * (nodes a 5 - nodes a 4) * (a 5 3 * Dv 3 + a 5 4 * Dv 4)
/-- `X22 = B̄6 a65 a54 D4` (needs `B̄7 = 0`, i.e. `c7 = 1`). -/
def X22 : K := Bv 5 * a 5 4 * a 4 3 * Dv 3
/-- `X23 = B̄6 a65 (c5-c4) D5` (needs `B̄7 = 0`). -/
def X23 : K := Bv 5 * a 5 4 * (nodes a 4 - nodes a 3) * Dv 4
/-- `X24 = B7 a76 a65 D̄5` (needs `D̄4 = 0`, i.e. `c4 = 0`). -/
def X24 : K := Bv 6 * a 6 5 * a 5 4 * Dv 4
/-- `X25 = B6 (c6-c7) a65 D̄5` (needs `D̄4 = 0`). -/
def X25 : K := Bv 5 * (nodes a 5 - nodes a 6) * a 5 4 * Dv 4
/-- `X26 = B̄6 (c6-c5) Σ_j a6j Dj` (needs `B̄7 = 0`). -/
def X26 : K := Bv 5 * (nodes a 5 - nodes a 4) * (a 5 3 * Dv 3 + a 5 4 * Dv 4)
/-- `X27 = (B6 a65 + B7 a75)(c5-c6) D̄5` (needs `D̄4 = 0`). -/
def X27 : K := (Bv 5 * a 5 4 + Bv 6 * a 6 4) * (nodes a 4 - nodes a 5) * Dv 4
/-- `X28 = B̄6 a65 D̄5` (needs `B̄7 = 0`, `D̄4 = 0`). -/
def X28 : K := Bv 5 * a 5 4 * Dv 4

end Xcol

/-! ## Butcher's matrix `M` of (3.1)-(3.3) -/

/-- `[1 x] M [1 y]^T` with Butcher's `M` (p. 528) built from `u0..u3 = U 0 .. U 3`:
`M11 = u0u1RS`, `M12 = (u0u2-u1²)RS`, `M21 = u0u1R² + 2u0u2RS + u1u2S²`,
`M22 = (u0u2-u1²)R² + (u0u3-u1u2)RS + (u1u3-u2²)S²`. -/
def Mbil (U : ℕ → K) (R S x y : K) : K :=
  U 0 * U 1 * R * S + y * ((U 0 * U 2 - U 1 ^ 2) * R * S)
    + x * (U 0 * U 1 * R ^ 2 + 2 * U 0 * U 2 * R * S + U 1 * U 2 * S ^ 2)
    + x * y * ((U 0 * U 2 - U 1 ^ 2) * R ^ 2 + (U 0 * U 3 - U 1 * U 2) * R * S
      + (U 1 * U 3 - U 2 ^ 2) * S ^ 2)

/-- (3.1): `Y1Y2 - Y3Y4 = [1 c4] M [1 c6]^T` (identity in `U`). -/
theorem Y_bil1 (U : ℕ → K) (R S c4 c6 : K) :
    Y1 U R S * Y2 U R S c4 c6 - Y3 U R S c4 * Y4 U R S c6 = Mbil U R S c4 c6 := by
  unfold Y1 Y2 Y3 Y4 Mbil; ring

/-- (3.2): `Y1Y5 - Y3Y6 = [1 c4] M [1 c7]^T`. -/
theorem Y_bil2 (U : ℕ → K) (R S c4 c7 : K) :
    Y1 U R S * Y5 U R S c4 c7 - Y3 U R S c4 * Y6 U R S c7 = Mbil U R S c4 c7 := by
  unfold Y1 Y5 Y3 Y6 Mbil; ring

/-- (3.3): `Y1Y7 - Y6Y8 = [1 c5] M [1 c7]^T`. -/
theorem Y_bil3 (U : ℕ → K) (R S c5 c7 : K) :
    Y1 U R S * Y7 U R S c5 c7 - Y6 U R S c7 * Y8 U R S c5 = Mbil U R S c5 c7 := by
  unfold Y1 Y7 Y6 Y8 Mbil; ring

/-! ## A point with its cases -/

/-- A point of `Cat n 8 10` together with a B-case and a D-case that hold for it. -/
structure Pt (K : Type*) [Field K] where
  /-- Butcher's `n`. -/
  n : ℕ
  /-- The tableau. -/
  a : Tab K
  /-- The weights. -/
  b : Vec K
  /-- The B-case (A-F). -/
  kB : BCase
  /-- The D-case (a-c). -/
  kD : DCase
  /-- All conditions (1.3). -/
  cat : Cat n 8 10 a b
  /-- The B-case holds. -/
  hkB : kB.Hyp n a b
  /-- The D-case holds. -/
  hkD : kD.Hyp a

namespace Pt

variable (x : Pt K)

/-- The left case data `B^T = b^T L`. -/
abbrev B : LCase K := x.kB.data x.n x.a x.b
/-- The right case data `D = L c`. -/
abbrev D : RCase K := x.kD.data x.a
/-- Butcher's `P`. -/
abbrev P : K := x.B.P
/-- Butcher's `Q`. -/
abbrev Q : K := x.B.Q
/-- Butcher's `R`. -/
abbrev R : K := x.D.R
/-- Butcher's `S`. -/
abbrev S : K := x.D.S
/-- Butcher's `u_k = P/(8-k+n)! + Q/(7-k+n)!`. -/
abbrev u (k : ℕ) : K := uu x.n x.P x.Q k
/-- The vector `B` (index layer). -/
abbrev Bv : Vec K := Bvec x.a x.b x.B
/-- The vector `D` (index layer). -/
abbrev Dv : Vec K := Dvec x.a x.D
/-- `c4` (Butcher, 1-based) `= nodes a 3`. -/
abbrev c4 : K := nodes x.a 3
/-- `c5 = nodes a 4`. -/
abbrev c5 : K := nodes x.a 4
/-- `c6 = nodes a 5`. -/
abbrev c6 : K := nodes x.a 5
/-- `c7 = nodes a 6`. -/
abbrev c7 : K := nodes x.a 6
/-- `c8 = nodes a 7`. -/
abbrev c8 : K := nodes x.a 7
/-- `c9 = nodes a 8`. -/
abbrev c9 : K := nodes x.a 8
/-- `c10 = nodes a 9`. -/
abbrev c10 : K := nodes x.a 9
/-- Butcher's `D = u1² - u0u2` (cases 1-5; called `dl` here to avoid a clash with the vector
`D`). -/
abbrev dl : K := x.u 1 ^ 2 - x.u 0 * x.u 2

open Classical in
/-- Butcher's `N` (cases 6-11, 16), as an element of `K`: `N = n` if `P ≠ 0` (then `Q = 0`),
`N = n - 1` if `P = 0`. Never `n - 1` in `ℕ`: `N = -1` occurs (cases E, F at `n = 0`). -/
def NP : K := if x.P = 0 then (x.n : K) - 1 else (x.n : K)

open Classical in
/-- Butcher's `K` (cases 12-16), as an element of `K`: `K = n` if `R ≠ 0` (then `S = 0`),
`K = n - 1` if `R = 0`. -/
def KR : K := if x.R = 0 then (x.n : K) - 1 else (x.n : K)

/-- `V = R² + 2RS(N+7) + S²(N+7)(N+8)` (case 6). -/
def V : K := x.R ^ 2 + 2 * x.R * x.S * (x.NP + 7) + x.S ^ 2 * (x.NP + 7) * (x.NP + 8)

/-- `W2 = P² + 2(K+7)PQ + (K+7)(K+8)Q²` (case 12; (6.1) reads `(1-c7) W2 + PQ = 0`). -/
def W2 : K := x.P ^ 2 + 2 * (x.KR + 7) * x.P * x.Q + (x.KR + 7) * (x.KR + 8) * x.Q ^ 2

/-! ### Hypotheses of the cases (blueprint §4) -/

/-- Case 0: `PQRS ≠ 0`, `u0R + u1S ≠ 0`. -/
def Hyp0 : Prop := x.P ≠ 0 ∧ x.Q ≠ 0 ∧ x.R ≠ 0 ∧ x.S ≠ 0 ∧ x.u 0 * x.R + x.u 1 * x.S ≠ 0
/-- Case 1: `PQRS ≠ 0`, `u0R + u1S = 0`. -/
def Hyp1 : Prop := x.P ≠ 0 ∧ x.Q ≠ 0 ∧ x.R ≠ 0 ∧ x.S ≠ 0 ∧ x.u 0 * x.R + x.u 1 * x.S = 0
/-- Case 2: case 1 and `a54 D4 = 0`. -/
def Hyp2 : Prop := x.Hyp1 ∧ x.a 4 3 * x.Dv 3 = 0
/-- Case 3: case 1, `D4 = 0`, `c6 = c7`, `c6 D = u0u1`, `D ≠ 0` (`D = dl`). -/
def Hyp3 : Prop :=
  x.Hyp1 ∧ x.Dv 3 = 0 ∧ x.c6 = x.c7 ∧ x.c6 * x.dl = x.u 0 * x.u 1 ∧ x.dl ≠ 0
/-- Case 4: case 1 and `B7 a76 = 0`. -/
def Hyp4 : Prop := x.Hyp1 ∧ x.Bv 6 * x.a 6 5 = 0
/-- Case 5: case 1, `B7 = 0`, `c4 = c5`, `c4 D = u0u1`, `D ≠ 0`. -/
def Hyp5 : Prop :=
  x.Hyp1 ∧ x.Bv 6 = 0 ∧ x.c4 = x.c5 ∧ x.c4 * x.dl = x.u 0 * x.u 1 ∧ x.dl ≠ 0
/-- Case 6: `PQ = 0`, `RS ≠ 0`. -/
def Hyp6 : Prop := x.P * x.Q = 0 ∧ x.R ≠ 0 ∧ x.S ≠ 0
/-- Case 7: case 6, `c6 = c7 = 1`. -/
def Hyp7 : Prop := x.Hyp6 ∧ x.c6 = 1 ∧ x.c7 = 1
/-- Case 8: case 6, `c4 = c5`, `c6 = c7`. -/
def Hyp8 : Prop := x.Hyp6 ∧ x.c4 = x.c5 ∧ x.c6 = x.c7
/-- Case 9: case 6, `c7 = 1`, `c6 ≠ 1`, (5.1) `RS + c4 V = 0`. -/
def Hyp9 : Prop := x.Hyp6 ∧ x.c7 = 1 ∧ x.c6 ≠ 1 ∧ x.R * x.S + x.c4 * x.V = 0
/-- Case 10: case 6, `c4 = c5`, `c6 ≠ c7`, (5.1). -/
def Hyp10 : Prop := x.Hyp6 ∧ x.c4 = x.c5 ∧ x.c6 ≠ x.c7 ∧ x.R * x.S + x.c4 * x.V = 0
/-- Case 11: case 9 and some `c_i = 1`, `i ∈ {8, 9, 10}`. -/
def Hyp11 : Prop := x.Hyp9 ∧ (x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1)
/-- Case 12: `PQ ≠ 0`, `RS = 0`. -/
def Hyp12 : Prop := x.P ≠ 0 ∧ x.Q ≠ 0 ∧ x.R * x.S = 0
/-- Case 13: case 12, `c4 = c5 = 0`. -/
def Hyp13 : Prop := x.Hyp12 ∧ x.c4 = 0 ∧ x.c5 = 0
/-- Case 14: case 12, `c4 = c5`, `c6 = c7`. -/
def Hyp14 : Prop := x.Hyp12 ∧ x.c4 = x.c5 ∧ x.c6 = x.c7
/-- Case 15: case 12, `c4 = 0`, `c5 ≠ 0`, (6.1) `(1-c7) W2 + PQ = 0`. -/
def Hyp15 : Prop := x.Hyp12 ∧ x.c4 = 0 ∧ x.c5 ≠ 0 ∧ (1 - x.c7) * x.W2 + x.P * x.Q = 0
/-- Case 16: `PQ = 0`, `RS = 0`. -/
def Hyp16 : Prop := x.P * x.Q = 0 ∧ x.R * x.S = 0

/-- If `PQ = 0` and none of `c8, c9, c10` is `1`, the B-case is F (blueprint §4, cases 9, 10,
16: B with `PQ = 0` has `c8 = 1`; D, E have `c10 = 1`). -/
theorem kB_eq_F [CharZero K] (hPQ : x.P * x.Q = 0) (h : ¬ (x.c8 = 1 ∨ x.c9 = 1 ∨ x.c10 = 1)) :
    x.kB = .F := by
  rcases BCase.PQ_eq_zero x.hkB hPQ with ⟨-, h8⟩ | hD | hE | hF
  · exact absurd (Or.inl h8) h
  · have hk := x.hkB; rw [hD] at hk; exact absurd (Or.inr (Or.inr hk.1)) h
  · have hk := x.hkB; rw [hE] at hk; exact absurd (Or.inr (Or.inr hk.1)) h
  · exact hF

end Pt

end RK.B85
