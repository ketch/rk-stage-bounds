module

public import RKBound.B85.Table

@[expose] public section

/-!
# Butcher (1985): auxiliary vectors of cases 10, 12, 16 (stubs)

Blueprint §4 (cases 10, 12, 16) and §6; interfaces `notes/b85_interfaces.md`. As for the rows, each
object has a moment-layer lemma (under `Cat n 8 10`, generic in the scalars) and an index-layer
lemma (abstract vectors with zero patterns). The explicit polynomials `hH*`, `fF*`, `lamA`, `lamB`,
`gG*` were generated with sympy from the moment engine `scripts/butcher1985_engine.py` (values
times `(n+8)!`, for the moment-equivalent right vector `D ≃ R A c + S c`) and checked there.

## Case 10
* `Bst10 a Bv β γ c6 c7`: `B*^T = β (c7-c6) B^T A - γ B^T (c7 - C)` as a vector (Butcher:
  `β = B6`, `γ = B7 a76`); `Bstar10 a Bv` inserts `β = B6`, `γ = B7 a76`, `c6`, `c7`.
* `case10_Bst_moment`: the three sums `B*^T (C-c4) A² c`, `B*^T (C-c4) D`, `B*^T (C-c4) A D` are
  combinations of `Y17, Y11`, `Y15, Y10`, `Y8, Y19` (any `Good` B; no use of `PQ = 0`).
* `case10_Bst_index`: the three sums vanish when `c5 = c4` (and `B*_6 … B*_10 = 0`).
* `hH0` … `hH3`: `H_j = b^T A^(4-j) (C-c4) D` (`case10_H_moment`).
* `opF1` … `opF4`, `fF1` … `fF4`: the ε-factors of p. 535 (`case10_F_moment`, `case10_F_index`:
  `F1 F2 - F3 F4 = 0` at the index layer when `c5 = c4`).
* `case10_eps_cert`: `(n+6)(F1F2 - F3F4 + (n+1)ε6ε9ε10 H0H3) = lamA H1 + lamB H2`.

## Case 12
* `Dst12 a Dv δ g c4`: `D* = δ A D - g (C - c4) D`; `Dstar12` inserts `δ = (c5-c4) D5`, `g = a54 D4`.
* `case12_Dst_moment`, `case12_Dst_index` (sums `b^T A³ (c7-C) D*`, `B^T (c7-C) D*`,
  `B^T A (c7-C) D*`; zero when `c6 = c7`).

## Case 16
* `Bst16 n a b`: `B*^T = (n+1) b^T A - b^T (c10 - C)` (case F); `case16_Bst_zero`.
* `opG1` … `opG4`, `gG1` … `gG4`: the factors of (6.7) (`case16_G_moment`: `B*^T M D =
  (1 - c10) b^T M D`; `case16_G_index`; `case16_G_prod`, proved).
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-! ## Helpers (prefix `ax_`) -/

theorem ax_vec_oA (a : Tab K) (v : Vec K) : vec a (oA : Op K) v = mulA a v := by
  funext i; simp [vec, oA, act]

theorem ax_vec_osh (a : Tab K) (x : K) (v : Vec K) :
    vec a (osh x) v = fun i => (nodes a i - x) * v i := by
  funext i; simp only [vec, osh, act, mulC, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]; ring

theorem ax_vec_osh' (a : Tab K) (x : K) (v : Vec K) :
    vec a (osh' x) v = fun i => (x - nodes a i) * v i := by
  funext i; simp only [vec, osh', act, mulC, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]; ring

/-- A dot product over 10 stages vanishes if every term has a zero factor. -/
theorem ax_dot_eq_zero (X Y : Vec K) (h : ∀ i < 10, X i = 0 ∨ Y i = 0) : dot 10 X Y = 0 := by
  unfold dot
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases h i (Finset.mem_range.mp hi) with h | h <;> simp [h]

/-- The operator of `Bst10`: `B*^T = B^T [β (c7-c6) A - γ c7 + γ C]`. -/
def ax_L10 (β γ c6 c7 : K) : Op K :=
  [(β * (c7 - c6), [Letter.A]), (-(γ * c7), []), (γ, [Letter.C])]

/-- The operator of `Dst12`: `D* = [δ A - g C + g c4] D`. -/
def ax_L12 (δ g c4 : K) : Op K := [(δ, [Letter.A]), (-g, [Letter.C]), (g * c4, [])]

/-- The operator of `Bst16`: `B*^T = b^T [(n+1) A - c10 + C]`. -/
def ax_L16 (n : ℕ) (c10 : K) : Op K :=
  [((n : K) + 1, [Letter.A]), (-c10, []), (1, [Letter.C])]

/-! ## Case 10: `B*` -/

/-- `B*_j = β (c7 - c6) Σ_i B_i a_ij - γ B_j (c7 - c_j)` (Butcher p. 533 with `β = B6`,
`γ = B7 a76`), i.e. `B*^T = β (c7-c6) B^T A - γ B^T (c7 - C)` over 10 stages. -/
def Bst10 (a : Tab K) (Bv : Vec K) (β γ c6 c7 : K) : Vec K :=
  fun j => β * (c7 - c6) * peelB a 10 Bv j - γ * (Bv j * (c7 - nodes a j))

/-- Butcher's `B*` of case 10: `β = B6`, `γ = B7 a76`, `c6`, `c7` the nodes. -/
def Bstar10 (a : Tab K) (Bv : Vec K) : Vec K :=
  Bst10 a Bv (Bv 5) (Bv 6 * a 6 5) (nodes a 5) (nodes a 6)

theorem ax_Bst10_eq (a : Tab K) (Bv : Vec K) (β γ c6 c7 : K) :
    Bst10 a Bv β γ c6 c7 = leftVec a 10 Bv (ax_L10 β γ c6 c7) := by
  funext j
  simp only [Bst10, leftVec, ax_L10, leftAct, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- **Case 10, `B*`, moment layer.** For any B-case vector (no hypothesis on `P, Q`):
`I1 = B*^T (C-c4) A² c`, `I2 = B*^T (C-c4) D`, `I3 = B*^T (C-c4) A D`. Butcher's
`I1 = (P+Q) e2`, `I3 = (P+Q)(R e2 + S e3)`, `I2 = (P+Q)(R e3 + S e4)` follow when `PQ = 0`. -/
theorem case10_Bst_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (β γ c4 c6 c7 : K) :
    dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4 ⋆ oA ⋆ oA) (nodes a)) =
        β * (c7 - c6) * Y17 (uu n B.P B.Q) c4 + γ * Y11 (uu n B.P B.Q) c4 c7 ∧
      dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4) (Dvec a D)) =
        β * (c7 - c6) * Y15 (uu n B.P B.Q) D.R D.S c4
          + γ * Y10 (uu n B.P B.Q) D.R D.S c4 c7 ∧
      dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4 ⋆ oA) (Dvec a D)) =
        β * (c7 - c6) * Y8 (uu n B.P B.Q) D.R D.S c4
          + γ * Y19 (uu n B.P B.Q) D.R D.S c4 c7 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4 ⋆ oA ⋆ oA) (nodes a)) =
        dot 10 b (vec a (B.L ⋆ (ax_L10 β γ c6 c7 ⋆ (osh c4 ⋆ oA ⋆ oA))) (nodes a)) := by
      rw [ax_Bst10_eq]; simp only [Bvec, dot_leftVec, vec_omul]
    rw [e, cat_eval h _ ?hs, hB.2]
    case hs => exact Short.mono (Short.omul hB.1 (l := 4) (by simp [Short, ax_L10, osh, oA]))
                (by norm_num)
    simp only [ax_L10, osh, oA, omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, momW_cons,
      momW_nil, add_zero]
    simp only [Y17, Y11, uu]
    b85_mu_eval
    ring
  · have e : dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4) (Dvec a D)) =
        dot 10 b (vec a (B.L ⋆ ((ax_L10 β γ c6 c7 ⋆ osh c4) ⋆ D.L)) (nodes a)) := by
      rw [ax_Bst10_eq]; simp only [Bvec, Dvec, dot_leftVec, vec_omul]
    rw [e, cat_eval h _ ?hs, hB.2]
    case hs => exact Short.mono (Short.omul hB.1 (Short.omul (k := 3)
                (by simp [Short, ax_L10, osh]) hD.1)) (by norm_num)
    simp only [ax_L10, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, momW_append,
      momW_smulW, hD.momW]
    simp only [Y15, Y10, uu]
    b85_mu_eval
    ring
  · have e : dot 10 (Bst10 a (Bvec a b B) β γ c6 c7) (vec a (osh c4 ⋆ oA) (Dvec a D)) =
        dot 10 b (vec a (B.L ⋆ ((ax_L10 β γ c6 c7 ⋆ (osh c4 ⋆ oA)) ⋆ D.L)) (nodes a)) := by
      rw [ax_Bst10_eq]; simp only [Bvec, Dvec, dot_leftVec, vec_omul]
    rw [e, cat_eval h _ ?hs, hB.2]
    case hs => exact Short.mono (Short.omul hB.1 (Short.omul (k := 3)
                (by simp [Short, ax_L10, osh, oA]) hD.1)) (by norm_num)
    simp only [ax_L10, osh, oA, omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, momW_append,
      momW_smulW, hD.momW]
    simp only [Y8, Y19, uu]
    b85_mu_eval
    ring

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `B*_6 … B*_10 = 0` (1-based) for `Bstar10` when `B_8 = B_9 = B_10 = 0`. -/
theorem ax_Bstar10_zero (a : Tab K) {Bv : Vec K} (hBz : BZero Bv) (i : ℕ) (hi5 : 5 ≤ i)
    (hi : i < 10) : Bstar10 a Bv i = 0 := by
  obtain ⟨h7, h8, h9⟩ := hBz
  interval_cases i <;>
    simp only [Bstar10, Bst10, peelB, sum_filter, sum_range_succ, sum_range_zero] <;>
    norm_num [h7, h8, h9] <;> ring

/-- **Case 10, `B*`, index layer.** With `B_8 = B_9 = B_10 = 0`, `D_1 = D_2 = D_3 = 0` and
`c5 = c4`, the three sums of `Bstar10` vanish (blueprint §4 case 10). -/
theorem case10_Bst_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) :
    dot 10 (Bstar10 a Bv) (vec a (osh (nodes a 3) ⋆ oA ⋆ oA) (nodes a)) = 0 ∧
      dot 10 (Bstar10 a Bv) (vec a (osh (nodes a 3)) Dv) = 0 ∧
      dot 10 (Bstar10 a Bv) (vec a (osh (nodes a 3) ⋆ oA) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hz := ax_Bstar10_zero a hBz
  simp only [vec_omul, ax_vec_oA, ax_vec_osh]
  refine ⟨?_, ?_, ?_⟩ <;> apply ax_dot_eq_zero <;> intro i hi <;> interval_cases i <;>
    first
    | (refine Or.inl (hz _ ?_ ?_) <;> omega)
    | (right; simp [mulA, sum_range_succ, nodes_zero', hD0, hD1, hD2, h45])

/-! ## Case 10: `H_j` and the ε-factors -/

/-- `H0 · (n+8)!` for `D ≃ R A c + S c`: `b^T A^4 (C - c4) D = hH0 · ifac n 8` (generated). -/
def hH0 (n R S c4 : K) : K :=
  - n ^ 2 * S * c4 - n * R * c4 - 15 * n * S * c4 + 2 * n * S - 8 * R * c4 + 3 * R - 56 * S *
    c4 + 16 * S

/-- `H1 · (n+8)!` for `D ≃ R A c + S c`: `b^T A^3 (C - c4) D = hH1 · ifac n 8` (generated). -/
def hH1 (n R S c4 : K) : K :=
  - n ^ 3 * S * c4 - n ^ 2 * R * c4 - 21 * n ^ 2 * S * c4 + 2 * n ^ 2 * S - 15 * n * R * c4 +
    3 * n * R - 146 * n * S * c4 + 30 * n * S - 56 * R * c4 + 24 * R - 336 * S * c4 + 112 * S

/-- `H2 · (n+8)!` for `D ≃ R A c + S c`: `b^T A^2 (C - c4) D = hH2 · ifac n 8` (generated). -/
def hH2 (n R S c4 : K) : K :=
  - n ^ 4 * S * c4 - n ^ 3 * R * c4 - 26 * n ^ 3 * S * c4 + 2 * n ^ 3 * S - 21 * n ^ 2 * R *
    c4 + 3 * n ^ 2 * R - 251 * n ^ 2 * S * c4 + 42 * n ^ 2 * S - 146 * n * R * c4 + 45 * n * R -
    1066 * n * S * c4 + 292 * n * S - 336 * R * c4 + 168 * R - 1680 * S * c4 + 672 * S

/-- `H3 · (n+8)!` for `D ≃ R A c + S c`: `b^T A^1 (C - c4) D = hH3 · ifac n 8` (generated). -/
def hH3 (n R S c4 : K) : K :=
  - n ^ 5 * S * c4 - n ^ 4 * R * c4 - 30 * n ^ 4 * S * c4 + 2 * n ^ 4 * S - 26 * n ^ 3 * R *
    c4 + 3 * n ^ 3 * R - 355 * n ^ 3 * S * c4 + 52 * n ^ 3 * S - 251 * n ^ 2 * R * c4 + 63 * n ^
    2 * R - 2070 * n ^ 2 * S * c4 + 502 * n ^ 2 * S - 1066 * n * R * c4 + 438 * n * R - 5944 * n
    * S * c4 + 2132 * n * S - 1680 * R * c4 + 1008 * R - 6720 * S * c4 + 3360 * S

/-- `F1 · (n+8)!` (moment value of Butcher's ε-factor `F1`, p. 535; generated). -/
def fF1 (n R S c4 c10 : K) : K :=
  - n ^ 3 * S * c4 * c10 - n ^ 2 * R * c4 * c10 - 21 * n ^ 2 * S * c4 * c10 + 5 * n ^ 2 * S *
    c4 + 2 * n ^ 2 * S * c10 - 15 * n * R * c4 * c10 + 6 * n * R * c4 + 3 * n * R * c10 - 146 *
    n * S * c4 * c10 + 75 * n * S * c4 + 30 * n * S * c10 - 12 * n * S - 56 * R * c4 * c10 + 48
    * R * c4 + 24 * R * c10 - 21 * R - 336 * S * c4 * c10 + 280 * S * c4 + 112 * S * c10 - 96 *
    S

set_option maxHeartbeats 2000000 in
/-- `F2 · (n+8)!` (moment value of Butcher's ε-factor `F2`, p. 535; generated). -/
def fF2 (n R S c4 c6 c9 c10 : K) : K :=
  - n ^ 5 * S * c4 * c6 * c9 * c10 - n ^ 4 * R * c4 * c6 * c9 * c10 - 30 * n ^ 4 * S * c4 * c6
    * c9 * c10 + 3 * n ^ 4 * S * c4 * c6 * c9 + 3 * n ^ 4 * S * c4 * c6 * c10 + 2 * n ^ 4 * S *
    c4 * c9 * c10 + 2 * n ^ 4 * S * c6 * c9 * c10 - 26 * n ^ 3 * R * c4 * c6 * c9 * c10 + 4 * n
    ^ 3 * R * c4 * c6 * c9 + 4 * n ^ 3 * R * c4 * c6 * c10 + 3 * n ^ 3 * R * c4 * c9 * c10 + 3 *
    n ^ 3 * R * c6 * c9 * c10 - 355 * n ^ 3 * S * c4 * c6 * c9 * c10 + 78 * n ^ 3 * S * c4 * c6
    * c9 + 78 * n ^ 3 * S * c4 * c6 * c10 - 12 * n ^ 3 * S * c4 * c6 + 52 * n ^ 3 * S * c4 * c9
    * c10 - 8 * n ^ 3 * S * c4 * c9 - 8 * n ^ 3 * S * c4 * c10 + 52 * n ^ 3 * S * c6 * c9 * c10
    - 8 * n ^ 3 * S * c6 * c9 - 8 * n ^ 3 * S * c6 * c10 - 6 * n ^ 3 * S * c9 * c10 - 251 * n ^
    2 * R * c4 * c6 * c9 * c10 + 84 * n ^ 2 * R * c4 * c6 * c9 + 84 * n ^ 2 * R * c4 * c6 * c10
    - 20 * n ^ 2 * R * c4 * c6 + 63 * n ^ 2 * R * c4 * c9 * c10 - 15 * n ^ 2 * R * c4 * c9 - 15
    * n ^ 2 * R * c4 * c10 + 63 * n ^ 2 * R * c6 * c9 * c10 - 15 * n ^ 2 * R * c6 * c9 - 15 * n
    ^ 2 * R * c6 * c10 - 12 * n ^ 2 * R * c9 * c10 - 2070 * n ^ 2 * S * c4 * c6 * c9 * c10 + 753
    * n ^ 2 * S * c4 * c6 * c9 + 753 * n ^ 2 * S * c4 * c6 * c10 - 252 * n ^ 2 * S * c4 * c6 +
    502 * n ^ 2 * S * c4 * c9 * c10 - 168 * n ^ 2 * S * c4 * c9 - 168 * n ^ 2 * S * c4 * c10 +
    40 * n ^ 2 * S * c4 + 502 * n ^ 2 * S * c6 * c9 * c10 - 168 * n ^ 2 * S * c6 * c9 - 168 * n
    ^ 2 * S * c6 * c10 + 40 * n ^ 2 * S * c6 - 126 * n ^ 2 * S * c9 * c10 + 30 * n ^ 2 * S * c9
    + 30 * n ^ 2 * S * c10 - 1066 * n * R * c4 * c6 * c9 * c10 + 584 * n * R * c4 * c6 * c9 +
    584 * n * R * c4 * c6 * c10 - 300 * n * R * c4 * c6 + 438 * n * R * c4 * c9 * c10 - 225 * n
    * R * c4 * c9 - 225 * n * R * c4 * c10 + 90 * n * R * c4 + 438 * n * R * c6 * c9 * c10 - 225
    * n * R * c6 * c9 - 225 * n * R * c6 * c10 + 90 * n * R * c6 - 180 * n * R * c9 * c10 + 72 *
    n * R * c9 + 72 * n * R * c10 - 5944 * n * S * c4 * c6 * c9 * c10 + 3198 * n * S * c4 * c6 *
    c9 + 3198 * n * S * c4 * c6 * c10 - 1752 * n * S * c4 * c6 + 2132 * n * S * c4 * c9 * c10 -
    1168 * n * S * c4 * c9 - 1168 * n * S * c4 * c10 + 600 * n * S * c4 + 2132 * n * S * c6 * c9
    * c10 - 1168 * n * S * c6 * c9 - 1168 * n * S * c6 * c10 + 600 * n * S * c6 - 876 * n * S *
    c9 * c10 + 450 * n * S * c9 + 450 * n * S * c10 - 180 * n * S - 1680 * R * c4 * c6 * c9 *
    c10 + 1344 * R * c4 * c6 * c9 + 1344 * R * c4 * c6 * c10 - 1120 * R * c4 * c6 + 1008 * R *
    c4 * c9 * c10 - 840 * R * c4 * c9 - 840 * R * c4 * c10 + 720 * R * c4 + 1008 * R * c6 * c9 *
    c10 - 840 * R * c6 * c9 - 840 * R * c6 * c10 + 720 * R * c6 - 672 * R * c9 * c10 + 576 * R *
    c9 + 576 * R * c10 - 504 * R - 6720 * S * c4 * c6 * c9 * c10 + 5040 * S * c4 * c6 * c9 +
    5040 * S * c4 * c6 * c10 - 4032 * S * c4 * c6 + 3360 * S * c4 * c9 * c10 - 2688 * S * c4 *
    c9 - 2688 * S * c4 * c10 + 2240 * S * c4 + 3360 * S * c6 * c9 * c10 - 2688 * S * c6 * c9 -
    2688 * S * c6 * c10 + 2240 * S * c6 - 2016 * S * c9 * c10 + 1680 * S * c9 + 1680 * S * c10 -
    1440 * S

/-- `F3 · (n+8)!` (moment value of Butcher's ε-factor `F3`, p. 535; generated). -/
def fF3 (n R S c4 c9 c10 : K) : K :=
  - n ^ 4 * S * c4 * c9 * c10 - n ^ 3 * R * c4 * c9 * c10 - 26 * n ^ 3 * S * c4 * c9 * c10 + 4
    * n ^ 3 * S * c4 * c9 + 4 * n ^ 3 * S * c4 * c10 + 2 * n ^ 3 * S * c9 * c10 - 21 * n ^ 2 * R
    * c4 * c9 * c10 + 5 * n ^ 2 * R * c4 * c9 + 5 * n ^ 2 * R * c4 * c10 + 3 * n ^ 2 * R * c9 *
    c10 - 251 * n ^ 2 * S * c4 * c9 * c10 + 84 * n ^ 2 * S * c4 * c9 + 84 * n ^ 2 * S * c4 * c10
    - 20 * n ^ 2 * S * c4 + 42 * n ^ 2 * S * c9 * c10 - 10 * n ^ 2 * S * c9 - 10 * n ^ 2 * S *
    c10 - 146 * n * R * c4 * c9 * c10 + 75 * n * R * c4 * c9 + 75 * n * R * c4 * c10 - 30 * n *
    R * c4 + 45 * n * R * c9 * c10 - 18 * n * R * c9 - 18 * n * R * c10 - 1066 * n * S * c4 * c9
    * c10 + 584 * n * S * c4 * c9 + 584 * n * S * c4 * c10 - 300 * n * S * c4 + 292 * n * S * c9
    * c10 - 150 * n * S * c9 - 150 * n * S * c10 + 60 * n * S - 336 * R * c4 * c9 * c10 + 280 *
    R * c4 * c9 + 280 * R * c4 * c10 - 240 * R * c4 + 168 * R * c9 * c10 - 144 * R * c9 - 144 *
    R * c10 + 126 * R - 1680 * S * c4 * c9 * c10 + 1344 * S * c4 * c9 + 1344 * S * c4 * c10 -
    1120 * S * c4 + 672 * S * c9 * c10 - 560 * S * c9 - 560 * S * c10 + 480 * S

/-- `F4 · (n+8)!` (moment value of Butcher's ε-factor `F4`, p. 535; generated). -/
def fF4 (n R S c4 c6 c10 : K) : K :=
  - n ^ 4 * S * c4 * c6 * c10 - n ^ 3 * R * c4 * c6 * c10 - 26 * n ^ 3 * S * c4 * c6 * c10 + 4
    * n ^ 3 * S * c4 * c6 + 2 * n ^ 3 * S * c4 * c10 + 2 * n ^ 3 * S * c6 * c10 - 21 * n ^ 2 * R
    * c4 * c6 * c10 + 5 * n ^ 2 * R * c4 * c6 + 3 * n ^ 2 * R * c4 * c10 + 3 * n ^ 2 * R * c6 *
    c10 - 251 * n ^ 2 * S * c4 * c6 * c10 + 84 * n ^ 2 * S * c4 * c6 + 42 * n ^ 2 * S * c4 * c10
    - 10 * n ^ 2 * S * c4 + 42 * n ^ 2 * S * c6 * c10 - 10 * n ^ 2 * S * c6 - 6 * n ^ 2 * S *
    c10 - 146 * n * R * c4 * c6 * c10 + 75 * n * R * c4 * c6 + 45 * n * R * c4 * c10 - 18 * n *
    R * c4 + 45 * n * R * c6 * c10 - 18 * n * R * c6 - 12 * n * R * c10 - 1066 * n * S * c4 * c6
    * c10 + 584 * n * S * c4 * c6 + 292 * n * S * c4 * c10 - 150 * n * S * c4 + 292 * n * S * c6
    * c10 - 150 * n * S * c6 - 90 * n * S * c10 + 36 * n * S - 336 * R * c4 * c6 * c10 + 280 * R
    * c4 * c6 + 168 * R * c4 * c10 - 144 * R * c4 + 168 * R * c6 * c10 - 144 * R * c6 - 96 * R *
    c10 + 84 * R - 1680 * S * c4 * c6 * c10 + 1344 * S * c4 * c6 + 672 * S * c4 * c10 - 560 * S
    * c4 + 672 * S * c6 * c10 - 560 * S * c6 - 336 * S * c10 + 288 * S

set_option maxHeartbeats 2000000 in
/-- `(n+6) λ₁` of the case-10 certificate (generated by `butcher1985_case10_cert.py` logic). -/
def lamA (n R S c4 c6 c9 c10 : K) : K :=
  n ^ 6 * S * c4 * c6 * c9 * c10 - n ^ 6 * S * c4 * c6 * c9 - n ^ 6 * S * c4 * c6 * c10 + n ^
    6 * S * c4 * c6 - n ^ 6 * S * c4 * c9 * c10 + n ^ 6 * S * c4 * c9 + n ^ 6 * S * c4 * c10 - n
    ^ 6 * S * c4 + n ^ 5 * R * c4 * c6 * c9 * c10 - n ^ 5 * R * c4 * c6 * c9 - n ^ 5 * R * c4 *
    c6 * c10 + n ^ 5 * R * c4 * c6 - n ^ 5 * R * c4 * c9 * c10 + n ^ 5 * R * c4 * c9 + n ^ 5 * R
    * c4 * c10 - n ^ 5 * R * c4 + n ^ 5 * S * c4 * c6 * c9 * c10 ^ 2 + 31 * n ^ 5 * S * c4 * c6
    * c9 * c10 - 31 * n ^ 5 * S * c4 * c6 * c9 - n ^ 5 * S * c4 * c6 * c10 ^ 2 - 31 * n ^ 5 * S
    * c4 * c6 * c10 + 31 * n ^ 5 * S * c4 * c6 - 31 * n ^ 5 * S * c4 * c9 * c10 + 31 * n ^ 5 * S
    * c4 * c9 + 31 * n ^ 5 * S * c4 * c10 - 31 * n ^ 5 * S * c4 - 2 * n ^ 5 * S * c6 * c9 * c10
    + 2 * n ^ 5 * S * c6 * c9 + 2 * n ^ 5 * S * c6 * c10 - 2 * n ^ 5 * S * c6 + 2 * n ^ 5 * S *
    c9 * c10 - 2 * n ^ 5 * S * c9 - 2 * n ^ 5 * S * c10 + 2 * n ^ 5 * S + 28 * n ^ 4 * R * c4 *
    c6 * c9 * c10 - 28 * n ^ 4 * R * c4 * c6 * c9 - 28 * n ^ 4 * R * c4 * c6 * c10 + 28 * n ^ 4
    * R * c4 * c6 + n ^ 4 * R * c4 * c9 * c10 ^ 2 - 28 * n ^ 4 * R * c4 * c9 * c10 + 28 * n ^ 4
    * R * c4 * c9 - n ^ 4 * R * c4 * c10 ^ 2 + 28 * n ^ 4 * R * c4 * c10 - 28 * n ^ 4 * R * c4 -
    3 * n ^ 4 * R * c6 * c9 * c10 + 3 * n ^ 4 * R * c6 * c9 + 3 * n ^ 4 * R * c6 * c10 - 3 * n ^
    4 * R * c6 + 3 * n ^ 4 * R * c9 * c10 - 3 * n ^ 4 * R * c9 - 3 * n ^ 4 * R * c10 + 3 * n ^ 4
    * R + 32 * n ^ 4 * S * c4 * c6 * c9 * c10 ^ 2 + 375 * n ^ 4 * S * c4 * c6 * c9 * c10 - 384 *
    n ^ 4 * S * c4 * c6 * c9 - 32 * n ^ 4 * S * c4 * c6 * c10 ^ 2 - 376 * n ^ 4 * S * c4 * c6 *
    c10 + 385 * n ^ 4 * S * c4 * c6 - 385 * n ^ 4 * S * c4 * c9 * c10 + 385 * n ^ 4 * S * c4 *
    c9 + 385 * n ^ 4 * S * c4 * c10 - 385 * n ^ 4 * S * c4 - 56 * n ^ 4 * S * c6 * c9 * c10 + 56
    * n ^ 4 * S * c6 * c9 + 56 * n ^ 4 * S * c6 * c10 - 56 * n ^ 4 * S * c6 - 2 * n ^ 4 * S * c9
    * c10 ^ 2 + 56 * n ^ 4 * S * c9 * c10 - 56 * n ^ 4 * S * c9 + 2 * n ^ 4 * S * c10 ^ 2 - 56 *
    n ^ 4 * S * c10 + 56 * n ^ 4 * S + 299 * n ^ 3 * R * c4 * c6 * c9 * c10 - 299 * n ^ 3 * R *
    c4 * c6 * c9 - 299 * n ^ 3 * R * c4 * c6 * c10 + 299 * n ^ 3 * R * c4 * c6 + 27 * n ^ 3 * R
    * c4 * c9 * c10 ^ 2 - 309 * n ^ 3 * R * c4 * c9 * c10 + 298 * n ^ 3 * R * c4 * c9 - 27 * n ^
    3 * R * c4 * c10 ^ 2 + 308 * n ^ 3 * R * c4 * c10 - 297 * n ^ 3 * R * c4 + 3 * n ^ 3 * R *
    c6 * c9 * c10 ^ 2 - 72 * n ^ 3 * R * c6 * c9 * c10 + 72 * n ^ 3 * R * c6 * c9 - 3 * n ^ 3 *
    R * c6 * c10 ^ 2 + 72 * n ^ 3 * R * c6 * c10 - 72 * n ^ 3 * R * c6 - 6 * n ^ 3 * R * c9 *
    c10 ^ 2 + 72 * n ^ 3 * R * c9 * c10 - 72 * n ^ 3 * R * c9 + 6 * n ^ 3 * R * c10 ^ 2 - 72 * n
    ^ 3 * R * c10 + 72 * n ^ 3 * R + 407 * n ^ 3 * S * c4 * c6 * c9 * c10 ^ 2 + 2165 * n ^ 3 * S
    * c4 * c6 * c9 * c10 - 2383 * n ^ 3 * S * c4 * c6 * c9 - 407 * n ^ 3 * S * c4 * c6 * c10 ^ 2
    - 2187 * n ^ 3 * S * c4 * c6 * c10 + 2405 * n ^ 3 * S * c4 * c6 - 2425 * n ^ 3 * S * c4 * c9
    * c10 + 2425 * n ^ 3 * S * c4 * c9 + 2425 * n ^ 3 * S * c4 * c10 - 2425 * n ^ 3 * S * c4 -
    598 * n ^ 3 * S * c6 * c9 * c10 + 598 * n ^ 3 * S * c6 * c9 + 598 * n ^ 3 * S * c6 * c10 -
    598 * n ^ 3 * S * c6 - 54 * n ^ 3 * S * c9 * c10 ^ 2 + 618 * n ^ 3 * S * c9 * c10 - 596 * n
    ^ 3 * S * c9 + 54 * n ^ 3 * S * c10 ^ 2 - 616 * n ^ 3 * S * c10 + 594 * n ^ 3 * S + 1484 * n
    ^ 2 * R * c4 * c6 * c9 * c10 - 1484 * n ^ 2 * R * c4 * c6 * c9 - 1484 * n ^ 2 * R * c4 * c6
    * c10 + 1484 * n ^ 2 * R * c4 * c6 + 272 * n ^ 2 * R * c4 * c9 * c10 ^ 2 - 1694 * n ^ 2 * R
    * c4 * c9 * c10 + 1499 * n ^ 2 * R * c4 * c9 - 272 * n ^ 2 * R * c4 * c10 ^ 2 + 1679 * n ^ 2
    * R * c4 * c10 - 1484 * n ^ 2 * R * c4 + 63 * n ^ 2 * R * c6 * c9 * c10 ^ 2 - 627 * n ^ 2 *
    R * c6 * c9 * c10 + 594 * n ^ 2 * R * c6 * c9 - 63 * n ^ 2 * R * c6 * c10 ^ 2 + 624 * n ^ 2
    * R * c6 * c10 - 591 * n ^ 2 * R * c6 - 126 * n ^ 2 * R * c9 * c10 ^ 2 + 657 * n ^ 2 * R *
    c9 * c10 - 585 * n ^ 2 * R * c9 + 126 * n ^ 2 * R * c10 ^ 2 - 651 * n ^ 2 * R * c10 + 579 *
    n ^ 2 * R + 2572 * n ^ 2 * S * c4 * c6 * c9 * c10 ^ 2 + 5504 * n ^ 2 * S * c4 * c6 * c9 *
    c10 - 7427 * n ^ 2 * S * c4 * c6 * c9 - 2572 * n ^ 2 * S * c4 * c6 * c10 ^ 2 - 5671 * n ^ 2
    * S * c4 * c6 * c10 + 7594 * n ^ 2 * S * c4 * c6 - 8014 * n ^ 2 * S * c4 * c9 * c10 + 8014 *
    n ^ 2 * S * c4 * c9 + 8014 * n ^ 2 * S * c4 * c10 - 8014 * n ^ 2 * S * c4 - 2968 * n ^ 2 * S
    * c6 * c9 * c10 + 2968 * n ^ 2 * S * c6 * c9 + 2968 * n ^ 2 * S * c6 * c10 - 2968 * n ^ 2 *
    S * c6 - 544 * n ^ 2 * S * c9 * c10 ^ 2 + 3388 * n ^ 2 * S * c9 * c10 - 2998 * n ^ 2 * S *
    c9 + 544 * n ^ 2 * S * c10 ^ 2 - 3358 * n ^ 2 * S * c10 + 2968 * n ^ 2 * S + 3228 * n * R *
    c4 * c6 * c9 * c10 - 3228 * n * R * c4 * c6 * c9 - 3228 * n * R * c4 * c6 * c10 + 3228 * n *
    R * c4 * c6 + 1212 * n * R * c4 * c9 * c10 ^ 2 - 4688 * n * R * c4 * c9 * c10 + 3586 * n * R
    * c4 * c9 - 1212 * n * R * c4 * c10 ^ 2 + 4626 * n * R * c4 * c10 - 3524 * n * R * c4 + 438
    * n * R * c6 * c9 * c10 ^ 2 - 2322 * n * R * c6 * c9 * c10 + 1935 * n * R * c6 * c9 - 438 *
    n * R * c6 * c10 ^ 2 + 2295 * n * R * c6 * c10 - 1908 * n * R * c6 - 876 * n * R * c9 * c10
    ^ 2 + 2772 * n * R * c9 * c10 - 1986 * n * R * c9 + 876 * n * R * c10 ^ 2 - 2724 * n * R *
    c10 + 1938 * n * R + 8076 * n * S * c4 * c6 * c9 * c10 ^ 2 + 2004 * n * S * c4 * c6 * c9 *
    c10 - 9262 * n * S * c4 * c6 * c9 - 8076 * n * S * c4 * c6 * c10 ^ 2 - 2486 * n * S * c4 *
    c6 * c10 + 9744 * n * S * c4 * c6 - 12664 * n * S * c4 * c9 * c10 + 12664 * n * S * c4 * c9
    + 12664 * n * S * c4 * c10 - 12664 * n * S * c4 - 6456 * n * S * c6 * c9 * c10 + 6456 * n *
    S * c6 * c9 + 6456 * n * S * c6 * c10 - 6456 * n * S * c6 - 2424 * n * S * c9 * c10 ^ 2 +
    9376 * n * S * c9 * c10 - 7172 * n * S * c9 + 2424 * n * S * c10 ^ 2 - 9252 * n * S * c10 +
    7048 * n * S + 2016 * R * c4 * c6 * c9 * c10 - 2016 * R * c4 * c6 * c9 - 2016 * R * c4 * c6
    * c10 + 2016 * R * c4 * c6 + 2016 * R * c4 * c9 * c10 ^ 2 - 5376 * R * c4 * c9 * c10 + 3408
    * R * c4 * c9 - 2016 * R * c4 * c10 ^ 2 + 5328 * R * c4 * c10 - 3360 * R * c4 + 1008 * R *
    c6 * c9 * c10 ^ 2 - 3024 * R * c6 * c9 * c10 + 2040 * R * c6 * c9 - 1008 * R * c6 * c10 ^ 2
    + 3000 * R * c6 * c10 - 2016 * R * c6 - 2016 * R * c9 * c10 ^ 2 + 4704 * R * c9 * c10 - 2730
    * R * c9 + 2016 * R * c10 ^ 2 - 4662 * R * c10 + 2688 * R + 10080 * S * c4 * c6 * c9 * c10 ^
    2 - 10080 * S * c4 * c6 * c9 * c10 + 336 * S * c4 * c6 * c9 - 10080 * S * c4 * c6 * c10 ^ 2
    + 9744 * S * c4 * c6 * c10 - 6720 * S * c4 * c9 * c10 + 6720 * S * c4 * c9 + 6720 * S * c4 *
    c10 - 6720 * S * c4 - 4032 * S * c6 * c9 * c10 + 4032 * S * c6 * c9 + 4032 * S * c6 * c10 -
    4032 * S * c6 - 4032 * S * c9 * c10 ^ 2 + 10752 * S * c9 * c10 - 6816 * S * c9 + 4032 * S *
    c10 ^ 2 - 10656 * S * c10 + 6720 * S

set_option maxHeartbeats 2000000 in
/-- `(n+6) λ₂` of the case-10 certificate (generated). -/
def lamB (n R S c4 c6 c9 c10 : K) : K :=
  n ^ 3 * R * c4 * c6 * c9 * c10 ^ 2 - 2 * n ^ 3 * R * c4 * c6 * c9 * c10 + 2 * n ^ 3 * R * c4
    * c6 * c9 - n ^ 3 * R * c4 * c6 * c10 ^ 2 + 2 * n ^ 3 * R * c4 * c6 * c10 - 2 * n ^ 3 * R *
    c4 * c6 - n ^ 3 * R * c4 * c9 * c10 ^ 2 + 2 * n ^ 3 * R * c4 * c9 * c10 - 2 * n ^ 3 * R * c4
    * c9 + n ^ 3 * R * c4 * c10 ^ 2 - 2 * n ^ 3 * R * c4 * c10 + 2 * n ^ 3 * R * c4 - 2 * n ^ 3
    * S * c6 * c9 * c10 ^ 2 + 4 * n ^ 3 * S * c6 * c9 * c10 - 4 * n ^ 3 * S * c6 * c9 + 2 * n ^
    3 * S * c6 * c10 ^ 2 - 4 * n ^ 3 * S * c6 * c10 + 4 * n ^ 3 * S * c6 + 2 * n ^ 3 * S * c9 *
    c10 ^ 2 - 4 * n ^ 3 * S * c9 * c10 + 4 * n ^ 3 * S * c9 - 2 * n ^ 3 * S * c10 ^ 2 + 4 * n ^
    3 * S * c10 - 4 * n ^ 3 * S + 21 * n ^ 2 * R * c4 * c6 * c9 * c10 ^ 2 - 42 * n ^ 2 * R * c4
    * c6 * c9 * c10 + 31 * n ^ 2 * R * c4 * c6 * c9 - 21 * n ^ 2 * R * c4 * c6 * c10 ^ 2 + 41 *
    n ^ 2 * R * c4 * c6 * c10 - 30 * n ^ 2 * R * c4 * c6 - 21 * n ^ 2 * R * c4 * c9 * c10 ^ 2 +
    40 * n ^ 2 * R * c4 * c9 * c10 - 29 * n ^ 2 * R * c4 * c9 + 21 * n ^ 2 * R * c4 * c10 ^ 2 -
    39 * n ^ 2 * R * c4 * c10 + 28 * n ^ 2 * R * c4 - 6 * n ^ 2 * R * c6 * c9 * c10 ^ 2 + 12 * n
    ^ 2 * R * c6 * c9 * c10 - 12 * n ^ 2 * R * c6 * c9 + 6 * n ^ 2 * R * c6 * c10 ^ 2 - 12 * n ^
    2 * R * c6 * c10 + 12 * n ^ 2 * R * c6 + 6 * n ^ 2 * R * c9 * c10 ^ 2 - 12 * n ^ 2 * R * c9
    * c10 + 12 * n ^ 2 * R * c9 - 6 * n ^ 2 * R * c10 ^ 2 + 12 * n ^ 2 * R * c10 - 12 * n ^ 2 *
    R - 42 * n ^ 2 * S * c6 * c9 * c10 ^ 2 + 84 * n ^ 2 * S * c6 * c9 * c10 - 62 * n ^ 2 * S *
    c6 * c9 + 42 * n ^ 2 * S * c6 * c10 ^ 2 - 82 * n ^ 2 * S * c6 * c10 + 60 * n ^ 2 * S * c6 +
    42 * n ^ 2 * S * c9 * c10 ^ 2 - 80 * n ^ 2 * S * c9 * c10 + 58 * n ^ 2 * S * c9 - 42 * n ^ 2
    * S * c10 ^ 2 + 78 * n ^ 2 * S * c10 - 56 * n ^ 2 * S + 146 * n * R * c4 * c6 * c9 * c10 ^ 2
    - 292 * n * R * c4 * c6 * c9 * c10 + 163 * n * R * c4 * c6 * c9 - 146 * n * R * c4 * c6 *
    c10 ^ 2 + 283 * n * R * c4 * c6 * c10 - 154 * n * R * c4 * c6 - 146 * n * R * c4 * c9 * c10
    ^ 2 + 274 * n * R * c4 * c9 * c10 - 145 * n * R * c4 * c9 + 146 * n * R * c4 * c10 ^ 2 - 265
    * n * R * c4 * c10 + 136 * n * R * c4 - 84 * n * R * c6 * c9 * c10 ^ 2 + 168 * n * R * c6 *
    c9 * c10 - 96 * n * R * c6 * c9 + 84 * n * R * c6 * c10 ^ 2 - 162 * n * R * c6 * c10 + 90 *
    n * R * c6 + 84 * n * R * c9 * c10 ^ 2 - 156 * n * R * c9 * c10 + 84 * n * R * c9 - 84 * n *
    R * c10 ^ 2 + 150 * n * R * c10 - 78 * n * R - 292 * n * S * c6 * c9 * c10 ^ 2 + 584 * n * S
    * c6 * c9 * c10 - 326 * n * S * c6 * c9 + 292 * n * S * c6 * c10 ^ 2 - 566 * n * S * c6 *
    c10 + 308 * n * S * c6 + 292 * n * S * c9 * c10 ^ 2 - 548 * n * S * c9 * c10 + 290 * n * S *
    c9 - 292 * n * S * c10 ^ 2 + 530 * n * S * c10 - 272 * n * S + 336 * R * c4 * c6 * c9 * c10
    ^ 2 - 672 * R * c4 * c6 * c9 * c10 + 344 * R * c4 * c6 * c9 - 336 * R * c4 * c6 * c10 ^ 2 +
    664 * R * c4 * c6 * c10 - 336 * R * c4 * c6 - 336 * R * c4 * c9 * c10 ^ 2 + 656 * R * c4 *
    c9 * c10 - 328 * R * c4 * c9 + 336 * R * c4 * c10 ^ 2 - 648 * R * c4 * c10 + 320 * R * c4 -
    288 * R * c6 * c9 * c10 ^ 2 + 576 * R * c6 * c9 * c10 - 294 * R * c6 * c9 + 288 * R * c6 *
    c10 ^ 2 - 570 * R * c6 * c10 + 288 * R * c6 + 288 * R * c9 * c10 ^ 2 - 564 * R * c9 * c10 +
    282 * R * c9 - 288 * R * c10 ^ 2 + 558 * R * c10 - 276 * R - 672 * S * c6 * c9 * c10 ^ 2 +
    1344 * S * c6 * c9 * c10 - 688 * S * c6 * c9 + 672 * S * c6 * c10 ^ 2 - 1328 * S * c6 * c10
    + 672 * S * c6 + 672 * S * c9 * c10 ^ 2 - 1312 * S * c9 * c10 + 656 * S * c9 - 672 * S * c10
    ^ 2 + 1296 * S * c10 - 640 * S


/-- `F1 = b^T (c10 - C) A³ (C - c4) D`. -/
def opF1 (c4 c10 : K) : Op K := osh' c10 ⋆ oA ⋆ oA ⋆ oA ⋆ osh c4
/-- `F2 = b^T (c10 - C)(c9 - C) A (c6 - C)(C - c4) D`. -/
def opF2 (c4 c6 c9 c10 : K) : Op K := osh' c10 ⋆ osh' c9 ⋆ oA ⋆ osh' c6 ⋆ osh c4
/-- `F3 = b^T (c10 - C)(c9 - C) A² (C - c4) D`. -/
def opF3 (c4 c9 c10 : K) : Op K := osh' c10 ⋆ osh' c9 ⋆ oA ⋆ oA ⋆ osh c4
/-- `F4 = b^T (c10 - C) A² (c6 - C)(C - c4) D`. -/
def opF4 (c4 c6 c10 : K) : Op K := osh' c10 ⋆ oA ⋆ oA ⋆ osh' c6 ⋆ osh c4

/-- **Case 10, `H_j`, moment layer**: `H_j = b^T A^(4-j) (C-c4) D = hH_j · (n+8)!⁻¹`. -/
theorem case10_H_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c4 : K) :
    dot 10 b (vec a (oA ⋆ oA ⋆ oA ⋆ oA ⋆ osh c4 ⋆ D.L) (nodes a)) =
        hH0 (n : K) D.R D.S c4 * ifac n 8 ∧
      dot 10 b (vec a (oA ⋆ oA ⋆ oA ⋆ osh c4 ⋆ D.L) (nodes a)) =
        hH1 (n : K) D.R D.S c4 * ifac n 8 ∧
      dot 10 b (vec a (oA ⋆ oA ⋆ osh c4 ⋆ D.L) (nodes a)) = hH2 (n : K) D.R D.S c4 * ifac n 8 ∧
      dot 10 b (vec a (oA ⋆ osh c4 ⋆ D.L) (nodes a)) = hH3 (n : K) D.R D.S c4 * ifac n 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [cat_eval h _ ?hs]
    case hs => exact Short.mono (Short.omul (k := 5) (by simp [Short, oA, osh]) hD.1)
                (by norm_num)
    simp only [oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, mom_append, mom_smulW',
      hD.momW]
    simp only [hH0, hH1, hH2, hH3]
    b85_mu_eval
    ring

/-- **Case 10, ε-factors, moment layer** (p. 535; word length ≤ 6). -/
theorem case10_F_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c4 c6 c9 c10 : K) :
    dot 10 b (vec a (opF1 c4 c10 ⋆ D.L) (nodes a)) = fF1 (n : K) D.R D.S c4 c10 * ifac n 8 ∧
      dot 10 b (vec a (opF2 c4 c6 c9 c10 ⋆ D.L) (nodes a)) =
        fF2 (n : K) D.R D.S c4 c6 c9 c10 * ifac n 8 ∧
      dot 10 b (vec a (opF3 c4 c9 c10 ⋆ D.L) (nodes a)) =
        fF3 (n : K) D.R D.S c4 c9 c10 * ifac n 8 ∧
      dot 10 b (vec a (opF4 c4 c6 c10 ⋆ D.L) (nodes a)) =
        fF4 (n : K) D.R D.S c4 c6 c10 * ifac n 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [cat_eval h _ ?hs]
    case hs => exact Short.mono (Short.omul (k := 5)
                (by simp [Short, opF1, opF2, opF3, opF4, oA, osh, osh']) hD.1) (by norm_num)
    simp only [opF1, opF2, opF3, opF4, oA, osh, osh', omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, mom_append,
      mom_smulW', hD.momW]
    simp only [fF1, fF2, fF3, fF4]
    b85_mu_eval
    ring

/-- **Case 10, ε-factors, index layer**: with `D_1 = D_2 = D_3 = 0` and `c5 = c4`,
`F1 F2 - F3 F4 = 0` (each `F_k` is a single term; any `b`). -/
theorem case10_F_index (a : Tab K) (b : Vec K) {Dv : Vec K} (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) :
    dot 10 b (vec a (opF1 (nodes a 3) (nodes a 9)) Dv)
        * dot 10 b (vec a (opF2 (nodes a 3) (nodes a 5) (nodes a 8) (nodes a 9)) Dv)
      - dot 10 b (vec a (opF3 (nodes a 3) (nodes a 8) (nodes a 9)) Dv)
        * dot 10 b (vec a (opF4 (nodes a 3) (nodes a 5) (nodes a 9)) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [opF1, opF2, opF3, opF4, vec_omul, ax_vec_oA, ax_vec_osh, ax_vec_osh', dot, mulA,
    sum_range_succ, sum_range_zero, hD0, hD1, hD2, h45, sub_self, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

set_option maxHeartbeats 4000000 in
/-- **Case 10, ε-certificate** (blueprint §6; `λ_i = lam_i/(n+6)`):
`(n+6)(F1F2 - F3F4 + (n+1)ε6ε9ε10 H0H3) = lamA H1 + lamB H2` (all times `(n+8)!`). -/
theorem case10_eps_cert (n R S c4 c6 c9 c10 : K) :
    (n + 6) * (fF1 n R S c4 c10 * fF2 n R S c4 c6 c9 c10 - fF3 n R S c4 c9 c10 * fF4 n R S c4 c6 c10
      + (n + 1) * (1 - c6) * (1 - c9) * (1 - c10) * hH0 n R S c4 * hH3 n R S c4) =
      lamA n R S c4 c6 c9 c10 * hH1 n R S c4 + lamB n R S c4 c6 c9 c10 * hH2 n R S c4 := by
  unfold fF1 fF2 fF3 fF4 hH0 hH1 hH2 hH3 lamA lamB
  ring

/-! ## Case 12: `D*` -/

/-- `D*_i = δ Σ_j a_ij D_j - g (c_i - c4) D_i`, i.e. `D* = δ A D - g (C - c4) D` (Butcher p. 536
with `δ = (c5-c4) D5`, `g = a54 D4`). -/
def Dst12 (a : Tab K) (Dv : Vec K) (δ g c4 : K) : Vec K :=
  fun i => δ * mulA a Dv i - g * ((nodes a i - c4) * Dv i)

/-- Butcher's `D*` of case 12. -/
def Dstar12 (a : Tab K) (Dv : Vec K) : Vec K :=
  Dst12 a Dv ((nodes a 4 - nodes a 3) * Dv 4) (a 4 3 * Dv 3) (nodes a 3)

theorem ax_Dst12_eq (a : Tab K) (Dv : Vec K) (δ g c4 : K) :
    Dst12 a Dv δ g c4 = vec a (ax_L12 δ g c4) Dv := by
  funext i
  simp only [Dst12, vec, ax_L12, act, mulC, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

/-- **Case 12, `D*`, moment layer** (any B-case and D-case vectors): `J1 = b^T A³ (c7-C) D*`,
`J2 = B^T (c7-C) D*`, `J3 = B^T A (c7-C) D*`. Butcher's `J1 = (R+S) t1`, `J3 = (R+S)(P t1 + Q t2)`,
`J2 = (R+S)(P t2 + Q t3)` follow when `RS = 0`. -/
theorem case12_Dst_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (δ g c4 c7 : K) :
    dot 10 b (vec a (oA ⋆ oA ⋆ oA ⋆ osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        -δ * Y13 n D.R D.S c7 + g * Y9 n D.R D.S c4 c7 ∧
      dot 10 (Bvec a b B) (vec a (osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        -δ * Y16 (uu n B.P B.Q) D.R D.S c7 + g * Y10 (uu n B.P B.Q) D.R D.S c4 c7 ∧
      dot 10 (Bvec a b B) (vec a (oA ⋆ osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        -δ * Y8 (uu n B.P B.Q) D.R D.S c7 + g * Y2 (uu n B.P B.Q) D.R D.S c4 c7 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : dot 10 b (vec a (oA ⋆ oA ⋆ oA ⋆ osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        dot 10 b (vec a (((oA ⋆ oA ⋆ oA ⋆ osh' c7) ⋆ ax_L12 δ g c4) ⋆ D.L) (nodes a)) := by
      rw [ax_Dst12_eq]; simp only [Dvec, vec_omul]
    rw [e, cat_eval h _ ?hs]
    case hs => exact Short.mono (Short.omul (k := 5)
                (by simp [Short, ax_L12, oA, osh']) hD.1) (by norm_num)
    simp only [ax_L12, oA, osh', omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, mom_append,
      mom_smulW', hD.momW]
    simp only [Y13, Y9]
    b85_mu_eval
    ring
  · have e : dot 10 (Bvec a b B) (vec a (osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        dot 10 b (vec a (B.L ⋆ ((osh' c7 ⋆ ax_L12 δ g c4) ⋆ D.L)) (nodes a)) := by
      rw [ax_Dst12_eq]; simp only [Bvec, Dvec, dot_leftVec, vec_omul]
    rw [e, cat_eval h _ ?hs, hB.2]
    case hs => exact Short.mono (Short.omul hB.1 (Short.omul (k := 3)
                (by simp [Short, ax_L12, osh']) hD.1)) (by norm_num)
    simp only [ax_L12, osh', omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, momW_append,
      momW_smulW, hD.momW]
    simp only [Y16, Y10, uu]
    b85_mu_eval
    ring
  · have e : dot 10 (Bvec a b B) (vec a (oA ⋆ osh' c7) (Dst12 a (Dvec a D) δ g c4)) =
        dot 10 b (vec a (B.L ⋆ (((oA ⋆ osh' c7) ⋆ ax_L12 δ g c4) ⋆ D.L)) (nodes a)) := by
      rw [ax_Dst12_eq]; simp only [Bvec, Dvec, dot_leftVec, vec_omul]
    rw [e, cat_eval h _ ?hs, hB.2]
    case hs => exact Short.mono (Short.omul hB.1 (Short.omul (k := 3)
                (by simp [Short, ax_L12, oA, osh']) hD.1)) (by norm_num)
    simp only [ax_L12, oA, osh', omul_cons, omul_nil, smulW_cons, smulW_nil,
      List.append_nil, List.cons_append, List.nil_append, momW_append,
      momW_smulW, hD.momW]
    simp only [Y8, Y2, uu]
    b85_mu_eval
    ring

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `D*_1 … D*_5 = 0` (1-based) for `Dstar12` when `D_1 = D_2 = D_3 = 0`. -/
theorem ax_Dstar12_zero (a : Tab K) {Dv : Vec K} (hDz : DZero Dv) (i : ℕ) (hi : i < 5) :
    Dstar12 a Dv i = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  interval_cases i <;>
    simp only [Dstar12, Dst12, mulA, sum_range_succ, sum_range_zero, hD0, hD1, hD2, mul_zero,
      zero_mul, add_zero, zero_add, sub_self] <;> ring

/-- **Case 12, `D*`, index layer**: `D*_1 … D*_5 = 0`, and with `B_8 = B_9 = B_10 = 0`, `c7 = c6`
the three sums vanish (any `b`). -/
theorem case12_Dst_index (a : Tab K) (b : Vec K) {Bv Dv : Vec K} (hBz : BZero Bv)
    (hDz : DZero Dv) (h67 : nodes a 6 = nodes a 5) :
    dot 10 b (vec a (oA ⋆ oA ⋆ oA ⋆ osh' (nodes a 6)) (Dstar12 a Dv)) = 0 ∧
      dot 10 Bv (vec a (osh' (nodes a 6)) (Dstar12 a Dv)) = 0 ∧
      dot 10 Bv (vec a (oA ⋆ osh' (nodes a 6)) (Dstar12 a Dv)) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  have hz0 := ax_Dstar12_zero a hDz 0 (by norm_num)
  have hz1 := ax_Dstar12_zero a hDz 1 (by norm_num)
  have hz2 := ax_Dstar12_zero a hDz 2 (by norm_num)
  have hz3 := ax_Dstar12_zero a hDz 3 (by norm_num)
  have hz4 := ax_Dstar12_zero a hDz 4 (by norm_num)
  simp only [vec_omul, ax_vec_oA, ax_vec_osh']
  refine ⟨?_, ?_, ?_⟩ <;> apply ax_dot_eq_zero <;> intro i hi <;> interval_cases i <;>
    first
    | exact Or.inl hB7
    | exact Or.inl hB8
    | exact Or.inl hB9
    | (right; simp only [mulA, sum_range_succ, sum_range_zero, hz0, hz1, hz2, hz3, hz4,
        h67, sub_self, mul_zero, zero_mul, add_zero])

/-! ## Case 16: `B*` and (6.7) -/

/-- `B*_j = (n+1) Σ_i b_i a_ij - b_j (c10 - c_j)`, i.e. `B*^T = (n+1) b^T A - b^T (c10 - C)`
(Butcher p. 539, case F). -/
def Bst16 (n : ℕ) (a : Tab K) (b : Vec K) : Vec K :=
  fun j => ((n : K) + 1) * peelB a 10 b j - b j * (nodes a 9 - nodes a j)

/-- `B*_9 = -hyp_F = 0`, `B*_10 = 0` (1-based) in case F. -/
theorem case16_Bst_zero (n : ℕ) (a : Tab K) (b : Vec K) (hF : hB a b = ((n : K) + 1) * tB a b) :
    Bst16 n a b 8 = 0 ∧ Bst16 n a b 9 = 0 := by
  unfold hB tB at hF
  refine ⟨?_, ?_⟩
  · simp only [Bst16, peelB, sum_filter, sum_range_succ, sum_range_zero]
    norm_num
    linear_combination -hF
  · simp only [Bst16, peelB, sum_filter, sum_range_succ, sum_range_zero]
    norm_num

theorem ax_Bst16_eq (n : ℕ) (a : Tab K) (b : Vec K) :
    Bst16 n a b = leftVec a 10 b (ax_L16 n (nodes a 9)) := by
  funext j
  simp only [Bst16, leftVec, ax_L16, leftAct, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- `G1 = B*^T (C-c8) A (C-c5) A D`. -/
def opG1 (c5 c8 : K) : Op K := osh c8 ⋆ oA ⋆ osh c5 ⋆ oA
/-- `G2 = B*^T A⁴ D`. -/
def opG2 : Op K := oA ⋆ oA ⋆ oA ⋆ oA
/-- `G3 = B*^T (C-c8) A³ D`. -/
def opG3 (c8 : K) : Op K := osh c8 ⋆ oA ⋆ oA ⋆ oA
/-- `G4 = B*^T A² (C-c5) A D`. -/
def opG4 (c5 : K) : Op K := oA ⋆ oA ⋆ osh c5 ⋆ oA

/-- `b^T M1 D · (n+8)!` for the (6.7) factors (`D ≃ R A c + S c`; generated). -/
def gG1 (n R S c5 c8 : K) : K :=
  n ^ 4 * S * c5 * c8 + n ^ 3 * R * c5 * c8 + 26 * n ^ 3 * S * c5 * c8 - 4 * n ^ 3 * S * c5 -
    3 * n ^ 3 * S * c8 + 21 * n ^ 2 * R * c5 * c8 - 5 * n ^ 2 * R * c5 - 4 * n ^ 2 * R * c8 +
    251 * n ^ 2 * S * c5 * c8 - 84 * n ^ 2 * S * c5 - 63 * n ^ 2 * S * c8 + 15 * n ^ 2 * S + 146
    * n * R * c5 * c8 - 75 * n * R * c5 - 60 * n * R * c8 + 24 * n * R + 1066 * n * S * c5 * c8
    - 584 * n * S * c5 - 438 * n * S * c8 + 225 * n * S + 336 * R * c5 * c8 - 280 * R * c5 - 224
    * R * c8 + 192 * R + 1680 * S * c5 * c8 - 1344 * S * c5 - 1008 * S * c8 + 840 * S

/-- `b^T M2 D · (n+8)!` for the (6.7) factors (`D ≃ R A c + S c`; generated). -/
def gG2 (n R S : K) : K :=
  n ^ 2 * S + n * R + 15 * n * S + 8 * R + 56 * S

/-- `b^T M3 D · (n+8)!` for the (6.7) factors (`D ≃ R A c + S c`; generated). -/
def gG3 (n R S c8 : K) : K :=
  - n ^ 3 * S * c8 - n ^ 2 * R * c8 - 21 * n ^ 2 * S * c8 + 5 * n ^ 2 * S - 15 * n * R * c8 +
    6 * n * R - 146 * n * S * c8 + 75 * n * S - 56 * R * c8 + 48 * R - 336 * S * c8 + 280 * S

/-- `b^T M4 D · (n+8)!` for the (6.7) factors (`D ≃ R A c + S c`; generated). -/
def gG4 (n R S c5 : K) : K :=
  - n ^ 3 * S * c5 - n ^ 2 * R * c5 - 21 * n ^ 2 * S * c5 + 3 * n ^ 2 * S - 15 * n * R * c5 +
    4 * n * R - 146 * n * S * c5 + 45 * n * S - 56 * R * c5 + 32 * R - 336 * S * c5 + 168 * S

/-- **Case 16, (6.7) factors, moment layer**: `B*^T M D = (1 - c10) b^T M D` (`c10 = nodes a 9`),
with `b^T M_k D = gG_k · (n+8)!⁻¹`. -/
theorem case16_G_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c5 c8 : K) :
    dot 10 (Bst16 n a b) (vec a (opG1 c5 c8 ⋆ D.L) (nodes a)) =
        (1 - nodes a 9) * gG1 (n : K) D.R D.S c5 c8 * ifac n 8 ∧
      dot 10 (Bst16 n a b) (vec a (opG2 ⋆ D.L) (nodes a)) =
        (1 - nodes a 9) * gG2 (n : K) D.R D.S * ifac n 8 ∧
      dot 10 (Bst16 n a b) (vec a (opG3 c8 ⋆ D.L) (nodes a)) =
        (1 - nodes a 9) * gG3 (n : K) D.R D.S c8 * ifac n 8 ∧
      dot 10 (Bst16 n a b) (vec a (opG4 c5 ⋆ D.L) (nodes a)) =
        (1 - nodes a 9) * gG4 (n : K) D.R D.S c5 * ifac n 8 := by
  have e : ∀ M : Op K, dot 10 (Bst16 n a b) (vec a (M ⋆ D.L) (nodes a)) =
      dot 10 b (vec a ((ax_L16 n (nodes a 9) ⋆ M) ⋆ D.L) (nodes a)) := by
    intro M; rw [ax_Bst16_eq, dot_leftVec]; simp only [vec_omul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [e, cat_eval h _ ?hs]
    case hs => exact Short.mono (Short.omul (k := 5)
                (by simp [Short, ax_L16, opG1, opG2, opG3, opG4, oA, osh]) hD.1) (by norm_num)
    simp only [ax_L16, opG1, opG2, opG3, opG4, oA, osh, omul_cons, omul_nil, smulW_cons,
      smulW_nil, List.append_nil, List.cons_append, List.nil_append,
      mom_append, mom_smulW', hD.momW]
    simp only [gG1, gG2, gG3, gG4]
    b85_mu_eval
    ring

/-- **Case 16, (6.7), index layer**: for any `B*` with `B*_9 = B*_10 = 0` (1-based) and
`D_1 = D_2 = D_3 = 0`: `G1 G2 - G3 G4 = 0` (`c5`, `c8` the nodes). -/
theorem case16_G_index (a : Tab K) {Bs Dv : Vec K} (h8 : Bs 8 = 0) (h9 : Bs 9 = 0)
    (hDz : DZero Dv) :
    dot 10 Bs (vec a (opG1 (nodes a 4) (nodes a 7)) Dv) * dot 10 Bs (vec a opG2 Dv)
      - dot 10 Bs (vec a (opG3 (nodes a 7)) Dv) * dot 10 Bs (vec a (opG4 (nodes a 4)) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [opG1, opG2, opG3, opG4, vec_omul, ax_vec_oA, ax_vec_osh, dot, mulA, sum_range_succ,
    sum_range_zero, h8, h9, hD0, hD1, hD2, sub_self, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- **Case 16, (6.7), value**: `g1 g2 - g3 g4 = (1-c8)(n+7)(n+8)² (c5 V' + RS)` with
`V' = R² + 2RS(n+6) + S²(n+6)(n+7)`; for `RS = 0` this is Butcher's
`c5 (1-c8)(R+S)²/((K+6)!(K+7)!)` times `(n+8)!²`. -/
theorem case16_G_prod (n R S c5 c8 : K) :
    gG1 n R S c5 c8 * gG2 n R S - gG3 n R S c8 * gG4 n R S c5 =
      (1 - c8) * (n + 7) * (n + 8) ^ 2 *
        (c5 * (R ^ 2 + 2 * R * S * (n + 6) + S ^ 2 * (n + 6) * (n + 7)) + R * S) := by
  unfold gG1 gG2 gG3 gG4
  ring

end RK.B85
