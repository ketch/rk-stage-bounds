module

public import RKBound.B85.Table

/-!
# Butcher (1985): Table 2.1, rows 20-28 (stubs)

For every row `m`: `row{m}_moment` (moment layer: under `Cat n 8 10`, `W_m` evaluated by
`cat_eval` equals `Y_m`, for every left/right case vector of the stated kind and every value of the
shift parameters), `row{m}_index` (index layer: on abstract vectors with the zero patterns and the
stated hypotheses, the nested sum equals `X_m`; the shift parameters are the nodes), and `row{m}`
(`X_m = Y_m`; proved from the two). Blueprint §3; interfaces `notes/b85_interfaces.md`.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-- **Row 20, moment layer**: `W20 = B̃^T A³ D` equals `Y20` under (1.3) (`B̃`). -/
theorem row20_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodTil n) {D : RCase K} (hD : D.Good n) :
    dot 10 b (vec a (B.L ⋆ (mid20 ⋆ D.L)) (nodes a)) =
      Y20 (util n B.P B.Q) D.R D.S := by
  have hs : Short 6 (B.L ⋆ (mid20 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid20 : Op K) by simp [Short, mid20, oA]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid20, oA, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_smulW, hD.momW]
  simp only [Y20, util]
  b85_mu_eval
  ring

/-- **Row 20, index layer**: `X20` by strict lower triangularity and the zero patterns. -/
theorem row20_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid20) Dv) = X20 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid20, oA, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X20]
  ring

/-- **Row 20**: `X20 = Y20`. -/
public theorem row20 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodTil n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X20 a (Bvec a b B) (Dvec a D) = Y20 (util n B.P B.Q) D.R D.S := by
  rw [← row20_moment h hB hD, W_split, row20_index a hBz hDz]

/-- **Row 21, moment layer**: `W21 = B̃^T A(C-c5)A D` equals `Y21` under (1.3) (`B̃`). -/
theorem row21_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodTil n) {D : RCase K} (hD : D.Good n) (c5 : K) :
    dot 10 b (vec a (B.L ⋆ (mid21 c5 ⋆ D.L)) (nodes a)) =
      Y21 (util n B.P B.Q) D.R D.S c5 := by
  have hs : Short 6 (B.L ⋆ (mid21 c5 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid21 c5 : Op K) by simp [Short, mid21, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid21, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y21, util]
  b85_mu_eval
  ring

/-- **Row 21, index layer**: `X21` by strict lower triangularity and the zero patterns. -/
theorem row21_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid21 (nodes a 4)) Dv) = X21 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid21, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X21]
  ring

/-- **Row 21**: `X21 = Y21`. -/
public theorem row21 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodTil n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X21 a (Bvec a b B) (Dvec a D) = Y21 (util n B.P B.Q) D.R D.S (nodes a 4) := by
  rw [← row21_moment h hB hD (nodes a 4), W_split, row21_index a hBz hDz]

/-- **Row 22, moment layer**: `W22 = B̄^T A² D` equals `Y22` under (1.3) (`B̄`). -/
theorem row22_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) :
    dot 10 b (vec a (B.L ⋆ (mid22 ⋆ D.L)) (nodes a)) =
      Y22 (ubar n B.P B.Q) D.R D.S := by
  have hs : Short 6 (B.L ⋆ (mid22 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid22 : Op K) by simp [Short, mid22, oA]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid22, oA, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_smulW, hD.momW]
  simp only [Y22, ubar]
  b85_mu_eval
  ring

/-- **Row 22, index layer**: `X22` by strict lower triangularity and the zero patterns. -/
theorem row22_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hBz7 : BZero7 Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid22) Dv) = X22 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hB6 : Bv 6 = 0 := hBz7
  simp only [mid22, oA, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hB6, X22]
  ring

/-- **Row 22**: `X22 = Y22`. -/
public theorem row22 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hBz7 : BZero7 (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X22 a (Bvec a b B) (Dvec a D) = Y22 (ubar n B.P B.Q) D.R D.S := by
  rw [← row22_moment h hB hD, W_split, row22_index a hBz hBz7 hDz]

/-- **Row 23, moment layer**: `W23 = B̄^T A(C-c4) D` equals `Y23` under (1.3) (`B̄`). -/
theorem row23_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) (c4 : K) :
    dot 10 b (vec a (B.L ⋆ (mid23 c4 ⋆ D.L)) (nodes a)) =
      Y23 (ubar n B.P B.Q) D.R D.S c4 := by
  have hs : Short 6 (B.L ⋆ (mid23 c4 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid23 c4 : Op K) by simp [Short, mid23, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid23, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y23, ubar]
  b85_mu_eval
  ring

/-- **Row 23, index layer**: `X23` by strict lower triangularity and the zero patterns. -/
theorem row23_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hBz7 : BZero7 Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid23 (nodes a 3)) Dv) = X23 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hB6 : Bv 6 = 0 := hBz7
  simp only [mid23, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hB6, X23]
  ring

/-- **Row 23**: `X23 = Y23`. -/
public theorem row23 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hBz7 : BZero7 (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X23 a (Bvec a b B) (Dvec a D) = Y23 (ubar n B.P B.Q) D.R D.S (nodes a 3) := by
  rw [← row23_moment h hB hD (nodes a 3), W_split, row23_index a hBz hBz7 hDz]

/-- **Row 24, moment layer**: `W24 = B^T A² D̄` equals `Y24` under (1.3) (any B-case left vector). -/
theorem row24_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) :
    dot 10 b (vec a (B.L ⋆ (mid24 ⋆ D.L)) (nodes a)) =
      Y24 (uu n B.P B.Q) D.R D.S := by
  have hs : Short 6 (B.L ⋆ (mid24 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid24 : Op K) by simp [Short, mid24, oA]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid24, oA, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_smulW, hD.momW]
  simp only [Y24, uu]
  b85_mu_eval
  ring

/-- **Row 24, index layer**: `X24` by strict lower triangularity and the zero patterns. -/
theorem row24_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) (hDz4 : DZero4 Dv) :
    dot 10 Bv (vec a (mid24) Dv) = X24 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hD3 : Dv 3 = 0 := hDz4
  simp only [mid24, oA, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hD3, X24]
  ring

/-- **Row 24**: `X24 = Y24`. -/
public theorem row24 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) (hDz4 : DZero4 (Dvec a D)) :
    X24 a (Bvec a b B) (Dvec a D) = Y24 (uu n B.P B.Q) D.R D.S := by
  rw [← row24_moment h hB hD, W_split, row24_index a hBz hDz hDz4]

/-- **Row 25, moment layer**: `W25 = B^T (C-c7)A D̄` equals `Y25` under (1.3) (any B-case left vector). -/
theorem row25_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) (c7 : K) :
    dot 10 b (vec a (B.L ⋆ (mid25 c7 ⋆ D.L)) (nodes a)) =
      Y25 (uu n B.P B.Q) D.R D.S c7 := by
  have hs : Short 6 (B.L ⋆ (mid25 c7 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid25 c7 : Op K) by simp [Short, mid25, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid25, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y25, uu]
  b85_mu_eval
  ring

/-- **Row 25, index layer**: `X25` by strict lower triangularity and the zero patterns. -/
theorem row25_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) (hDz4 : DZero4 Dv) :
    dot 10 Bv (vec a (mid25 (nodes a 6)) Dv) = X25 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hD3 : Dv 3 = 0 := hDz4
  simp only [mid25, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hD3, X25]
  ring

/-- **Row 25**: `X25 = Y25`. -/
public theorem row25 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) (hDz4 : DZero4 (Dvec a D)) :
    X25 a (Bvec a b B) (Dvec a D) = Y25 (uu n B.P B.Q) D.R D.S (nodes a 6) := by
  rw [← row25_moment h hB hD (nodes a 6), W_split, row25_index a hBz hDz hDz4]

/-- **Row 26, moment layer**: `W26 = B̄^T (C-c5)A D` equals `Y26` under (1.3) (`B̄`). -/
theorem row26_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) (c5 : K) :
    dot 10 b (vec a (B.L ⋆ (mid26 c5 ⋆ D.L)) (nodes a)) =
      Y26 (ubar n B.P B.Q) D.R D.S c5 := by
  have hs : Short 6 (B.L ⋆ (mid26 c5 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid26 c5 : Op K) by simp [Short, mid26, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid26, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y26, ubar]
  b85_mu_eval
  ring

/-- **Row 26, index layer**: `X26` by strict lower triangularity and the zero patterns. -/
theorem row26_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hBz7 : BZero7 Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid26 (nodes a 4)) Dv) = X26 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hB6 : Bv 6 = 0 := hBz7
  simp only [mid26, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hB6, X26]
  ring

/-- **Row 26**: `X26 = Y26`. -/
public theorem row26 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hBz7 : BZero7 (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X26 a (Bvec a b B) (Dvec a D) = Y26 (ubar n B.P B.Q) D.R D.S (nodes a 4) := by
  rw [← row26_moment h hB hD (nodes a 4), W_split, row26_index a hBz hBz7 hDz]

/-- **Row 27, moment layer**: `W27 = B^T A(C-c6) D̄` equals `Y27` under (1.3) (any B-case left vector). -/
theorem row27_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) (c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid27 c6 ⋆ D.L)) (nodes a)) =
      Y27 (uu n B.P B.Q) D.R D.S c6 := by
  have hs : Short 6 (B.L ⋆ (mid27 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid27 c6 : Op K) by simp [Short, mid27, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid27, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y27, uu]
  b85_mu_eval
  ring

/-- **Row 27, index layer**: `X27` by strict lower triangularity and the zero patterns. -/
theorem row27_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) (hDz4 : DZero4 Dv) :
    dot 10 Bv (vec a (mid27 (nodes a 5)) Dv) = X27 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hD3 : Dv 3 = 0 := hDz4
  simp only [mid27, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hD3, X27]
  ring

/-- **Row 27**: `X27 = Y27`. -/
theorem row27 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.GoodBar n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) (hDz4 : DZero4 (Dvec a D)) :
    X27 a (Bvec a b B) (Dvec a D) = Y27 (uu n B.P B.Q) D.R D.S (nodes a 5) := by
  rw [← row27_moment h hB hD (nodes a 5), W_split, row27_index a hBz hDz hDz4]

/-- **Row 28, moment layer**: `W28 = B̄^T A D̄` equals `Y28` under (1.3) (`B̄`). -/
theorem row28_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.GoodBar n) :
    dot 10 b (vec a (B.L ⋆ (mid28 ⋆ D.L)) (nodes a)) =
      Y28 (ubar n B.P B.Q) D.R D.S := by
  have hs : Short 6 (B.L ⋆ (mid28 ⋆ D.L)) :=
    (hB.1.omul ((show Short 1 (mid28 : Op K) by simp [Short, mid28, oA]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid28, oA, omul_cons, omul_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_smulW, hD.momW]
  simp only [Y28, ubar]
  b85_mu_eval
  ring

/-- **Row 28, index layer**: `X28` by strict lower triangularity and the zero patterns. -/
theorem row28_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hBz7 : BZero7 Bv) (hDz : DZero Dv) (hDz4 : DZero4 Dv) :
    dot 10 Bv (vec a (mid28) Dv) = X28 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  have hB6 : Bv 6 = 0 := hBz7
  have hD3 : Dv 3 = 0 := hDz4
  simp only [mid28, oA,
    vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, add_zero, dot, act, mulA, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, hB6, hD3, X28]
  ring

/-- **Row 28**: `X28 = Y28`. -/
public theorem row28 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.GoodBar n) {D : RCase K} (hD : D.GoodBar n) (hBz : BZero (Bvec a b B)) (hBz7 : BZero7 (Bvec a b B)) (hDz : DZero (Dvec a D)) (hDz4 : DZero4 (Dvec a D)) :
    X28 a (Bvec a b B) (Dvec a D) = Y28 (ubar n B.P B.Q) D.R D.S := by
  rw [← row28_moment h hB hD, W_split, row28_index a hBz hBz7 hDz hDz4]

end RK.B85
