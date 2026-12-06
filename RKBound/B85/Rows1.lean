module

public import RKBound.B85.Table

/-!
# Butcher (1985): Table 2.1, rows 1-9 (stubs)

For every row `m`: `row{m}_moment` (moment layer: under `Cat n 8 10`, `W_m` evaluated by
`cat_eval` equals `Y_m`, for every left/right case vector of the stated kind and every value of the
shift parameters), `row{m}_index` (index layer: on abstract vectors with the zero patterns and the
stated hypotheses, the nested sum equals `X_m`; the shift parameters are the nodes), and `row{m}`
(`X_m = Y_m`; proved from the two). Blueprint §3; interfaces `notes/b85_interfaces.md`.
Rows 1 and 2 are proved (adapted from `Proto.lean`); they show the intended proof pattern.
-/

open Finset BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace RK.B85

open RK

variable {K : Type*} [Field K]

/-- **Row 1, moment layer**: `W1 = B^T A³ D` equals `Y1` under (1.3) (any B-case left vector). -/
theorem row1_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) :
    dot 10 b (vec a (B.L ⋆ (mid1 ⋆ D.L)) (nodes a)) =
      Y1 (uu n B.P B.Q) D.R D.S := by
  have hs : Short 6 (B.L ⋆ (mid1 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid1 : Op K) by simp [Short, mid1, oA]).omul hD.1)).mono
      (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid1, oA, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, momW_smulW, hD.momW]
  simp only [Y1, uu]
  b85_mu_eval
  ring

/-- **Row 1, index layer**: `X1` by strict lower triangularity and the zero patterns. -/
theorem row1_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid1) Dv) = X1 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid1, oA, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, sum_range_succ, sum_range_zero,
    hB7, hB8, hB9, hD0, hD1, hD2, X1]
  ring

/-- **Row 1**: `X1 = Y1`. -/
public theorem row1 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X1 a (Bvec a b B) (Dvec a D) = Y1 (uu n B.P B.Q) D.R D.S := by
  rw [← row1_moment h hB hD, W_split, row1_index a hBz hDz]

/-- **Row 2, moment layer**: `W2 = B^T A(C-c6)(C-c4) D` equals `Y2` under (1.3) (any B-case left vector). -/
theorem row2_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c4 c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid2 c4 c6 ⋆ D.L)) (nodes a)) =
      Y2 (uu n B.P B.Q) D.R D.S c4 c6 := by
  have hs : Short 6 (B.L ⋆ (mid2 c4 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid2 c4 c6 : Op K) by simp [Short, mid2, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid2, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y2, uu]
  b85_mu_eval
  ring

/-- **Row 2, index layer**: `X2` by strict lower triangularity and the zero patterns. -/
theorem row2_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid2 (nodes a 3) (nodes a 5)) Dv) = X2 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid2, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X2]
  ring

/-- **Row 2**: `X2 = Y2`. -/
public theorem row2 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X2 a (Bvec a b B) (Dvec a D) = Y2 (uu n B.P B.Q) D.R D.S (nodes a 3) (nodes a 5) := by
  rw [← row2_moment h hB hD (nodes a 3) (nodes a 5), W_split, row2_index a hBz hDz]

/-- **Row 3, moment layer**: `W3 = B^T A²(C-c4) D` equals `Y3` under (1.3) (any B-case left vector). -/
theorem row3_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c4 : K) :
    dot 10 b (vec a (B.L ⋆ (mid3 c4 ⋆ D.L)) (nodes a)) =
      Y3 (uu n B.P B.Q) D.R D.S c4 := by
  have hs : Short 6 (B.L ⋆ (mid3 c4 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid3 c4 : Op K) by simp [Short, mid3, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid3, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y3, uu]
  b85_mu_eval
  ring

/-- **Row 3, index layer**: `X3` by strict lower triangularity and the zero patterns. -/
theorem row3_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid3 (nodes a 3)) Dv) = X3 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid3, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X3]
  ring

/-- **Row 3**: `X3 = Y3`. -/
public theorem row3 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X3 a (Bvec a b B) (Dvec a D) = Y3 (uu n B.P B.Q) D.R D.S (nodes a 3) := by
  rw [← row3_moment h hB hD (nodes a 3), W_split, row3_index a hBz hDz]

/-- **Row 4, moment layer**: `W4 = B^T A(C-c6)A D` equals `Y4` under (1.3) (any B-case left vector). -/
theorem row4_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid4 c6 ⋆ D.L)) (nodes a)) =
      Y4 (uu n B.P B.Q) D.R D.S c6 := by
  have hs : Short 6 (B.L ⋆ (mid4 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid4 c6 : Op K) by simp [Short, mid4, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid4, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y4, uu]
  b85_mu_eval
  ring

/-- **Row 4, index layer**: `X4` by strict lower triangularity and the zero patterns. -/
theorem row4_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid4 (nodes a 5)) Dv) = X4 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid4, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X4]
  ring

/-- **Row 4**: `X4 = Y4`. -/
public theorem row4 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X4 a (Bvec a b B) (Dvec a D) = Y4 (uu n B.P B.Q) D.R D.S (nodes a 5) := by
  rw [← row4_moment h hB hD (nodes a 5), W_split, row4_index a hBz hDz]

/-- **Row 5, moment layer**: `W5 = B^T (C-c7)A(C-c4) D` equals `Y5` under (1.3) (any B-case left vector). -/
theorem row5_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c4 c7 : K) :
    dot 10 b (vec a (B.L ⋆ (mid5 c4 c7 ⋆ D.L)) (nodes a)) =
      Y5 (uu n B.P B.Q) D.R D.S c4 c7 := by
  have hs : Short 6 (B.L ⋆ (mid5 c4 c7 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid5 c4 c7 : Op K) by simp [Short, mid5, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid5, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y5, uu]
  b85_mu_eval
  ring

/-- **Row 5, index layer**: `X5` by strict lower triangularity and the zero patterns. -/
theorem row5_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid5 (nodes a 3) (nodes a 6)) Dv) = X5 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid5, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X5]
  ring

/-- **Row 5**: `X5 = Y5`. -/
public theorem row5 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X5 a (Bvec a b B) (Dvec a D) = Y5 (uu n B.P B.Q) D.R D.S (nodes a 3) (nodes a 6) := by
  rw [← row5_moment h hB hD (nodes a 3) (nodes a 6), W_split, row5_index a hBz hDz]

/-- **Row 6, moment layer**: `W6 = B^T (C-c7)A² D` equals `Y6` under (1.3) (any B-case left vector). -/
theorem row6_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c7 : K) :
    dot 10 b (vec a (B.L ⋆ (mid6 c7 ⋆ D.L)) (nodes a)) =
      Y6 (uu n B.P B.Q) D.R D.S c7 := by
  have hs : Short 6 (B.L ⋆ (mid6 c7 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid6 c7 : Op K) by simp [Short, mid6, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid6, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y6, uu]
  b85_mu_eval
  ring

/-- **Row 6, index layer**: `X6` by strict lower triangularity and the zero patterns. -/
theorem row6_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid6 (nodes a 6)) Dv) = X6 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid6, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X6]
  ring

/-- **Row 6**: `X6 = Y6`. -/
public theorem row6 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X6 a (Bvec a b B) (Dvec a D) = Y6 (uu n B.P B.Q) D.R D.S (nodes a 6) := by
  rw [← row6_moment h hB hD (nodes a 6), W_split, row6_index a hBz hDz]

/-- **Row 7, moment layer**: `W7 = B^T (C-c7)(C-c5)A D` equals `Y7` under (1.3) (any B-case left vector). -/
theorem row7_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c5 c7 : K) :
    dot 10 b (vec a (B.L ⋆ (mid7 c5 c7 ⋆ D.L)) (nodes a)) =
      Y7 (uu n B.P B.Q) D.R D.S c5 c7 := by
  have hs : Short 6 (B.L ⋆ (mid7 c5 c7 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid7 c5 c7 : Op K) by simp [Short, mid7, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid7, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y7, uu]
  b85_mu_eval
  ring

/-- **Row 7, index layer**: `X7` by strict lower triangularity and the zero patterns. -/
theorem row7_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid7 (nodes a 4) (nodes a 6)) Dv) = X7 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid7, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X7]
  ring

/-- **Row 7**: `X7 = Y7`. -/
public theorem row7 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X7 a (Bvec a b B) (Dvec a D) = Y7 (uu n B.P B.Q) D.R D.S (nodes a 4) (nodes a 6) := by
  rw [← row7_moment h hB hD (nodes a 4) (nodes a 6), W_split, row7_index a hBz hDz]

/-- **Row 8, moment layer**: `W8 = B^T A(C-c5)A D` equals `Y8` under (1.3) (any B-case left vector). -/
theorem row8_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c5 : K) :
    dot 10 b (vec a (B.L ⋆ (mid8 c5 ⋆ D.L)) (nodes a)) =
      Y8 (uu n B.P B.Q) D.R D.S c5 := by
  have hs : Short 6 (B.L ⋆ (mid8 c5 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid8 c5 : Op K) by simp [Short, mid8, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid8, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y8, uu]
  b85_mu_eval
  ring

/-- **Row 8, index layer**: `X8` by strict lower triangularity and the zero patterns. -/
theorem row8_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv) :
    dot 10 Bv (vec a (mid8 (nodes a 4)) Dv) = X8 a Bv Dv := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid8, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hB7, hB8, hB9, hD0, hD1, hD2, X8]
  ring

/-- **Row 8**: `X8 = Y8`. -/
public theorem row8 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D)) :
    X8 a (Bvec a b B) (Dvec a D) = Y8 (uu n B.P B.Q) D.R D.S (nodes a 4) := by
  rw [← row8_moment h hB hD (nodes a 4), W_split, row8_index a hBz hDz]

/-- **Row 9, moment layer**: `W9 = b^T A³(C-c6)(C-c4) D` equals `Y9` under (1.3) (`b`). -/
theorem row9_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c4 c6 : K) :
    dot 10 b (vec a (mid9 c4 c6 ⋆ D.L) (nodes a)) =
      Y9 n D.R D.S c4 c6 := by
  have hs : Short 6 (mid9 c4 c6 ⋆ D.L) :=
    ((show Short 5 (mid9 c4 c6 : Op K) by simp [Short, mid9, oA, osh]).omul hD.1).mono
      (by norm_num)
  rw [cat_eval h _ hs]
  simp only [mid9, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, mom_append, mom_smulW', hD.momW]
  simp only [Y9]
  b85_mu_eval
  ring

/-- **Row 9, index layer**: `X9` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, c7 = c6. -/
theorem row9_index (a : Tab K) (b : Vec K) {Dv : Vec K} (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    dot 10 b (vec a (mid9 (nodes a 3) (nodes a 5)) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid9, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, hD0, hD1, hD2, h45, h67]
  ring

/-- **Row 9**: `X9 = Y9` (here X = 0). -/
public theorem row9 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (hDz : DZero (Dvec a D))
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    Y9 n D.R D.S (nodes a 3) (nodes a 5) = 0 := by
  rw [← row9_moment h hD (nodes a 3) (nodes a 5), vec_omul]
  exact row9_index a b hDz h45 h67

end RK.B85
