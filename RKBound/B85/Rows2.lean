module

public import RKBound.B85.Table

/-!
# Butcher (1985): Table 2.1, rows 10-19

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

/-- **Row 10, moment layer**: `W10 = B^T (C-c6)(C-c4) D` equals `Y10` under (1.3) (any B-case left vector). -/
theorem row10_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c4 c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid10 c4 c6 ⋆ D.L)) (nodes a)) =
      Y10 (uu n B.P B.Q) D.R D.S c4 c6 := by
  have hs : Short 6 (B.L ⋆ (mid10 c4 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid10 c4 c6 : Op K) by simp [Short, mid10, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid10, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y10, uu]
  b85_mu_eval
  ring

/-- **Row 10, index layer**: `X10` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, c7 = c6. -/
theorem row10_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    dot 10 Bv (vec a (mid10 (nodes a 3) (nodes a 5)) Dv) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid10, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h45, h67, hB7, hB8, hB9, hD0, hD1, hD2]
  ring

/-- **Row 10**: `X10 = Y10` (here X = 0). -/
public theorem row10 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D))
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    Y10 (uu n B.P B.Q) D.R D.S (nodes a 3) (nodes a 5) = 0 := by
  rw [← row10_moment h hB hD (nodes a 3) (nodes a 5), W_split]
  exact row10_index a hBz hDz h45 h67

/-- **Row 11, moment layer**: `W11 = B^T (C-c6)(C-c4)A² c` equals `Y11` under (1.3) (any B-case left vector). -/
theorem row11_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (c4 c6 : K) :
    dot 10 b (vec a (B.L ⋆ mid11 c4 c6) (nodes a)) =
      Y11 (uu n B.P B.Q) c4 c6 := by
  have hs : Short 6 (B.L ⋆ mid11 c4 c6) :=
    (hB.1.omul (show Short 4 (mid11 c4 c6 : Op K) by simp [Short, mid11, oA, osh])).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid11, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_cons, momW_nil]
  simp only [Y11, uu]
  b85_mu_eval
  ring

/-- **Row 11, index layer**: `X11` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, c7 = c6. -/
theorem row11_index (a : Tab K) {Bv : Vec K} (hBz : BZero Bv)
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    dot 10 Bv (vec a (mid11 (nodes a 3) (nodes a 5)) (nodes a)) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  simp only [mid11, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h45, h67, hB7, hB8, hB9]
  ring

/-- **Row 11**: `X11 = Y11` (here X = 0). -/
public theorem row11 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (hBz : BZero (Bvec a b B))
    (h45 : nodes a 4 = nodes a 3) (h67 : nodes a 6 = nodes a 5) :
    Y11 (uu n B.P B.Q) (nodes a 3) (nodes a 5) = 0 := by
  rw [← row11_moment h hB (nodes a 3) (nodes a 5), vec_omul, ← dot_leftVec]
  exact row11_index a hBz h45 h67

/-- **Row 12, moment layer**: `W12 = B^T (C-c6)A³ c` equals `Y12` under (1.3) (any B-case left vector). -/
theorem row12_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (c6 : K) :
    dot 10 b (vec a (B.L ⋆ mid12 c6) (nodes a)) =
      Y12 (uu n B.P B.Q) c6 := by
  have hs : Short 6 (B.L ⋆ mid12 c6) :=
    (hB.1.omul (show Short 4 (mid12 c6 : Op K) by simp [Short, mid12, oA, osh])).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid12, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_cons, momW_nil]
  simp only [Y12, uu]
  b85_mu_eval
  ring

/-- **Row 12, index layer**: `X12` = 0 by strict lower triangularity and the zero patterns; hypotheses c7 = c6, a54 = 0. -/
theorem row12_index (a : Tab K) {Bv : Vec K} (hBz : BZero Bv)
    (h67 : nodes a 6 = nodes a 5) (ha : a 4 3 = 0) :
    dot 10 Bv (vec a (mid12 (nodes a 5)) (nodes a)) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  simp only [mid12, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h67, ha, hB7, hB8, hB9]
  ring

/-- **Row 12**: `X12 = Y12` (here X = 0). -/
public theorem row12 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (hBz : BZero (Bvec a b B))
    (h67 : nodes a 6 = nodes a 5) (ha : a 4 3 = 0) :
    Y12 (uu n B.P B.Q) (nodes a 5) = 0 := by
  rw [← row12_moment h hB (nodes a 5), vec_omul, ← dot_leftVec]
  exact row12_index a hBz h67 ha

/-- **Row 13, moment layer**: `W13 = b^T A³(C-c6)A D` equals `Y13` under (1.3) (`b`). -/
theorem row13_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c6 : K) :
    dot 10 b (vec a (mid13 c6 ⋆ D.L) (nodes a)) =
      Y13 n D.R D.S c6 := by
  have hs : Short 6 (mid13 c6 ⋆ D.L) :=
    ((show Short 5 (mid13 c6 : Op K) by simp [Short, mid13, oA, osh]).omul hD.1).mono (by norm_num)
  rw [cat_eval h _ hs]
  simp only [mid13, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, mom_append,
    mom_smulW', hD.momW]
  simp only [Y13]
  b85_mu_eval
  ring

/-- **Row 13, index layer**: `X13` = 0 by strict lower triangularity and the zero patterns; hypotheses c7 = c6, a54 = 0. -/
theorem row13_index (a : Tab K) (b : Vec K) {Dv : Vec K} (hDz : DZero Dv)
    (h67 : nodes a 6 = nodes a 5) (ha : a 4 3 = 0) :
    dot 10 b (vec a (mid13 (nodes a 5)) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid13, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h67, ha, hD0, hD1, hD2]
  ring

/-- **Row 13**: `X13 = Y13` (here X = 0). -/
public theorem row13 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (hDz : DZero (Dvec a D))
    (h67 : nodes a 6 = nodes a 5) (ha : a 4 3 = 0) :
    Y13 n D.R D.S (nodes a 5) = 0 := by
  rw [← row13_moment h hD (nodes a 5), vec_omul]
  exact row13_index a b hDz h67 ha

/-- **Row 14, moment layer**: `W14 = B^T A(C-c6)(C-c5) D` equals `Y14` under (1.3) (any B-case left vector). -/
theorem row14_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c5 c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid14 c5 c6 ⋆ D.L)) (nodes a)) =
      Y14 (uu n B.P B.Q) D.R D.S c5 c6 := by
  have hs : Short 6 (B.L ⋆ (mid14 c5 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid14 c5 c6 : Op K) by simp [Short, mid14, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid14, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y14, uu]
  b85_mu_eval
  ring

/-- **Row 14, index layer**: `X14` = 0 by strict lower triangularity and the zero patterns; hypotheses c7 = c6, D4 = 0. -/
theorem row14_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (h67 : nodes a 6 = nodes a 5) (hD4 : Dv 3 = 0) :
    dot 10 Bv (vec a (mid14 (nodes a 4) (nodes a 5)) Dv) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid14, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h67, hD4, hB7, hB8, hB9, hD0, hD1, hD2]
  ring

/-- **Row 14**: `X14 = Y14` (here X = 0). -/
public theorem row14 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D))
    (h67 : nodes a 6 = nodes a 5) (hD4 : (Dvec a D) 3 = 0) :
    Y14 (uu n B.P B.Q) D.R D.S (nodes a 4) (nodes a 5) = 0 := by
  rw [← row14_moment h hB hD (nodes a 4) (nodes a 5), W_split]
  exact row14_index a hBz hDz h67 hD4

/-- **Row 15, moment layer**: `W15 = B^T A(C-c5) D` equals `Y15` under (1.3) (any B-case left vector). -/
theorem row15_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c5 : K) :
    dot 10 b (vec a (B.L ⋆ (mid15 c5 ⋆ D.L)) (nodes a)) =
      Y15 (uu n B.P B.Q) D.R D.S c5 := by
  have hs : Short 6 (B.L ⋆ (mid15 c5 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid15 c5 : Op K) by simp [Short, mid15, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid15, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y15, uu]
  b85_mu_eval
  ring

/-- **Row 15, index layer**: `X15` = 0 by strict lower triangularity and the zero patterns; hypotheses (c5 = c6 = c7, D4 = 0) or (c4 = c5 = c6, B7 = 0). -/
theorem row15_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (hc : (nodes a 5 = nodes a 4 ∧ nodes a 6 = nodes a 4 ∧ Dv 3 = 0) ∨
      (nodes a 4 = nodes a 3 ∧ nodes a 5 = nodes a 3 ∧ Bv 6 = 0)) :
    dot 10 Bv (vec a (mid15 (nodes a 4)) Dv) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  rcases hc with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · simp only [mid15, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
      List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
      sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, hx, hy, hz, hB7, hB8, hB9, hD0, hD1, hD2]
    ring
  · simp only [mid15, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
      List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
      sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, hx, hy, hz, hB7, hB8, hB9, hD0, hD1, hD2]
    ring

/-- **Row 15**: `X15 = Y15` (here X = 0). -/
public theorem row15 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D))
    (hc : (nodes a 5 = nodes a 4 ∧ nodes a 6 = nodes a 4 ∧ (Dvec a D) 3 = 0) ∨
      (nodes a 4 = nodes a 3 ∧ nodes a 5 = nodes a 3 ∧ (Bvec a b B) 6 = 0)) :
    Y15 (uu n B.P B.Q) D.R D.S (nodes a 4) = 0 := by
  rw [← row15_moment h hB hD (nodes a 4), W_split]
  exact row15_index a hBz hDz hc

/-- **Row 16, moment layer**: `W16 = B^T (C-c5)A D` equals `Y16` under (1.3) (any B-case left vector). -/
theorem row16_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c5 : K) :
    dot 10 b (vec a (B.L ⋆ (mid16 c5 ⋆ D.L)) (nodes a)) =
      Y16 (uu n B.P B.Q) D.R D.S c5 := by
  have hs : Short 6 (B.L ⋆ (mid16 c5 ⋆ D.L)) :=
    (hB.1.omul ((show Short 2 (mid16 c5 : Op K) by simp [Short, mid16, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid16, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y16, uu]
  b85_mu_eval
  ring

/-- **Row 16, index layer**: `X16` = 0 by strict lower triangularity and the zero patterns; hypotheses (c5 = c6 = c7, D4 = 0) or (c4 = c5 = c6, B7 = 0). -/
theorem row16_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (hc : (nodes a 5 = nodes a 4 ∧ nodes a 6 = nodes a 4 ∧ Dv 3 = 0) ∨
      (nodes a 4 = nodes a 3 ∧ nodes a 5 = nodes a 3 ∧ Bv 6 = 0)) :
    dot 10 Bv (vec a (mid16 (nodes a 4)) Dv) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  rcases hc with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · simp only [mid16, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
      List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
      sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, hx, hy, hz, hB7, hB8, hB9, hD0, hD1, hD2]
    ring
  · simp only [mid16, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
      List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
      sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, hx, hy, hz, hB7, hB8, hB9, hD0, hD1, hD2]
    ring

/-- **Row 16**: `X16 = Y16` (here X = 0). -/
public theorem row16 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D))
    (hc : (nodes a 5 = nodes a 4 ∧ nodes a 6 = nodes a 4 ∧ (Dvec a D) 3 = 0) ∨
      (nodes a 4 = nodes a 3 ∧ nodes a 5 = nodes a 3 ∧ (Bvec a b B) 6 = 0)) :
    Y16 (uu n B.P B.Q) D.R D.S (nodes a 4) = 0 := by
  rw [← row16_moment h hB hD (nodes a 4), W_split]
  exact row16_index a hBz hDz hc

/-- **Row 17, moment layer**: `W17 = B^T A(C-c4)A² c` equals `Y17` under (1.3) (any B-case left vector). -/
theorem row17_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (c4 : K) :
    dot 10 b (vec a (B.L ⋆ mid17 c4) (nodes a)) =
      Y17 (uu n B.P B.Q) c4 := by
  have hs : Short 6 (B.L ⋆ mid17 c4) :=
    (hB.1.omul (show Short 4 (mid17 c4 : Op K) by simp [Short, mid17, oA, osh])).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid17, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_cons, momW_nil]
  simp only [Y17, uu]
  b85_mu_eval
  ring

/-- **Row 17, index layer**: `X17` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, a76 = 0. -/
theorem row17_index (a : Tab K) {Bv : Vec K} (hBz : BZero Bv)
    (h45 : nodes a 4 = nodes a 3) (ha : a 6 5 = 0) :
    dot 10 Bv (vec a (mid17 (nodes a 3)) (nodes a)) = 0 := by
  obtain ⟨hB7, hB8, hB9⟩ := hBz
  simp only [mid17, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h45, ha, hB7, hB8, hB9]
  ring

/-- **Row 17**: `X17 = Y17` (here X = 0). -/
public theorem row17 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) (hBz : BZero (Bvec a b B))
    (h45 : nodes a 4 = nodes a 3) (ha : a 6 5 = 0) :
    Y17 (uu n B.P B.Q) (nodes a 3) = 0 := by
  rw [← row17_moment h hB (nodes a 3), vec_omul, ← dot_leftVec]
  exact row17_index a hBz h45 ha

/-- **Row 18, moment layer**: `W18 = b^T A⁴(C-c4) D` equals `Y18` under (1.3) (`b`). -/
theorem row18_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (c4 : K) :
    dot 10 b (vec a (mid18 c4 ⋆ D.L) (nodes a)) =
      Y18 n D.R D.S c4 := by
  have hs : Short 6 (mid18 c4 ⋆ D.L) :=
    ((show Short 5 (mid18 c4 : Op K) by simp [Short, mid18, oA, osh]).omul hD.1).mono (by norm_num)
  rw [cat_eval h _ hs]
  simp only [mid18, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, mom_append,
    mom_smulW', hD.momW]
  simp only [Y18]
  b85_mu_eval
  ring

/-- **Row 18, index layer**: `X18` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, a76 = 0. -/
theorem row18_index (a : Tab K) (b : Vec K) {Dv : Vec K} (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) (ha : a 6 5 = 0) :
    dot 10 b (vec a (mid18 (nodes a 3)) Dv) = 0 := by
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid18, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h45, ha, hD0, hD1, hD2]
  ring

/-- **Row 18**: `X18 = Y18` (here X = 0). -/
public theorem row18 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {D : RCase K} (hD : D.Good n) (hDz : DZero (Dvec a D))
    (h45 : nodes a 4 = nodes a 3) (ha : a 6 5 = 0) :
    Y18 n D.R D.S (nodes a 3) = 0 := by
  rw [← row18_moment h hD (nodes a 3), vec_omul]
  exact row18_index a b hDz h45 ha

/-- **Row 19, moment layer**: `W19 = B^T (C-c6)(C-c4)A D` equals `Y19` under (1.3) (any B-case left vector). -/
theorem row19_moment [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (c4 c6 : K) :
    dot 10 b (vec a (B.L ⋆ (mid19 c4 c6 ⋆ D.L)) (nodes a)) =
      Y19 (uu n B.P B.Q) D.R D.S c4 c6 := by
  have hs : Short 6 (B.L ⋆ (mid19 c4 c6 ⋆ D.L)) :=
    (hB.1.omul ((show Short 3 (mid19 c4 c6 : Op K) by simp [Short, mid19, oA, osh]).omul
      hD.1)).mono (by norm_num)
  rw [cat_eval h _ hs, hB.2]
  simp only [mid19, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil,
    List.append_nil, List.cons_append, List.nil_append, momW_append, momW_smulW, hD.momW]
  simp only [Y19, uu]
  b85_mu_eval
  ring

/-- **Row 19, index layer**: `X19` = 0 by strict lower triangularity and the zero patterns; hypotheses c5 = c4, B7 = 0. -/
theorem row19_index (a : Tab K) {Bv Dv : Vec K} (hBz : BZero Bv) (hDz : DZero Dv)
    (h45 : nodes a 4 = nodes a 3) (hB7 : Bv 6 = 0) :
    dot 10 Bv (vec a (mid19 (nodes a 3) (nodes a 5)) Dv) = 0 := by
  obtain ⟨hB7z, hB8, hB9⟩ := hBz
  obtain ⟨hD0, hD1, hD2⟩ := hDz
  simp only [mid19, oA, osh, omul_cons, omul_nil, smulW_cons, smulW_nil, List.append_nil,
    List.cons_append, List.nil_append, vec, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, mul_one, add_zero, dot, act, mulA, mulC, sum_range_succ,
    sum_range_zero, nodes_zero', mul_zero, zero_mul, zero_add, h45, hB7, hB7z, hB8, hB9, hD0, hD1, hD2]
  ring

/-- **Row 19**: `X19 = Y19` (here X = 0). -/
public theorem row19 [CharZero K] {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 10 a b)
    {B : LCase K} (hB : B.Good n) {D : RCase K} (hD : D.Good n) (hBz : BZero (Bvec a b B)) (hDz : DZero (Dvec a D))
    (h45 : nodes a 4 = nodes a 3) (hB7 : (Bvec a b B) 6 = 0) :
    Y19 (uu n B.P B.Q) D.R D.S (nodes a 3) (nodes a 5) = 0 := by
  rw [← row19_moment h hB hD (nodes a 3) (nodes a 5), W_split]
  exact row19_index a hBz hDz h45 hB7

end RK.B85
