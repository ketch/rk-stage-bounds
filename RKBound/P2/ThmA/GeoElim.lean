module

public import RKBound.P2.ThmA.GeoCertR1
public import RKBound.P2.ThmA.GeoCertR23

/-!
# Thm A Step 5 and appendix "Resultant identities": the three eliminations

proof.tex, Step 5 "The geometric family" (route adopted 2026-12-05). The polynomial inputs
(`GeoInput.lean`, defined in `scripts/peN_common.py`) of the rows (R1), (R2), (R3) of the geometric
family have no common zero at any natural n, in any field of characteristic zero. Each case is one
Bézout certificate U·A + V·B = D with D free of x (Sylvester adjugate, common n-content removed),
checked by `decide +kernel` in `GeoCertR1.lean` / `GeoCertR23.lean`:

* (R1) `Q1a(n,x) = GamA(n,x) = 0` (Θ = Γ = 0) is impossible:
  D_R1 = 84934656 (n+1)²(n+2)²(n+8) · f(n)² · g*(n) · P10(n).
  (Res_x(Q1a, GamA) = c (n+1)²(n+2)⁶(n+5)⁴(n+6)¹⁴(n+7)¹⁰(n+8)⁸ f² g*² P10.)
* (R2) `R2Th(n,x) = R2Dl(n,x) = 0` (Θ_1 = det E = 0) is impossible:
  D_2 = 497664 (n+2)⁶(n+3)²(n+7) · f(n) · g*(n).
* (R3) `R3Th = R3Dl = 0` is impossible: D_3 = 248832 (n+1)(n+3)⁶(n+4)(n+8) · g*(n)
  (Res_x = c (n+1)⁴(n+3)⁸(n+4)²(n+6)⁷(n+7)¹⁰(n+8)³ g*²).

f, g*, P10 are `fA`, `gA`, `P10A` of `Cert/Exceptional.lean`, nonzero at every natural n
(`fA_ne`, `gA_ne`, `P10A_ne`). Generators: `scripts/peN_data.py` (certificates, log
`peN_data.log`) and `scripts/peN_gen_cert.py` (the certificate files).
-/

namespace RK.ThmA.GeoEl

open RK.Cert RK.ThmA.GeoIn

variable {K : Type*} [Field K] [CharZero K]

/-- `n + l ≠ 0` for an integer `l > 0` (array form). -/
theorem peC_linA_ne (n : ℕ) (l : ℤ) (hl : 0 < l) : eval1 (n : K) (linA l) ≠ 0 := by
  rw [eval1_cast]
  refine Int.cast_ne_zero.mpr ?_
  simp only [linA, eval1_cons, eval1_nil, Int.cast_id, mul_zero, add_zero, mul_one]
  omega

/-- A nonzero integer constant (array form). -/
theorem peC_const_ne (n : ℕ) (c : ℤ) (hc : c ≠ 0) : eval1 (n : K) [c] ≠ 0 := by
  simpa using hc

omit [CharZero K] in
/-- Reading off `D` from the `isZero1` check: if `Da` is free of `x` with `Da = Dfac` and
`Da = 0` at `(n, x)`, then `Dfac(n) = 0`. -/
theorem peC_final (n x : K) (Da : P2) (Dfac : P1)
    (hc : isZero1 (add1 (Da.headD []) (neg1 Dfac)) = true ∧ Da.length = 1)
    (hD : eval2 n x Da = 0) : eval1 n Dfac = 0 := by
  rw [singleton_of_length Da hc.2, eval2_cons, eval2_nil, mul_zero, add_zero] at hD
  have hf := eval1_of_isZero n _ hc.1
  rw [eval1_add, eval1_neg, hD, zero_add, neg_eq_zero] at hf
  exact hf

set_option linter.unusedTactic false in
theorem peC_D1_ne (n : ℕ) : eval1 (n : K) GeoC1.DfacA ≠ 0 := by
  simp only [GeoC1.DfacA, eval1_mul]
  repeat' apply mul_ne_zero
  all_goals first
    | exact fA_ne n | exact gA_ne n | exact P10A_ne n
    | exact peC_linA_ne n _ (by norm_num) | exact peC_const_ne n _ (by norm_num)

set_option linter.unusedTactic false in
theorem peC_D2_ne (n : ℕ) : eval1 (n : K) GeoC23.D2facA ≠ 0 := by
  simp only [GeoC23.D2facA, eval1_mul]
  repeat' apply mul_ne_zero
  all_goals first
    | exact fA_ne n | exact gA_ne n | exact P10A_ne n
    | exact peC_linA_ne n _ (by norm_num) | exact peC_const_ne n _ (by norm_num)

set_option linter.unusedTactic false in
theorem peC_D3_ne (n : ℕ) : eval1 (n : K) GeoC23.D3facA ≠ 0 := by
  simp only [GeoC23.D3facA, eval1_mul]
  repeat' apply mul_ne_zero
  all_goals first
    | exact fA_ne n | exact gA_ne n | exact P10A_ne n
    | exact peC_linA_ne n _ (by norm_num) | exact peC_const_ne n _ (by norm_num)

/-- (R1): Θ = Γ = 0 has no solution. -/
public theorem R1_elim (n : ℕ) (x : K) (hQ1 : eval2 (n : K) x Q1a = 0)
    (hG : eval2 (n : K) x GamA = 0) : False := by
  have hD := cert2_zero (n : K) x GeoC1.Ua Q1a GeoC1.Va GamA GeoC1.Da GeoC1.x_check hQ1 hG
  exact peC_D1_ne n (peC_final (n : K) x _ _ GeoC1.D_check hD)

/-- (R2): Θ_1 = 0 and det E = 0 have no common solution. -/
public theorem R2_elim (n : ℕ) (x : K) (hT : eval2 (n : K) x R2Th = 0)
    (hV : eval2 (n : K) x R2Dl = 0) : False := by
  have hD := cert2_zero (n : K) x GeoC23.U2a R2Th GeoC23.V2a R2Dl GeoC23.D2a GeoC23.R2_check hT hV
  exact peC_D2_ne n (peC_final (n : K) x _ _ GeoC23.D2_check hD)

/-- (R3): Θ_2 = 0 and det E = 0 have no common solution. -/
public theorem R3_elim (n : ℕ) (x : K) (hT : eval2 (n : K) x R3Th = 0)
    (hV : eval2 (n : K) x R3Dl = 0) : False := by
  have hD := cert2_zero (n : K) x GeoC23.U3a R3Th GeoC23.V3a R3Dl GeoC23.D3a GeoC23.R3_check hT hV
  exact peC_D3_ne n (peC_final (n : K) x _ _ GeoC23.D3_check hD)

end RK.ThmA.GeoEl
