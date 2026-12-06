module

public import RKBound.P2.ThmA.Step3

/-!
# Thm A (part d): the interface theorem `thmA_reduction` (blueprint §4.2)

Every point of Cat_n(8,11) with c_11 ≠ 1 gives a solution of eq:system (`SystemA`, part e) for some
family and row. `system_of_data` is the homogeneity bookkeeping (normalizers κ, κ'; ψ written by
its coefficients; the divided difference `qdivA` equals κ' q because ψ(y) = 0; J²h = κ·`hJ2Fam`).

Helper lemmas added by proof agents must carry the prefix `dr_`.
-/

open Polynomial Finset BigOperators

noncomputable section

namespace RK.ThmA.DR

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- A polynomial of degree ≤ 2 is `C q0 + C q1 X + C q2 X²`. -/
theorem dr_quad {q : K[X]} (hq : q.natDegree ≤ 2) :
    q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 := by
  ext k
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have : k ≠ 0 := by omega
    have : k ≠ 1 := by omega
    have : k ≠ 2 := by omega
    simp [*, eq_comm]

/-- Homogeneity bookkeeping: normalized data give a solution of eq:system. -/
theorem system_of_data (n : ℕ) (fam : FamA) (row : RowA) (x y c8 κ κ' : K) (q hh : K[X])
    (hq : q.natDegree ≤ 2) (hκ : κ ≠ 0) (hx : x ≠ 0) (hhF : hh = C κ * hFam x fam)
    (hM : MomNorm n (C κ' * ((X - C y) * q)) x fam)
    (hov : Lmom n (q * polyJ (polyJ hh)) = 0)
    (hrow : RowCond n ((X - C y) * hh) c8 row) :
    ∃ a0 a1 a2 a3 : K, SystemA n fam row x y c8 a0 a1 a2 a3 := by
  obtain ⟨r0, r1, r2, hqr⟩ : ∃ r0 r1 r2 : K, C κ' * q = C r0 + C r1 * X + C r2 * X ^ 2 := by
    refine ⟨κ' * q.coeff 0, κ' * q.coeff 1, κ' * q.coeff 2, ?_⟩
    conv_lhs => rw [dr_quad hq]
    simp only [map_mul]
    ring
  have hpsi : psiA (-(y * r0)) (r0 - y * r1) (r1 - y * r2) r2 = C κ' * ((X - C y) * q) := by
    rw [show C κ' * ((X - C y) * q) = (X - C y) * (C κ' * q) by ring, hqr]
    simp only [psiA, map_sub, map_neg, map_mul]
    ring
  have hqd : qdivA (r0 - y * r1) (r1 - y * r2) r2 y = C κ' * q := by
    rw [hqr]
    simp only [qdivA]
    rw [show r1 - y * r2 + r2 * y = r1 by ring,
      show r0 - y * r1 + (r1 - y * r2) * y + r2 * y ^ 2 = r0 by ring]
    ring
  refine ⟨-(y * r0), r0 - y * r1, r1 - y * r2, r2, hx, ?_, by ring, ?_, ?_⟩
  · rw [hpsi]; exact hM
  · have hJ : polyJ (polyJ hh) = C κ * polyJ (polyJ (hFam x fam)) := by
      rw [hhF, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul]
    rw [hJ, show q * (C κ * polyJ (polyJ (hFam x fam))) =
        C κ * (q * polyJ (polyJ (hFam x fam))) by ring, Lmom_C_mul] at hov
    have h0 := (mul_eq_zero.1 hov).resolve_left hκ
    rw [hqd, ← D0.polyJ_polyJ_hFam, mul_assoc, LmomA_C_mul, ← D0.Lmom_eq_LmomA, h0, mul_zero]
  · rw [hhF, show (X - C y) * (C κ * hFam x fam) = C κ * ((X - C y) * hFam x fam) by ring] at hrow
    cases row with
    | R1 =>
      obtain ⟨h2, h3, h4⟩ := hrow
      refine ⟨fun h => h2 (by rw [LmomA_C_mul, h, mul_zero]),
        fun h => h3 (by rw [LmomA_C_mul, h, mul_zero]), fun i hi => ?_⟩
      have := h4 i hi
      rw [show X ^ i * (X - C c8) * (C κ * ((X - C y) * hFam x fam)) =
          C κ * (X ^ i * (X - C c8) * ((X - C y) * hFam x fam)) by ring, LmomA_C_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hκ
    | R2 =>
      obtain ⟨h3, h1, h2⟩ := hrow
      rw [LmomA_C_mul] at h3 h1 h2
      exact ⟨right_ne_zero_of_mul h3, (mul_eq_zero.1 h1).resolve_left hκ,
        (mul_eq_zero.1 h2).resolve_left hκ⟩
    | R3 =>
      obtain ⟨h2, h3⟩ := hrow
      rw [LmomA_C_mul] at h2 h3
      exact ⟨(mul_eq_zero.1 h2).resolve_left hκ, (mul_eq_zero.1 h3).resolve_left hκ⟩

end RK.ThmA.DR

namespace RK.ThmA

variable {K : Type*} [Field K] [CharZero K]

/-- **Thm A, Steps 1–3** (blueprint §4.2): reduction of Cat_n(8,11) with c_11 ≠ 1 to eq:system. -/
public theorem thmA_reduction {n : ℕ} {a : Tab K} {b : Vec K} (h : Cat n 8 11 a b)
    (hc : nodes a 10 ≠ 1) :
    ∃ (fam : FamA) (row : RowA) (x y c8 a0 a1 a2 a3 : K), SystemA n fam row x y c8 a0 a1 a2 a3 := by
  obtain ⟨v, hh, hR, hne, hv, hv5⟩ := D2.step2a h hc
  obtain ⟨u, q, hq, hG, hu6, hu⟩ := D2b.step2b h hc
  have hq0 : q ≠ 0 := D2.q_ne_zero h hc hG hu6 hu
  have h56 : nodes a 5 = nodes a 6 := D2e.c5_eq_c6 h hc hq0 hq hG hu hu6 hR hv hne hv5
  obtain ⟨hG', hu'⟩ := D3.step3_left (y := nodes a 5) hG hu rfl h56.symm
  obtain ⟨hR'', hv''⟩ := D3.step3_right (y := nodes a 5) hR hv rfl h56.symm
  obtain ⟨-, hov⟩ := D2.overlap hG hu hu6 hR hv
  have hψ0 : (X - C (nodes a 5)) * q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hq0
  have hψ : ((X - C (nodes a 5)) * q).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  obtain ⟨e1, e2, e3⟩ := D0.orth3 hG' hu' hR hv
  have hI5 : Irred a 5 := (D0.irred_11 h).mono (by norm_num)
  have hG5 := hG'.trunc (r := 5) (by norm_num) (fun i h1 h2 => hu' i h1 (by omega))
  obtain ⟨row, hrow⟩ : ∃ row : RowA, RowCond n ((X - C (nodes a 5)) * hh) (nodes a 7) row := by
    rcases D3.step3_rows h hc hR'' hv'' with hr | hr | hr
    · exact ⟨_, hr⟩
    · exact ⟨_, hr⟩
    · exact ⟨_, hr⟩
  have hmono : ∀ (γ : K) (d : ℕ), γ ≠ 0 → 1 ≤ d → d ≤ 3 → hh ≠ C γ * X ^ d := by
    intro γ d hγ h1 h3 heq
    rw [heq] at hrow
    exact D3.not_monomial n hγ h1 h3 row hrow
  obtain ⟨fam, x, κ, κ', hx, hκ, -, hhF, hM⟩ :=
    D3.families hI5 hG5 hψ0 hψ hR hne e1 e2 e3 hmono
  obtain ⟨a0, a1, a2, a3, hS⟩ :=
    DR.system_of_data n fam row x (nodes a 5) (nodes a 7) κ κ' q hh hq hκ hx hhF hM hov hrow
  exact ⟨fam, row, x, nodes a 5, nodes a 7, a0, a1, a2, a3, hS⟩

end RK.ThmA
