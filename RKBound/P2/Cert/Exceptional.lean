module

public import RKBound.P2.Cert.Arr

@[expose] public section

/-!
# Phase II part e: nonvanishing at natural numbers (blueprint E0.3, E0.4)

"Harmless" factors `(n + l)`, `l ≥ 1`, and the four exceptional polynomials of proof.tex,
Appendix A:

* f  = 17n³ − 56n² − 619n − 942   (one real root ≈ 8.408; f(9+m) = 17m³+403m²+2504m+1344),
* g* = 17n³ − 5n² − 680n − 1600   (g*(n) = f(n+1); g*(8+m) = the same shifted polynomial),
* e  = 1019n³ + 1387n² − 13031n − 25663 (e(4+m) = 1019m³+13615m²+46977m+9621),
* P10 (degree 10, positive coefficients).

Each is nonzero at every `n : ℕ`, first over `ℤ`, then in every field of characteristic zero, both
as an explicit expression and in array form (`fA`, `gA`, `eA`, `P10A`, `linA l`) for the certificate
files. Proofs as in the prototype `scripts/p2e_proto_R1_chain.lean`.
-/

namespace RK.Cert

/-! ## Over ℤ -/

theorem f_ne (n : ℕ) : 17 * (n : ℤ) ^ 3 - 56 * (n : ℤ) ^ 2 - 619 * (n : ℤ) - 942 ≠ 0 := by
  rcases lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 17 * ((9 + m : ℕ) : ℤ) ^ 3 - 56 * ((9 + m : ℕ) : ℤ) ^ 2 - 619 * ((9 + m : ℕ) : ℤ) - 942
        = 17 * (m : ℤ) ^ 3 + 403 * (m : ℤ) ^ 2 + 2504 * (m : ℤ) + 1344 := by push_cast; ring
    rw [this]; positivity

theorem g_ne (n : ℕ) : 17 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 680 * (n : ℤ) - 1600 ≠ 0 := by
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 17 * ((8 + m : ℕ) : ℤ) ^ 3 - 5 * ((8 + m : ℕ) : ℤ) ^ 2 - 680 * ((8 + m : ℕ) : ℤ) - 1600
        = 17 * (m : ℤ) ^ 3 + 403 * (m : ℤ) ^ 2 + 2504 * (m : ℤ) + 1344 := by push_cast; ring
    rw [this]; positivity

theorem e_ne (n : ℕ) : 1019 * (n : ℤ) ^ 3 + 1387 * (n : ℤ) ^ 2 - 13031 * (n : ℤ) - 25663 ≠ 0 := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have : 1019 * ((4 + m : ℕ) : ℤ) ^ 3 + 1387 * ((4 + m : ℕ) : ℤ) ^ 2 - 13031 * ((4 + m : ℕ) : ℤ)
        - 25663 = 1019 * (m : ℤ) ^ 3 + 13615 * (m : ℤ) ^ 2 + 46977 * (m : ℤ) + 9621 := by
      push_cast; ring
    rw [this]; positivity

/-! ## Arrays (variable `n`) -/

def fA : P1 := [-942, -619, -56, 17]
def gA : P1 := [-1600, -680, -5, 17]
def eA : P1 := [-25663, -13031, 1387, 1019]
def P10A : P1 := [2436961000000, 5053769416720, 4421968363929, 2120860570232, 610179068588,
  110529346632, 13565439206, 1275659528, 89596044, 3754408, 181897]
/-- `n + l`. -/
def linA (l : ℤ) : P1 := [l, 1]

theorem P10A_pos (n : ℕ) : 0 < eval1 (n : ℤ) P10A := by
  simp only [P10A, eval1_cons, eval1_nil]; positivity

variable {K : Type*} [Field K] [CharZero K]

/-! ## In a field of characteristic zero -/

/-- `n + l ≠ 0` for `l ≥ 1` (harmless factor). -/
theorem cast_add_ne (n l : ℕ) (hl : l ≠ 0) : (n : K) + (l : K) ≠ 0 := by
  exact_mod_cast (by omega : n + l ≠ 0)

theorem fK_ne (n : ℕ) : 17 * (n : K) ^ 3 - 56 * (n : K) ^ 2 - 619 * (n : K) - 942 ≠ 0 := by
  exact_mod_cast f_ne n

theorem gK_ne (n : ℕ) : 17 * (n : K) ^ 3 - 5 * (n : K) ^ 2 - 680 * (n : K) - 1600 ≠ 0 := by
  exact_mod_cast g_ne n

theorem eK_ne (n : ℕ) : 1019 * (n : K) ^ 3 + 1387 * (n : K) ^ 2 - 13031 * (n : K) - 25663 ≠ 0 := by
  exact_mod_cast e_ne n

theorem fA_ne (n : ℕ) : eval1 (n : K) fA ≠ 0 := by
  have h : eval1 (n : K) fA = 17 * (n : K) ^ 3 - 56 * (n : K) ^ 2 - 619 * (n : K) - 942 := by
    simp only [fA, eval1_cons, eval1_nil]; push_cast; ring
  rw [h]; exact fK_ne n

theorem gA_ne (n : ℕ) : eval1 (n : K) gA ≠ 0 := by
  have h : eval1 (n : K) gA = 17 * (n : K) ^ 3 - 5 * (n : K) ^ 2 - 680 * (n : K) - 1600 := by
    simp only [gA, eval1_cons, eval1_nil]; push_cast; ring
  rw [h]; exact gK_ne n

theorem eA_ne (n : ℕ) : eval1 (n : K) eA ≠ 0 := by
  have h : eval1 (n : K) eA = 1019 * (n : K) ^ 3 + 1387 * (n : K) ^ 2 - 13031 * (n : K) - 25663 := by
    simp only [eA, eval1_cons, eval1_nil]; push_cast; ring
  rw [h]; exact eK_ne n

theorem P10A_ne (n : ℕ) : eval1 (n : K) P10A ≠ 0 := by
  rw [eval1_cast]; exact Int.cast_ne_zero.mpr (ne_of_gt (P10A_pos n))

theorem linA_ne (n l : ℕ) (hl : l ≠ 0) : eval1 (n : K) (linA (l : ℤ)) ≠ 0 := by
  have h : eval1 (n : K) (linA (l : ℤ)) = (n : K) + (l : K) := by simp [linA]; ring
  rw [h]; exact cast_add_ne n l hl

end RK.Cert
