module

public import RKBound.Gen.Pivot
public import RKBound.Gen.Degen

/-!
# WP9: Butcher's Theorem 4.3

Blueprint `notes/butcher1975_blueprint.md` §2.3, §2.5, §8 WP9. With Butcher's `s = N + 1`,
`q = ⌊(p-1)/2⌋ = q43 p`, `r = ⌊(s-q)/2⌋ = r43 N p`: if `5 ≤ p`, `p + 2 ≤ 2s ≤ 3p - 5` and every
scheme with `s - 1 - r` stages and order `p - r` is degenerate, then every scheme with `s` stages
and order `p` is degenerate. (`5 ≤ p` excludes only `(s,p) = (3,4)`, where Theorem 4.3 is never
applied; "Runge-Kutta scheme" in Butcher's statement means generalized scheme.)

The index facts are in `Gen/Defs.lean` (`r43_pos`, `q43_bound`, `qr43_bound`, `r43_le`,
`e43_le`, `count43`, `lowerRight43`). `thm43` is proved from
`case_i`, `case_ii`, `pair1`, `pair2`, `pair3` and `thm42_iter`; all are proved (no `sorry`).
-/

open Finset BigOperators

noncomputable section

namespace RK

variable {K : Type*} [Field K] [CharZero K]
variable {m n p N : ℕ} {c d : Vec K} {a : Tab K} {b : Vec K}

/-- **Case (i)** ([R] NOTE 7): `c_2 = c_3 = 0` implies `c_s = 1` (Lemma 3.8, delete the first two
stages; then (H2) if `r ≥ 2`, the hypothesis `hH` if `r = 1`). -/
theorem case_i (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p))
    (hH2 : 2 ≤ r43 N p → NoGen K (N - 2) (p - 1))
    (hG : GOrd m n p N c d a b) (hc0 : c 0 = 0) (hc1 : c 1 = 0) : c (N - 1) = 1 := by
  have hr1 := r43_pos hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hS := hG.scale
  have hS1 := hS.dropFirst (by simp [hc0])
  have hS2 := hS1.dropFirst (by simp [hc1])
  rw [show N - 1 - 1 = N - 2 by omega] at hS2
  rcases Nat.lt_or_ge (r43 N p) 2 with hr | hr
  · have hr' : r43 N p = 1 := by omega
    rw [hr', show N - 1 - 1 = N - 2 by omega] at hH
    have hD := (hH _ _ _ _ ⟨m + 1, n, hS2⟩).2
    simp only [shV_apply] at hD
    rwa [show N - 2 - 1 + 1 + 1 = N - 1 by omega] at hD
  · exact absurd ⟨m + 1, n, hS2⟩ (hH2 hr _ _ _ _)

/-- **Case (ii)** ([R] NOTE 7): `c_{s-1} = c_s = 1` implies `c_2 = 0` (Lemma 3.7, delete the last
two stages; then (H2) if `r ≥ 2`, the hypothesis `hH` if `r = 1`). -/
theorem case_ii (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p))
    (hH2 : 2 ≤ r43 N p → NoGen K (N - 2) (p - 1))
    (hG : GOrd m n p N c d a b) (hcm : c (N - 2) = 1) (hcl : c (N - 1) = 1) : c 0 = 0 := by
  have hr1 := r43_pos hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hW := hG.weight
  have hW1 := hW.dropLast (by simp [hcl])
  have hW2 := hW1.dropLast (by
    rw [show N - 1 - 1 = N - 2 by omega]; simp [hcm])
  rw [show N - 1 - 1 = N - 2 by omega] at hW2
  rcases Nat.lt_or_ge (r43 N p) 2 with hr | hr
  · have hr' : r43 N p = 1 := by omega
    rw [hr', show N - 1 - 1 = N - 2 by omega] at hH
    exact (hH _ _ _ _ ⟨m, n + 1, hW2⟩).1
  · exact absurd ⟨m, n + 1, hW2⟩ (hH2 hr _ _ _ _)

/-- **Theorem 4.3** (generalized schemes; `N = s - 1` effective stages). -/
public theorem thm43 (hp5 : 5 ≤ p) (h1 : p + 2 ≤ 2 * (N + 1)) (h2 : 2 * (N + 1) + 5 ≤ 3 * p)
    (hH : AllDegen K (N - 1 - r43 N p) (p - r43 N p)) : AllDegen K N p := by
  rintro c d a b ⟨m, n, hG⟩
  have hr1 := r43_pos hp5 h1 h2
  have hrN := r43_le hp5 h1 h2
  have hqr := qr43_bound hp5 h1 h2
  -- (H1): Theorem 4.2 with `l = 1`
  have hH1 : NoGen K (N - r43 N p) (p - r43 N p + 1) := by
    have := thm42_iter (l := 1) le_rfl hH
    rwa [show N - 1 - r43 N p + 1 = N - r43 N p by omega] at this
  -- (H2): Theorem 4.2 with `l = r - 1`
  have hH2 : 2 ≤ r43 N p → NoGen K (N - 2) (p - 1) := by
    intro hr2
    have := thm42_iter (l := r43 N p - 1) (by omega) hH
    rwa [show N - 1 - r43 N p + (r43 N p - 1) = N - 2 by omega,
      show p - r43 N p + (r43 N p - 1) = p - 1 by omega] at this
  have P1 := pair1 hp5 h1 h2 hH hH1 hG
  have P2 := pair2 hp5 h1 h2 hH hH1 hG
  have Ci := case_i hp5 h1 h2 hH hH2 hG
  have Cii := case_ii hp5 h1 h2 hH hH2 hG
  rcases P1 with h0 | hm <;> rcases P2 with hl | h1'
  · exact ⟨h0, hl⟩                               -- (iv)
  · exact ⟨h0, Ci h0 h1'⟩                        -- (i)
  · exact ⟨Cii hm hl, hl⟩                        -- (ii)
  · rcases pair3 hp5 h1 h2 hH hH1 hG h1' with h0 | hl   -- (iii)
    · exact ⟨h0, Ci h0 h1'⟩
    · exact ⟨Cii hm hl, hl⟩

end RK

end
