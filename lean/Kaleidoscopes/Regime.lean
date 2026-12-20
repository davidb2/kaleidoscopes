import Kaleidoscopes.Model

/-!
# One update map for every `b` with `1.8 < b < 2` (Lemma S1, second claim)

For `w = 1`, the comparison of a cooperator payoff `1 + i` with a defector payoff `b j`, for
`0 ≤ i, j ≤ 8`, has the same result for every `b` with `1.8 < b < 2`. In the update, only
cooperator payoffs and defector payoffs are compared. Hence, on every graph with at most eight
neighbors per individual, the update map is the same for every such `b` and every tie rule.
-/

namespace Kaleidoscopes

open Strat

/-- The comparisons of `1 + i` with `b j` are the same for any two `b, b'` in `(1.8, 2)`. -/
theorem regime_cmp {b b' : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2) (hb1' : 9 / 5 < b')
    (hb2' : b' < 2) (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) :
    (b * j < 1 + i ↔ b' * j < 1 + i) ∧ (1 + i < b * j ↔ 1 + i < b' * j) := by
  have hcase : 2 * j ≤ 1 + i ∨ 5 * (1 + i) ≤ 9 * j := by
    interval_cases j <;> omega
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases hcase with h | h
  · have hr : (2 : ℝ) * j ≤ 1 + i := by exact_mod_cast h
    have e : b * j < 1 + i ∧ b' * j < 1 + i := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · have hj0 : (j : ℝ) = 0 := by exact_mod_cast h0
        rw [hj0, mul_zero, mul_zero]
        constructor <;> linarith
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
        constructor <;> nlinarith
    obtain ⟨e1, e2⟩ := e
    constructor <;> constructor <;> intro _ <;> linarith
  · have hr : (5 : ℝ) * (1 + i) ≤ 9 * j := by exact_mod_cast h
    have hpos : 1 ≤ j := by omega
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
    have e1 : 1 + i < b * j := by nlinarith
    have e2 : 1 + i < b' * j := by nlinarith
    constructor <;> constructor <;> intro _ <;> linarith

/-- **Lemma S1, second claim, for the update map.** On a graph with at most eight neighbors per
individual and with `w = 1`, the update maps for any two `b, b'` in `(1.8, 2)` are equal, for every
tie rule. -/
theorem regime_same_step {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ x, G.degree x ≤ 8) {b b' : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2)
    (hb1' : 9 / 5 < b') (hb2' : b' < 2) (tie : TieRule V) :
    step G 1 b tie = step G 1 b' tie := by
  funext s x
  have hk : ∀ y, numC G s y ≤ 8 := fun y => (numC_le_degree G s y).trans (hdeg y)
  have hcmp := fun y z =>
    regime_cmp hb1 hb2 hb1' hb2' (numC G s y) (numC G s z) (hk y) (hk z)
  have hC : CWins (nbhd G x) s (payoff G 1 b s) ↔ CWins (nbhd G x) s (payoff G 1 b' s) := by
    unfold CWins
    constructor
    · rintro ⟨y, hy, hyC, H⟩
      refine ⟨y, hy, hyC, fun z hz hzD => ?_⟩
      have h1 := H z hz hzD
      rw [payoff_of_D G hzD, payoff_of_C G hyC] at h1
      rw [payoff_of_D G hzD, payoff_of_C G hyC]
      exact (hcmp y z).1.mp h1
    · rintro ⟨y, hy, hyC, H⟩
      refine ⟨y, hy, hyC, fun z hz hzD => ?_⟩
      have h1 := H z hz hzD
      rw [payoff_of_D G hzD, payoff_of_C G hyC] at h1
      rw [payoff_of_D G hzD, payoff_of_C G hyC]
      exact (hcmp y z).1.mpr h1
  have hD : DWins (nbhd G x) s (payoff G 1 b s) ↔ DWins (nbhd G x) s (payoff G 1 b' s) := by
    unfold DWins
    constructor
    · rintro ⟨y, hy, hyD, H⟩
      refine ⟨y, hy, hyD, fun z hz hzC => ?_⟩
      have h1 := H z hz hzC
      rw [payoff_of_C G hzC, payoff_of_D G hyD] at h1
      rw [payoff_of_C G hzC, payoff_of_D G hyD]
      exact (hcmp z y).2.mp h1
    · rintro ⟨y, hy, hyD, H⟩
      refine ⟨y, hy, hyD, fun z hz hzC => ?_⟩
      have h1 := H z hz hzC
      rw [payoff_of_C G hzC, payoff_of_D G hyD] at h1
      rw [payoff_of_C G hzC, payoff_of_D G hyD]
      exact (hcmp z y).2.mpr h1
  show imitate (nbhd G x) s (payoff G 1 b s) (tie s x) =
    imitate (nbhd G x) s (payoff G 1 b' s) (tie s x)
  unfold imitate
  rw [propext hC, propext hD]

/-- For all `b` in `(1.8, 2)`, the trajectories from every initial state are equal. -/
theorem regime_same_iterate {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ x, G.degree x ≤ 8) {b b' : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2)
    (hb1' : 9 / 5 < b') (hb2' : b' < 2) (tie : TieRule V) (s₀ : V → Strat) (t : ℕ) :
    (step G 1 b tie)^[t] s₀ = (step G 1 b' tie)^[t] s₀ := by
  rw [regime_same_step G hdeg hb1 hb2 hb1' hb2' tie]

end Kaleidoscopes
