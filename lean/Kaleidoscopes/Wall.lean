import Kaleidoscopes.Slice

/-!
# Each mirror is a reflecting wall

The statement is a sentence of SI Sec. S3, after the proof of Proposition 2. Let `σ` be the
reflection in one of the two mirrors of `I_2(p)` (`Dp p` in Lean). A point `z` of the neighboring
wedge `σ W` has exactly one image in the wedge `W`, and the image is `σ z`.
-/

namespace Kaleidoscopes

open Complex Real

/-- Every reflection is an involution, `σ (σ z) = z`. -/
theorem refl_refl (θ : ℝ) (z : ℂ) : refl θ (refl θ z) = z := (refl θ).left_inv z

/-- The reflection in the mirror at the angle `π / p` is an element of `I_2(p)`. -/
theorem refl_pi_div_mem (p : ℕ) : refl (π / p) ∈ Dp p := Subgroup.subset_closure (by simp)

/-- **Each mirror is a reflecting wall.** Let `p ≥ 1`, and let `σ` be the reflection in one of the
two mirrors at the angles `0` and `π / p`. For every point `z` of the wedge `σ W` across the mirror,
the point `σ z` is in the orbit of `z` and in the wedge `W`, and `σ z` is the only point of the
orbit of `z` in `W`. -/
theorem mirror_wall (p : ℕ) (hp : 1 ≤ p) {σ : Equiv.Perm ℂ}
    (hσ : σ = refl 0 ∨ σ = refl (π / p)) (z : ℂ) (hz : z ∈ σ '' wedge p) :
    σ z ∈ MulAction.orbit (Dp p) z ∧ σ z ∈ wedge p ∧
      ∀ w, w ∈ MulAction.orbit (Dp p) z → w ∈ wedge p → w = σ z := by
  have hmem : σ ∈ Dp p := by
    rcases hσ with rfl | rfl
    · exact refl_zero_mem p
    · exact refl_pi_div_mem p
  have hinv : ∀ u, σ (σ u) = u := by
    rcases hσ with rfl | rfl
    · exact refl_refl 0
    · exact refl_refl (π / p)
  obtain ⟨u, hu, rfl⟩ := hz
  have h1 : σ (σ u) ∈ MulAction.orbit (Dp p) (σ u) :=
    MulAction.mem_orbit_iff.mpr ⟨⟨σ, hmem⟩, rfl⟩
  have h2 : σ (σ u) ∈ wedge p := by
    rw [hinv]
    exact hu
  refine ⟨h1, h2, fun w hw hwW => ?_⟩
  obtain ⟨c, _, hc⟩ := slice p hp (σ u)
  exact (hc w ⟨hw, hwW⟩).trans (hc _ ⟨h1, h2⟩).symm

end Kaleidoscopes
