import Kaleidoscopes.OrbitGraph
import Kaleidoscopes.Slice

/-!
# Chambers, sets with exactly one point of every orbit

Let `H` be a group with an action on a set `V`. A set `C ⊆ V` is a *slice* for the action
(`IsSlice H C`) if every `H`-orbit has exactly one point in `C`. By Lemma S12, the closed chamber
of a finite reflection group is a slice. The proofs for the three classical families are in
`ChamberA.lean`, `ChamberB.lean`, and `ChamberD.lean`.

Below is the part of the statement without dependence on the group.

* `sliceEquiv` is a bijection between the points of a slice and the orbits.
* `IsSlice.wall` is the reflecting wall. Let `y` be a point of the slice and `g` a group element.
  The only point of the slice in the orbit of `g • y` is `y`.
* `isSlice_Dp` is the lemma `slice` of `Slice.lean` in the form of `IsSlice`.
-/

namespace Kaleidoscopes

section Generic

variable (H : Type*) {V : Type*} [Group H] [MulAction H V]

/-- `C` is a slice for the action of `H` on `V`. Every `H`-orbit has exactly one point in `C`. -/
def IsSlice (C : Set V) : Prop := ∀ x, ∃! y, y ∈ MulAction.orbit H x ∧ y ∈ C

variable {H} {C : Set V}

/-- Every orbit has a point of the slice. -/
theorem IsSlice.exists_mem (hC : IsSlice H C) (x : V) : ∃ y ∈ MulAction.orbit H x, y ∈ C := by
  obtain ⟨y, ⟨hy, hyC⟩, _⟩ := hC x
  exact ⟨y, hy, hyC⟩

/-- Two points of a slice in the same orbit are equal. -/
theorem IsSlice.eq_of_mem_orbit (hC : IsSlice H C) {y u : V} (hy : y ∈ C) (hu : u ∈ C)
    (h : u ∈ MulAction.orbit H y) : u = y := by
  obtain ⟨c, _, hc⟩ := hC y
  exact (hc u ⟨h, hu⟩).trans (hc y ⟨MulAction.mem_orbit_self y, hy⟩).symm

/-- **Reflecting wall, general form.** Let `C` be a slice, `y` a point of `C`, and `g` a group
element. The only point of `C` in the orbit of `g • y` is `y`. -/
theorem IsSlice.wall (hC : IsSlice H C) {y : V} (hy : y ∈ C) (g : H) {u : V}
    (hu : u ∈ MulAction.orbit H (g • y)) (huC : u ∈ C) : u = y := by
  rw [MulAction.orbit_smul] at hu
  exact hC.eq_of_mem_orbit hy huC hu

/-- The map from the points of a slice to the orbits is injective. -/
theorem IsSlice.orb_injective (hC : IsSlice H C) :
    Function.Injective (fun y : C => orb H (y : V)) := by
  intro y₁ y₂ h
  have h' : orb H (y₁ : V) = orb H (y₂ : V) := h
  obtain ⟨g, hg⟩ := (orb_eq_iff H).mp h'
  exact Subtype.ext (hC.eq_of_mem_orbit y₂.2 y₁.2 (MulAction.mem_orbit_iff.mpr ⟨g, hg⟩))

/-- The map from the points of a slice to the orbits is surjective. -/
theorem IsSlice.orb_surjective (hC : IsSlice H C) :
    Function.Surjective (fun y : C => orb H (y : V)) := by
  intro O
  obtain ⟨x, rfl⟩ := Quotient.exists_rep O
  obtain ⟨y, hy, hyC⟩ := hC.exists_mem x
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact ⟨⟨g • x, hyC⟩, orb_smul H g x⟩

/-- The bijection between the points of a slice and the orbits, with a point of the slice mapped to
the orbit of the point. -/
noncomputable def sliceEquiv (hC : IsSlice H C) : C ≃ Orb H V :=
  Equiv.ofBijective (fun y : C => orb H (y : V)) ⟨hC.orb_injective, hC.orb_surjective⟩

theorem sliceEquiv_apply (hC : IsSlice H C) (y : C) : sliceEquiv hC y = orb H (y : V) := rfl

/-- The image of the orbit of `x` under the inverse of `sliceEquiv` is the point of the slice in the
orbit of `x`. -/
theorem sliceEquiv_symm_mem_orbit (hC : IsSlice H C) (x : V) :
    ((sliceEquiv hC).symm (orb H x) : V) ∈ MulAction.orbit H x := by
  have h : orb H (((sliceEquiv hC).symm (orb H x) : C) : V) = orb H x :=
    (sliceEquiv hC).apply_symm_apply (orb H x)
  obtain ⟨g, hg⟩ := (orb_eq_iff H).mp h
  exact MulAction.mem_orbit_iff.mpr ⟨g, hg⟩

end Generic

section Perm

variable {V : Type*}

/-- For a group `K` of permutations of `V`, the image of a point of an orbit under an element of `K`
is in the same orbit. -/
theorem perm_apply_mem_orbit {K : Subgroup (Equiv.Perm V)} {z w : V}
    (hw : w ∈ MulAction.orbit K z) {g : Equiv.Perm V} (hg : g ∈ K) :
    g w ∈ MulAction.orbit K z := by
  obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hw
  refine MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩ * h, ?_⟩
  rw [mul_smul]
  rfl

end Perm

/-- **Lemma S12 for `I_2(p)`, in the form of a slice.** For `p ≥ 1`, the closed wedge between the
two mirrors is a slice for the group `I_2(p)` (`Dp p` in Lean). -/
theorem isSlice_Dp (p : ℕ) (hp : 1 ≤ p) : IsSlice (Dp p) (wedge p) := fun z => slice p hp z

end Kaleidoscopes
