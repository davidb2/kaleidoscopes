import Kaleidoscopes.Chamber

/-!
# On symmetric states, the game is the chamber game (Proposition 2)

Let `H` be a group with an action on the individuals `V` of a graph `G` by automorphisms, and let
`C ⊆ V` be a slice for the action (`IsSlice H C`). Every orbit has exactly one point in `C`. For a
reflection group, `C` is the set of individuals in one closed chamber.

* `IsSlice.rho z` is the individual `ρ(z)` of the Letter, the point of `C` in the orbit of `z`. The
  Lean name `rho` alone is a rotation in `Slice.lean`.
* An `H`-invariant state is determined by the restriction to `C`. Every state on `C` has exactly
  one `H`-invariant extension `chamberExt hC sC` (`chamberStateEquiv`).
* `chamberStep` is the update map `M_C` of the chamber game. Every individual `x` of `C` has the
  payoff of the game of `Model.lean` against the neighbors of `x` in `G`, and the strategy of a
  neighbor `z` outside `C` is the strategy of the individual `ρ(z)` of `C` (`numC_chamberExt`,
  `chamberStep_eq_imitate`).
* `chamber_conjugacy` is Proposition 2. For an `H`-invariant state without ties, the restriction
  to `C` of the next state equals `M_C` of the restriction of the state.
-/

namespace Kaleidoscopes

section ChamberGame

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
  {H : Type*} [Group H] [MulAction H V] {C : Set V}

/-! ### The map `ρ` onto the slice -/

/-- The point of the slice `C` in the orbit of `z`. -/
noncomputable def IsSlice.rho (hC : IsSlice H C) (z : V) : V := Classical.choose (hC z).exists

theorem IsSlice.rho_mem_orbit (hC : IsSlice H C) (z : V) : hC.rho z ∈ MulAction.orbit H z :=
  (Classical.choose_spec (hC z).exists).1

theorem IsSlice.rho_mem (hC : IsSlice H C) (z : V) : hC.rho z ∈ C :=
  (Classical.choose_spec (hC z).exists).2

/-- `rho z` is the only point of `C` in the orbit of `z`. -/
theorem IsSlice.rho_eq (hC : IsSlice H C) {z y : V} (hy : y ∈ MulAction.orbit H z)
    (hyC : y ∈ C) : hC.rho z = y :=
  (hC z).unique ⟨hC.rho_mem_orbit z, hC.rho_mem z⟩ ⟨hy, hyC⟩

theorem IsSlice.rho_of_mem (hC : IsSlice H C) {z : V} (hz : z ∈ C) : hC.rho z = z :=
  hC.rho_eq (MulAction.mem_orbit_self z) hz

theorem IsSlice.rho_smul (hC : IsSlice H C) (g : H) (z : V) : hC.rho (g • z) = hC.rho z := by
  apply hC.rho_eq
  · rw [MulAction.orbit_smul]
    exact hC.rho_mem_orbit z
  · exact hC.rho_mem z

theorem IsSlice.rho_rho (hC : IsSlice H C) (z : V) : hC.rho (hC.rho z) = hC.rho z :=
  hC.rho_of_mem (hC.rho_mem z)

/-! ### Invariant states are constant on orbits -/

/-- An `H`-invariant state has the same value at `z` and at the point `rho z` of the slice. -/
theorem invariant_apply_rho (hC : IsSlice H C) {s : V → Strat} (hs : IsInvariant H s) (z : V) :
    s z = s (hC.rho z) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hC.rho_mem_orbit z)
  rw [← hg]
  exact (hs g z).symm

/-- For an `H`-invariant state the number of cooperating neighbors is constant on orbits. -/
theorem numC_smul_of_invariant (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    {s : V → Strat} (hs : IsInvariant H s) (g : H) (x : V) :
    numC G s (g • x) = numC G s x := by
  let e : V ≃ V := MulAction.toPerm g
  have he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y := fun x y => hH g x y
  have hse : s ∘ e = s := by
    funext y
    exact hs g y
  have h := numC_equiv G e he s x
  rw [hse] at h
  exact h

/-- For an `H`-invariant state the payoff is constant on orbits. -/
theorem payoff_smul_of_invariant (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) {s : V → Strat} (hs : IsInvariant H s) (g : H) (x : V) :
    payoff G w b s (g • x) = payoff G w b s x := by
  let e : V ≃ V := MulAction.toPerm g
  have he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y := fun x y => hH g x y
  have hse : s ∘ e = s := by
    funext y
    exact hs g y
  have h := payoff_equiv G e he w b s x
  rw [hse] at h
  exact h

/-- For an `H`-invariant state the payoff of `z` is the payoff of the point `rho z` of the
slice. -/
theorem payoff_rho (hC : IsSlice H C)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) {s : V → Strat} (hs : IsInvariant H s) (z : V) :
    payoff G w b s z = payoff G w b s (hC.rho z) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hC.rho_mem_orbit z)
  rw [← hg]
  exact (payoff_smul_of_invariant hH w b hs g z).symm

/-- Two `H`-invariant states with the same values on the slice are equal. -/
theorem invariant_eq_of_eqOn (hC : IsSlice H C) {s s' : V → Strat} (hs : IsInvariant H s)
    (hs' : IsInvariant H s') (h : ∀ x ∈ C, s x = s' x) : s = s' := by
  funext z
  rw [invariant_apply_rho hC hs z, invariant_apply_rho hC hs' z]
  exact h _ (hC.rho_mem z)

/-! ### States on the slice -/

/-- The extension of a state on the slice `C` to all individuals. The individual `z` has the
strategy of the individual `rho z` of `C`. -/
noncomputable def chamberExt (hC : IsSlice H C) (sC : C → Strat) : V → Strat :=
  fun z => sC ⟨hC.rho z, hC.rho_mem z⟩

theorem chamberExt_apply (hC : IsSlice H C) (sC : C → Strat) (z : V) :
    chamberExt hC sC z = sC ⟨hC.rho z, hC.rho_mem z⟩ := rfl

/-- On the slice the extension is the given state. -/
theorem chamberExt_apply_mem (hC : IsSlice H C) (sC : C → Strat) (x : C) :
    chamberExt hC sC x = sC x := by
  show sC ⟨hC.rho x, hC.rho_mem x⟩ = sC x
  congr 1
  exact Subtype.ext (hC.rho_of_mem x.2)

/-- The extension of a state on the slice is `H`-invariant. -/
theorem chamberExt_isInvariant (hC : IsSlice H C) (sC : C → Strat) :
    IsInvariant H (chamberExt hC sC) := by
  intro g x
  show sC ⟨hC.rho (g • x), hC.rho_mem (g • x)⟩ = sC ⟨hC.rho x, hC.rho_mem x⟩
  congr 1
  exact Subtype.ext (hC.rho_smul g x)

/-- An `H`-invariant state is the extension of the restriction of the state to the slice. -/
theorem chamberExt_restrict (hC : IsSlice H C) {s : V → Strat} (hs : IsInvariant H s) :
    chamberExt hC (fun x : C => s x) = s :=
  funext fun z => (invariant_apply_rho hC hs z).symm

/-- The restriction to the slice of the extension of a state on the slice is the given state. -/
theorem restrict_chamberExt (hC : IsSlice H C) (sC : C → Strat) :
    (fun x : C => chamberExt hC sC x) = sC :=
  funext fun x => chamberExt_apply_mem hC sC x

/-- The `H`-invariant states are in bijection with the states on the slice. -/
noncomputable def chamberStateEquiv (hC : IsSlice H C) :
    {s : V → Strat // IsInvariant H s} ≃ (C → Strat) where
  toFun s := fun x : C => s.1 x
  invFun sC := ⟨chamberExt hC sC, chamberExt_isInvariant hC sC⟩
  left_inv s := Subtype.ext (chamberExt_restrict hC s.2)
  right_inv sC := restrict_chamberExt hC sC

/-! ### The chamber game -/

variable (G) in
/-- The update map `M_C` of the chamber game on the slice `C`. Every individual of `C` adopts the
strategy of the highest earner among the individual and the neighbors of the individual in `G`,
with the strategies of the extension of the state. -/
noncomputable def chamberStep (hC : IsSlice H C) (w b : ℝ) (tie : TieRule V)
    (sC : C → Strat) : C → Strat :=
  fun x => step G w b tie (chamberExt hC sC) x

theorem chamberStep_apply (hC : IsSlice H C) (w b : ℝ) (tie : TieRule V) (sC : C → Strat)
    (x : C) : chamberStep G hC w b tie sC x = step G w b tie (chamberExt hC sC) x := rfl

/-- The counting form of the payoff in the chamber game. Every neighbor `z` of `x` in `G` is
counted at the individual `rho z` of the slice, with repetition, as the opponents
`ρ(z_1), …, ρ(z_k)` of the Letter. -/
theorem numC_chamberExt (hC : IsSlice H C) (sC : C → Strat) (x : V) :
    numC G (chamberExt hC sC) x =
      ((G.neighborFinset x).filter
        (fun z => sC ⟨hC.rho z, hC.rho_mem z⟩ = Strat.C)).card := rfl

/-- The payoff of an individual `x` of the slice in the chamber game. -/
theorem payoff_chamberExt (hC : IsSlice H C) (w b : ℝ) (sC : C → Strat) (x : C) :
    payoff G w b (chamberExt hC sC) x =
      if sC x = Strat.C then w + (numC G (chamberExt hC sC) x : ℝ)
      else b * (numC G (chamberExt hC sC) x : ℝ) := by
  unfold payoff
  rw [chamberExt_apply_mem]

/-- In the chamber game, an individual `x` of the slice compares the payoffs of individuals of the
slice only, the individuals `rho y` for `y` in the closed neighborhood of `x`. -/
theorem chamberStep_eq_imitate (hC : IsSlice H C)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) (tie : TieRule V) (sC : C → Strat) (x : C) :
    chamberStep G hC w b tie sC x =
      imitate (hC.rho '' nbhd G x) (chamberExt hC sC) (payoff G w b (chamberExt hC sC))
        (tie (chamberExt hC sC) x) := by
  have hinv : IsInvariant H (chamberExt hC sC) := chamberExt_isInvariant hC sC
  show imitate (nbhd G x) (chamberExt hC sC) (payoff G w b (chamberExt hC sC))
    (tie (chamberExt hC sC) x) = _
  exact imitate_transport hC.rho rfl (fun y _ => invariant_apply_rho hC hinv y)
    (fun y _ => payoff_rho hC hH w b hinv y) _

/-- **Proposition 2.** Let `H` have an action on the graph `G` by automorphisms, let `C` be a slice
for the action, and let `s` be an `H`-invariant state without ties. The next state is
`H`-invariant, and the restriction to `C` of the next state is `M_C` of the restriction of `s` to
`C`. -/
theorem chamber_conjugacy (hC : IsSlice H C)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) (tie : TieRule V) (s : V → Strat) (hs : IsInvariant H s)
    (hno : ∀ x, NoTieAt G w b s x) :
    IsInvariant H (step G w b tie s) ∧
      (fun x : C => step G w b tie s x) = chamberStep G hC w b tie (fun x : C => s x) := by
  refine ⟨invariant_step hH w b tie s hs hno, ?_⟩
  funext x
  show step G w b tie s x = step G w b tie (chamberExt hC (fun x : C => s x)) x
  rw [chamberExt_restrict hC hs]

/-- Proposition 2 for every generation. Without ties, the restriction to `C` of the trajectory from
an `H`-invariant initial state is the trajectory of the restricted initial state under `M_C`. -/
theorem chamber_conjugacy_iterate (hC : IsSlice H C)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) (tie : TieRule V) (s₀ : V → Strat) (hs : IsInvariant H s₀)
    (hno : ∀ t x, NoTieAt G w b ((step G w b tie)^[t] s₀) x) (t : ℕ) :
    (fun x : C => (step G w b tie)^[t] s₀ x) =
      (chamberStep G hC w b tie)^[t] (fun x : C => s₀ x) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (chamber_conjugacy hC hH w b tie _ (invariant_iterate hH w b tie s₀ hs hno n)
      (hno n)).2

end ChamberGame

end Kaleidoscopes
