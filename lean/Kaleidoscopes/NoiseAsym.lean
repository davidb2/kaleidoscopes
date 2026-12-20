import Kaleidoscopes.NoiseBound

/-!
# The mean asymmetry (Corollary 4 on a finite graph)

`H` is a group of symmetries of the graph, `T` is a set with at most one individual of every orbit,
and `R` is an `H`-invariant set of individuals (`R_t` in the Letter). The asymmetry of a state `s`
is the sum over the orbits of the individuals of `T ∩ R` of
`min (cooperators of the orbit, defectors of the orbit)`, divided by `|R|`.

* The asymmetry of `s` is at most the fraction of the individuals of `R` with a strategy other than
  the strategy in an `H`-symmetric state `c` (`asymNum_le`).
* The mean asymmetry in generation `t` of the stochastic rule from an `H`-symmetric initial state
  is at most `Δ e^{-βδ} ∑_{u<t} Vb (2u)` (`mean_asym_le`, Corollary 4).

In the SI, Corollary 4 is derived from Theorem 3. The Lean proof of Corollary 4 is an induction on
the generation (`Pdiff_succ_le` in `NoiseBound.lean`), with the same union bound.
-/

namespace Kaleidoscopes

open Strat

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

section Defs

variable (H : Type*) [Group H] [MulAction H V]

open Classical in
/-- The number of individuals of the orbit of `x` with the strategy `χ`. -/
noncomputable def orbCount (s : V → Strat) (x : V) (χ : Strat) : ℕ :=
  (Finset.univ.filter (fun y => y ∈ MulAction.orbit H x ∧ s y = χ)).card

open Classical in
/-- The individuals of the orbit of `x` with a strategy in `s` other than the strategy in `c`. -/
noncomputable def orbDiff (s c : V → Strat) (x : V) : Finset V :=
  Finset.univ.filter (fun y => y ∈ MulAction.orbit H x ∧ s y ≠ c y)

theorem mem_orbDiff {s c : V → Strat} {x y : V} :
    y ∈ orbDiff H s c x ↔ y ∈ MulAction.orbit H x ∧ s y ≠ c y := by
  unfold orbDiff
  simp

open Classical in
/-- If no individual of the orbit of `x` has the strategy `χ` in `c`, then every individual of the
orbit with the strategy `χ` in `s` has a strategy in `s` other than the strategy in `c`. -/
theorem orbCount_le_orbDiff {s c : V → Strat} {x : V} {χ : Strat}
    (h : ∀ y ∈ MulAction.orbit H x, c y ≠ χ) :
    orbCount H s x χ ≤ (orbDiff H s c x).card := by
  unfold orbCount
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter] at hy
  rw [mem_orbDiff]
  exact ⟨hy.2.1, fun h' => h y hy.2.1 (h'.symm.trans hy.2.2)⟩

open Classical in
/-- The numerator of the asymmetry. For every orbit of an individual of `T ∩ R`, the smallest number
of changes of strategy for a constant state on the orbit, summed over the orbits. -/
noncomputable def asymNum (T R : Finset V) (s : V → Strat) : ℕ :=
  ∑ x ∈ T.filter (fun x => x ∈ R), min (orbCount H s x C) (orbCount H s x D)

/-- The asymmetry `α(s)` of a state. -/
noncomputable def asym (T R : Finset V) (s : V → Strat) : ℝ :=
  (asymNum H T R s : ℝ) / (R.card : ℝ)

end Defs

variable {H : Type*} [Group H] [MulAction H V]

open Classical in
/-- The numerator of the asymmetry of `s` is at most the number of individuals of `R` with a
strategy other than the strategy in an `H`-symmetric state `c`. -/
theorem asymNum_le (T R : Finset V)
    (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (c : V → Strat) (hc : IsInvariant H c)
    (s : V → Strat) :
    asymNum H T R s ≤ (R.filter (fun y => s y ≠ c y)).card := by
  have h1 : ∀ x ∈ T.filter (fun x => x ∈ R),
      min (orbCount H s x C) (orbCount H s x D) ≤ (orbDiff H s c x).card := by
    intro x _
    have hcx : ∀ y ∈ MulAction.orbit H x, c y = c x := by
      intro y hy
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hy
      rw [← hg]
      exact hc g x
    cases hcase : c x with
    | C =>
      have hno : ∀ y ∈ MulAction.orbit H x, c y ≠ D := by
        intro y hy
        rw [hcx y hy, hcase]
        intro h
        cases h
      exact (min_le_right _ _).trans (orbCount_le_orbDiff H hno)
    | D =>
      have hno : ∀ y ∈ MulAction.orbit H x, c y ≠ C := by
        intro y hy
        rw [hcx y hy, hcase]
        intro h
        cases h
      exact (min_le_left _ _).trans (orbCount_le_orbDiff H hno)
  have h2 : ((T.filter (fun x => x ∈ R)).biUnion (orbDiff H s c)).card
      = ∑ x ∈ T.filter (fun x => x ∈ R), (orbDiff H s c x).card := by
    apply Finset.card_biUnion
    intro x hx x' hx' hne
    have hx0 : x ∈ T.filter (fun x => x ∈ R) := hx
    have hx0' : x' ∈ T.filter (fun x => x ∈ R) := hx'
    show Disjoint (orbDiff H s c x) (orbDiff H s c x')
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [mem_orbDiff] at hy hy'
    have hxT := (Finset.mem_filter.mp hx0).1
    have hxT' := (Finset.mem_filter.mp hx0').1
    have e1 : MulAction.orbit H y = MulAction.orbit H x := MulAction.orbit_eq_iff.mpr hy.1
    have e2 : MulAction.orbit H y = MulAction.orbit H x' := MulAction.orbit_eq_iff.mpr hy'.1
    have hx'x : x' ∈ MulAction.orbit H x := by
      rw [← e1, e2]
      exact MulAction.mem_orbit_self x'
    exact hne (hT2 x hxT x' hxT' hx'x).symm
  have h3 : (T.filter (fun x => x ∈ R)).biUnion (orbDiff H s c)
      ⊆ R.filter (fun y => s y ≠ c y) := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [mem_orbDiff] at hyx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hyx.1
    refine ⟨?_, hyx.2⟩
    rw [← hg]
    exact hR g x hx.2
  unfold asymNum
  calc ∑ x ∈ T.filter (fun x => x ∈ R), min (orbCount H s x C) (orbCount H s x D)
      ≤ ∑ x ∈ T.filter (fun x => x ∈ R), (orbDiff H s c x).card := Finset.sum_le_sum h1
    _ = ((T.filter (fun x => x ∈ R)).biUnion (orbDiff H s c)).card := h2.symm
    _ ≤ (R.filter (fun y => s y ≠ c y)).card := Finset.card_le_card h3

section Bound

variable {β w b δ : ℝ} {Δ : ℕ}

open Classical in
/-- **Corollary 4 on a finite graph.** The mean over the distribution of the state of generation
`t` of the asymmetry is at most `Δ e^{-βδ} ∑_{u<t} Vb (2u)`. -/
theorem mean_asym_le (hβ : 0 ≤ β) (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|)
    (hnt : ∀ (s : V → Strat) (x : V), NoTieAt G w b s x)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (tie : TieRule V) (s0 : V → Strat) (hs0 : IsInvariant H s0)
    (T R : Finset V) (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (hRpos : 0 < R.card)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) :
    ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) := by
  have hRpos' : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hRpos
  have hd : IsInvariant H ((step G w b tie)^[t] s0) :=
    invariant_iterate hH w b tie s0 hs0 (fun τ x => hnt _ x) t
  have hpoint : ∀ s : V → Strat, asym H T R s
      ≤ (∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ) := by
    intro s
    have h1 := asymNum_le T R hT2 hR ((step G w b tie)^[t] s0) hd s
    have h2 : ((R.filter (fun y => s y ≠ (step G w b tie)^[t] s0 y)).card : ℝ)
        = ∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      simp
    have h3 : (asymNum H T R s : ℝ)
        ≤ ((R.filter (fun y => s y ≠ (step G w b tie)^[t] s0 y)).card : ℝ) := by
      exact_mod_cast h1
    unfold asym
    rw [← h2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hRpos'.le)
  have hy : ∀ y ∈ R, ∑ s : V → Strat, dist G β w b s0 t s
        * (if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0)
      = Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y} := by
    intro y _
    rw [Pdiff_eq_sum_ite]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s y ≠ (step G w b tie)^[t] s0 y
    · rw [if_pos h, if_pos (⟨y, Finset.mem_singleton_self y, h⟩ :
        ∃ x ∈ ({y} : Finset V), s x ≠ (step G w b tie)^[t] s0 x), mul_one]
    · have hno : ¬ ∃ x ∈ ({y} : Finset V), s x ≠ (step G w b tie)^[t] s0 x := by
        rintro ⟨x, hx, hne⟩
        rw [Finset.mem_singleton] at hx
        rw [hx] at hne
        exact h hne
      rw [if_neg h, if_neg hno, mul_zero]
  have hterm : ∀ s ∈ (Finset.univ : Finset (V → Strat)),
      dist G β w b s0 t s
          * ((∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ))
        = ∑ y ∈ R, dist G β w b s0 t s
            * (if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ) := by
    intro s _
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  have hsum : ∑ s, dist G β w b s0 t s
        * ((∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ))
      = (∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}) / (R.card : ℝ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y hyR
    rw [← Finset.sum_div, hy y hyR]
  have hP : ∀ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}
      ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) :=
    fun y _ => prob_diff_le G hβ hΔ hδ hnt tie s0 Vb hV t y
  calc ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ ∑ s, dist G β w b s0 t s
          * ((∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ)) :=
        Finset.sum_le_sum (fun s _ =>
          mul_le_mul_of_nonneg_left (hpoint s) (dist_nonneg G β w b s0 t s))
    _ = (∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}) / (R.card : ℝ) := hsum
    _ ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) := by
        rw [div_le_iff₀ hRpos']
        calc ∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}
            ≤ ∑ _y ∈ R, (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) :=
              Finset.sum_le_sum hP
          _ = (Δ : ℝ) * Real.exp (-(β * δ)) * (∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ))
                * (R.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- With a positive gap `δ` between the payoffs of cooperators and defectors, every state is
without ties. -/
theorem noTie_of_gap (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|) (hpos : 0 < δ)
    (s : V → Strat) (x : V) : NoTieAt G w b s x := by
  rintro ⟨y, _, z, _, hyC, hzD, hyz, _⟩
  have h := hδ (numC G s y) (numC G s z) ((numC_le_degree G s y).trans (hΔ y))
    ((numC_le_degree G s z).trans (hΔ z))
  have h1 : payoff G w b s y = w + (numC G s y : ℝ) := payoff_of_C G hyC
  have h2 : payoff G w b s z = b * (numC G s z : ℝ) := payoff_of_D G hzD
  have h3 : w + (numC G s y : ℝ) - b * (numC G s z : ℝ) = 0 := by
    rw [← h1, ← h2, hyz, sub_self]
  rw [h3, abs_zero] at h
  linarith

open Classical in
/-- Corollary 4 on a finite graph, with the hypothesis `0 < δ` of the Letter in place of the
hypothesis of no ties. -/
theorem mean_asym_le_of_gap (hβ : 0 ≤ β) (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|) (hpos : 0 < δ)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (tie : TieRule V) (s0 : V → Strat) (hs0 : IsInvariant H s0)
    (T R : Finset V) (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (hRpos : 0 < R.card)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) :
    ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) :=
  mean_asym_le G hβ hΔ hδ (noTie_of_gap G hΔ hδ hpos) hH tie s0 hs0 T R hT2 hR hRpos Vb hV t

end Bound

end Kaleidoscopes
