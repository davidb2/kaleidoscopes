import Kaleidoscopes.Equivariance

/-!
# The stochastic rule and the choice probabilities (SI Sec. S4)

At the selection strength `β`, individual `x` chooses one individual `y` of the closed neighborhood
`U[x]` with probability `exp (β * payoff y) / ∑ z ∈ U[x], exp (β * payoff z)` and adopts the
strategy of `y`. The probability of the adoption of the strategy `χ` by `x` is `adoptProb`, the
probability `q_s(x, χ)` of the SI.

* The choice probabilities are invariant under every symmetry of the graph (`adoptProb_equiv` and
  `adoptProb_automorphism`, first claim of Lemma S13).
* The sum of the two choice probabilities is one (`adoptProb_C_add_D`).
* In a state without a tie at `x`, the probability of the adoption by `x` of the strategy other
  than `(Ms)(x)` is at most `Δ * exp (-(β * δ))` (`error_prob_le`, the bound of Lemma S15). In the
  identifier, `error` is a deviation.
-/

namespace Kaleidoscopes

open Strat

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The closed neighborhood `U[x]` as a finite set. -/
def cnbhd (x : V) : Finset V := insert x (G.neighborFinset x)

theorem mem_cnbhd {x y : V} : y ∈ cnbhd G x ↔ y = x ∨ G.Adj x y := by
  simp [cnbhd]

theorem mem_cnbhd_iff_mem_nbhd {x y : V} : y ∈ cnbhd G x ↔ y ∈ nbhd G x := by
  simp [cnbhd, nbhd]

theorem self_mem_cnbhd (x : V) : x ∈ cnbhd G x := (mem_cnbhd G).mpr (Or.inl rfl)

/-- The weight `exp (β * payoff)` of an individual. -/
noncomputable def bw (β w b : ℝ) (s : V → Strat) (y : V) : ℝ :=
  Real.exp (β * payoff G w b s y)

/-- The total weight of the closed neighborhood of `x`. -/
noncomputable def tw (β w b : ℝ) (s : V → Strat) (x : V) : ℝ :=
  ∑ y ∈ cnbhd G x, bw G β w b s y

/-- The weight of the individuals of the closed neighborhood of `x` with the strategy `χ`. -/
noncomputable def aw (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) : ℝ :=
  ∑ y ∈ (cnbhd G x).filter (fun y => s y = χ), bw G β w b s y

/-- The probability `q_s(x, χ)` of the adoption of the strategy `χ` by `x` in the stochastic
rule. -/
noncomputable def adoptProb (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) : ℝ :=
  aw G β w b s x χ / tw G β w b s x

theorem bw_pos (β w b : ℝ) (s : V → Strat) (y : V) : 0 < bw G β w b s y := Real.exp_pos _

theorem tw_pos (β w b : ℝ) (s : V → Strat) (x : V) : 0 < tw G β w b s x :=
  Finset.sum_pos (fun y _ => bw_pos G β w b s y) ⟨x, self_mem_cnbhd G x⟩

theorem aw_nonneg (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) : 0 ≤ aw G β w b s x χ :=
  Finset.sum_nonneg (fun y _ => (bw_pos G β w b s y).le)

theorem adoptProb_nonneg (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) :
    0 ≤ adoptProb G β w b s x χ :=
  div_nonneg (aw_nonneg G β w b s x χ) (tw_pos G β w b s x).le

theorem aw_C_add_aw_D (β w b : ℝ) (s : V → Strat) (x : V) :
    aw G β w b s x C + aw G β w b s x D = tw G β w b s x := by
  unfold aw tw
  have h : (cnbhd G x).filter (fun y => s y = D) = (cnbhd G x).filter (fun y => ¬ s y = C) := by
    apply Finset.filter_congr
    intro y _
    exact Strat.ne_C_iff.symm
  rw [h]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The sum of the two choice probabilities is one. -/
theorem adoptProb_C_add_D (β w b : ℝ) (s : V → Strat) (x : V) :
    adoptProb G β w b s x C + adoptProb G β w b s x D = 1 := by
  unfold adoptProb
  rw [← add_div, aw_C_add_aw_D]
  exact div_self (tw_pos G β w b s x).ne'

/-! ### The choice probabilities are invariant under every symmetry -/

section Core

variable (e : V ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y)
include he

theorem cnbhd_equiv (x : V) : cnbhd G (e x) = (cnbhd G x).map e.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, mem_cnbhd, mem_cnbhd, ← he x (e.symm y), Equiv.apply_symm_apply]
  constructor
  · rintro (h | h)
    · left
      rw [h, Equiv.symm_apply_apply]
    · right
      exact h
  · rintro (h | h)
    · left
      rw [← h, Equiv.apply_symm_apply]
    · right
      exact h

theorem bw_equiv (β w b : ℝ) (s : V → Strat) (y : V) :
    bw G β w b s (e y) = bw G β w b (s ∘ e) y := by
  unfold bw
  rw [payoff_equiv G e he]

theorem tw_equiv (β w b : ℝ) (s : V → Strat) (x : V) :
    tw G β w b s (e x) = tw G β w b (s ∘ e) x := by
  unfold tw
  rw [cnbhd_equiv G e he, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  exact bw_equiv G e he β w b s y

theorem aw_equiv (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) :
    aw G β w b s (e x) χ = aw G β w b (s ∘ e) x χ := by
  unfold aw
  rw [cnbhd_equiv G e he, Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  exact bw_equiv G e he β w b s y

/-- Lemma S13, first claim, for a bijection `e` with adjacency invariant under `e`.
`q_s(e x, χ) = q_{s ∘ e}(x, χ)`. -/
theorem adoptProb_equiv (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) :
    adoptProb G β w b s (e x) χ = adoptProb G β w b (s ∘ e) x χ := by
  unfold adoptProb
  rw [aw_equiv G e he, tw_equiv G e he]

end Core

/-- **Lemma S13, first claim.** For a graph automorphism `φ` with `(φ s)(x) = s(φ⁻¹ x)`,
`q_{φ s}(φ x, χ) = q_s(x, χ)`. -/
theorem adoptProb_automorphism (φ : G ≃g G) (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) :
    adoptProb G β w b (s ∘ φ.symm) (φ x) χ = adoptProb G β w b s x χ := by
  have he : ∀ x y, G.Adj (φ.toEquiv x) (φ.toEquiv y) ↔ G.Adj x y := fun x y => φ.map_rel_iff
  have h3 : (s ∘ φ.symm) ∘ φ.toEquiv = s := by
    funext y
    simp
  have key := adoptProb_equiv G φ.toEquiv he β w b (s ∘ φ.symm) x χ
  rw [h3] at key
  exact key

/-! ### The probability of a deviation -/

/-- Let some individual `y0` of the closed neighborhood of `x` have a strategy other than `χ`, and
let `y0` earn at least `δ` more than every individual of the closed neighborhood with the strategy
`χ`. Then `x` adopts `χ` with probability at most `deg x * exp (-(β * δ))`. -/
theorem adoptProb_le_of_gap {β w b δ : ℝ} (hβ : 0 ≤ β) {s : V → Strat} {x : V} {χ : Strat}
    {y0 : V} (hy0 : y0 ∈ cnbhd G x) (hy0s : s y0 ≠ χ)
    (hgap : ∀ z ∈ cnbhd G x, s z = χ → payoff G w b s z + δ ≤ payoff G w b s y0) :
    adoptProb G β w b s x χ ≤ (G.degree x : ℝ) * Real.exp (-(β * δ)) := by
  have hcard : ((cnbhd G x).filter (fun z => s z = χ)).card ≤ G.degree x := by
    have h1 : ((cnbhd G x).filter (fun z => s z = χ)).card ≤ ((cnbhd G x).erase y0).card := by
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_erase]
      refine ⟨?_, hz.1⟩
      intro hzy
      rw [hzy] at hz
      exact hy0s hz.2
    have h2 : ((cnbhd G x).erase y0).card = (cnbhd G x).card - 1 := Finset.card_erase_of_mem hy0
    have h3 : (cnbhd G x).card ≤ (G.neighborFinset x).card + 1 := Finset.card_insert_le _ _
    have h4 : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
    omega
  have htw : Real.exp (β * payoff G w b s y0) ≤ tw G β w b s x := by
    unfold tw
    exact Finset.single_le_sum (f := fun y => bw G β w b s y)
      (fun y _ => (bw_pos G β w b s y).le) hy0
  have haw : aw G β w b s x χ
      ≤ (G.degree x : ℝ) * Real.exp (β * (payoff G w b s y0 - δ)) := by
    unfold aw
    have h1 : ∑ z ∈ (cnbhd G x).filter (fun z => s z = χ), bw G β w b s z
        ≤ ((cnbhd G x).filter (fun z => s z = χ)).card
          • Real.exp (β * (payoff G w b s y0 - δ)) := by
      apply Finset.sum_le_card_nsmul
      intro z hz
      rw [Finset.mem_filter] at hz
      unfold bw
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hβ
      have := hgap z hz.1 hz.2
      linarith
    rw [nsmul_eq_mul] at h1
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact_mod_cast hcard
  unfold adoptProb
  rw [div_le_iff₀ (tw_pos G β w b s x)]
  have hsplit : β * (payoff G w b s y0 - δ) = -(β * δ) + β * payoff G w b s y0 := by ring
  calc aw G β w b s x χ
      ≤ (G.degree x : ℝ) * Real.exp (β * (payoff G w b s y0 - δ)) := haw
    _ = (G.degree x : ℝ) * Real.exp (-(β * δ)) * Real.exp (β * payoff G w b s y0) := by
        rw [hsplit, Real.exp_add, mul_assoc]
    _ ≤ (G.degree x : ℝ) * Real.exp (-(β * δ)) * tw G β w b s x := by
        apply mul_le_mul_of_nonneg_left htw
        exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

/-- The strategy other than `χ`. -/
def other : Strat → Strat
  | C => D
  | D => C

/-- **Lemma S15, the bound.** Let every individual have at most `Δ` neighbors, and let
`δ ≤ |w + i - b j|` for all integers `0 ≤ i, j ≤ Δ`. In a state without a tie at `x`, individual
`x` adopts the strategy other than `(Ms)(x)` with probability at most `Δ * exp (-(β * δ))`. -/
theorem error_prob_le {β w b δ : ℝ} (hβ : 0 ≤ β) {Δ : ℕ} (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|)
    (tie : TieRule V) (s : V → Strat) (x : V) (hnt : NoTieAt G w b s x) :
    adoptProb G β w b s x (other (step G w b tie s x)) ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := by
  have hdeg : (G.degree x : ℝ) * Real.exp (-(β * δ)) ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact_mod_cast hΔ x
  rcases CWins_or_DWins_of_noTie G hnt with h | h
  · rw [step_of_CWins G h]
    show adoptProb G β w b s x D ≤ (Δ : ℝ) * Real.exp (-(β * δ))
    obtain ⟨y0, hy0, hy0C, hlt⟩ := h
    have hy0s : s y0 ≠ D := by
      rw [hy0C]
      decide
    refine le_trans (adoptProb_le_of_gap G hβ ((mem_cnbhd_iff_mem_nbhd G).mpr hy0) hy0s ?_) hdeg
    intro z hz hzD
    have h1 := hlt z ((mem_cnbhd_iff_mem_nbhd G).mp hz) hzD
    rw [payoff_of_C G hy0C, payoff_of_D G hzD] at h1
    rw [payoff_of_C G hy0C, payoff_of_D G hzD]
    have h2 := hδ (numC G s y0) (numC G s z) ((numC_le_degree G s y0).trans (hΔ y0))
      ((numC_le_degree G s z).trans (hΔ z))
    rw [abs_of_pos (by linarith)] at h2
    linarith
  · rw [step_of_DWins G h]
    show adoptProb G β w b s x C ≤ (Δ : ℝ) * Real.exp (-(β * δ))
    obtain ⟨y0, hy0, hy0D, hlt⟩ := h
    have hy0s : s y0 ≠ C := by
      rw [hy0D]
      decide
    refine le_trans (adoptProb_le_of_gap G hβ ((mem_cnbhd_iff_mem_nbhd G).mpr hy0) hy0s ?_) hdeg
    intro z hz hzC
    have h1 := hlt z ((mem_cnbhd_iff_mem_nbhd G).mp hz) hzC
    rw [payoff_of_D G hy0D, payoff_of_C G hzC] at h1
    rw [payoff_of_D G hy0D, payoff_of_C G hzC]
    have h2 := hδ (numC G s z) (numC G s y0) ((numC_le_degree G s z).trans (hΔ z))
      ((numC_le_degree G s y0).trans (hΔ y0))
    rw [abs_of_neg (by linarith)] at h2
    linarith

end Kaleidoscopes
