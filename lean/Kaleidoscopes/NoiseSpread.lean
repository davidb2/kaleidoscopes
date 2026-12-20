import Kaleidoscopes.Noise

/-!
# Deviations and differences from the deterministic trajectory

A trajectory `σ 0, σ 1, …` of the stochastic rule is compared with the deterministic trajectory
from the same initial state. Individual `e` deviates in generation `τ + 1` if
`σ (τ + 1) e ≠ step (σ τ) e`, as in SI Sec. S4. In the identifiers, `error` is a deviation.

* The new strategy of `x` in the deterministic rule is a function of the strategies of the
  individuals at graph distance at most `2` from `x` (`step_congr_of_near`).
* Every individual with a strategy in generation `t` other than the strategy in the deterministic
  trajectory is at distance at most `2 (t - τ')` from an individual with a deviation in a
  generation `τ' ≤ t` (`diff_near_error`).
* On a finite graph, the number of such individuals is at most the sum over the generations of the
  number of deviations times the largest size of a ball of radius `2 (t - τ')` (`card_diff_le`).

The count of `card_diff_le` is the count of the SI proof of Theorem 3, without the restriction to
primary deviations. `Near` and `step_congr_of_near` are steps of the Lean proofs of Theorem 3 and
Corollary 4.
-/

namespace Kaleidoscopes

open Strat

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The individual `y` is at graph distance at most `n` from `x`, with a walk of length at most
`n`. -/
def Near (n : ℕ) (x y : V) : Prop := ∃ p : G.Walk x y, p.length ≤ n

theorem near_refl (x : V) : Near G 0 x x := ⟨SimpleGraph.Walk.nil, by simp⟩

theorem near_of_adj {x y : V} (h : G.Adj x y) : Near G 1 x y :=
  ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simp⟩

theorem near_mono {a b : ℕ} (hab : a ≤ b) {x y : V} (h : Near G a x y) : Near G b x y := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.trans hab⟩

theorem near_symm {n : ℕ} {x y : V} (h : Near G n x y) : Near G n y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hp⟩

theorem near_trans {a b : ℕ} {x y z : V} (h1 : Near G a x y) (h2 : Near G b y z) :
    Near G (a + b) x z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem near_of_mem_nbhd {x y : V} (h : y ∈ nbhd G x) : Near G 1 x y := by
  rcases h with h | h
  · rw [h]
    exact near_mono G (Nat.zero_le 1) (near_refl G x)
  · exact near_of_adj G h

theorem numC_congr {s s' : V → Strat} {y : V} (h : ∀ z ∈ G.neighborFinset y, s z = s' z) :
    numC G s y = numC G s' y := by
  unfold numC
  congr 1
  apply Finset.filter_congr
  intro z hz
  rw [h z hz]

/-- The payoff of `y` is a function of the strategies in the closed neighborhood of `y`. -/
theorem payoff_congr {w b : ℝ} {s s' : V → Strat} {y : V} (h : ∀ z ∈ nbhd G y, s z = s' z) :
    payoff G w b s y = payoff G w b s' y := by
  have hn : numC G s y = numC G s' y := by
    apply numC_congr
    intro z hz
    apply h
    right
    exact (G.mem_neighborFinset y z).mp hz
  unfold payoff
  rw [hn, h y (mem_nbhd_self G y)]

/-- The new strategy of `x` in the deterministic rule is a function of the strategies of the
individuals at graph distance at most `2` from `x`. -/
theorem step_congr_of_near {w b : ℝ} (tie : TieRule V) {s s' : V → Strat} {x : V}
    (hnt : NoTieAt G w b s x) (h : ∀ z, Near G 2 x z → s z = s' z) :
    step G w b tie s x = step G w b tie s' x := by
  have hs : ∀ y ∈ nbhd G x, s y = s' (id y) := fun y hy =>
    h y (near_mono G (by norm_num) (near_of_mem_nbhd G hy))
  have hp : ∀ y ∈ nbhd G x, payoff G w b s y = payoff G w b s' (id y) := by
    intro y hy
    apply payoff_congr
    intro z hz
    exact h z (near_trans G (near_of_mem_nbhd G hy) (near_of_mem_nbhd G hz))
  unfold step
  rw [imitate_of_TieTop_free (CWins_or_DWins_of_noTie G hnt) (tie s x) (tie s' x)]
  exact imitate_transport id (Set.image_id _) hs hp _

/-- Every individual with a strategy in generation `t` other than the strategy in the deterministic
trajectory is at distance at most `2 (t - (τ + 1))` from an individual with a deviation in a
generation `τ + 1 ≤ t`. -/
theorem diff_near_error {w b : ℝ} (tie : TieRule V) (s0 : V → Strat) (σ : ℕ → V → Strat)
    (h0 : σ 0 = s0) (hnt : ∀ τ x, NoTieAt G w b (σ τ) x) :
    ∀ t x, σ t x ≠ (step G w b tie)^[t] s0 x →
      ∃ τ, τ < t ∧ ∃ e, σ (τ + 1) e ≠ step G w b tie (σ τ) e ∧
        Near G (2 * (t - (τ + 1))) e x := by
  intro t
  induction t with
  | zero =>
    intro x hx
    exact absurd (by simp [h0]) hx
  | succ t ih =>
    intro x hx
    by_cases herr : σ (t + 1) x = step G w b tie (σ t) x
    · rw [Function.iterate_succ_apply'] at hx
      have hex : ∃ z, Near G 2 x z ∧ σ t z ≠ (step G w b tie)^[t] s0 z := by
        by_contra hcon
        push_neg at hcon
        apply hx
        rw [herr]
        exact step_congr_of_near G tie (hnt t x) hcon
      obtain ⟨z, hz, hne⟩ := hex
      obtain ⟨τ, hτ, e, he, hnear⟩ := ih z hne
      refine ⟨τ, by omega, e, he, ?_⟩
      have h2 := near_trans G hnear (near_symm G hz)
      exact near_mono G (by omega) h2
    · exact ⟨t, by omega, x, herr, near_mono G (by omega) (near_refl G x)⟩

open Classical in
/-- On a finite graph, the number of individuals with a strategy in generation `t` other than the
strategy in the deterministic trajectory is at most a sum over the generations `τ + 1 ≤ t`. The term
of generation `τ + 1` is the number of deviations in generation `τ + 1` times a bound
`Vb (2 (t - (τ + 1)))` on the size of a ball. -/
theorem card_diff_le [Fintype V] {w b : ℝ} (tie : TieRule V) (s0 : V → Strat)
    (σ : ℕ → V → Strat) (h0 : σ 0 = s0) (hnt : ∀ τ x, NoTieAt G w b (σ τ) x)
    (Vb : ℕ → ℕ) (hV : ∀ e r, (Finset.univ.filter (fun x => Near G r e x)).card ≤ Vb r) (t : ℕ) :
    (Finset.univ.filter (fun x => σ t x ≠ (step G w b tie)^[t] s0 x)).card
      ≤ ∑ τ ∈ Finset.range t,
          (Finset.univ.filter (fun e => σ (τ + 1) e ≠ step G w b tie (σ τ) e)).card
            * Vb (2 * (t - (τ + 1))) := by
  have hsub : Finset.univ.filter (fun x => σ t x ≠ (step G w b tie)^[t] s0 x)
      ⊆ (Finset.range t).biUnion (fun τ =>
          (Finset.univ.filter (fun e => σ (τ + 1) e ≠ step G w b tie (σ τ) e)).biUnion
            (fun e => Finset.univ.filter (fun x => Near G (2 * (t - (τ + 1))) e x))) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨τ, hτ, e, he, hnear⟩ := diff_near_error G tie s0 σ h0 hnt t x hx.2
    rw [Finset.mem_biUnion]
    refine ⟨τ, Finset.mem_range.mpr hτ, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨e, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e, he⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, hnear⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  apply Finset.sum_le_sum
  intro τ _
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (fun e _ => hV e (2 * (t - (τ + 1))))).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

end Kaleidoscopes
