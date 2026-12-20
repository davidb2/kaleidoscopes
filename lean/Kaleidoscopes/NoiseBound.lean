import Kaleidoscopes.NoiseChain
import Kaleidoscopes.NoiseSpread

/-!
# Differences from the deterministic trajectory (Lean proof of Corollary 4 on a finite graph)

`Pdiff t c A` is the probability of a difference between the state of generation `t` of the
stochastic rule and the state `c` at some individual of `A`.

* The probability of the adoption of `χ` by `x` in the next state is `adoptProb`
  (`kernel_marginal`).
* `Pdiff (t+1) (step c) A ≤ Pdiff t c (ball A 2) + |A| Δ e^{-βδ}` (`Pdiff_succ_le`).
* `Pdiff t (deterministic state of generation t) A ≤ Δ e^{-βδ} ∑_{u<t} |ball A (2u)|`
  (`Pdiff_le`).
* For every individual `x`, the probability of a difference between the strategy of `x` in
  generation `t` and the strategy of `x` in the deterministic trajectory is at most
  `Δ e^{-βδ} ∑_{u<t} Vb (2u)` (`prob_diff_le`).
-/

namespace Kaleidoscopes

open Strat

theorem ne_iff_eq_other (a c : Strat) : a ≠ c ↔ a = other c := by
  cases a <;> cases c <;> decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

theorem dist_nonneg (β w b : ℝ) (s0 : V → Strat) (t : ℕ) :
    ∀ s : V → Strat, 0 ≤ dist G β w b s0 t s := by
  induction t with
  | zero =>
    intro s
    rw [dist_zero]
    split_ifs <;> norm_num
  | succ t ih =>
    intro s
    rw [dist_succ]
    exact Finset.sum_nonneg (fun s' _ => mul_nonneg (ih s') (kernel_nonneg G β w b s' s))

open Classical in
/-- The probability of the adoption of the strategy `χ` by `x` in the next state. -/
theorem kernel_marginal (β w b : ℝ) (s : V → Strat) (x : V) (χ : Strat) :
    ∑ s' ∈ Finset.univ.filter (fun s' : V → Strat => s' x = χ), kernel G β w b s s'
      = adoptProb G β w b s x χ := by
  unfold kernel
  have h := Finset.prod_univ_sum
    (t := fun y : V => if y = x then ({χ} : Finset Strat) else Finset.univ)
    (f := fun y c => adoptProb G β w b s y c)
  have hset : Fintype.piFinset (fun y : V => if y = x then ({χ} : Finset Strat) else Finset.univ)
      = Finset.univ.filter (fun s' : V → Strat => s' x = χ) := by
    ext s'
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'
      have h1 := h' x
      simpa using h1
    · intro h' y
      by_cases hy : y = x
      · simp [hy, h']
      · simp [hy]
  rw [hset] at h
  rw [← h]
  have hfac : ∀ y ∈ (Finset.univ : Finset V),
      (∑ c ∈ (if y = x then ({χ} : Finset Strat) else Finset.univ), adoptProb G β w b s y c)
        = if y = x then adoptProb G β w b s x χ else 1 := by
    intro y _
    by_cases hy : y = x
    · rw [if_pos hy, if_pos hy, Finset.sum_singleton, hy]
    · rw [if_neg hy, if_neg hy, sum_strat]
      exact adoptProb_C_add_D G β w b s y
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite_eq']
  simp

open Classical in
/-- The probability of a difference between the next state and the state `c` at some individual of
`A`, from the state `s`. -/
noncomputable def badNext (β w b : ℝ) (s : V → Strat) (A : Finset V) (c : V → Strat) : ℝ :=
  ∑ s' ∈ Finset.univ.filter (fun s' : V → Strat => ∃ x ∈ A, s' x ≠ c x), kernel G β w b s s'

theorem badNext_nonneg (β w b : ℝ) (s : V → Strat) (A : Finset V) (c : V → Strat) :
    0 ≤ badNext G β w b s A c :=
  Finset.sum_nonneg (fun s' _ => kernel_nonneg G β w b s s')

theorem badNext_le_one (β w b : ℝ) (s : V → Strat) (A : Finset V) (c : V → Strat) :
    badNext G β w b s A c ≤ 1 := by
  unfold badNext
  rw [← kernel_sum G β w b s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun s' _ _ => kernel_nonneg G β w b s s')

open Classical in
/-- Union bound over the individuals of `A`. -/
theorem badNext_le_sum (β w b : ℝ) (s : V → Strat) (A : Finset V) (c : V → Strat) :
    badNext G β w b s A c ≤ ∑ x ∈ A, adoptProb G β w b s x (other (c x)) := by
  have hnn : ∀ (s' : V → Strat), ∀ x ∈ A,
      0 ≤ (if s' x ≠ c x then kernel G β w b s s' else 0) := by
    intro s' x _
    split_ifs
    · exact kernel_nonneg G β w b s s'
    · exact le_refl 0
  have h1 : badNext G β w b s A c
      = ∑ s' : V → Strat, if (∃ x ∈ A, s' x ≠ c x) then kernel G β w b s s' else 0 := by
    unfold badNext
    exact Finset.sum_filter _ _
  have h2 : ∀ s' ∈ (Finset.univ : Finset (V → Strat)),
      (if (∃ x ∈ A, s' x ≠ c x) then kernel G β w b s s' else 0)
        ≤ ∑ x ∈ A, if s' x ≠ c x then kernel G β w b s s' else 0 := by
    intro s' _
    by_cases hex : ∃ x ∈ A, s' x ≠ c x
    · rw [if_pos hex]
      obtain ⟨x0, hx0, hne⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum (hnn s') hx0)
      rw [if_pos hne]
    · rw [if_neg hex]
      exact Finset.sum_nonneg (hnn s')
  have h3 : ∀ x ∈ A, (∑ s' : V → Strat, if s' x ≠ c x then kernel G β w b s s' else 0)
      = adoptProb G β w b s x (other (c x)) := by
    intro x _
    rw [← Finset.sum_filter, ← kernel_marginal G β w b s x (other (c x))]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro s' _
    exact ne_iff_eq_other _ _
  rw [h1]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl h3]

open Classical in
/-- The set of individuals at graph distance at most `r` from an individual of `A`. -/
noncomputable def ball (A : Finset V) (r : ℕ) : Finset V :=
  Finset.univ.filter (fun z => ∃ x ∈ A, Near G r x z)

theorem mem_ball {A : Finset V} {r : ℕ} {z : V} : z ∈ ball G A r ↔ ∃ x ∈ A, Near G r x z := by
  unfold ball
  simp

theorem subset_ball_zero (A : Finset V) : A ⊆ ball G A (2 * 0) := by
  intro x hx
  rw [mem_ball]
  exact ⟨x, hx, near_mono G (Nat.zero_le _) (near_refl G x)⟩

theorem ball_ball_subset (A : Finset V) (u : ℕ) :
    ball G (ball G A 2) (2 * u) ⊆ ball G A (2 * (u + 1)) := by
  intro z hz
  rw [mem_ball] at hz ⊢
  obtain ⟨y, hy, hyz⟩ := hz
  rw [mem_ball] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨x, hx, near_mono G (by omega) (near_trans G hxy hyz)⟩

open Classical in
/-- The probability of a difference between the state of generation `t` of the stochastic rule from
the initial state `s0` and the state `c` at some individual of `A`. -/
noncomputable def Pdiff (β w b : ℝ) (s0 : V → Strat) (t : ℕ) (c : V → Strat) (A : Finset V) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : V → Strat => ∃ x ∈ A, s x ≠ c x), dist G β w b s0 t s

open Classical in
theorem Pdiff_eq_sum_ite (β w b : ℝ) (s0 : V → Strat) (t : ℕ) (c : V → Strat) (A : Finset V) :
    Pdiff G β w b s0 t c A
      = ∑ s : V → Strat, if (∃ x ∈ A, s x ≠ c x) then dist G β w b s0 t s else 0 := by
  unfold Pdiff
  exact Finset.sum_filter _ _

theorem Pdiff_succ_eq (β w b : ℝ) (s0 : V → Strat) (t : ℕ) (c : V → Strat) (A : Finset V) :
    Pdiff G β w b s0 (t + 1) c A = ∑ s, dist G β w b s0 t s * badNext G β w b s A c := by
  unfold Pdiff badNext
  simp only [dist_succ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]

section Bound

variable {β w b δ : ℝ} {Δ : ℕ}

open Classical in
/-- One generation. A difference in `A` is possible only with a difference within distance `2` of
`A` one generation earlier, or with a deviation of an individual of `A`. -/
theorem Pdiff_succ_le (hβ : 0 ≤ β) (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|)
    (hnt : ∀ (s : V → Strat) (x : V), NoTieAt G w b s x) (tie : TieRule V) (s0 : V → Strat)
    (t : ℕ) (c : V → Strat) (A : Finset V) :
    Pdiff G β w b s0 (t + 1) (step G w b tie c) A
      ≤ Pdiff G β w b s0 t c (ball G A 2) + (A.card : ℝ) * ((Δ : ℝ) * Real.exp (-(β * δ))) := by
  have hε0 : 0 ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hQ2 : ∀ s : V → Strat, (∀ z ∈ ball G A 2, s z = c z) →
      badNext G β w b s A (step G w b tie c) ≤ (A.card : ℝ) * ((Δ : ℝ) * Real.exp (-(β * δ))) := by
    intro s hs
    refine (badNext_le_sum G β w b s A (step G w b tie c)).trans ?_
    have h2 : ∀ x ∈ A, adoptProb G β w b s x (other (step G w b tie c x))
        ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := by
      intro x hx
      have hstep : step G w b tie s x = step G w b tie c x :=
        step_congr_of_near G tie (hnt s x) (fun z hz => hs z ((mem_ball G).mpr ⟨x, hx, hz⟩))
      rw [← hstep]
      exact error_prob_le G hβ hΔ hδ tie s x (hnt s x)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Pdiff_succ_eq, Pdiff_eq_sum_ite]
  have hterm : ∀ s ∈ (Finset.univ : Finset (V → Strat)),
      dist G β w b s0 t s * badNext G β w b s A (step G w b tie c)
        ≤ (if (∃ x ∈ ball G A 2, s x ≠ c x) then dist G β w b s0 t s else 0)
          + dist G β w b s0 t s * ((A.card : ℝ) * ((Δ : ℝ) * Real.exp (-(β * δ)))) := by
    intro s _
    have hd0 := dist_nonneg G β w b s0 t s
    by_cases hbad : ∃ x ∈ ball G A 2, s x ≠ c x
    · rw [if_pos hbad]
      have h1 : dist G β w b s0 t s * badNext G β w b s A (step G w b tie c)
          ≤ dist G β w b s0 t s * 1 :=
        mul_le_mul_of_nonneg_left (badNext_le_one G β w b s A _) hd0
      have h3 : 0 ≤ dist G β w b s0 t s * ((A.card : ℝ) * ((Δ : ℝ) * Real.exp (-(β * δ)))) :=
        mul_nonneg hd0 (mul_nonneg (Nat.cast_nonneg _) hε0)
      linarith
    · rw [if_neg hbad, zero_add]
      apply mul_le_mul_of_nonneg_left _ hd0
      apply hQ2
      intro z hz
      by_contra hne
      exact hbad ⟨z, hz, hne⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, dist_sum, one_mul]

/-- The probability of a difference from the deterministic trajectory somewhere in `A`. -/
theorem Pdiff_le (hβ : 0 ≤ β) (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|)
    (hnt : ∀ (s : V → Strat) (x : V), NoTieAt G w b s x) (tie : TieRule V) (s0 : V → Strat)
    (t : ℕ) :
    ∀ A : Finset V, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) A
      ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, ((ball G A (2 * u)).card : ℝ) := by
  have hε0 : 0 ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  induction t with
  | zero =>
    intro A
    have h0 : Pdiff G β w b s0 0 ((step G w b tie)^[0] s0) A = 0 := by
      unfold Pdiff
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨_, x, _, hne⟩ := hs
      rw [dist_zero, if_neg]
      intro h
      exact hne (by simp [h])
    rw [h0]
    simp
  | succ t ih =>
    intro A
    rw [Function.iterate_succ_apply']
    have hstep := Pdiff_succ_le G hβ hΔ hδ hnt tie s0 t ((step G w b tie)^[t] s0) A
    have hih := ih (ball G A 2)
    have hball : ∀ u ∈ Finset.range t, ((ball G (ball G A 2) (2 * u)).card : ℝ)
        ≤ ((ball G A (2 * (u + 1))).card : ℝ) := by
      intro u _
      exact_mod_cast Finset.card_le_card (ball_ball_subset G A u)
    have hA : (A.card : ℝ) ≤ ((ball G A (2 * 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (subset_ball_zero G A)
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hball) hε0
    have hA' := mul_le_mul_of_nonneg_left hA hε0
    rw [Finset.sum_range_succ', mul_add]
    linarith

/-- For every individual `x`, the probability of a difference between the strategy of `x` in
generation `t` of the stochastic rule and the strategy of `x` in the deterministic trajectory is at
most `Δ e^{-βδ} ∑_{u<t} Vb (2u)`. Here `Vb r` is a bound on the number of individuals at graph
distance at most `r` from one individual, the function `V(r)` of the Letter. -/
theorem prob_diff_le (hβ : 0 ≤ β) (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|)
    (hnt : ∀ (s : V → Strat) (x : V), NoTieAt G w b s x) (tie : TieRule V) (s0 : V → Strat)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) (x : V) :
    Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {x}
      ≤ (Δ : ℝ) * Real.exp (-(β * δ)) * ∑ u ∈ Finset.range t, (Vb (2 * u) : ℝ) := by
  have hε0 : 0 ≤ (Δ : ℝ) * Real.exp (-(β * δ)) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine (Pdiff_le G hβ hΔ hδ hnt tie s0 t {x}).trans ?_
  apply mul_le_mul_of_nonneg_left _ hε0
  apply Finset.sum_le_sum
  intro u _
  exact_mod_cast hV x (2 * u)

end Bound

end Kaleidoscopes
