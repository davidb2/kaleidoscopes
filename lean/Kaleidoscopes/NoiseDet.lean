import Kaleidoscopes.NoiseAsym

/-!
# A bound on the mean asymmetry from the deterministic trajectory (Theorem 3 on a finite graph)

`devProb c x` is the probability of the adoption by `x` of the strategy other than the strategy of
the deterministic rule, after one generation of the stochastic rule from the state `c`. The sum of
`devProb c x` over the individuals `x` is the number `μ` of the Letter for the state `c`.

* The choice probabilities of `x` are a function of the strategies at graph distance at most `2`
  from `x` (`adoptProb_congr_of_near`).
* `Pdiff (t+1) (step c) A ≤ Pdiff t c (ball A 2) + ∑_{x ∈ A} devProb c x` (`Pdiff_succ_le_dev`).
* `Pdiff t (deterministic state of generation t) A
  ≤ ∑_{u<t} ∑_{x ∈ ball A (2 (t-1-u))} devProb (deterministic state of generation u) x`
  (`Pdiff_le_dev`).
* The mean asymmetry in generation `t` of the stochastic rule from an `H`-symmetric initial state
  is at most `(1/|R|) ∑_{u<t} μ_u Vb (2 (t-1-u))` (`mean_asym_le_det`, Theorem 3).

In the SI proof of Theorem 3, primary deviations are counted. The Lean proof is an induction on the
generation, with the same union bound.
-/

namespace Kaleidoscopes

open Strat

section Local

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The probability of the adoption of the strategy `χ` by `x` is a function of the strategies of
the individuals at graph distance at most `2` from `x`. -/
theorem adoptProb_congr_of_near {β w b : ℝ} {s s' : V → Strat} {x : V}
    (h : ∀ z, Near G 2 x z → s z = s' z) (χ : Strat) :
    adoptProb G β w b s x χ = adoptProb G β w b s' x χ := by
  have hs : ∀ y ∈ cnbhd G x, s y = s' y := fun y hy =>
    h y (near_mono G (by norm_num) (near_of_mem_nbhd G ((mem_cnbhd_iff_mem_nbhd G).mp hy)))
  have hp : ∀ y ∈ cnbhd G x, payoff G w b s y = payoff G w b s' y := by
    intro y hy
    apply payoff_congr
    intro z hz
    exact h z (near_trans G (near_of_mem_nbhd G ((mem_cnbhd_iff_mem_nbhd G).mp hy))
      (near_of_mem_nbhd G hz))
  have hbw : ∀ y ∈ cnbhd G x, bw G β w b s y = bw G β w b s' y := by
    intro y hy
    unfold bw
    rw [hp y hy]
  have htw : tw G β w b s x = tw G β w b s' x := by
    unfold tw
    exact Finset.sum_congr rfl hbw
  have hfil : (cnbhd G x).filter (fun y => s y = χ) = (cnbhd G x).filter (fun y => s' y = χ) := by
    apply Finset.filter_congr
    intro y hy
    rw [hs y hy]
  have haw : aw G β w b s x χ = aw G β w b s' x χ := by
    unfold aw
    rw [hfil]
    apply Finset.sum_congr rfl
    intro y hy
    exact hbw y (Finset.mem_filter.mp hy).1
  unfold adoptProb
  rw [haw, htw]

end Local

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The probability of the adoption by `x` of the strategy other than the strategy of the
deterministic rule, after one generation of the stochastic rule from the state `c`. -/
noncomputable def devProb (β w b : ℝ) (tie : TieRule V) (c : V → Strat) (x : V) : ℝ :=
  adoptProb G β w b c x (other (step G w b tie c x))

theorem devProb_nonneg (β w b : ℝ) (tie : TieRule V) (c : V → Strat) (x : V) :
    0 ≤ devProb G β w b tie c x :=
  adoptProb_nonneg G β w b c x _

section Det

variable {β w b : ℝ}

open Classical in
/-- One generation with a general bound `K` on the probability of a difference in `A` from the
state `c'`, given a state equal to `c` on `B`. -/
theorem Pdiff_succ_le_of_badNext (s0 : V → Strat) (t : ℕ) (c c' : V → Strat) (A B : Finset V)
    (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ s : V → Strat, (∀ z ∈ B, s z = c z) → badNext G β w b s A c' ≤ K) :
    Pdiff G β w b s0 (t + 1) c' A ≤ Pdiff G β w b s0 t c B + K := by
  rw [Pdiff_succ_eq, Pdiff_eq_sum_ite]
  have hterm : ∀ s ∈ (Finset.univ : Finset (V → Strat)),
      dist G β w b s0 t s * badNext G β w b s A c'
        ≤ (if (∃ x ∈ B, s x ≠ c x) then dist G β w b s0 t s else 0)
          + dist G β w b s0 t s * K := by
    intro s _
    have hd0 := dist_nonneg G β w b s0 t s
    by_cases hbad : ∃ x ∈ B, s x ≠ c x
    · rw [if_pos hbad]
      have h1 : dist G β w b s0 t s * badNext G β w b s A c' ≤ dist G β w b s0 t s * 1 :=
        mul_le_mul_of_nonneg_left (badNext_le_one G β w b s A _) hd0
      have h3 : 0 ≤ dist G β w b s0 t s * K := mul_nonneg hd0 hK
      linarith
    · rw [if_neg hbad, zero_add]
      apply mul_le_mul_of_nonneg_left _ hd0
      apply h
      intro z hz
      by_contra hne
      exact hbad ⟨z, hz, hne⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, dist_sum, one_mul]

/-- One generation. A difference in `A` from the deterministic rule is possible only with a
difference within distance `2` of `A` one generation earlier, or with an individual of `A` with the
strategy other than the strategy of the deterministic rule from the state `c`. -/
theorem Pdiff_succ_le_dev (tie : TieRule V) (s0 : V → Strat) (t : ℕ) (c : V → Strat)
    (A : Finset V) :
    Pdiff G β w b s0 (t + 1) (step G w b tie c) A
      ≤ Pdiff G β w b s0 t c (ball G A 2) + ∑ x ∈ A, devProb G β w b tie c x := by
  apply Pdiff_succ_le_of_badNext G s0 t c (step G w b tie c) A (ball G A 2)
    (∑ x ∈ A, devProb G β w b tie c x)
    (Finset.sum_nonneg (fun x _ => devProb_nonneg G β w b tie c x))
  intro s hs
  refine (badNext_le_sum G β w b s A (step G w b tie c)).trans ?_
  apply Finset.sum_le_sum
  intro x hx
  unfold devProb
  exact le_of_eq
    (adoptProb_congr_of_near G (fun z hz => hs z ((mem_ball G).mpr ⟨x, hx, hz⟩)) _)

/-- The probability of a difference from the deterministic trajectory somewhere in `A`. -/
theorem Pdiff_le_dev (tie : TieRule V) (s0 : V → Strat) (t : ℕ) :
    ∀ A : Finset V, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) A
      ≤ ∑ u ∈ Finset.range t, ∑ x ∈ ball G A (2 * (t - 1 - u)),
          devProb G β w b tie ((step G w b tie)^[u] s0) x := by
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
    have hstep := Pdiff_succ_le_dev G (β := β) (w := w) (b := b) tie s0 t
      ((step G w b tie)^[t] s0) A
    have hih := ih (ball G A 2)
    have hmono : ∀ u ∈ Finset.range t,
        (∑ x ∈ ball G (ball G A 2) (2 * (t - 1 - u)),
            devProb G β w b tie ((step G w b tie)^[u] s0) x)
          ≤ ∑ x ∈ ball G A (2 * (t + 1 - 1 - u)),
              devProb G β w b tie ((step G w b tie)^[u] s0) x := by
      intro u hu
      have hu' : u < t := Finset.mem_range.mp hu
      have he : t + 1 - 1 - u = (t - 1 - u) + 1 := by omega
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (ball_ball_subset G A (t - 1 - u))
        (fun x _ _ => devProb_nonneg G β w b tie _ x)
    have hlast : (∑ x ∈ A, devProb G β w b tie ((step G w b tie)^[t] s0) x)
        ≤ ∑ x ∈ ball G A (2 * (t + 1 - 1 - t)),
            devProb G β w b tie ((step G w b tie)^[t] s0) x := by
      have he : t + 1 - 1 - t = 0 := by omega
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_ball_zero G A)
        (fun x _ _ => devProb_nonneg G β w b tie _ x)
    have hsum := Finset.sum_le_sum hmono
    rw [Finset.sum_range_succ]
    linarith

/-- The sum over the individuals `y` of `R` of the sums of `f` over the balls of radius `r`
around `y` is at most the sum of `f` times the bound `Vb r` on the size of a ball. -/
theorem sum_ball_le (R : Finset V) (r : ℕ) (Vb : ℕ → ℕ)
    (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ R, ∑ x ∈ ball G {y} r, f x ≤ (∑ x, f x) * (Vb r : ℝ) := by
  have hcomm : ∑ y ∈ R, ∑ x ∈ ball G {y} r, f x
      = ∑ x, ∑ _y ∈ R.filter (fun y => x ∈ ball G {y} r), f x := by
    apply Finset.sum_comm'
    intro y x
    simp only [Finset.mem_filter, Finset.mem_univ, and_true]
  rw [hcomm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hf x)
  have hsub : R.filter (fun y => x ∈ ball G {y} r) ⊆ ball G {x} r := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨x', hx', hnear⟩ := (mem_ball G).mp hy.2
    rw [Finset.mem_singleton] at hx'
    rw [hx'] at hnear
    rw [mem_ball]
    exact ⟨x, Finset.mem_singleton_self x, near_symm G hnear⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (hV x r)

/-- The sum over the individuals of `R` of the probabilities of a difference from the
deterministic trajectory. -/
theorem sum_Pdiff_le_dev (tie : TieRule V) (s0 : V → Strat) (R : Finset V)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) :
    ∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}
      ≤ ∑ u ∈ Finset.range t, (∑ x, devProb G β w b tie ((step G w b tie)^[u] s0) x)
          * (Vb (2 * (t - 1 - u)) : ℝ) := by
  calc ∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}
      ≤ ∑ y ∈ R, ∑ u ∈ Finset.range t, ∑ x ∈ ball G {y} (2 * (t - 1 - u)),
          devProb G β w b tie ((step G w b tie)^[u] s0) x :=
        Finset.sum_le_sum (fun y _ => Pdiff_le_dev G (β := β) (w := w) (b := b) tie s0 t {y})
    _ = ∑ u ∈ Finset.range t, ∑ y ∈ R, ∑ x ∈ ball G {y} (2 * (t - 1 - u)),
          devProb G β w b tie ((step G w b tie)^[u] s0) x := Finset.sum_comm
    _ ≤ ∑ u ∈ Finset.range t, (∑ x, devProb G β w b tie ((step G w b tie)^[u] s0) x)
          * (Vb (2 * (t - 1 - u)) : ℝ) :=
        Finset.sum_le_sum (fun u _ =>
          sum_ball_le G R (2 * (t - 1 - u)) Vb hV
            (fun x => devProb G β w b tie ((step G w b tie)^[u] s0) x)
            (fun x => devProb_nonneg G β w b tie _ x))

variable {H : Type*} [Group H] [MulAction H V]

open Classical in
/-- The mean asymmetry is at most the mean fraction of the individuals of `R` with a strategy other
than the strategy in the deterministic trajectory. -/
theorem mean_asym_le_sum_Pdiff (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (tie : TieRule V) (s0 : V → Strat) (hs0 : IsInvariant H s0)
    (hnt : ∀ (τ : ℕ) (x : V), NoTieAt G w b ((step G w b tie)^[τ] s0) x)
    (T R : Finset V) (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (hRpos : 0 < R.card) (t : ℕ) :
    ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ (∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}) / (R.card : ℝ) := by
  have hRpos' : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hRpos
  have hd : IsInvariant H ((step G w b tie)^[t] s0) :=
    invariant_iterate hH w b tie s0 hs0 hnt t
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
  calc ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ ∑ s, dist G β w b s0 t s
          * ((∑ y ∈ R, if s y ≠ (step G w b tie)^[t] s0 y then (1 : ℝ) else 0) / (R.card : ℝ)) :=
        Finset.sum_le_sum (fun s _ =>
          mul_le_mul_of_nonneg_left (hpoint s) (dist_nonneg G β w b s0 t s))
    _ = (∑ y ∈ R, Pdiff G β w b s0 t ((step G w b tie)^[t] s0) {y}) / (R.card : ℝ) := hsum

/-- **Theorem 3 on a finite graph.** The mean over the distribution of the state of generation `t`
of the asymmetry is at most `(1/|R|) ∑_{u<t} μ_u Vb (2 (t-1-u))`, with `μ_u` the sum over the
individuals `x` of `devProb` in the deterministic state of generation `u`. The hypothesis `hnt` is
the absence of ties in every state of the deterministic trajectory. -/
theorem mean_asym_le_det (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (tie : TieRule V) (s0 : V → Strat) (hs0 : IsInvariant H s0)
    (hnt : ∀ (τ : ℕ) (x : V), NoTieAt G w b ((step G w b tie)^[τ] s0) x)
    (T R : Finset V) (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (hRpos : 0 < R.card)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) :
    ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ (∑ u ∈ Finset.range t, (∑ x, devProb G β w b tie ((step G w b tie)^[u] s0) x)
            * (Vb (2 * (t - 1 - u)) : ℝ)) / (R.card : ℝ) := by
  have hRpos' : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hRpos
  refine (mean_asym_le_sum_Pdiff G (β := β) hH tie s0 hs0 hnt T R hT2 hR hRpos t).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (sum_Pdiff_le_dev G (β := β) (w := w) (b := b) tie s0 R Vb hV t)
    (inv_nonneg.mpr hRpos'.le)

/-- Theorem 3 on a finite graph, with the hypothesis `0 < δ` of Corollary 4 in place of the
hypothesis of no ties in the deterministic trajectory. -/
theorem mean_asym_le_det_of_gap {δ : ℝ} {Δ : ℕ} (hΔ : ∀ y, G.degree y ≤ Δ)
    (hδ : ∀ i j : ℕ, i ≤ Δ → j ≤ Δ → δ ≤ |w + (i : ℝ) - b * (j : ℝ)|) (hpos : 0 < δ)
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (tie : TieRule V) (s0 : V → Strat) (hs0 : IsInvariant H s0)
    (T R : Finset V) (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x)
    (hR : ∀ (g : H) (x : V), x ∈ R → g • x ∈ R) (hRpos : 0 < R.card)
    (Vb : ℕ → ℕ) (hV : ∀ (x : V) (r : ℕ), (ball G {x} r).card ≤ Vb r) (t : ℕ) :
    ∑ s, dist G β w b s0 t s * asym H T R s
      ≤ (∑ u ∈ Finset.range t, (∑ x, devProb G β w b tie ((step G w b tie)^[u] s0) x)
            * (Vb (2 * (t - 1 - u)) : ℝ)) / (R.card : ℝ) :=
  mean_asym_le_det G (β := β) hH tie s0 hs0 (fun _ x => noTie_of_gap G hΔ hδ hpos _ x) T R hT2 hR hRpos
    Vb hV t

end Det

end Kaleidoscopes
