import Mathlib

/-!
# The model

Individuals occupy the vertices of a locally finite simple graph `G`. The vertex set may be
infinite. Each individual is a cooperator `C` or a defector `D`. An individual with `k` cooperating
neighbors earns `w + k` as a cooperator and `b * k` as a defector. In the next state, every
individual adopts the strategy of an individual with the highest payoff in the closed neighborhood
`U[x] = {x} ∪ U(x)` of the SI. The Lean name of `U[x]` is `nbhd G x`.

The update map `M` of the SI is `step` with an arbitrary tie rule. `CWins N s p` holds if some
cooperator of `N` earns strictly more than every defector of `N`. `DWins` is the same statement with
the two strategies exchanged. Without `CWins` and without `DWins`, a cooperator and a defector are
tied for the highest payoff in `N` (`CWins_or_DWins_of_not_TieTop`), and the new strategy is the
value of the tie rule. Every theorem of the project holds for every tie rule, or under the
hypothesis of no tie between a cooperator and a defector.
-/

namespace Kaleidoscopes

/-- The two strategies. -/
inductive Strat
  | C
  | D
  deriving DecidableEq, Repr

open Strat

theorem Strat.eq_D_of_ne_C {a : Strat} (h : a ≠ C) : a = D := by
  cases a
  · exact absurd rfl h
  · rfl

theorem Strat.eq_C_of_ne_D {a : Strat} (h : a ≠ D) : a = C := by
  cases a
  · rfl
  · exact absurd rfl h

theorem Strat.ne_C_iff {a : Strat} : a ≠ C ↔ a = D := by
  cases a <;> simp

theorem Strat.ne_D_iff {a : Strat} : a ≠ D ↔ a = C := by
  cases a <;> simp

section Decision

variable {α β : Type*}

/-- Some cooperator in `N` earns strictly more than every defector in `N`. -/
def CWins (N : Set α) (s : α → Strat) (p : α → ℝ) : Prop :=
  ∃ y ∈ N, s y = C ∧ ∀ z ∈ N, s z = D → p z < p y

/-- Some defector in `N` earns strictly more than every cooperator in `N`. -/
def DWins (N : Set α) (s : α → Strat) (p : α → ℝ) : Prop :=
  ∃ y ∈ N, s y = D ∧ ∀ z ∈ N, s z = C → p z < p y

/-- A tie at the top of `N`. A cooperator and a defector in `N` have the same payoff, and no
individual of `N` has a higher payoff. -/
def TieTop (N : Set α) (s : α → Strat) (p : α → ℝ) : Prop :=
  ∃ y ∈ N, ∃ z ∈ N, s y = C ∧ s z = D ∧ p y = p z ∧ ∀ u ∈ N, p u ≤ p y

open Classical in
/-- The new strategy of an individual with the closed neighborhood `N`. The new strategy is `C` if
some cooperator of `N` earns more than every defector of `N`, `D` if some defector of `N` earns more
than every cooperator of `N`, and the tie-rule value `dflt` otherwise. -/
noncomputable def imitate (N : Set α) (s : α → Strat) (p : α → ℝ) (dflt : Strat) : Strat :=
  if CWins N s p then C else if DWins N s p then D else dflt

variable {N : Set α} {s : α → Strat} {p : α → ℝ} {d : Strat}

theorem not_CWins_and_DWins : ¬ (CWins N s p ∧ DWins N s p) := by
  rintro ⟨⟨y, hy, hyC, hy'⟩, ⟨z, hz, hzD, hz'⟩⟩
  have h1 := hy' z hz hzD
  have h2 := hz' y hy hyC
  linarith

theorem imitate_of_CWins (h : CWins N s p) : imitate N s p d = C := by
  unfold imitate
  rw [if_pos h]

theorem imitate_of_DWins (h : DWins N s p) : imitate N s p d = D := by
  have hc : ¬ CWins N s p := fun hc => not_CWins_and_DWins ⟨hc, h⟩
  unfold imitate
  rw [if_neg hc, if_pos h]

theorem imitate_of_TieTop_free (h : CWins N s p ∨ DWins N s p) (d d' : Strat) :
    imitate N s p d = imitate N s p d' := by
  rcases h with h | h
  · rw [imitate_of_CWins h, imitate_of_CWins h]
  · rw [imitate_of_DWins h, imitate_of_DWins h]

/-- On a finite nonempty set `N` without a tie at the top, `CWins` or `DWins` holds. -/
theorem CWins_or_DWins_of_not_TieTop (hfin : N.Finite) (hne : N.Nonempty)
    (h : ¬ TieTop N s p) : CWins N s p ∨ DWins N s p := by
  obtain ⟨u, huN, hu⟩ := Set.exists_max_image N p hfin hne
  cases hsu : s u with
  | C =>
    by_cases hall : ∀ z ∈ N, s z = D → p z < p u
    · exact Or.inl ⟨u, huN, hsu, hall⟩
    · exfalso
      push_neg at hall
      obtain ⟨z, hzN, hzD, hz⟩ := hall
      have hz' := hu z hzN
      exact h ⟨u, huN, z, hzN, hsu, hzD, le_antisymm hz hz', hu⟩
  | D =>
    by_cases hall : ∀ z ∈ N, s z = C → p z < p u
    · exact Or.inr ⟨u, huN, hsu, hall⟩
    · exfalso
      push_neg at hall
      obtain ⟨z, hzN, hzC, hz⟩ := hall
      have hz' := hu z hzN
      have hzu : p z = p u := le_antisymm hz' hz
      refine h ⟨z, hzN, u, huN, hzC, hsu, hzu, ?_⟩
      intro v hv
      rw [hzu]
      exact hu v hv

theorem not_TieTop_of_CWins (h : CWins N s p) : ¬ TieTop N s p := by
  rintro ⟨y, hy, z, hz, hyC, hzD, hyz, hmax⟩
  obtain ⟨y', hy', hy'C, hlt⟩ := h
  have h1 := hlt z hz hzD
  have h2 := hmax y' hy'
  linarith

theorem not_TieTop_of_DWins (h : DWins N s p) : ¬ TieTop N s p := by
  rintro ⟨y, hy, z, hz, hyC, hzD, hyz, hmax⟩
  obtain ⟨z', hz', hz'D, hlt⟩ := h
  have h1 := hlt y hy hyC
  have h2 := hmax z' hz'
  linarith

/-! ### Transport along a map

Let `f` be a map from `N` onto `N'` with the same strategies and the same payoffs. Then the new
strategies are equal. The same lemma is used for Lemma S10 (`f` an automorphism) and for
Proposition S11 (`f` the map onto the orbits). -/

section Transport

variable (f : α → β) {N' : Set β} {s' : β → Strat} {p' : β → ℝ}

theorem CWins_transport (hN : f '' N = N') (hs : ∀ y ∈ N, s y = s' (f y))
    (hp : ∀ y ∈ N, p y = p' (f y)) : CWins N s p ↔ CWins N' s' p' := by
  subst hN
  constructor
  · rintro ⟨y, hy, hyC, H⟩
    refine ⟨f y, Set.mem_image_of_mem f hy, by rw [← hs y hy]; exact hyC, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hzD
    rw [← hp z hz, ← hp y hy]
    exact H z hz (by rw [hs z hz]; exact hzD)
  · rintro ⟨_, ⟨y, hy, rfl⟩, hyC, H⟩
    refine ⟨y, hy, by rw [hs y hy]; exact hyC, ?_⟩
    intro z hz hzD
    rw [hp z hz, hp y hy]
    exact H (f z) (Set.mem_image_of_mem f hz) (by rw [← hs z hz]; exact hzD)

theorem DWins_transport (hN : f '' N = N') (hs : ∀ y ∈ N, s y = s' (f y))
    (hp : ∀ y ∈ N, p y = p' (f y)) : DWins N s p ↔ DWins N' s' p' := by
  subst hN
  constructor
  · rintro ⟨y, hy, hyD, H⟩
    refine ⟨f y, Set.mem_image_of_mem f hy, by rw [← hs y hy]; exact hyD, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hzC
    rw [← hp z hz, ← hp y hy]
    exact H z hz (by rw [hs z hz]; exact hzC)
  · rintro ⟨_, ⟨y, hy, rfl⟩, hyD, H⟩
    refine ⟨y, hy, by rw [hs y hy]; exact hyD, ?_⟩
    intro z hz hzC
    rw [hp z hz, hp y hy]
    exact H (f z) (Set.mem_image_of_mem f hz) (by rw [← hs z hz]; exact hzC)

theorem TieTop_transport (hN : f '' N = N') (hs : ∀ y ∈ N, s y = s' (f y))
    (hp : ∀ y ∈ N, p y = p' (f y)) : TieTop N s p ↔ TieTop N' s' p' := by
  subst hN
  constructor
  · rintro ⟨y, hy, z, hz, hyC, hzD, hyz, hmax⟩
    refine ⟨f y, Set.mem_image_of_mem f hy, f z, Set.mem_image_of_mem f hz,
      by rw [← hs y hy]; exact hyC, by rw [← hs z hz]; exact hzD,
      by rw [← hp y hy, ← hp z hz]; exact hyz, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← hp u hu, ← hp y hy]
    exact hmax u hu
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, hyC, hzD, hyz, hmax⟩
    refine ⟨y, hy, z, hz, by rw [hs y hy]; exact hyC, by rw [hs z hz]; exact hzD,
      by rw [hp y hy, hp z hz]; exact hyz, ?_⟩
    intro u hu
    rw [hp u hu, hp y hy]
    exact hmax (f u) (Set.mem_image_of_mem f hu)

theorem imitate_transport (hN : f '' N = N') (hs : ∀ y ∈ N, s y = s' (f y))
    (hp : ∀ y ∈ N, p y = p' (f y)) (d : Strat) : imitate N s p d = imitate N' s' p' d := by
  unfold imitate
  rw [propext (CWins_transport f hN hs hp), propext (DWins_transport f hN hs hp)]

end Transport

end Decision

/-! ### The game on a graph -/

/-- A tie rule, any function from a state and an individual to a strategy. The value of the tie rule
is the new strategy only in a tie between a cooperator and a defector at the top of the closed
neighborhood. -/
abbrev TieRule (V : Type*) := (V → Strat) → V → Strat

section Graph

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The closed neighborhood `U[x] = {x} ∪ U(x)` of the SI. -/
def nbhd (x : V) : Set V := insert x (G.neighborSet x)

theorem mem_nbhd_self (x : V) : x ∈ nbhd G x := Set.mem_insert x _

theorem nbhd_finite (x : V) : (nbhd G x).Finite :=
  (Set.toFinite (G.neighborSet x)).insert x

theorem nbhd_nonempty (x : V) : (nbhd G x).Nonempty := ⟨x, mem_nbhd_self G x⟩

/-- The number of cooperating neighbors of `x`. The individual `x` is not counted. -/
def numC (s : V → Strat) (x : V) : ℕ :=
  ((G.neighborFinset x).filter (fun y => s y = C)).card

/-- The payoff, `w + k` for a cooperator and `b * k` for a defector with `k` cooperating
neighbors. -/
def payoff (w b : ℝ) (s : V → Strat) (x : V) : ℝ :=
  if s x = C then w + (numC G s x : ℝ) else b * (numC G s x : ℝ)

theorem payoff_of_C {w b : ℝ} {s : V → Strat} {x : V} (h : s x = C) :
    payoff G w b s x = w + (numC G s x : ℝ) := by
  simp [payoff, h]

theorem payoff_of_D {w b : ℝ} {s : V → Strat} {x : V} (h : s x = D) :
    payoff G w b s x = b * (numC G s x : ℝ) := by
  simp [payoff, h]

theorem numC_le_degree (s : V → Strat) (x : V) : numC G s x ≤ G.degree x := by
  unfold numC
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- The update map `M` of the SI with the tie rule `tie`. Every individual adopts the strategy of an
individual with the highest payoff in the closed neighborhood. In a tie between a cooperator and a
defector, the new strategy is the value of the tie rule. -/
noncomputable def step (w b : ℝ) (tie : TieRule V) (s : V → Strat) : V → Strat :=
  fun x => imitate (nbhd G x) s (payoff G w b s) (tie s x)

/-- No tie between a cooperator and a defector at the top of `U[x]` in the state `s`. -/
def NoTieAt (w b : ℝ) (s : V → Strat) (x : V) : Prop :=
  ¬ TieTop (nbhd G x) s (payoff G w b s)

theorem CWins_or_DWins_of_noTie {w b : ℝ} {s : V → Strat} {x : V} (h : NoTieAt G w b s x) :
    CWins (nbhd G x) s (payoff G w b s) ∨ DWins (nbhd G x) s (payoff G w b s) :=
  CWins_or_DWins_of_not_TieTop (nbhd_finite G x) (nbhd_nonempty G x) h

/-- Without a tie at `x`, the new strategy of `x` is the same for every tie rule. -/
theorem step_tie_indep {w b : ℝ} {s : V → Strat} {x : V} (h : NoTieAt G w b s x)
    (tie tie' : TieRule V) : step G w b tie s x = step G w b tie' s x :=
  imitate_of_TieTop_free (CWins_or_DWins_of_noTie G h) _ _

theorem step_of_CWins {w b : ℝ} {tie : TieRule V} {s : V → Strat} {x : V}
    (h : CWins (nbhd G x) s (payoff G w b s)) : step G w b tie s x = C :=
  imitate_of_CWins h

theorem step_of_DWins {w b : ℝ} {tie : TieRule V} {s : V → Strat} {x : V}
    (h : DWins (nbhd G x) s (payoff G w b s)) : step G w b tie s x = D :=
  imitate_of_DWins h

/-- An individual with only cooperators in the closed neighborhood remains a cooperator. -/
theorem step_of_all_C {w b : ℝ} {tie : TieRule V} {s : V → Strat} {x : V}
    (h : ∀ y ∈ nbhd G x, s y = C) : step G w b tie s x = C := by
  apply step_of_CWins
  refine ⟨x, mem_nbhd_self G x, h x (mem_nbhd_self G x), ?_⟩
  intro z hz hzD
  rw [h z hz] at hzD
  exact absurd hzD (by decide)

/-- An individual with only defectors in the closed neighborhood remains a defector. -/
theorem step_of_all_D {w b : ℝ} {tie : TieRule V} {s : V → Strat} {x : V}
    (h : ∀ y ∈ nbhd G x, s y = D) : step G w b tie s x = D := by
  apply step_of_DWins
  refine ⟨x, mem_nbhd_self G x, h x (mem_nbhd_self G x), ?_⟩
  intro z hz hzC
  rw [h z hz] at hzC
  exact absurd hzC (by decide)

end Graph

end Kaleidoscopes
