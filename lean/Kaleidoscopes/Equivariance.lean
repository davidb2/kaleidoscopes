import Kaleidoscopes.Model

/-!
# The update map is equivariant under every symmetry (Lemma S10)

The core lemmas are for a bijection `e : V ≃ V` with adjacency invariant under `e`. A graph
automorphism `φ : G ≃g G` and the action of an element of a group of automorphisms are bijections
of the same kind. The file also has the first claim of Proposition S11 for every generation and
the absence of ties for `(w, b)` on no comparison line.
-/

namespace Kaleidoscopes

open Strat

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

section Core

variable (e : V ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y)
include he

theorem neighborFinset_equiv (x : V) :
    G.neighborFinset (e x) = (G.neighborFinset x).map e.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
    ← he x (e.symm y), Equiv.apply_symm_apply]

theorem neighborSet_equiv (x : V) : G.neighborSet (e x) = e '' G.neighborSet x := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro h
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [← he, Equiv.apply_symm_apply]
    exact h
  · rintro ⟨z, hz, rfl⟩
    exact (he x z).mpr hz

theorem nbhd_equiv (x : V) : nbhd G (e x) = e '' nbhd G x := by
  unfold nbhd
  rw [Set.image_insert_eq, neighborSet_equiv G e he]

theorem numC_equiv (s : V → Strat) (x : V) : numC G s (e x) = numC G (s ∘ e) x := by
  unfold numC
  rw [neighborFinset_equiv G e he, Finset.filter_map, Finset.card_map]
  rfl

theorem payoff_equiv (w b : ℝ) (s : V → Strat) (x : V) :
    payoff G w b s (e x) = payoff G w b (s ∘ e) x := by
  unfold payoff
  rw [numC_equiv G e he]
  rfl

end Core

/-- The tie rule conjugated by a bijection `e`. -/
def conjTie (e : V ≃ V) (tie : TieRule V) : TieRule V := fun s x => tie (s ∘ e.symm) (e x)

section Core2

variable (e : V ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y)
include he

/-- Equivariance without a hypothesis on ties. With the tie rule conjugated by `e`, the update map
is equivariant under the bijection `e`, for every state. -/
theorem step_comp_equiv (w b : ℝ) (tie : TieRule V) (s : V → Strat) :
    step G w b (conjTie e tie) (s ∘ e) = step G w b tie s ∘ e := by
  funext x
  have h1 : (s ∘ e) ∘ e.symm = s := by
    funext y
    simp
  show imitate (nbhd G x) (s ∘ e) (payoff G w b (s ∘ e)) (tie ((s ∘ e) ∘ e.symm) (e x)) =
    imitate (nbhd G (e x)) s (payoff G w b s) (tie s (e x))
  rw [h1]
  exact imitate_transport e (nbhd_equiv G e he x).symm (fun y _ => rfl)
    (fun y _ => (payoff_equiv G e he w b s y).symm) _

theorem iterate_step_comp_equiv (w b : ℝ) (tie : TieRule V) (s : V → Strat) (t : ℕ) :
    (step G w b (conjTie e tie))^[t] (s ∘ e) = ((step G w b tie)^[t] s) ∘ e := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      step_comp_equiv G e he]

theorem noTie_equiv {w b : ℝ} {s : V → Strat} {x : V} :
    NoTieAt G w b s (e x) ↔ NoTieAt G w b (s ∘ e) x := by
  unfold NoTieAt
  have := TieTop_transport e (nbhd_equiv G e he x).symm (s := s ∘ e) (s' := s)
    (p := payoff G w b (s ∘ e)) (p' := payoff G w b s) (fun y _ => rfl)
    (fun y _ => (payoff_equiv G e he w b s y).symm)
  exact not_congr this.symm

/-- Equivariance at an individual without a tie, for one and the same tie rule. -/
theorem step_equiv_of_noTie {w b : ℝ} (tie : TieRule V) {s : V → Strat} {x : V}
    (h : NoTieAt G w b (s ∘ e) x) : step G w b tie s (e x) = step G w b tie (s ∘ e) x := by
  have := congrFun (step_comp_equiv G e he w b tie s) x
  simp only [Function.comp] at this
  rw [← this]
  exact step_tie_indep G h _ _

end Core2

/-! ### Lemma S10 for a graph automorphism `φ`, with `(φ s)(x) = s(φ⁻¹ x)` -/

section Automorphism

variable {G}

/-- Proof of Lemma S10. `k_{φs}(φx) = k_s(x)` and `π_{φs}(φx) = π_s(x)`. -/
theorem equivariance_payoff (φ : G ≃g G) (w b : ℝ) (s : V → Strat) (x : V) :
    numC G (s ∘ φ.symm) (φ x) = numC G s x ∧
      payoff G w b (s ∘ φ.symm) (φ x) = payoff G w b s x := by
  have he : ∀ x y, G.Adj (φ.toEquiv x) (φ.toEquiv y) ↔ G.Adj x y := fun x y => φ.map_rel_iff
  have h1 := numC_equiv G φ.toEquiv he (s ∘ φ.symm) x
  have h2 := payoff_equiv G φ.toEquiv he w b (s ∘ φ.symm) x
  have h3 : (s ∘ φ.symm) ∘ φ.toEquiv = s := by
    funext y
    simp
  rw [h3] at h1 h2
  exact ⟨h1, h2⟩

/-- Proof of Lemma S10. If `U[x]` has no tie at the top in the state `s`, then
`(M φs)(φx) = (Ms)(x)`, for every tie rule. -/
theorem equivariance_step (φ : G ≃g G) (w b : ℝ) (tie : TieRule V) (s : V → Strat) (x : V)
    (h : NoTieAt G w b s x) : step G w b tie (s ∘ φ.symm) (φ x) = step G w b tie s x := by
  have he : ∀ x y, G.Adj (φ.toEquiv x) (φ.toEquiv y) ↔ G.Adj x y := fun x y => φ.map_rel_iff
  have h3 : (s ∘ φ.symm) ∘ φ.toEquiv = s := by
    funext y
    simp
  have key := step_equiv_of_noTie G φ.toEquiv he tie (s := s ∘ φ.symm) (x := x)
    (by rw [h3]; exact h)
  rw [h3] at key
  exact key

/-- **Lemma S10.** For a state `s` without ties, `M(φs) = φ(Ms)`. -/
theorem equivariance (φ : G ≃g G) (w b : ℝ) (tie : TieRule V) (s : V → Strat)
    (h : ∀ x, NoTieAt G w b s x) :
    step G w b tie (s ∘ φ.symm) = step G w b tie s ∘ φ.symm := by
  funext y
  have := equivariance_step φ w b tie s (φ.symm y) (h _)
  simp only [Function.comp, RelIso.apply_symm_apply] at this ⊢
  exact this

end Automorphism

/-! ### Groups of automorphisms and symmetric states (first claim of Proposition S11) -/

section Group

variable {H : Type*} [Group H] [MulAction H V]

/-- `s` is invariant under the group `H`. -/
def IsInvariant (H : Type*) [Group H] [MulAction H V] (s : V → Strat) : Prop :=
  ∀ (g : H) (x : V), s (g • x) = s x

variable {G}

theorem invariant_step (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) (tie : TieRule V) (s : V → Strat) (hs : IsInvariant H s)
    (hno : ∀ x, NoTieAt G w b s x) : IsInvariant H (step G w b tie s) := by
  intro g x
  let e : V ≃ V := MulAction.toPerm g
  have he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y := fun x y => hH g x y
  have hse : s ∘ e = s := by
    funext y
    exact hs g y
  have := step_equiv_of_noTie G e he tie (s := s) (x := x) (by rw [hse]; exact hno x)
  rw [hse] at this
  exact this

/-- Let the initial state be `H`-invariant. If no state of the trajectory has a tie, then the state
of every generation is `H`-invariant. The statement is the first claim of Proposition S11, with
induction on `t`. -/
theorem invariant_iterate (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    (w b : ℝ) (tie : TieRule V) (s₀ : V → Strat) (hs : IsInvariant H s₀)
    (hno : ∀ t x, NoTieAt G w b ((step G w b tie)^[t] s₀) x) (t : ℕ) :
    IsInvariant H ((step G w b tie)^[t] s₀) := by
  induction t with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invariant_step hH w b tie _ ih (hno n)

end Group

/-! ### No ties off the comparison lines -/

/-- The point `(w, b)` is on no comparison line `w + i = b j` with `0 ≤ i ≤ d` and `1 ≤ j ≤ d`. -/
def Generic (w b : ℝ) (d : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ d → 1 ≤ j → j ≤ d → w + (i : ℝ) ≠ b * (j : ℝ)

/-- If `U[x]` has a cooperator and a defector, then some defector of `U[x]` has a cooperating
neighbor. Not stated in the paper. -/
theorem exists_defector_with_C_neighbor (s : V → Strat) (x : V) {y z : V}
    (hy : y ∈ nbhd G x) (hz : z ∈ nbhd G x) (hyC : s y = C) (hzD : s z = D) :
    ∃ z' ∈ nbhd G x, s z' = D ∧ 1 ≤ numC G s z' := by
  have hpos : ∀ u v, G.Adj u v → s u = C → 1 ≤ numC G s v := by
    intro u v huv huC
    unfold numC
    apply Finset.card_pos.mpr
    exact ⟨u, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huC⟩⟩
  cases hx : s x with
  | C =>
    refine ⟨z, hz, hzD, ?_⟩
    rcases (Set.mem_insert_iff.mp hz) with h | h
    · subst h
      rw [hx] at hzD
      exact absurd hzD (by decide)
    · exact hpos x z h hx
  | D =>
    refine ⟨x, mem_nbhd_self G x, hx, ?_⟩
    rcases (Set.mem_insert_iff.mp hy) with h | h
    · subst h
      rw [hx] at hyC
      exact absurd hyC (by decide)
    · exact hpos y x h.symm hyC

/-- Let `b > 0`, let every individual have at most `d` neighbors, and let `(w, b)` be on no
comparison line. Then every state is without ties. The statement is a sentence of SI Sec. S1, with
the hypothesis `b > 0` in place of `w > 0`. -/
theorem noTie_of_generic {w b : ℝ} (hb : 0 < b) {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d)
    (hgen : Generic w b d) (s : V → Strat) (x : V) : NoTieAt G w b s x := by
  rintro ⟨y, hy, z, hz, hyC, hzD, hyz, hmax⟩
  obtain ⟨z', hz', hz'D, h1⟩ := exists_defector_with_C_neighbor G s x hy hz hyC hzD
  have hpz' : b ≤ payoff G w b s z' := by
    rw [payoff_of_D G hz'D]
    have : (1 : ℝ) ≤ (numC G s z' : ℝ) := by exact_mod_cast h1
    nlinarith
  have hle := hmax z' hz'
  rw [payoff_of_C G hyC] at hyz hle
  rw [payoff_of_D G hzD] at hyz
  have hz1 : 1 ≤ numC G s z := by
    rcases Nat.eq_zero_or_pos (numC G s z) with h0 | h0
    · rw [h0] at hyz
      simp at hyz
      linarith
    · exact h0
  exact hgen (numC G s y) (numC G s z) ((numC_le_degree G s y).trans (hdeg y)) hz1
    ((numC_le_degree G s z).trans (hdeg z)) hyz

/-- The first claim of Proposition S11 for every generation, for `(w, b)` on no comparison line. -/
theorem invariant_iterate_of_generic {H : Type*} [Group H] [MulAction H V]
    (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
    {w b : ℝ} (hb : 0 < b) {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d) (hgen : Generic w b d)
    (tie : TieRule V) (s₀ : V → Strat) (hs : IsInvariant H s₀) (t : ℕ) :
    IsInvariant H ((step G w b tie)^[t] s₀) :=
  invariant_iterate hH w b tie s₀ hs (fun _ _ => noTie_of_generic G hb hdeg hgen _ _) t

end Kaleidoscopes
