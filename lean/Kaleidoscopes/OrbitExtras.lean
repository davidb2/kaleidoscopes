import Kaleidoscopes.OrbitGraph

/-!
# Two statements on symmetric states, not stated in the paper

* Let `(w, b)` be on no comparison line. If `φ s_t = s_t` for an automorphism `φ`, then
  `φ s_{t'} = s_{t'}` for every `t' ≥ t`. Hence the symmetry group of `s_t` is a subgroup of the
  symmetry group of `s_{t'}`.
* For finite orbits, `W(O, O') |O| = W(O', O) |O'|`.
-/

namespace Kaleidoscopes

open Strat

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- One step. If `φ s = s` and `s` is without ties, then `φ (M s) = M s`. -/
theorem sym_step (φ : G ≃g G) {w b : ℝ} (tie : TieRule V) (s : V → Strat)
    (hno : ∀ x, NoTieAt G w b s x) (hs : s ∘ φ.symm = s) :
    step G w b tie s ∘ φ.symm = step G w b tie s := by
  rw [← equivariance φ w b tie s hno, hs]

/-- **Symmetries of the state in later generations.** Let `b > 0`, let every individual have at
most `d` neighbors, and let `(w, b)` be on no comparison line. If `φ s_t = s_t` for an automorphism
`φ`, then `φ s_{t'} = s_{t'}` for every `t' ≥ t` and every tie rule. Not stated in the paper. -/
theorem sym_grows (φ : G ≃g G) {w b : ℝ} (hb : 0 < b) {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d)
    (hgen : Generic w b d) (tie : TieRule V) (s₀ : V → Strat) {t t' : ℕ} (htt : t ≤ t')
    (hs : (step G w b tie)^[t] s₀ ∘ φ.symm = (step G w b tie)^[t] s₀) :
    (step G w b tie)^[t'] s₀ ∘ φ.symm = (step G w b tie)^[t'] s₀ := by
  induction t', htt using Nat.le_induction with
  | base => exact hs
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact sym_step G φ tie _ (fun x => noTie_of_generic G hb hdeg hgen _ x) ih

section DoubleCount

variable {H : Type*} [Group H] [MulAction H V]
variable (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)

/-- `W(O, O') = |{y ∈ O' : x ∼ y}|` for every `x ∈ O`, when `O'` is finite. -/
theorem W_eq_card_adj (O O' : Orb H V) (hO' : {x : V | orb H x = O'}.Finite) (x : V)
    (hx : orb H x = O) [DecidablePred (fun y => G.Adj x y)] :
    W G hH O O' = (hO'.toFinset.filter (fun y => G.Adj x y)).card := by
  classical
  rw [← hx, W_orb]
  unfold Wt
  congr 1
  ext y
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Set.Finite.mem_toFinset,
    Set.mem_setOf_eq]
  exact and_comm

/-- `W(O, O') |O| = ∑_{x ∈ O} ∑_{y ∈ O'} [x ∼ y]`. -/
theorem W_mul_card (O O' : Orb H V) (hO : {x : V | orb H x = O}.Finite)
    (hO' : {x : V | orb H x = O'}.Finite) [DecidableRel G.Adj] :
    W G hH O O' * hO.toFinset.card =
      ∑ x ∈ hO.toFinset, ∑ y ∈ hO'.toFinset, if G.Adj x y then 1 else 0 := by
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx
  rw [W_eq_card_adj G hH O O' hO' x hx, Finset.card_filter]

/-- **Double count of the orbit weights.** For finite orbits `O` and `O'`,
`W(O, O') |O| = W(O', O) |O'|`. Not stated in the paper. -/
theorem W_double_count (O O' : Orb H V) (hO : {x : V | orb H x = O}.Finite)
    (hO' : {x : V | orb H x = O'}.Finite) :
    W G hH O O' * hO.toFinset.card = W G hH O' O * hO'.toFinset.card := by
  classical
  rw [W_mul_card G hH O O' hO hO', W_mul_card G hH O' O hO' hO, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : G.Adj x y
  · have h' : G.Adj y x := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj y x := fun h'' => h h''.symm
    simp [h, h']

end DoubleCount

end Kaleidoscopes
