import Kaleidoscopes.Equivariance

/-!
# The orbit game (Proposition S11)

Let `H` be a group with an action on the individuals by graph automorphisms. The `H`-invariant
states are in bijection with the functions on the orbits. The update of an invariant state
corresponds to the orbit game of the SI on the weighted directed graph of the orbits, with the
weights `W(O, O') = |U(x) ∩ O'|` for `x ∈ O`. The sets `V` and `H` may be infinite.
-/

namespace Kaleidoscopes

open Strat

/-! ### The game on a weighted directed graph -/

section Weighted

variable {Q : Type*}

/-- `k̄(O) = ∑_{O'} W(O, O') [s̄(O') = C]`. -/
noncomputable def wNumC (W : Q → Q → ℕ) (sb : Q → Strat) (O : Q) : ℕ :=
  ∑ᶠ O', W O O' * (if sb O' = C then 1 else 0)

/-- The payoff in the orbit game, `w + k̄(O)` for a cooperating orbit and `b k̄(O)` for a defecting
orbit. -/
noncomputable def wPayoff (w b : ℝ) (W : Q → Q → ℕ) (sb : Q → Strat) (O : Q) : ℝ :=
  if sb O = C then w + (wNumC W sb O : ℝ) else b * (wNumC W sb O : ℝ)

/-- The closed neighborhood of `O` in the weighted graph, `O` and every `O'` with
`W(O, O') > 0`. -/
def wNbhd (W : Q → Q → ℕ) (O : Q) : Set Q := insert O {O' | 0 < W O O'}

/-- The update map `M̄` of the orbit game. Every orbit adopts the strategy of the highest earner
among the orbit and the neighbors of the orbit, with the tie rule `tie`. -/
noncomputable def wStep (w b : ℝ) (W : Q → Q → ℕ) (tie : TieRule Q) (sb : Q → Strat) :
    Q → Strat :=
  fun O => imitate (wNbhd W O) sb (wPayoff w b W sb) (tie sb O)

end Weighted

/-! ### Orbits -/

section Orbit

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (H : Type*) [Group H] [MulAction H V]

/-- The set `V/H` of orbits. -/
abbrev Orb (H V : Type*) [Group H] [MulAction H V] := MulAction.orbitRel.Quotient H V

/-- The orbit of an individual. -/
def orb (x : V) : Orb H V := Quotient.mk (MulAction.orbitRel H V) x

theorem orb_smul (g : H) (x : V) : orb H (g • x) = orb H x :=
  Quotient.sound (MulAction.mem_orbit x g)

theorem orb_eq_iff {x y : V} : orb H x = orb H y ↔ ∃ g : H, g • y = x := by
  unfold orb
  rw [Quotient.eq]
  exact MulAction.mem_orbit_iff

/-- The restriction `s ↦ s̄` of an invariant state to the orbits. -/
def restrictInv (s : V → Strat) (hs : IsInvariant H s) : Orb H V → Strat :=
  Quotient.lift s (by
    intro a b hab
    obtain ⟨g, rfl⟩ := hab
    exact hs g b)

theorem lift_isInvariant (sb : Orb H V → Strat) : IsInvariant H (sb ∘ orb H) := by
  intro g x
  simp only [Function.comp, orb_smul]

/-- The restriction is a bijection from the `H`-invariant states onto `{C, D}^{V/H}`. The image of
a state is the orbit state of SI Sec. S3. -/
def invEquiv : {s : V → Strat // IsInvariant H s} ≃ (Orb H V → Strat) where
  toFun s := restrictInv H s.1 s.2
  invFun sb := ⟨sb ∘ orb H, lift_isInvariant H sb⟩
  left_inv s := Subtype.ext (funext fun _ => rfl)
  right_inv sb := funext fun O => Quotient.inductionOn O (fun _ => rfl)

variable {H}
variable (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)

open Classical in
/-- `|U(x) ∩ O|`. -/
noncomputable def Wt (x : V) (O : Orb H V) : ℕ :=
  ((G.neighborFinset x).filter (fun y => orb H y = O)).card

include hH in
/-- `|U(gx) ∩ O'| = |U(x) ∩ O'|`. Hence `W(O, O')` is the same for every `x ∈ O`, as in SI
Sec. S3. -/
theorem Wt_smul (g : H) (x : V) (O : Orb H V) : Wt G (g • x) O = Wt G x O := by
  classical
  have he : ∀ x y, G.Adj ((MulAction.toPerm g : V ≃ V) x) ((MulAction.toPerm g : V ≃ V) y) ↔
      G.Adj x y := fun x y => hH g x y
  unfold Wt
  rw [show g • x = (MulAction.toPerm g : V ≃ V) x from rfl, neighborFinset_equiv G _ he x,
    Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro y _
  simp [orb_smul]

/-- The orbit weights `W(O, O') = |U(x) ∩ O'|` for any `x ∈ O`. -/
noncomputable def W : Orb H V → Orb H V → ℕ := fun O O' =>
  Quotient.liftOn O (fun x => Wt G x O') (by
    intro a b hab
    obtain ⟨g, rfl⟩ := hab
    exact Wt_smul G hH g b O')

theorem W_orb (x : V) (O' : Orb H V) : W G hH (orb H x) O' = Wt G x O' := rfl

/-- `W(O, O') > 0` if and only if `W(O', O) > 0`, because adjacency in `G` is symmetric. Not stated
in the paper. -/
theorem W_pos_symm (O O' : Orb H V) : 0 < W G hH O O' ↔ 0 < W G hH O' O := by
  classical
  have key : ∀ x y : V, 0 < W G hH (orb H x) (orb H y) → 0 < W G hH (orb H y) (orb H x) := by
    intro x y hxy
    rw [W_orb] at hxy
    unfold Wt at hxy
    obtain ⟨y', hy'⟩ := Finset.card_pos.mp hxy
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy'
    rw [← hy'.2, W_orb]
    unfold Wt
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y' x).mpr hy'.1.symm, rfl⟩⟩
  induction O using Quotient.inductionOn with
  | h x =>
    induction O' using Quotient.inductionOn with
    | h y => exact ⟨key x y, key y x⟩

/-- For an invariant state, `k_s(x) = k̄(O)` for `x ∈ O`. -/
theorem numC_lift (sb : Orb H V → Strat) (x : V) :
    numC G (sb ∘ orb H) x = wNumC (W G hH) sb (orb H x) := by
  classical
  unfold numC wNumC
  have hmaps : ∀ y ∈ (G.neighborFinset x).filter (fun y => (sb ∘ orb H) y = C),
      orb H y ∈ (G.neighborFinset x).image (orb H) := by
    intro y hy
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
  rw [Finset.card_eq_sum_card_fiberwise (by intro y hy; exact hmaps y hy)]
  have hsupp : Function.support (fun O' => W G hH (orb H x) O' * (if sb O' = C then 1 else 0)) ⊆
      ↑((G.neighborFinset x).image (orb H)) := by
    intro O hO
    rw [Function.mem_support] at hO
    have hW : W G hH (orb H x) O ≠ 0 := by
      intro h
      apply hO
      rw [h, zero_mul]
    rw [W_orb] at hW
    unfold Wt at hW
    obtain ⟨y, hy⟩ := Finset.card_ne_zero.mp hW
    rw [Finset.mem_filter] at hy
    rw [Finset.coe_image]
    exact ⟨y, hy.1, hy.2⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  apply Finset.sum_congr rfl
  intro O _
  rw [W_orb]
  unfold Wt
  rw [Finset.filter_filter]
  by_cases hO : sb O = C
  · rw [if_pos hO, mul_one]
    congr 1
    apply Finset.filter_congr
    intro y _
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      show sb (orb H y) = C
      rw [h]
      exact hO
  · rw [if_neg hO, mul_zero]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    rintro y _ ⟨hC, hy⟩
    apply hO
    rw [← hy]
    exact hC

theorem payoff_lift (w b : ℝ) (sb : Orb H V → Strat) (x : V) :
    payoff G w b (sb ∘ orb H) x = wPayoff w b (W G hH) sb (orb H x) := by
  unfold payoff wPayoff
  rw [numC_lift G hH]
  rfl

/-- The orbits of the individuals of `U[x]` are exactly the orbits in the closed neighborhood of
the orbit of `x` in the orbit game. -/
theorem image_nbhd (x : V) : orb H '' nbhd G x = wNbhd (W G hH) (orb H x) := by
  classical
  ext O
  simp only [nbhd, wNbhd, Set.image_insert_eq, Set.mem_insert_iff, Set.mem_setOf_eq,
    Set.mem_image, SimpleGraph.mem_neighborSet]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · right
      rw [W_orb]
      unfold Wt
      apply Finset.card_pos.mpr
      exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hy, rfl⟩⟩
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [W_orb] at h
      unfold Wt at h
      obtain ⟨y, hy⟩ := Finset.card_pos.mp h
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      exact ⟨y, hy.1, hy.2⟩

/-- A tie at `x` in the game on `G` is the same as a tie at the orbit of `x` in the orbit game. -/
theorem orbit_tie_iff (w b : ℝ) (sb : Orb H V → Strat) (x : V) :
    TieTop (nbhd G x) (sb ∘ orb H) (payoff G w b (sb ∘ orb H)) ↔
      TieTop (wNbhd (W G hH) (orb H x)) sb (wPayoff w b (W G hH) sb) :=
  TieTop_transport (orb H) (image_nbhd G hH x) (fun _ _ => rfl)
    (fun y _ => payoff_lift G hH w b sb y)

/-- Proposition S11 at one individual. Without a tie, the new strategy of `x` in the lift of `s̄`
equals the new strategy of the orbit of `x` in the orbit game, for any tie rules in the two
games. -/
theorem orbit_step (w b : ℝ) (tie : TieRule V) (tie' : TieRule (Orb H V))
    (sb : Orb H V → Strat) (x : V) (h : NoTieAt G w b (sb ∘ orb H) x) :
    step G w b tie (sb ∘ orb H) x = wStep w b (W G hH) tie' sb (orb H x) := by
  have hc := CWins_transport (orb H) (image_nbhd G hH x) (s := sb ∘ orb H) (s' := sb)
    (p := payoff G w b (sb ∘ orb H)) (p' := wPayoff w b (W G hH) sb) (fun _ _ => rfl)
    (fun y _ => payoff_lift G hH w b sb y)
  have hd := DWins_transport (orb H) (image_nbhd G hH x) (s := sb ∘ orb H) (s' := sb)
    (p := payoff G w b (sb ∘ orb H)) (p' := wPayoff w b (W G hH) sb) (fun _ _ => rfl)
    (fun y _ => payoff_lift G hH w b sb y)
  rcases CWins_or_DWins_of_noTie G h with h1 | h1
  · rw [step_of_CWins G h1]
    exact (imitate_of_CWins (hc.mp h1)).symm
  · rw [step_of_DWins G h1]
    exact (imitate_of_DWins (hd.mp h1)).symm

/-- **Proposition S11.** For every invariant state `s` without ties, `Ms` is invariant and
`\overline{Ms} = M̄ s̄`. -/
theorem orbit_conjugacy (w b : ℝ) (tie : TieRule V) (tie' : TieRule (Orb H V))
    (s : V → Strat) (hs : IsInvariant H s) (hno : ∀ x, NoTieAt G w b s x) :
    restrictInv H (step G w b tie s) (invariant_step hH w b tie s hs hno) =
      wStep w b (W G hH) tie' (restrictInv H s hs) := by
  funext O
  refine Quotient.inductionOn O (fun x => ?_)
  show step G w b tie s x = wStep w b (W G hH) tie' (restrictInv H s hs) (orb H x)
  exact orbit_step G hH w b tie tie' (restrictInv H s hs) x (hno x)

/-- Proposition S11 for every generation, for `(w, b)` on no comparison line. The trajectory from an
invariant initial state `s₀`, restricted to the orbits, is the trajectory of `s̄₀` in the orbit
game. -/
theorem orbit_conjugacy_iterate {w b : ℝ} (hb : 0 < b) {d : ℕ} (hdeg : ∀ x, G.degree x ≤ d)
    (hgen : Generic w b d) (tie : TieRule V) (tie' : TieRule (Orb H V))
    (s₀ : V → Strat) (hs : IsInvariant H s₀) (t : ℕ) (x : V) :
    ((step G w b tie)^[t] s₀) x = ((wStep w b (W G hH) tie')^[t] (restrictInv H s₀ hs)) (orb H x) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hinv := invariant_iterate_of_generic G hH hb hdeg hgen tie s₀ hs n
    have hfun : (step G w b tie)^[n] s₀ =
        ((wStep w b (W G hH) tie')^[n] (restrictInv H s₀ hs)) ∘ orb H := funext ih
    rw [hfun]
    exact orbit_step G hH w b tie tie' _ x (noTie_of_generic G hb hdeg hgen _ _)

end Orbit

end Kaleidoscopes
