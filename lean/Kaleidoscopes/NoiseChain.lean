import Kaleidoscopes.Noise

/-!
# The stochastic rule on a finite graph, the Markov chain of the states

On a finite graph, the individuals choose independently. The probability of the next state `s'`
from the state `s` is the product `kernel s s' = ∏ x, adoptProb s x (s' x)`, the probability
`K(s, s')` of the SI.

* `K(s ∘ e, s' ∘ e) = K(s, s')` for every symmetry `e` (`kernel_equiv`, second claim of
  Lemma S13).
* The kernel is stochastic (`kernel_sum`).
* From an initial state invariant under a symmetry, the distribution of the state of generation `t`
  is invariant under the symmetry (`dist_symm`, Proposition S14 on finite graphs).
* For `H`-symmetric states, the probability of one step is a product over one individual of every
  orbit, with the sizes of the orbits as exponents (`kernel_eq_prod_transversal` and `runProb_eq`,
  not stated in the paper).
-/

namespace Kaleidoscopes

open Strat

instance : Fintype Strat := ⟨{C, D}, by intro a; cases a <;> simp⟩

theorem sum_strat (f : Strat → ℝ) : ∑ c : Strat, f c = f C + f D := by
  show ∑ c ∈ ({C, D} : Finset Strat), f c = f C + f D
  rw [Finset.sum_pair (by decide)]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The probability `K(s, s')` of the next state `s'` from the state `s`. -/
noncomputable def kernel (β w b : ℝ) (s s' : V → Strat) : ℝ :=
  ∏ x, adoptProb G β w b s x (s' x)

theorem kernel_nonneg (β w b : ℝ) (s s' : V → Strat) : 0 ≤ kernel G β w b s s' :=
  Finset.prod_nonneg (fun x _ => adoptProb_nonneg G β w b s x (s' x))

/-- The kernel is stochastic. The sum of the probabilities of the next states is one. -/
theorem kernel_sum (β w b : ℝ) (s : V → Strat) : ∑ s', kernel G β w b s s' = 1 := by
  unfold kernel
  have h := Finset.prod_univ_sum (t := fun _ : V => (Finset.univ : Finset Strat))
    (f := fun x c => adoptProb G β w b s x c)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_eq_one
  intro x _
  rw [sum_strat]
  exact adoptProb_C_add_D G β w b s x

section Core

variable (e : V ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y)
include he

/-- **Lemma S13, second claim.** `K(s ∘ e, s' ∘ e) = K(s, s')`. -/
theorem kernel_equiv (β w b : ℝ) (s s' : V → Strat) :
    kernel G β w b (s ∘ e) (s' ∘ e) = kernel G β w b s s' := by
  unfold kernel
  rw [← Equiv.prod_comp e (fun y => adoptProb G β w b s y (s' y))]
  apply Finset.prod_congr rfl
  intro x _
  exact (adoptProb_equiv G e he β w b s x (s' (e x))).symm

end Core

/-- Composition with a bijection of the individuals, as a bijection of the states. -/
def precomp (e : V ≃ V) : (V → Strat) ≃ (V → Strat) where
  toFun s := s ∘ e
  invFun s := s ∘ e.symm
  left_inv s := by
    funext y
    simp
  right_inv s := by
    funext y
    simp

open Classical in
/-- The distribution of the state of generation `t` of the stochastic rule from the initial state
`s0`. The value `dist G β w b s0 t s` is `Pr[s^β_t = s]`. -/
noncomputable def dist (β w b : ℝ) (s0 : V → Strat) : ℕ → (V → Strat) → ℝ
  | 0 => fun s => if s = s0 then 1 else 0
  | t + 1 => fun s' => ∑ s, dist β w b s0 t s * kernel G β w b s s'

open Classical in
theorem dist_zero (β w b : ℝ) (s0 s : V → Strat) :
    dist G β w b s0 0 s = if s = s0 then 1 else 0 := rfl

theorem dist_succ (β w b : ℝ) (s0 : V → Strat) (t : ℕ) (s' : V → Strat) :
    dist G β w b s0 (t + 1) s' = ∑ s, dist G β w b s0 t s * kernel G β w b s s' := rfl

/-- The total probability of every generation is one. -/
theorem dist_sum (β w b : ℝ) (s0 : V → Strat) (t : ℕ) : ∑ s, dist G β w b s0 t s = 1 := by
  induction t with
  | zero =>
    classical
    simp [dist_zero]
  | succ t ih =>
    simp only [dist_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, kernel_sum, mul_one]
    exact ih

/-- **Proposition S14 on a finite graph.** Let the initial state be invariant under the symmetry
`e`. Then `Pr[s_t = s ∘ e] = Pr[s_t = s]` for every generation `t` and every state `s`. -/
theorem dist_symm (e : V ≃ V) (he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y)
    (β w b : ℝ) (s0 : V → Strat) (hs0 : s0 ∘ e = s0) (t : ℕ) :
    ∀ s : V → Strat, dist G β w b s0 t (s ∘ e) = dist G β w b s0 t s := by
  induction t with
  | zero =>
    intro s
    have hiff : s ∘ e = s0 ↔ s = s0 := by
      constructor
      · intro h
        funext y
        have h1 := congrFun h (e.symm y)
        have h2 := congrFun hs0 (e.symm y)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
        rw [h1, ← h2]
      · intro h
        rw [h]
        exact hs0
    rw [dist_zero, dist_zero]
    simp only [hiff]
  | succ t ih =>
    intro s'
    rw [dist_succ, dist_succ,
      ← Equiv.sum_comp (precomp e) (fun s => dist G β w b s0 t s * kernel G β w b s (s' ∘ e))]
    apply Finset.sum_congr rfl
    intro s _
    show dist G β w b s0 t (s ∘ e) * kernel G β w b (s ∘ e) (s' ∘ e) = _
    rw [ih s, kernel_equiv G e he]

/-! ### The probability of a symmetric step is a product over one individual of every orbit -/

section Orbits

variable {H : Type*} [Group H] [MulAction H V]

open Classical in
/-- A product over all individuals of an `H`-invariant function equals a product over a set `T` with
one individual of every orbit, with the sizes of the orbits as exponents. -/
theorem prod_eq_prod_transversal (f : V → ℝ) (hf : ∀ (g : H) (x : V), f (g • x) = f x)
    (T : Finset V) (hT1 : ∀ y, ∃ x ∈ T, y ∈ MulAction.orbit H x)
    (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x) :
    ∏ y, f y = ∏ x ∈ T, f x ^ (Finset.univ.filter (fun y => y ∈ MulAction.orbit H x)).card := by
  choose rep hrepT hrep using hT1
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := rep)
    (fun y _ => hrepT y) f]
  apply Finset.prod_congr rfl
  intro x hx
  have hfib : ∀ y, rep y = x ↔ y ∈ MulAction.orbit H x := by
    intro y
    constructor
    · intro h
      rw [← h]
      exact hrep y
    · intro h
      apply hT2 x hx (rep y) (hrepT y)
      have h1 : MulAction.orbit H y = MulAction.orbit H x := MulAction.orbit_eq_iff.mpr h
      have h2 : MulAction.orbit H y = MulAction.orbit H (rep y) :=
        MulAction.orbit_eq_iff.mpr (hrep y)
      rw [← h1, h2]
      exact MulAction.mem_orbit_self _
  have e1 : Finset.univ.filter (fun y => rep y = x)
      = Finset.univ.filter (fun y => y ∈ MulAction.orbit H x) :=
    Finset.filter_congr (fun y _ => hfib y)
  have hconst : ∀ y ∈ Finset.univ.filter (fun y => y ∈ MulAction.orbit H x), f y = f x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hy.2
    rw [← hg, hf]
  rw [e1, Finset.prod_congr rfl hconst, Finset.prod_const]

variable (hH : ∀ (g : H) (x y : V), G.Adj (g • x) (g • y) ↔ G.Adj x y)
include hH

/-- For `H`-symmetric states, the choice probabilities are constant on every orbit. -/
theorem adoptProb_smul (β w b : ℝ) (s s' : V → Strat) (hs : IsInvariant H s)
    (hs' : IsInvariant H s') (g : H) (x : V) :
    adoptProb G β w b s (g • x) (s' (g • x)) = adoptProb G β w b s x (s' x) := by
  let e : V ≃ V := MulAction.toPerm g
  have he : ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y := fun x y => hH g x y
  have hse : s ∘ e = s := by
    funext y
    exact hs g y
  have key := adoptProb_equiv G e he β w b s x (s' (g • x))
  rw [hse] at key
  rw [hs' g x] at key ⊢
  exact key

open Classical in
/-- The probability of one step between `H`-symmetric states, on a finite graph. For `H`-symmetric
states `s` and `s'`, the probability `K(s, s')` is the product over a set `T` with one individual
of every orbit of the choice probabilities to the power of the sizes of the orbits. Not stated in
the paper. -/
theorem kernel_eq_prod_transversal (β w b : ℝ) (s s' : V → Strat) (hs : IsInvariant H s)
    (hs' : IsInvariant H s') (T : Finset V) (hT1 : ∀ y, ∃ x ∈ T, y ∈ MulAction.orbit H x)
    (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x) :
    kernel G β w b s s' = ∏ x ∈ T, adoptProb G β w b s x (s' x)
      ^ (Finset.univ.filter (fun y => y ∈ MulAction.orbit H x)).card := by
  unfold kernel
  exact prod_eq_prod_transversal (fun x => adoptProb G β w b s x (s' x))
    (fun g x => adoptProb_smul G hH β w b s s' hs hs' g x) T hT1 hT2

/-- The probability of the trajectory `σ 0, σ 1, …, σ t` from the initial state `σ 0`. -/
noncomputable def runProb (β w b : ℝ) (σ : ℕ → V → Strat) (t : ℕ) : ℝ :=
  ∏ τ ∈ Finset.range t, kernel G β w b (σ τ) (σ (τ + 1))

omit hH in
theorem runProb_nonneg (β w b : ℝ) (σ : ℕ → V → Strat) (t : ℕ) : 0 ≤ runProb G β w b σ t :=
  Finset.prod_nonneg (fun τ _ => kernel_nonneg G β w b (σ τ) (σ (τ + 1)))

open Classical in
/-- The probability of a trajectory of `H`-symmetric states, on a finite graph. The probability is
the product over the generations and over one individual of every orbit of the choice
probabilities to the power of the sizes of the orbits. Not stated in the paper. -/
theorem runProb_eq (β w b : ℝ) (σ : ℕ → V → Strat) (hσ : ∀ τ, IsInvariant H (σ τ)) (t : ℕ)
    (T : Finset V) (hT1 : ∀ y, ∃ x ∈ T, y ∈ MulAction.orbit H x)
    (hT2 : ∀ x ∈ T, ∀ x' ∈ T, x' ∈ MulAction.orbit H x → x' = x) :
    runProb G β w b σ t = ∏ τ ∈ Finset.range t, ∏ x ∈ T,
      adoptProb G β w b (σ τ) x (σ (τ + 1) x)
        ^ (Finset.univ.filter (fun y => y ∈ MulAction.orbit H x)).card := by
  unfold runProb
  apply Finset.prod_congr rfl
  intro τ _
  exact kernel_eq_prod_transversal G hH β w b (σ τ) (σ (τ + 1)) (hσ τ) (hσ (τ + 1)) T hT1 hT2

end Orbits

end Kaleidoscopes
