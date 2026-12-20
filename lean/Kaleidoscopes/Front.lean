import Kaleidoscopes.Lattice
import Kaleidoscopes.Pascal

/-!
# The expanding front on ℤ² (Theorem 1 and Lemma S5 for d = 2)

For `d = 2`, the strip condition of the SI is `5b > w + 8` and `3b < w + 5`. Every statement of
the file holds for every tie rule, because the proof of Lemma S5 has only strict comparisons of
payoffs.
-/

namespace Kaleidoscopes

open Strat

theorem Strat.eq_of_iff_D {a c : Strat} (h : a = D ↔ c = D) : a = c := by
  cases a <;> cases c <;> simp_all

section TwoRow

variable {w b : ℝ} (s : ℤ × ℤ → Strat) (t : ℤ)

/-- Proof of Lemma S5 for d = 2. The cooperator in row `t + 1` has at least five cooperating
neighbors. -/
theorem numC_ahead (hA : ∀ x y, t < y → s (x, y) = C) (x : ℤ) :
    5 ≤ numC moore s (x, t + 1) := by
  rw [numC_moore]
  have h2 : ∀ a, cI s (a, t + 1 + 1) = 1 := fun a => cI_of_C (hA a _ (by omega))
  have h1 : ∀ a, cI s (a, t + 1) = 1 := fun a => cI_of_C (hA a _ (by omega))
  have := h2 (x - 1)
  have := h2 x
  have := h2 (x + 1)
  have := h1 (x - 1)
  have := h1 (x + 1)
  omega

/-- Proof of Lemma S5 for d = 2. The defector at an end of the outer row has at least five
cooperating neighbors. -/
theorem numC_end (hA : ∀ x y, t < y → s (x, y) = C) (hB : ∀ x, s (x, t) = s (x, t - 1))
    (e : ℤ) (hend : s (e - 1, t) = C ∨ s (e + 1, t) = C) : 5 ≤ numC moore s (e, t) := by
  rw [numC_moore]
  have h1 : ∀ a, cI s (a, t + 1) = 1 := fun a => cI_of_C (hA a _ (by omega))
  have hrow : ∀ a, cI s (a, t - 1) = cI s (a, t) := by
    intro a
    unfold cI
    rw [hB a]
  have := h1 (e - 1)
  have := h1 e
  have := h1 (e + 1)
  have := hrow (e - 1)
  have := hrow (e + 1)
  rcases hend with h | h
  · have := cI_of_C h
    omega
  · have := cI_of_C h
    omega

/-- Proof of Lemma S5 for d = 2. A defector of the outer row with a defector on each side has
exactly three cooperating neighbors. -/
theorem numC_inner (hA : ∀ x y, t < y → s (x, y) = C) (hB : ∀ x, s (x, t) = s (x, t - 1))
    (x : ℤ) (hl : s (x - 1, t) = D) (hc : s (x, t) = D) (hr : s (x + 1, t) = D) :
    numC moore s (x, t) = 3 := by
  rw [numC_moore]
  have h1 : ∀ a, cI s (a, t + 1) = 1 := fun a => cI_of_C (hA a _ (by omega))
  have := h1 (x - 1)
  have := h1 x
  have := h1 (x + 1)
  have := cI_of_D hl
  have := cI_of_D hr
  have := cI_of_D (show s (x - 1, t - 1) = D by rw [← hB]; exact hl)
  have := cI_of_D (show s (x, t - 1) = D by rw [← hB]; exact hc)
  have := cI_of_D (show s (x + 1, t - 1) = D by rw [← hB]; exact hr)
  omega

/-- Proof of Lemma S5 for d = 2. The defector at `(x, t - 1)`, below the three defectors at
`(x - 1, t)`, `(x, t)`, and `(x + 1, t)`, has at most three cooperating neighbors. -/
theorem numC_second (hB : ∀ x, s (x, t) = s (x, t - 1))
    (x : ℤ) (hl : s (x - 1, t) = D) (hc : s (x, t) = D) (hr : s (x + 1, t) = D) :
    numC moore s (x, t - 1) ≤ 3 := by
  rw [numC_moore]
  simp only [sub_add_cancel]
  have := cI_of_D hl
  have := cI_of_D hc
  have := cI_of_D hr
  have := cI_of_D (show s (x - 1, t - 1) = D by rw [← hB]; exact hl)
  have := cI_of_D (show s (x + 1, t - 1) = D by rw [← hB]; exact hr)
  have := cI_le s (x - 1, t - 1 - 1)
  have := cI_le s (x, t - 1 - 1)
  have := cI_le s (x + 1, t - 1 - 1)
  omega

/-- Case 1 of the proof of Lemma S5 for d = 2, at `z = (x, t + 1)` or `z = (x, t)`. Let an end `e`
of the outer row be at distance at most 1 from `x`. Then the defector at `(e, t)` earns more than
every cooperator of `U[z]`. Only the hypotheses `5b > w + 8` and `b > 0` are used. -/
theorem two_row_case1 (hb : 0 < b) (h5 : w + 8 < 5 * b)
    (hA : ∀ x y, t < y → s (x, y) = C) (hB : ∀ x, s (x, t) = s (x, t - 1))
    (x : ℤ) (z : ℤ × ℤ) (hz : z = (x, t + 1) ∨ z = (x, t))
    (hE : E (fun x' => s (x', t) = D) x) : DWins (nbhd moore z) s (payoff moore w b s) := by
  have hz1 : z.1 = x := by rcases hz with rfl | rfl <;> rfl
  have hz2 : z.2 = t + 1 ∨ z.2 = t := by rcases hz with rfl | rfl <;> simp
  obtain ⟨e, he, hend, hxe⟩ := hE
  rw [abs_le] at hxe
  refine ⟨(e, t), ?_, he, ?_⟩
  · rw [mem_nbhd_moore]
    simp only
    omega
  · intro y _ hyC
    have hend' : s (e - 1, t) = C ∨ s (e + 1, t) = C := by
      rcases hend with h | h
      · exact Or.inl (Strat.ne_D_iff.mp h)
      · exact Or.inr (Strat.ne_D_iff.mp h)
    have h5n := numC_end s t hA hB e hend'
    have hyle := payoff_C_le (w := w) (b := b) hyC
    rw [payoff_of_D moore he]
    have : (5 : ℝ) ≤ (numC moore s (e, t) : ℝ) := by exact_mod_cast h5n
    nlinarith

/-- Case 2 of the proof of Lemma S5 for d = 2, at `z = (x, t + 1)` or `z = (x, t)`. Let no end of
the outer row be at distance at most 1 from `x`. Then the cooperator at `(x, t + 1) ∈ U[z]` earns at
least `w + 5`, and every defector of `U[z]` earns at most `3b`. Only the hypothesis `b > 0` is
used. -/
theorem two_row_case2 (hb : 0 < b)
    (hA : ∀ x y, t < y → s (x, y) = C) (hB : ∀ x, s (x, t) = s (x, t - 1))
    (x : ℤ) (z : ℤ × ℤ) (hz : z = (x, t + 1) ∨ z = (x, t))
    (hE : ¬ E (fun x' => s (x', t) = D) x) :
      s (x, t + 1) = C ∧ w + 5 ≤ payoff moore w b s (x, t + 1) ∧ (x, t + 1) ∈ nbhd moore z ∧
      ∀ y ∈ nbhd moore z, s y = D → payoff moore w b s y ≤ 3 * b := by
  have hz1 : z.1 = x := by rcases hz with rfl | rfl <;> rfl
  have hz2 : z.2 = t + 1 ∨ z.2 = t := by rcases hz with rfl | rfl <;> simp
  have hxC : s (x, t + 1) = C := hA x (t + 1) (by omega)
  refine ⟨hxC, ?_, ?_, ?_⟩
  · rw [payoff_of_C moore hxC]
    have : (5 : ℝ) ≤ (numC moore s (x, t + 1) : ℝ) := by exact_mod_cast numC_ahead s t hA x
    linarith
  · rw [mem_nbhd_moore]
    simp only
    omega
  · rintro ⟨a, c⟩ hy hyD
    rw [mem_nbhd_moore] at hy
    simp only at hy
    -- the defector is in row `t` or `t - 1`
    have hc : c ≤ t := by
      by_contra hct
      rw [hA a c (by omega)] at hyD
      exact absurd hyD (by decide)
    have hat : s (a, t) = D := by
      rcases (show c = t ∨ c = t - 1 by omega) with hct | hct
      · rw [hct] at hyD
        exact hyD
      · rw [hB a, ← hct]
        exact hyD
    -- `a` is not an end of the outer row
    have hnotend : s (a - 1, t) = D ∧ s (a + 1, t) = D := by
      by_contra hne
      apply hE
      refine ⟨a, hat, ?_, ?_⟩
      · by_cases h1 : s (a - 1, t) = D
        · right
          intro h2
          exact hne ⟨h1, h2⟩
        · left
          exact h1
      · rw [abs_le]
        omega
    rcases (show c = t ∨ c = t - 1 by omega) with hct | hct
    · rw [hct] at hyD ⊢
      rw [payoff_of_D moore hyD, numC_inner s t hA hB a hnotend.1 hat hnotend.2]
      push_cast
      linarith
    · rw [hct] at hyD ⊢
      rw [payoff_of_D moore hyD]
      have h3' := numC_second s t hB a hnotend.1 hat hnotend.2
      have : (numC moore s (a, t - 1) : ℝ) ≤ 3 := by exact_mod_cast h3'
      nlinarith

/-- **Lemma S5 for d = 2.** Assume the strip condition. Let every individual with `y > t` be a
cooperator in the state `s`, and let row `t` of `s` equal row `t - 1` of `s`. Then every individual
with `y > t + 1` is a cooperator in `M s`, and each of the rows `t + 1` and `t` of `M s` equals
`L(P)`, with `P` the set of defectors in row `t` of `s`. The statement has no hypothesis on the rows
`y ≤ t - 2` and holds for every tie rule. -/
theorem two_row (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (hA : ∀ x y, t < y → s (x, y) = C) (hB : ∀ x, s (x, t) = s (x, t - 1)) :
    (∀ x y, t + 1 < y → step moore w b tie s (x, y) = C) ∧
    (∀ x, step moore w b tie s (x, t + 1) = D ↔ E (fun x' => s (x', t) = D) x) ∧
    (∀ x, step moore w b tie s (x, t) = D ↔ E (fun x' => s (x', t) = D) x) := by
  have site : ∀ x (z : ℤ × ℤ), (z = (x, t + 1) ∨ z = (x, t)) →
      (step moore w b tie s z = D ↔ E (fun x' => s (x', t) = D) x) := by
    intro x z hz
    have hb : 0 < b := by linarith
    by_cases hE : E (fun x' => s (x', t) = D) x
    · refine iff_of_true ?_ hE
      exact step_of_DWins moore (two_row_case1 s t hb h5 hA hB x z hz hE)
    · refine iff_of_false ?_ hE
      obtain ⟨hxC, hpay, hmem, hD⟩ := two_row_case2 (w := w) s t hb hA hB x z hz hE
      have hCW : CWins (nbhd moore z) s (payoff moore w b s) := by
        refine ⟨(x, t + 1), hmem, hxC, ?_⟩
        intro y hy hyD
        have := hD y hy hyD
        linarith
      rw [step_of_CWins moore hCW]
      decide
  refine ⟨?_, fun x => site x _ (Or.inl rfl), fun x => site x _ (Or.inr rfl)⟩
  intro x y hy
  apply step_of_all_C
  rintro ⟨a, c⟩ hz
  rw [mem_nbhd_moore] at hz
  simp only at hz
  exact hA a c (by omega)

end TwoRow

/-! ### The induction on `t` in the proof of Theorem 1 -/

/-- The state `s_t` of the square lattice in generation `t`, from one defector at the origin. -/
noncomputable def latticeState (w b : ℝ) (tie : TieRule (ℤ × ℤ)) (t : ℕ) : ℤ × ℤ → Strat :=
  (step moore w b tie)^[t] single

/-- The statement `Q(t)` of the proof of Theorem 1, for the top side. Every individual with `y > t`
is a cooperator, and each of the rows `t` and `t - 1` equals `P_t`. -/
def TopSide (s : ℤ × ℤ → Strat) (t : ℕ) : Prop :=
  (∀ x y : ℤ, (t : ℤ) < y → s (x, y) = C) ∧
  (∀ x : ℤ, s (x, (t : ℤ)) = D ↔ x ∈ frontSet t) ∧
  (∀ x : ℤ, s (x, (t : ℤ) - 1) = D ↔ x ∈ frontSet t)

variable {w b : ℝ}

theorem numC_single_origin : numC moore single (0, 0) = 8 := by
  rw [numC_moore]
  simp [cI, single]

/-- Generation 1. The set of defectors is `[-1, 1]²`. -/
theorem step_single (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (z : ℤ × ℤ) :
    step moore w b tie single z = D ↔ (-1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1) := by
  have hb : 0 < b := by linarith
  by_cases hz : -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1
  · refine iff_of_true ?_ hz
    apply step_of_DWins
    have h0D : single (0, 0) = D := by simp [single]
    refine ⟨(0, 0), by rw [mem_nbhd_moore]; simp only; omega, h0D, ?_⟩
    intro y _ hyC
    rw [payoff_of_D moore h0D, numC_single_origin]
    have := payoff_C_le (w := w) (b := b) hyC
    push_cast
    linarith
  · refine iff_of_false ?_ hz
    rw [step_of_all_C]
    · decide
    intro y hy
    rw [mem_nbhd_moore] at hy
    simp only [single]
    rw [if_neg]
    intro h
    subst h
    simp only at hy
    omega

theorem topSide_one (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ)) :
    TopSide (step moore w b tie single) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    apply Strat.eq_C_of_ne_D
    intro h
    rw [step_single h5 h3 tie] at h
    simp only [Nat.cast_one] at hy h
    omega
  · intro x
    rw [step_single h5 h3 tie, frontSet_one]
    simp only [Nat.cast_one]
    constructor <;> intro h <;> omega
  · intro x
    rw [step_single h5 h3 tie, frontSet_one]
    simp only [Nat.cast_one, sub_self]
    constructor <;> intro h <;> omega

theorem topSide_succ (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (s : ℤ × ℤ → Strat) (t : ℕ) (ht : 1 ≤ t) (h : TopSide s t) :
    TopSide (step moore w b tie s) (t + 1) := by
  obtain ⟨hA, hrow, hrow'⟩ := h
  have hB : ∀ x, s (x, (t : ℤ)) = s (x, (t : ℤ) - 1) := by
    intro x
    apply Strat.eq_of_iff_D
    rw [hrow x, hrow' x]
  obtain ⟨hbeyond, hnew, hnew'⟩ := two_row s (t : ℤ) h5 h3 tie hA hB
  have hE : ∀ x, E (fun x' => s (x', (t : ℤ)) = D) x ↔ x ∈ frontSet (t + 1) := by
    intro x
    rw [E_congr (fun x' => hrow x')]
    exact block t ht x
  refine ⟨?_, ?_, ?_⟩
  · intro x y hy
    apply hbeyond
    push_cast at hy
    linarith
  · intro x
    have : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
    rw [this, hnew, hE]
  · intro x
    have : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by push_cast; ring
    rw [this, hnew', hE]

/-- `Q(t)` for every `t ≥ 1` and every tie rule. -/
theorem topSide (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ)) (t : ℕ)
    (ht : 1 ≤ t) : TopSide (latticeState w b tie t) t := by
  induction t, ht using Nat.le_induction with
  | base =>
    unfold latticeState
    rw [Function.iterate_one]
    exact topSide_one h5 h3 tie
  | succ n hn ih =>
    unfold latticeState at ih ⊢
    rw [Function.iterate_succ_apply']
    exact topSide_succ h5 h3 tie _ n hn ih

/-- The other three sides. `Q(t)` holds for the state composed with a symmetry of the lattice with
the origin as a fixed point. The tie rule is conjugated by the symmetry, and the statement for the
top side holds for every tie rule. -/
theorem topSide_comp (e : ℤ × ℤ ≃ ℤ × ℤ) (he : ∀ z z', moore.Adj (e z) (e z') ↔ moore.Adj z z')
    (h0 : e (0, 0) = (0, 0)) (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5)
    (tie : TieRule (ℤ × ℤ)) (t : ℕ) (ht : 1 ≤ t) :
    TopSide (latticeState w b tie t ∘ e) t := by
  unfold latticeState
  rw [← iterate_step_comp_equiv moore e he w b tie single t, single_comp e h0]
  exact topSide h5 h3 (conjTie e tie) t ht

/-- **Theorem 1 for d = 2.** On the square lattice ℤ² with eight neighbors, assume the strip
condition `5b > w + 8` and `3b < w + 5`. Start from one defector at the origin. For every `t ≥ 1`
and every tie rule, (i) every defector is in `[-t, t]²`, and (ii) on each of the four sides of
`[-t, t]²`, each of the outer row and the adjacent inner row equals `P_t`. -/
theorem front_theorem (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (t : ℕ) (ht : 1 ≤ t) :
    (∀ z : ℤ × ℤ, latticeState w b tie t z = D → |z.1| ≤ t ∧ |z.2| ≤ t) ∧
    (∀ x : ℤ, (latticeState w b tie t (x, t) = D ↔ x ∈ frontSet t) ∧
      (latticeState w b tie t (x, (t : ℤ) - 1) = D ↔ x ∈ frontSet t)) ∧
    (∀ x : ℤ, (latticeState w b tie t (x, -(t : ℤ)) = D ↔ x ∈ frontSet t) ∧
      (latticeState w b tie t (x, -(t : ℤ) + 1) = D ↔ x ∈ frontSet t)) ∧
    (∀ x : ℤ, (latticeState w b tie t (t, x) = D ↔ x ∈ frontSet t) ∧
      (latticeState w b tie t ((t : ℤ) - 1, x) = D ↔ x ∈ frontSet t)) ∧
    (∀ x : ℤ, (latticeState w b tie t (-(t : ℤ), x) = D ↔ x ∈ frontSet t) ∧
      (latticeState w b tie t (-(t : ℤ) + 1, x) = D ↔ x ∈ frontSet t)) := by
  have hT := topSide h5 h3 tie t ht
  have hB := topSide_comp reflY reflY_adj (by simp) h5 h3 tie t ht
  have hR := topSide_comp swapXY swapXY_adj (by simp) h5 h3 tie t ht
  have hL := topSide_comp rot rot_adj (by simp) h5 h3 tie t ht
  refine ⟨?_, fun x => ⟨hT.2.1 x, hT.2.2 x⟩, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩,
    fun x => ⟨?_, ?_⟩⟩
  · exact lightCone_abs w b tie t
  · have := hB.2.1 x
    simpa [Function.comp] using this
  · have := hB.2.2 x
    simp only [Function.comp, reflY_apply, neg_sub] at this
    rw [show -(t : ℤ) + 1 = 1 - t by ring]
    exact this
  · have := hR.2.1 x
    simpa [Function.comp] using this
  · have := hR.2.2 x
    simpa [Function.comp] using this
  · have := hL.2.1 x
    simpa [Function.comp] using this
  · have := hL.2.2 x
    simp only [Function.comp, rot_apply, neg_sub] at this
    rw [show -(t : ℤ) + 1 = 1 - t by ring]
    exact this

/-- The four corners `(±t, ±t)` are defectors in every generation `t ≥ 1`. A consequence of
Theorem 1 for d = 2, not stated in the paper. -/
theorem corners (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (t : ℕ) (ht : 1 ≤ t) :
    latticeState w b tie t (t, t) = D ∧ latticeState w b tie t (-(t : ℤ), t) = D ∧
    latticeState w b tie t (t, -(t : ℤ)) = D ∧ latticeState w b tie t (-(t : ℤ), -(t : ℤ)) = D := by
  obtain ⟨_, hT, hB, _, _⟩ := front_theorem h5 h3 tie t ht
  obtain ⟨hp, hm⟩ := self_mem_frontSet t ht
  exact ⟨(hT t).1.mpr hp, (hT (-(t : ℤ))).1.mpr hm, (hB t).1.mpr hp, (hB (-(t : ℤ))).1.mpr hm⟩

end Kaleidoscopes
