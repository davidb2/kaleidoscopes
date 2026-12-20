import Kaleidoscopes.Front

/-!
# Sharpness of the interval of Theorem 1 for d = 2

Let `5b < w + 8`, or let `5b > w + 8` and `3b > w + 5`. Then, for every tie rule, the statement of
Theorem 1 for the top side is false at some generation `t ≤ 3`. In generation `t`, row `t` or row
`t - 1` of the state differs from `P_t`. The Lean statement has no hypothesis on ties and no
hypothesis on the sign of `b`. The statement is a sentence of the Letter after Theorem 1.

The steps of the proof are the steps of the proof of Proposition S6 for `d = 2`. If the top rows
differ from `P_1` in generation 1, the statement holds. Otherwise rows `0` and `1` equal `[-1, 1]`
in generation 1. The individual at `(1, 1)` is a defector in generation 1, and hence `8b ≥ w + 8`.
* If `5b < w + 8`, then `b > 0`, and the individual at `(0, 2)` is a cooperator in generation 2,
  although `0 ∈ P_2`.
* If `5b > w + 8` and `3b > w + 5`, then every individual of rows `1` and `2` over `[-2, 2]` is a
  defector in generation 2, and the individual at `(0, 2)` is a defector in generation 3,
  although `0 ∉ P_3`.
-/

namespace Kaleidoscopes

open Strat

variable {w b : ℝ}

/-- `mem_nbhd_moore` for explicit pairs. -/
theorem mem_nbhd_moore_mk {x y a c : ℤ} :
    (a, c) ∈ nbhd moore (x, y) ↔ x - 1 ≤ a ∧ a ≤ x + 1 ∧ y - 1 ≤ c ∧ c ≤ y + 1 :=
  mem_nbhd_moore

theorem single_C_of (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : single (x, y) = C := by
  unfold single
  rw [if_neg]
  intro h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  omega

theorem single_origin : single (0, 0) = D := by
  unfold single
  rw [if_pos rfl]

theorem latticeState_succ (tie : TieRule (ℤ × ℤ)) (t : ℕ) :
    latticeState w b tie (t + 1) = step moore w b tie (latticeState w b tie t) := by
  unfold latticeState
  rw [Function.iterate_succ_apply']

theorem latticeState_one (tie : TieRule (ℤ × ℤ)) :
    latticeState w b tie 1 = step moore w b tie single := by
  unfold latticeState
  rw [Function.iterate_one]

theorem latticeState_two (tie : TieRule (ℤ × ℤ)) :
    latticeState w b tie 2 = step moore w b tie (latticeState w b tie 1) :=
  latticeState_succ tie 1

theorem latticeState_three (tie : TieRule (ℤ × ℤ)) :
    latticeState w b tie 3 = step moore w b tie (latticeState w b tie 2) :=
  latticeState_succ tie 2

/-- Every individual above row `t` is a cooperator in generation `t`. -/
theorem cone_above (tie : TieRule (ℤ × ℤ)) (t : ℕ) (x y : ℤ) (hy : (t : ℤ) < y) :
    latticeState w b tie t (x, y) = C :=
  lightCone w b tie t (x, y) (Or.inr (Or.inr (Or.inl hy)))

/-! ### Counting cooperating neighbors in the configurations of the proof -/

/-- Eight cooperating neighbors, when every individual in the rows `y ≥ c - 1` is a cooperator. -/
theorem numC_eight (s : ℤ × ℤ → Strat) (a c : ℤ) (h : ∀ x y, c - 1 ≤ y → s (x, y) = C) :
    numC moore s (a, c) = 8 := by
  rw [numC_moore]
  have := cI_of_C (h (a - 1) (c - 1) le_rfl)
  have := cI_of_C (h a (c - 1) le_rfl)
  have := cI_of_C (h (a + 1) (c - 1) le_rfl)
  have := cI_of_C (h (a - 1) c (by omega))
  have := cI_of_C (h (a + 1) c (by omega))
  have := cI_of_C (h (a - 1) (c + 1) (by omega))
  have := cI_of_C (h a (c + 1) (by omega))
  have := cI_of_C (h (a + 1) (c + 1) (by omega))
  omega

/-- At most five cooperating neighbors when three particular neighbors defect. -/
theorem numC_le_five (s : ℤ × ℤ → Strat) (a c : ℤ) (h0 : s (a, c - 1) = D)
    (h0' : s (a - 1, c - 1) = D ∨ s (a + 1, c - 1) = D)
    (h1' : s (a - 1, c) = D ∨ s (a + 1, c) = D) : numC moore s (a, c) ≤ 5 := by
  rw [numC_moore]
  have := cI_of_D h0
  have := cI_le s (a - 1, c - 1)
  have := cI_le s (a + 1, c - 1)
  have := cI_le s (a - 1, c)
  have := cI_le s (a + 1, c)
  have := cI_le s (a - 1, c + 1)
  have := cI_le s (a, c + 1)
  have := cI_le s (a + 1, c + 1)
  rcases h0' with h | h <;> rcases h1' with h' | h' <;>
    (have := cI_of_D h; have := cI_of_D h'; omega)

/-- Exactly five cooperating neighbors at a right end of a two-row block. -/
theorem numC_end_right (s : ℤ × ℤ → Strat) (a c : ℤ) (hup : ∀ x y, c < y → s (x, y) = C)
    (hD : ∀ x y, a - 1 ≤ x → x ≤ a → c - 1 ≤ y → y ≤ c → s (x, y) = D)
    (hC : ∀ y, c - 1 ≤ y → y ≤ c → s (a + 1, y) = C) : numC moore s (a, c) = 5 := by
  rw [numC_moore]
  have := cI_of_D (hD (a - 1) (c - 1) le_rfl (by omega) le_rfl (by omega))
  have := cI_of_D (hD a (c - 1) (by omega) le_rfl le_rfl (by omega))
  have := cI_of_C (hC (c - 1) le_rfl (by omega))
  have := cI_of_D (hD (a - 1) c le_rfl (by omega) (by omega) le_rfl)
  have := cI_of_C (hC c (by omega) le_rfl)
  have := cI_of_C (hup (a - 1) (c + 1) (by omega))
  have := cI_of_C (hup a (c + 1) (by omega))
  have := cI_of_C (hup (a + 1) (c + 1) (by omega))
  omega

/-- Exactly five cooperating neighbors at a left end of a two-row block. -/
theorem numC_end_left (s : ℤ × ℤ → Strat) (a c : ℤ) (hup : ∀ x y, c < y → s (x, y) = C)
    (hD : ∀ x y, a ≤ x → x ≤ a + 1 → c - 1 ≤ y → y ≤ c → s (x, y) = D)
    (hC : ∀ y, c - 1 ≤ y → y ≤ c → s (a - 1, y) = C) : numC moore s (a, c) = 5 := by
  rw [numC_moore]
  have := cI_of_C (hC (c - 1) le_rfl (by omega))
  have := cI_of_D (hD a (c - 1) le_rfl (by omega) le_rfl (by omega))
  have := cI_of_D (hD (a + 1) (c - 1) (by omega) le_rfl le_rfl (by omega))
  have := cI_of_C (hC c (by omega) le_rfl)
  have := cI_of_D (hD (a + 1) c (by omega) le_rfl (by omega) le_rfl)
  have := cI_of_C (hup (a - 1) (c + 1) (by omega))
  have := cI_of_C (hup a (c + 1) (by omega))
  have := cI_of_C (hup (a + 1) (c + 1) (by omega))
  omega

/-- Exactly three cooperating neighbors inside a two-row block, below cooperators. -/
theorem numC_three (s : ℤ × ℤ → Strat) (a c : ℤ) (hup : ∀ x y, c < y → s (x, y) = C)
    (hD : ∀ x y, a - 1 ≤ x → x ≤ a + 1 → c - 1 ≤ y → y ≤ c → s (x, y) = D) :
    numC moore s (a, c) = 3 := by
  rw [numC_moore]
  have := cI_of_D (hD (a - 1) (c - 1) le_rfl (by omega) le_rfl (by omega))
  have := cI_of_D (hD a (c - 1) (by omega) (by omega) le_rfl (by omega))
  have := cI_of_D (hD (a + 1) (c - 1) (by omega) le_rfl le_rfl (by omega))
  have := cI_of_D (hD (a - 1) c le_rfl (by omega) (by omega) le_rfl)
  have := cI_of_D (hD (a + 1) c (by omega) le_rfl (by omega) le_rfl)
  have := cI_of_C (hup (a - 1) (c + 1) (by omega))
  have := cI_of_C (hup a (c + 1) (by omega))
  have := cI_of_C (hup (a + 1) (c + 1) (by omega))
  omega

/-- Exactly five cooperating neighbors just above three defectors, below cooperators. -/
theorem numC_five_ahead (s : ℤ × ℤ → Strat) (a c : ℤ) (hup : ∀ x y, c ≤ y → s (x, y) = C)
    (hdown : ∀ x, a - 1 ≤ x → x ≤ a + 1 → s (x, c - 1) = D) : numC moore s (a, c) = 5 := by
  rw [numC_moore]
  have := cI_of_D (hdown (a - 1) le_rfl (by omega))
  have := cI_of_D (hdown a (by omega) (by omega))
  have := cI_of_D (hdown (a + 1) (by omega) le_rfl)
  have := cI_of_C (hup (a - 1) c le_rfl)
  have := cI_of_C (hup (a + 1) c le_rfl)
  have := cI_of_C (hup (a - 1) (c + 1) (by omega))
  have := cI_of_C (hup a (c + 1) (by omega))
  have := cI_of_C (hup (a + 1) (c + 1) (by omega))
  omega

/-! ### The two cases of the proof -/

/-- Case `5b < w + 8`. A cooperator above a row of defectors with at most five cooperating neighbors
each remains a cooperator, because the cooperator two rows up earns `w + 8 > 5b`. -/
theorem stays_C (tie : TieRule (ℤ × ℤ)) (s : ℤ × ℤ → Strat) (x c : ℤ) (hb : 0 < b)
    (h5 : 5 * b < w + 8) (hA : ∀ x' y, c ≤ y → s (x', y) = C)
    (hrow : ∀ a, s (a, c - 1) = D → numC moore s (a, c - 1) ≤ 5) :
    step moore w b tie s (x, c) = C := by
  apply step_of_CWins
  have hup : s (x, c + 1) = C := hA x (c + 1) (by omega)
  refine ⟨(x, c + 1), by rw [mem_nbhd_moore_mk]; omega, hup, ?_⟩
  rintro ⟨a, d⟩ hy hyD
  rw [mem_nbhd_moore_mk] at hy
  have hd : d = c - 1 := by
    by_contra hne
    rw [hA a d (by omega)] at hyD
    exact absurd hyD (by decide)
  subst hd
  rw [payoff_of_D moore hyD, payoff_of_C moore hup,
    numC_eight s x (c + 1) (fun x' y hy' => hA x' y (by omega))]
  have h5' : (numC moore s (a, c - 1) : ℝ) ≤ 5 := by exact_mod_cast hrow a hyD
  push_cast
  nlinarith

/-- Case `5b > w + 8`. Let the defectors of rows `0` and `1` be the individuals over `[-1, 1]`, as
in generation 1. Then every individual of rows `1` and `2` over `[-2, 2]` is a defector in the next
state. The end defectors at `(±1, 1)` have exactly five cooperating neighbors, and no hypothesis on
the sign of `b` is needed. -/
theorem rows_D_next (tie : TieRule (ℤ × ℤ)) (s : ℤ × ℤ → Strat) (h5 : w + 8 < 5 * b)
    (hD1 : ∀ x y, -1 ≤ x → x ≤ 1 → (y = 0 ∨ y = 1) → s (x, y) = D)
    (hC1 : ∀ x y, (x < -1 ∨ 1 < x) → (y = 0 ∨ y = 1) → s (x, y) = C)
    (hC1' : ∀ x y, 1 < y → s (x, y) = C) :
    ∀ x y, -2 ≤ x → x ≤ 2 → (y = 1 ∨ y = 2) → step moore w b tie s (x, y) = D := by
  intro x y hx1 hx2 hy
  have hR : numC moore s (1, 1) = 5 :=
    numC_end_right s 1 1 hC1'
      (fun x' y' h1 h2 h3 h4 => hD1 x' y' (by omega) (by omega) (by omega))
      (fun y' h3 h4 => hC1 (1 + 1) y' (by omega) (by omega))
  have hL : numC moore s (-1, 1) = 5 :=
    numC_end_left s (-1) 1 hC1'
      (fun x' y' h1 h2 h3 h4 => hD1 x' y' (by omega) (by omega) (by omega))
      (fun y' h3 h4 => hC1 (-1 - 1) y' (by omega) (by omega))
  apply step_of_DWins
  rcases le_or_gt 0 x with hx | hx
  · have he : s (1, 1) = D := hD1 1 1 (by omega) le_rfl (by omega)
    refine ⟨(1, 1), by rw [mem_nbhd_moore_mk]; omega, he, ?_⟩
    intro y' _ hyC
    rw [payoff_of_D moore he, hR]
    have := payoff_C_le (w := w) (b := b) hyC
    push_cast
    linarith
  · have he : s (-1, 1) = D := hD1 (-1) 1 le_rfl (by omega) (by omega)
    refine ⟨(-1, 1), by rw [mem_nbhd_moore_mk]; omega, he, ?_⟩
    intro y' _ hyC
    rw [payoff_of_D moore he, hL]
    have := payoff_C_le (w := w) (b := b) hyC
    push_cast
    linarith

/-- Case `5b > w + 8` and `3b > w + 5`. Let every individual of rows `1` and `2` over `[-2, 2]` be
a defector, and let every individual above row `2` be a cooperator. Then the defector at `(0, 2)`
earns `3b`, every cooperator of the closed neighborhood of `(0, 2)` earns `w + 5`, and the
individual at `(0, 2)` remains a defector. -/
theorem stays_D (tie : TieRule (ℤ × ℤ)) (s : ℤ × ℤ → Strat) (h3 : w + 5 < 3 * b)
    (hD2 : ∀ x y, -2 ≤ x → x ≤ 2 → (y = 1 ∨ y = 2) → s (x, y) = D)
    (hC2 : ∀ x y, 2 < y → s (x, y) = C) : step moore w b tie s (0, 2) = D := by
  apply step_of_DWins
  have h02 : s (0, 2) = D := hD2 0 2 (by omega) (by omega) (by omega)
  refine ⟨(0, 2), mem_nbhd_self moore _, h02, ?_⟩
  rintro ⟨a, d⟩ hy hyC
  rw [mem_nbhd_moore_mk] at hy
  have hd : d = 3 := by
    by_contra hne
    rw [hD2 a d (by omega) (by omega) (by omega)] at hyC
    exact absurd hyC (by decide)
  subst hd
  rw [payoff_of_C moore hyC, payoff_of_D moore h02,
    numC_five_ahead s a 3 (fun x' y' hy' => hC2 x' y' (by omega))
      (fun x' h1 h2 => hD2 x' (3 - 1) (by omega) (by omega) (by omega)),
    numC_three s 0 2 hC2 (fun x' y' h1 h2 h3 h4 => hD2 x' y' (by omega) (by omega) (by omega))]
  push_cast
  linarith

/-! ### The sharpness statement -/

/-- The statement of Theorem 1 for the top side in generation `t`. Each of the rows `t` and `t - 1`
equals `P_t`. -/
def TopRows (s : ℤ × ℤ → Strat) (t : ℕ) : Prop :=
  ∀ x : ℤ, (s (x, (t : ℤ)) = D ↔ x ∈ frontSet t) ∧ (s (x, (t : ℤ) - 1) = D ↔ x ∈ frontSet t)

theorem zero_mem_frontSet_two : (0 : ℤ) ∈ frontSet 2 := by
  rw [show (2 : ℕ) = 2 * 0 + 2 from rfl, frontSet_even]
  exact ⟨0, S_zero_right 0, by norm_num⟩

theorem zero_not_mem_frontSet_three : (0 : ℤ) ∉ frontSet 3 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, frontSet_odd]
  rintro ⟨j, hj, hx⟩
  have h0 := S_nonneg hj
  have h1 := S_le hj
  push_cast at h1 hx
  rw [abs_le] at hx
  omega

/-- **Sharpness of the interval of Theorem 1 for d = 2.** Let `5b < w + 8`, or let `5b > w + 8` and
`3b > w + 5`. Then, for every tie rule, the statement of Theorem 1 for the top side is false at
some `t ∈ {1, 2, 3}`. -/
theorem sharpness (tie : TieRule (ℤ × ℤ))
    (hcase : 5 * b < w + 8 ∨ (w + 8 < 5 * b ∧ w + 5 < 3 * b)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 3 ∧ ¬ TopRows (latticeState w b tie t) t := by
  by_cases hT1 : TopRows (latticeState w b tie 1) 1
  swap
  · exact ⟨1, le_rfl, by norm_num, hT1⟩
  -- The rows `0` and `1` in generation `1`.
  have hrow : ∀ x y, (y = 0 ∨ y = 1) →
      (latticeState w b tie 1 (x, y) = D ↔ -1 ≤ x ∧ x ≤ 1) := by
    intro x y hy
    rcases hy with rfl | rfl
    · have h := (hT1 x).2
      rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, frontSet_one] at h
      exact h
    · have h := (hT1 x).1
      rw [show ((1 : ℕ) : ℤ) = 1 by norm_num, frontSet_one] at h
      exact h
  have hD1 : ∀ x y, -1 ≤ x → x ≤ 1 → (y = 0 ∨ y = 1) → latticeState w b tie 1 (x, y) = D :=
    fun x y h1 h2 hy => (hrow x y hy).mpr ⟨h1, h2⟩
  have hC1 : ∀ x y, (x < -1 ∨ 1 < x) → (y = 0 ∨ y = 1) → latticeState w b tie 1 (x, y) = C := by
    intro x y hx hy
    apply Strat.eq_C_of_ne_D
    intro h
    have := (hrow x y hy).mp h
    omega
  have hC1' : ∀ x y, 1 < y → latticeState w b tie 1 (x, y) = C :=
    fun x y hy => cone_above tie 1 x y (by exact_mod_cast hy)
  -- `(1, 1)` is a defector in generation `1`, so `8b ≥ w + 8`.
  have hb8 : w + 8 ≤ 8 * b := by
    by_contra hlt
    have hlt' : 8 * b < w + 8 := not_le.mp hlt
    have h11 : latticeState w b tie 1 (1, 1) = C := by
      rw [latticeState_one]
      apply step_of_CWins
      have h22 : single (2, 2) = C := single_C_of 2 2 (by omega)
      refine ⟨(2, 2), by rw [mem_nbhd_moore_mk]; omega, h22, ?_⟩
      rintro ⟨a, c⟩ _ hzD
      have hz0 : a = 0 ∧ c = 0 := by
        by_contra hne
        rw [single_C_of a c (by omega)] at hzD
        exact absurd hzD (by decide)
      obtain ⟨rfl, rfl⟩ := hz0
      rw [payoff_of_D moore hzD, numC_single_origin, payoff_of_C moore h22,
        numC_eight single 2 2 (fun x y hy => single_C_of x y (by omega))]
      push_cast
      linarith
    rw [hD1 1 1 (by omega) le_rfl (by omega)] at h11
    exact absurd h11 (by decide)
  rcases hcase with hA | ⟨h5, h3⟩
  · -- `5b < w + 8`. `(0, 2)` is a cooperator in generation `2`, although `0 ∈ P_2`.
    have hb : 0 < b := by linarith
    refine ⟨2, by norm_num, by norm_num, fun hT2 => ?_⟩
    have hC : latticeState w b tie 2 (0, 2) = C := by
      rw [latticeState_two]
      refine stays_C tie _ 0 2 hb hA (fun x y hy => hC1' x y (by omega)) ?_
      intro a ha
      have hab : -1 ≤ a ∧ a ≤ 1 := by
        by_contra hne
        rw [hC1 a (2 - 1) (by omega) (by omega)] at ha
        exact absurd ha (by decide)
      apply numC_le_five (latticeState w b tie 1) a (2 - 1)
        (hD1 a (2 - 1 - 1) hab.1 hab.2 (by omega))
      · rcases le_or_gt a 0 with h | h
        · exact Or.inr (hD1 _ _ (by omega) (by omega) (by omega))
        · exact Or.inl (hD1 _ _ (by omega) (by omega) (by omega))
      · rcases le_or_gt a 0 with h | h
        · exact Or.inr (hD1 _ _ (by omega) (by omega) (by omega))
        · exact Or.inl (hD1 _ _ (by omega) (by omega) (by omega))
    have hD := ((hT2 0).1).mpr zero_mem_frontSet_two
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num, hC] at hD
    exact absurd hD (by decide)
  · -- `5b > w + 8` and `3b > w + 5`. The individual at `(0, 2)` is a defector in generation `3`,
    -- although `0 ∉ P_3`.
    refine ⟨3, by norm_num, le_rfl, fun hT3 => ?_⟩
    have hD2 : ∀ x y, -2 ≤ x → x ≤ 2 → (y = 1 ∨ y = 2) → latticeState w b tie 2 (x, y) = D := by
      intro x y hx1 hx2 hy
      rw [latticeState_two]
      exact rows_D_next tie _ h5 hD1 hC1 hC1' x y hx1 hx2 hy
    have hC2 : ∀ x y, 2 < y → latticeState w b tie 2 (x, y) = C :=
      fun x y hy => cone_above tie 2 x y (by exact_mod_cast hy)
    have hD3 : latticeState w b tie 3 (0, 2) = D := by
      rw [latticeState_three]
      exact stays_D tie _ h3 hD2 hC2
    apply zero_not_mem_frontSet_three
    apply ((hT3 0).2).mp
    rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
    exact hD3

/-- Sharpness at `w = 1`. For every `b < 1.8` and every `b > 2`, and for every tie rule, the
statement of Theorem 1 for the top side is false at some `t ≤ 3`. -/
theorem sharpness_w_one (tie : TieRule (ℤ × ℤ)) (hb : b < 9 / 5 ∨ 2 < b) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 3 ∧ ¬ TopRows (latticeState 1 b tie t) t := by
  apply sharpness tie
  rcases hb with hb | hb
  · left
    linarith
  · right
    constructor <;> linarith

end Kaleidoscopes
