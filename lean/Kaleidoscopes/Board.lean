import Kaleidoscopes.Sharpness

/-!
# The finite board and the absence of ties (Lemma S1)

The `n × n` board with fixed edges, `n = 2h + 1`, is the graph `moore` restricted to `[-h, h]²`.
An individual on the edge of the board has fewer neighbors, and only individuals on the board take
part in payoffs and imitation. Start from one defector at the center. Under the strip condition and
with `(w, b)` on no comparison line, the state on the board equals the restriction of the state on
the lattice in every generation `t ≤ h - 1 = (n - 3)/2`, for any two tie rules. The agreement for
`w = 1` and `1.8 < b < 2` is a sentence of the Letter.

In the proof, an individual with the closed neighborhood inside `[-(h-1), h-1]²` has the same
payoffs in the two systems. An individual outside `[-(t+1), t+1]²` has only cooperators in the
closed neighborhood. For an individual on the boundary of `[-(t+1), t+1]²`, the two cases of the
proof of Lemma S5 for d = 2 hold on the board as well. In Case 1, the whole closed neighborhood of
the end defector is on the board. In Case 2, the whole closed neighborhood of the individual is on
the board.
-/

namespace Kaleidoscopes

open Strat

/-! ### No ties on the square lattice at `w = 1` (Lemma S1) -/

/-- **Lemma S1, first claim.** For `w = 1` and `1.8 < b < 2`, no cooperator payoff `1 + i` with
`0 ≤ i ≤ 8` equals a defector payoff `b j` with `1 ≤ j ≤ 8`. Hence `(1, b)` is on no comparison
line of a graph with at most eight neighbors per individual. -/
theorem regime_generic {b : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2) : Generic 1 b 8 := by
  intro i j hi hj1 _ heq
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h1 : (9 * j : ℝ) < 5 * (1 + i) := by
    rw [heq]
    nlinarith
  have h2 : (5 * (1 + i) : ℝ) < 10 * j := by
    rw [heq]
    nlinarith
  have h1' : 9 * j < 5 * (1 + i) := by exact_mod_cast h1
  have h2' : 5 * (1 + i) < 10 * j := by exact_mod_cast h2
  omega

/-- For `w = 1` and `1.8 < b < 2`, the strip condition for d = 2 holds. -/
theorem star_of_regime {b : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2) :
    (1 : ℝ) + 8 < 5 * b ∧ 3 * b < 1 + 5 := by
  constructor <;> linarith

/-! ### The board graph -/

/-- Membership in the board `[-h, h]²`. -/
def InBoard (h : ℕ) (z : ℤ × ℤ) : Prop := |z.1| ≤ h ∧ |z.2| ≤ h

instance (h : ℕ) : DecidablePred (InBoard h) := fun z =>
  inferInstanceAs (Decidable (|z.1| ≤ h ∧ |z.2| ≤ h))

/-- The points of the board. -/
abbrev Board (h : ℕ) := Subtype (InBoard h)

/-- The graph `moore` restricted to the board (fixed edges). -/
def boardGraph (h : ℕ) : SimpleGraph (Board h) where
  Adj a c := moore.Adj a.1 c.1
  symm := ⟨fun _ _ hac => hac.symm⟩
  loopless := ⟨fun _ haa => (moore_adj_iff.mp haa).1 rfl⟩

instance boardGraph_fintype (h : ℕ) (a : Board h) : Fintype ((boardGraph h).neighborSet a) :=
  Fintype.ofFinset (((box a.1).erase a.1).subtype (InBoard h)) (by
    intro c
    rw [Finset.mem_subtype, Finset.mem_erase, mem_box, SimpleGraph.mem_neighborSet]
    show _ ↔ moore.Adj a.1 c.1
    rw [moore_adj_iff]
    constructor
    · rintro ⟨hne, h'⟩
      exact ⟨Ne.symm hne, h'⟩
    · rintro ⟨hne, h'⟩
      exact ⟨Ne.symm hne, h'⟩)

instance (h : ℕ) : (boardGraph h).LocallyFinite := fun a => boardGraph_fintype h a

variable {h : ℕ}

theorem mem_nbhd_board {a c : Board h} : c ∈ nbhd (boardGraph h) a ↔ c.1 ∈ nbhd moore a.1 := by
  unfold nbhd
  rw [Set.mem_insert_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet,
    SimpleGraph.mem_neighborSet, Subtype.ext_iff]
  rfl

theorem board_map_subset (s : ℤ × ℤ → Strat) (a : Board h) :
    (((boardGraph h).neighborFinset a).filter (fun c => s c.1 = C)).map
      (Function.Embedding.subtype (InBoard h)) ⊆
      (moore.neighborFinset a.1).filter (fun y => s y = C) := by
  intro y hy
  rw [Finset.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hc ⊢
  exact hc

/-- An individual on the board has at most as many cooperating neighbors as on the lattice. -/
theorem numC_board_le (s : ℤ × ℤ → Strat) (a : Board h) :
    numC (boardGraph h) (s ∘ Subtype.val) a ≤ numC moore s a.1 := by
  unfold numC
  rw [← Finset.card_map (Function.Embedding.subtype (InBoard h))]
  exact Finset.card_le_card (board_map_subset s a)

/-- An individual on the board with every lattice neighbor on the board has the same number of
cooperating neighbors as on the lattice. -/
theorem numC_board_eq (s : ℤ × ℤ → Strat) (a : Board h)
    (hin : ∀ y, moore.Adj a.1 y → InBoard h y) :
    numC (boardGraph h) (s ∘ Subtype.val) a = numC moore s a.1 := by
  apply le_antisymm (numC_board_le s a)
  unfold numC
  rw [← Finset.card_map (Function.Embedding.subtype (InBoard h))]
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
  rw [Finset.mem_map]
  refine ⟨⟨y, hin y hy.1⟩, ?_, rfl⟩
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact hy

variable {w b : ℝ}

theorem payoff_board_le (hb : 0 ≤ b) (s : ℤ × ℤ → Strat) (a : Board h) :
    payoff (boardGraph h) w b (s ∘ Subtype.val) a ≤ payoff moore w b s a.1 := by
  have hn : (numC (boardGraph h) (s ∘ Subtype.val) a : ℝ) ≤ numC moore s a.1 := by
    exact_mod_cast numC_board_le s a
  by_cases hC : s a.1 = C
  · rw [payoff_of_C (boardGraph h) (show (s ∘ Subtype.val) a = C from hC), payoff_of_C moore hC]
    linarith
  · have hD : s a.1 = D := Strat.eq_D_of_ne_C hC
    rw [payoff_of_D (boardGraph h) (show (s ∘ Subtype.val) a = D from hD), payoff_of_D moore hD]
    nlinarith

theorem payoff_board_eq (s : ℤ × ℤ → Strat) (a : Board h)
    (hin : ∀ y, moore.Adj a.1 y → InBoard h y) :
    payoff (boardGraph h) w b (s ∘ Subtype.val) a = payoff moore w b s a.1 := by
  unfold payoff
  rw [numC_board_eq s a hin]
  rfl

theorem payoff_board_C_le (s : ℤ × ℤ → Strat) (a : Board h) (hC : s a.1 = C) :
    payoff (boardGraph h) w b (s ∘ Subtype.val) a ≤ w + 8 := by
  rw [payoff_of_C (boardGraph h) (show (s ∘ Subtype.val) a = C from hC)]
  have h1 := numC_board_le s a
  have h2 := numC_moore_le s a.1
  have : (numC (boardGraph h) (s ∘ Subtype.val) a : ℝ) ≤ 8 := by exact_mod_cast h1.trans h2
  linarith

/-- The lattice neighbors of a point in `[-(h-1), h-1]²` are on the board. -/
theorem inBoard_of_adj {y y' : ℤ × ℤ} (hy1 : |y.1| ≤ (h : ℤ) - 1) (hy2 : |y.2| ≤ (h : ℤ) - 1)
    (hadj : moore.Adj y y') : InBoard h y' := by
  rw [moore_adj_iff] at hadj
  obtain ⟨_, ha, hc, hd, he⟩ := hadj
  rw [abs_le] at hy1 hy2
  show |y'.1| ≤ h ∧ |y'.2| ≤ h
  rw [abs_le, abs_le]
  omega

/-! ### The two cases on the boundary of `[-(t+1), t+1]²` -/

/-- The two cases of the proof of Lemma S5 for d = 2 at a point `z` on the boundary of
`[-(t+1), t+1]²`, with the facts needed on the board. -/
def DichAt (w b : ℝ) (s : ℤ × ℤ → Strat) (z : ℤ × ℤ) (t : ℤ) : Prop :=
  (∃ y ∈ nbhd moore z, s y = D ∧ |y.1| ≤ t ∧ |y.2| ≤ t ∧ w + 8 < payoff moore w b s y) ∨
  (s z = C ∧ w + 5 ≤ payoff moore w b s z ∧
    ∀ y ∈ nbhd moore z, s y = D → payoff moore w b s y ≤ 3 * b)

theorem dichAt_comp (e : ℤ × ℤ ≃ ℤ × ℤ) (he : ∀ z z', moore.Adj (e z) (e z') ↔ moore.Adj z z')
    (s : ℤ × ℤ → Strat) (t : ℤ)
    (hnorm : ∀ y : ℤ × ℤ, |y.1| ≤ t → |y.2| ≤ t → |(e y).1| ≤ t ∧ |(e y).2| ≤ t)
    (z : ℤ × ℤ) (hd : DichAt w b (s ∘ e) z t) : DichAt w b s (e z) t := by
  rcases hd with ⟨y, hy, hyD, hy1, hy2, hpay⟩ | ⟨hzC, hpay, hD⟩
  · left
    refine ⟨e y, ?_, hyD, (hnorm y hy1 hy2).1, (hnorm y hy1 hy2).2, ?_⟩
    · rw [nbhd_equiv moore e he]
      exact Set.mem_image_of_mem e hy
    · rw [payoff_equiv moore e he]
      exact hpay
  · right
    refine ⟨hzC, ?_, ?_⟩
    · rw [payoff_equiv moore e he]
      exact hpay
    · intro y' hy' hy'D
      rw [nbhd_equiv moore e he] at hy'
      obtain ⟨y, hy, rfl⟩ := hy'
      rw [payoff_equiv moore e he]
      exact hD y hy hy'D

/-- The two cases on the top side, from `Q(t)`. -/
theorem dich_of_topSide (hb : 0 < b) (h5 : w + 8 < 5 * b) (s : ℤ × ℤ → Strat) (t : ℕ)
    (ht : 1 ≤ t) (hT : TopSide s t) (x : ℤ) : DichAt w b s (x, (t : ℤ) + 1) t := by
  obtain ⟨hA, hrow, hrow'⟩ := hT
  have hB : ∀ x, s (x, (t : ℤ)) = s (x, (t : ℤ) - 1) := by
    intro x
    apply Strat.eq_of_iff_D
    rw [hrow x, hrow' x]
  by_cases hE : E (fun x' => s (x', (t : ℤ)) = D) x
  · left
    obtain ⟨e, he, hend, hxe⟩ := hE
    have hesub := frontSet_subset t ht e ((hrow e).mp he)
    rw [abs_le] at hxe
    refine ⟨(e, t), by rw [mem_nbhd_moore_mk]; omega, he, ?_, ?_, ?_⟩
    · rw [abs_le]
      exact hesub
    · show |(t : ℤ)| ≤ t
      rw [abs_of_nonneg (by positivity)]
    · have hend' : s (e - 1, t) = C ∨ s (e + 1, t) = C := by
        rcases hend with h | h
        · exact Or.inl (Strat.ne_D_iff.mp h)
        · exact Or.inr (Strat.ne_D_iff.mp h)
      have h5n := numC_end s t hA hB e hend'
      rw [payoff_of_D moore he]
      have : (5 : ℝ) ≤ (numC moore s (e, t) : ℝ) := by exact_mod_cast h5n
      nlinarith
  · right
    obtain ⟨hxC, hpay, _, hD⟩ := two_row_case2 (w := w) s t hb hA hB x (x, (t : ℤ) + 1)
      (Or.inl rfl) hE
    exact ⟨hxC, hpay, hD⟩

/-- The two cases at every point on the boundary of `[-(t+1), t+1]²`, for the state on the lattice
in generation `t`. -/
theorem dich_lattice (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (t : ℕ) (z : ℤ × ℤ) (hz1 : |z.1| ≤ t + 1) (hz2 : |z.2| ≤ t + 1)
    (hring : ¬ (|z.1| ≤ t ∧ |z.2| ≤ t)) : DichAt w b (latticeState w b tie t) z t := by
  have hb : 0 < b := by linarith
  obtain ⟨a, c⟩ := z
  change |a| ≤ t + 1 at hz1
  change |c| ≤ t + 1 at hz2
  change ¬ (|a| ≤ t ∧ |c| ≤ t) at hring
  rw [abs_le] at hz1 hz2
  rw [abs_le, abs_le] at hring
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · -- `t = 0`. The defector at the origin earns `8b > w + 8`.
    subst h0
    left
    refine ⟨(0, 0), ?_, single_origin, by simp, by simp, ?_⟩
    · rw [mem_nbhd_moore_mk]
      omega
    · show w + 8 < payoff moore w b single (0, 0)
      rw [payoff_of_D moore single_origin, numC_single_origin]
      push_cast
      linarith
  · have hcases : c = (t : ℤ) + 1 ∨ c = -((t : ℤ) + 1) ∨ a = (t : ℤ) + 1 ∨ a = -((t : ℤ) + 1) := by
      omega
    have hnorm_reflY : ∀ y : ℤ × ℤ, |y.1| ≤ t → |y.2| ≤ t →
        |(reflY y).1| ≤ t ∧ |(reflY y).2| ≤ t := by
      rintro ⟨p, q⟩ h1 h2
      simp only [reflY_apply, abs_neg]
      exact ⟨h1, h2⟩
    have hnorm_swap : ∀ y : ℤ × ℤ, |y.1| ≤ t → |y.2| ≤ t →
        |(swapXY y).1| ≤ t ∧ |(swapXY y).2| ≤ t := by
      rintro ⟨p, q⟩ h1 h2
      simp only [swapXY_apply]
      exact ⟨h2, h1⟩
    have hnorm_rot : ∀ y : ℤ × ℤ, |y.1| ≤ t → |y.2| ≤ t →
        |(rot y).1| ≤ t ∧ |(rot y).2| ≤ t := by
      rintro ⟨p, q⟩ h1 h2
      simp only [rot_apply, abs_neg]
      exact ⟨h2, h1⟩
    rcases hcases with hc | hc | hc | hc
    · subst hc
      exact dich_of_topSide hb h5 _ t ht (topSide h5 h3 tie t ht) a
    · subst hc
      have := dichAt_comp reflY reflY_adj (latticeState w b tie t) t hnorm_reflY (a, (t : ℤ) + 1)
        (dich_of_topSide hb h5 _ t ht (topSide_comp reflY reflY_adj (by simp) h5 h3 tie t ht) a)
      simpa using this
    · subst hc
      have := dichAt_comp swapXY swapXY_adj (latticeState w b tie t) t hnorm_swap
        (c, (t : ℤ) + 1)
        (dich_of_topSide hb h5 _ t ht (topSide_comp swapXY swapXY_adj (by simp) h5 h3 tie t ht) c)
      simpa using this
    · subst hc
      have := dichAt_comp rot rot_adj (latticeState w b tie t) t hnorm_rot (c, (t : ℤ) + 1)
        (dich_of_topSide hb h5 _ t ht (topSide_comp rot rot_adj (by simp) h5 h3 tie t ht) c)
      simpa using this

/-! ### One step on the board -/

/-- One step on the board equals one step on the lattice, restricted to the board, under four
conditions. Every defector is in `[-t, t]²`, `t + 2 ≤ h`, the two cases hold on the boundary of
`[-(t+1), t+1]²`, and `(w, b)` is on no comparison line. The two tie rules are arbitrary. -/
theorem step_board (hb : 0 < b) (h3 : 3 * b < w + 5) (hgen : Generic w b 8)
    (tieB : TieRule (Board h)) (tieL : TieRule (ℤ × ℤ)) (s : ℤ × ℤ → Strat) (t : ℕ)
    (ht : t + 2 ≤ h) (hcone : ∀ z, s z = D → |z.1| ≤ t ∧ |z.2| ≤ t)
    (hdich : ∀ z : ℤ × ℤ, |z.1| ≤ t + 1 → |z.2| ≤ t + 1 → ¬ (|z.1| ≤ t ∧ |z.2| ≤ t) →
      DichAt w b s z t)
    (a : Board h) :
    step (boardGraph h) w b tieB (s ∘ Subtype.val) a = step moore w b tieL s a.1 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := a
  show imitate (nbhd (boardGraph h) ⟨(p, q), hpq⟩) (s ∘ Subtype.val)
      (payoff (boardGraph h) w b (s ∘ Subtype.val)) (tieB (s ∘ Subtype.val) ⟨(p, q), hpq⟩) =
    imitate (nbhd moore (p, q)) s (payoff moore w b s) (tieL s (p, q))
  by_cases hin : |p| ≤ t ∧ |q| ≤ t
  · -- Interior. The payoffs are the same in the two systems, and there is no tie.
    have hint : ∀ y ∈ nbhd moore (p, q), |y.1| ≤ (h : ℤ) - 1 ∧ |y.2| ≤ (h : ℤ) - 1 := by
      rintro ⟨y1, y2⟩ hy
      rw [mem_nbhd_moore_mk] at hy
      obtain ⟨h1, h2⟩ := hin
      rw [abs_le] at h1 h2
      show |y1| ≤ (h : ℤ) - 1 ∧ |y2| ≤ (h : ℤ) - 1
      rw [abs_le, abs_le]
      omega
    have hN : Subtype.val '' nbhd (boardGraph h) ⟨(p, q), hpq⟩ = nbhd moore (p, q) := by
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact mem_nbhd_board.mp hc
      · intro hy
        have hyb : InBoard h y := by
          obtain ⟨h1, h2⟩ := hint y hy
          show |y.1| ≤ h ∧ |y.2| ≤ h
          constructor <;> omega
        exact ⟨⟨y, hyb⟩, mem_nbhd_board.mpr hy, rfl⟩
    have hp : ∀ c ∈ nbhd (boardGraph h) ⟨(p, q), hpq⟩,
        payoff (boardGraph h) w b (s ∘ Subtype.val) c = payoff moore w b s c.1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := hint c.1 (mem_nbhd_board.mp hc)
      exact payoff_board_eq s c (fun y' hy' => inBoard_of_adj h1 h2 hy')
    rw [imitate_transport (s := s ∘ Subtype.val) (s' := s) Subtype.val hN (fun c _ => rfl) hp]
    exact imitate_of_TieTop_free
      (CWins_or_DWins_of_noTie moore (noTie_of_generic moore hb moore_degree hgen s (p, q))) _ _
  by_cases hnear : |p| ≤ t + 1 ∧ |q| ≤ t + 1
  · -- The boundary of `[-(t+1), t+1]²`. The two cases of the proof of Lemma S5.
    rcases hdich (p, q) hnear.1 hnear.2 hin with ⟨y, hy, hyD, hy1, hy2, hpay⟩ | ⟨hzC, hpay, hD⟩
    · have hyb : InBoard h y := by
        show |y.1| ≤ h ∧ |y.2| ≤ h
        constructor <;> omega
      have hyeq : payoff (boardGraph h) w b (s ∘ Subtype.val) ⟨y, hyb⟩ = payoff moore w b s y :=
        payoff_board_eq s ⟨y, hyb⟩
          (fun y' hy' => inBoard_of_adj (y := y) (by omega) (by omega) hy')
      have hL : DWins (nbhd moore (p, q)) s (payoff moore w b s) := by
        refine ⟨y, hy, hyD, ?_⟩
        intro y' _ hy'C
        have := payoff_C_le (w := w) (b := b) hy'C
        linarith
      have hBd : DWins (nbhd (boardGraph h) ⟨(p, q), hpq⟩) (s ∘ Subtype.val)
          (payoff (boardGraph h) w b (s ∘ Subtype.val)) := by
        refine ⟨⟨y, hyb⟩, mem_nbhd_board.mpr hy, hyD, ?_⟩
        intro c _ hcC
        have := payoff_board_C_le (w := w) (b := b) s c hcC
        rw [hyeq]
        linarith
      rw [imitate_of_DWins hL, imitate_of_DWins hBd]
    · have hzeq : payoff (boardGraph h) w b (s ∘ Subtype.val) ⟨(p, q), hpq⟩ =
          payoff moore w b s (p, q) := by
        apply payoff_board_eq s ⟨(p, q), hpq⟩
        intro y' hy'
        refine inBoard_of_adj (y := (p, q)) ?_ ?_ hy'
        · show |p| ≤ (h : ℤ) - 1
          omega
        · show |q| ≤ (h : ℤ) - 1
          omega
      have hL : CWins (nbhd moore (p, q)) s (payoff moore w b s) := by
        refine ⟨(p, q), mem_nbhd_self moore _, hzC, ?_⟩
        intro y hy hyD
        have := hD y hy hyD
        linarith
      have hBd : CWins (nbhd (boardGraph h) ⟨(p, q), hpq⟩) (s ∘ Subtype.val)
          (payoff (boardGraph h) w b (s ∘ Subtype.val)) := by
        refine ⟨⟨(p, q), hpq⟩, mem_nbhd_self (boardGraph h) _, hzC, ?_⟩
        intro c hc hcD
        have h1 := payoff_board_le (w := w) hb.le s c
        have h2 := hD c.1 (mem_nbhd_board.mp hc) hcD
        rw [hzeq]
        linarith
      rw [imitate_of_CWins hL, imitate_of_CWins hBd]
  · -- Far from the front. Only cooperators are in the closed neighborhood.
    have hallC : ∀ y ∈ nbhd moore (p, q), s y = C := by
      rintro ⟨y1, y2⟩ hy
      rw [mem_nbhd_moore_mk] at hy
      apply Strat.eq_C_of_ne_D
      intro hyD
      obtain ⟨h1, h2⟩ := hcone _ hyD
      apply hnear
      change |y1| ≤ t at h1
      change |y2| ≤ t at h2
      rw [abs_le] at h1 h2 ⊢
      rw [abs_le]
      constructor <;> constructor <;> omega
    have hL := step_of_all_C (G := moore) (w := w) (b := b) (tie := tieL) hallC
    have hBd := step_of_all_C (G := boardGraph h) (w := w) (b := b) (tie := tieB)
      (s := s ∘ Subtype.val) (x := ⟨(p, q), hpq⟩)
      (fun c hc => hallC c.1 (mem_nbhd_board.mp hc))
    exact hBd.trans hL.symm

/-! ### The board equals the lattice -/

/-- The state on the board in generation `t`, from one defector at the center. -/
noncomputable def boardState (h : ℕ) (w b : ℝ) (tie : TieRule (Board h)) (t : ℕ) :
    Board h → Strat :=
  (step (boardGraph h) w b tie)^[t] (fun a => single a.1)

/-- **The board equals the lattice.** Assume the strip condition, and let `(w, b)` be on no
comparison line. On the board `[-h, h]²` with fixed edges, for every `t ≤ h - 1` and any tie rules
on the board and on the lattice, the state on the board equals the state on the lattice restricted
to the board. -/
theorem board_eq_lattice (hgen : Generic w b 8) (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5)
    (tieB : TieRule (Board h)) (tieL : TieRule (ℤ × ℤ)) (t : ℕ) (ht : t + 1 ≤ h)
    (a : Board h) : boardState h w b tieB t a = latticeState w b tieL t a.1 := by
  have hb : 0 < b := by linarith
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have hS : boardState h w b tieB t = latticeState w b tieL t ∘ Subtype.val :=
      funext (fun a => ih (by omega) a)
    have e1 : boardState h w b tieB (t + 1) =
        step (boardGraph h) w b tieB (boardState h w b tieB t) := by
      unfold boardState
      rw [Function.iterate_succ_apply']
    rw [e1, latticeState_succ, hS]
    exact step_board hb h3 hgen tieB tieL (latticeState w b tieL t) t (by omega)
      (fun z hz => lightCone_abs w b tieL t z hz)
      (fun z hz1 hz2 hring => dich_lattice h5 h3 tieL t z hz1 hz2 hring) a

/-- The board equals the lattice at `w = 1` and `1.8 < b < 2`, the setting of the Letter. For
`n = 2h + 1`, the condition `t ≤ h - 1` is `t ≤ (n - 3)/2`. -/
theorem board_eq_lattice_w_one {b : ℝ} (hb1 : 9 / 5 < b) (hb2 : b < 2)
    (tieB : TieRule (Board h)) (tieL : TieRule (ℤ × ℤ)) (t : ℕ) (ht : t + 1 ≤ h)
    (a : Board h) : boardState h 1 b tieB t a = latticeState 1 b tieL t a.1 :=
  board_eq_lattice (regime_generic hb1 hb2) (star_of_regime hb1 hb2).1
    (star_of_regime hb1 hb2).2 tieB tieL t ht a

end Kaleidoscopes
