import Kaleidoscopes.Equivariance

/-!
# The square lattice ℤ² with eight neighbors

`moore` is the simple graph on `ℤ × ℤ` with an edge between two distinct points at distance at
most one in each coordinate. The closed neighborhood of `z` is `z + {-1, 0, 1}²`. The dynamics on
ℤ² is the dynamics `step moore w b tie` of `Model.lean`.
-/

namespace Kaleidoscopes

open Strat

/-- The square lattice ℤ² with the eight neighbors of every point. -/
def moore : SimpleGraph (ℤ × ℤ) where
  Adj z z' := z ≠ z' ∧ |z.1 - z'.1| ≤ 1 ∧ |z.2 - z'.2| ≤ 1
  symm := ⟨fun z z' h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun z h => h.1 rfl⟩

theorem moore_adj_iff {z z' : ℤ × ℤ} :
    moore.Adj z z' ↔
      z ≠ z' ∧ z.1 - 1 ≤ z'.1 ∧ z'.1 ≤ z.1 + 1 ∧ z.2 - 1 ≤ z'.2 ∧ z'.2 ≤ z.2 + 1 := by
  show (z ≠ z' ∧ |z.1 - z'.1| ≤ 1 ∧ |z.2 - z'.2| ≤ 1) ↔ _
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨h, ⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h, a, b, c, d⟩
    exact ⟨h, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The `3 × 3` block centered at `z`. -/
def box (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (z.1 - 1) (z.1 + 1) ×ˢ Finset.Icc (z.2 - 1) (z.2 + 1)

theorem mem_box {z y : ℤ × ℤ} :
    y ∈ box z ↔ z.1 - 1 ≤ y.1 ∧ y.1 ≤ z.1 + 1 ∧ z.2 - 1 ≤ y.2 ∧ y.2 ≤ z.2 + 1 := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

instance moore_fintype (z : ℤ × ℤ) : Fintype (moore.neighborSet z) :=
  Fintype.ofFinset ((box z).erase z) (by
    intro y
    rw [Finset.mem_erase, mem_box, SimpleGraph.mem_neighborSet, moore_adj_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨Ne.symm h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Ne.symm h, h'⟩)

instance : moore.LocallyFinite := fun z => moore_fintype z

theorem moore_neighborFinset (z : ℤ × ℤ) : moore.neighborFinset z = (box z).erase z := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_box, moore_adj_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨Ne.symm h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨Ne.symm h, h'⟩

theorem mem_nbhd_moore {z y : ℤ × ℤ} :
    y ∈ nbhd moore z ↔ z.1 - 1 ≤ y.1 ∧ y.1 ≤ z.1 + 1 ∧ z.2 - 1 ≤ y.2 ∧ y.2 ≤ z.2 + 1 := by
  unfold nbhd
  rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, moore_adj_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · omega
    · exact h
  · intro h
    by_cases hyz : y = z
    · exact Or.inl hyz
    · exact Or.inr ⟨Ne.symm hyz, h⟩

theorem moore_degree (z : ℤ × ℤ) : moore.degree z ≤ 8 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, moore_neighborFinset]
  have hb : (box z).card = 9 := by
    rw [box, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : z.1 + 1 + 1 - (z.1 - 1) = 3 := by ring
    have h2 : z.2 + 1 + 1 - (z.2 - 1) = 3 := by ring
    rw [h1, h2]
    rfl
  have hz : z ∈ box z := by
    rw [mem_box]
    omega
  have h := Finset.card_erase_of_mem hz
  rw [hb] at h
  omega

/-! ### Counting cooperating neighbors -/

/-- `1` for a cooperator at `z` and `0` for a defector at `z`. -/
def cI (s : ℤ × ℤ → Strat) (z : ℤ × ℤ) : ℕ := if s z = C then 1 else 0

theorem cI_le (s : ℤ × ℤ → Strat) (z : ℤ × ℤ) : cI s z ≤ 1 := by
  unfold cI
  split <;> omega

theorem cI_of_C {s : ℤ × ℤ → Strat} {z : ℤ × ℤ} (h : s z = C) : cI s z = 1 := by
  simp [cI, h]

theorem cI_of_D {s : ℤ × ℤ → Strat} {z : ℤ × ℤ} (h : s z = D) : cI s z = 0 := by
  simp [cI, h]

theorem sum_Icc_three (x : ℤ) (g : ℤ → ℕ) :
    ∑ a ∈ Finset.Icc (x - 1) (x + 1), g a = g (x - 1) + g x + g (x + 1) := by
  have h : Finset.Icc (x - 1) (x + 1) = {x - 1, x, x + 1} := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
  ring

theorem box_mk (x y : ℤ) :
    box (x, y) = Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1) := rfl

/-- The number of cooperating neighbors of `(x, y)`, written out over the eight neighbors. -/
theorem numC_moore (s : ℤ × ℤ → Strat) (x y : ℤ) :
    numC moore s (x, y) =
      cI s (x - 1, y - 1) + cI s (x, y - 1) + cI s (x + 1, y - 1) +
      cI s (x - 1, y) + cI s (x + 1, y) +
      cI s (x - 1, y + 1) + cI s (x, y + 1) + cI s (x + 1, y + 1) := by
  have hmem : (x, y) ∈ box (x, y) := by
    rw [mem_box]
    omega
  have h1 : numC moore s (x, y) + cI s (x, y) = ∑ z ∈ box (x, y), cI s z := by
    unfold numC
    rw [moore_neighborFinset, Finset.card_filter,
      ← Finset.sum_erase_add (box (x, y)) (cI s) hmem]
    rfl
  rw [box_mk, Finset.sum_product] at h1
  simp only [sum_Icc_three] at h1
  omega

theorem numC_moore_le (s : ℤ × ℤ → Strat) (z : ℤ × ℤ) : numC moore s z ≤ 8 :=
  (numC_le_degree moore s z).trans (moore_degree z)

theorem payoff_C_le {w b : ℝ} {s : ℤ × ℤ → Strat} {z : ℤ × ℤ} (h : s z = C) :
    payoff moore w b s z ≤ w + 8 := by
  rw [payoff_of_C moore h]
  have : (numC moore s z : ℝ) ≤ 8 := by exact_mod_cast numC_moore_le s z
  linarith

/-! ### Symmetries of the lattice -/

/-- Reflection in the horizontal axis, `(x, y) ↦ (x, -y)`. -/
def reflY : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- Reflection in the diagonal, `(x, y) ↦ (y, x)`. -/
def swapXY : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.2, z.1)
  invFun z := (z.2, z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- Rotation by a quarter turn, `(x, y) ↦ (-y, x)`. -/
def rot : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

@[simp] theorem reflY_apply (x y : ℤ) : reflY (x, y) = (x, -y) := rfl
@[simp] theorem swapXY_apply (x y : ℤ) : swapXY (x, y) = (y, x) := rfl
@[simp] theorem rot_apply (x y : ℤ) : rot (x, y) = (-y, x) := rfl

theorem reflY_adj (z z' : ℤ × ℤ) : moore.Adj (reflY z) (reflY z') ↔ moore.Adj z z' := by
  rcases z with ⟨a, b⟩
  rcases z' with ⟨c, d⟩
  simp only [moore_adj_iff, reflY_apply, ne_eq, Prod.mk.injEq]
  constructor <;> intro h <;> omega

theorem swapXY_adj (z z' : ℤ × ℤ) : moore.Adj (swapXY z) (swapXY z') ↔ moore.Adj z z' := by
  rcases z with ⟨a, b⟩
  rcases z' with ⟨c, d⟩
  simp only [moore_adj_iff, swapXY_apply, ne_eq, Prod.mk.injEq]
  constructor <;> intro h <;> omega

theorem rot_adj (z z' : ℤ × ℤ) : moore.Adj (rot z) (rot z') ↔ moore.Adj z z' := by
  rcases z with ⟨a, b⟩
  rcases z' with ⟨c, d⟩
  simp only [moore_adj_iff, rot_apply, ne_eq, Prod.mk.injEq]
  constructor <;> intro h <;> omega

/-! ### One initial defector and the square of the defectors -/

/-- One defector at the origin among cooperators. -/
def single : ℤ × ℤ → Strat := fun z => if z = (0, 0) then D else C

theorem single_comp (e : ℤ × ℤ ≃ ℤ × ℤ) (h0 : e (0, 0) = (0, 0)) : single ∘ e = single := by
  funext z
  have hiff : e z = (0, 0) ↔ z = (0, 0) := by
    constructor
    · intro h
      apply e.injective
      rw [h, h0]
    · intro h
      rw [h, h0]
  simp only [Function.comp, single]
  by_cases hz : z = (0, 0)
  · rw [if_pos hz, if_pos (hiff.mpr hz)]
  · rw [if_neg hz, if_neg (fun h => hz (hiff.mp h))]

/-- Every individual outside `[-t, t]²` is a cooperator in generation `t`, for all parameters and
every tie rule. The statement is a sentence of the Letter before Theorem 1. -/
theorem lightCone (w b : ℝ) (tie : TieRule (ℤ × ℤ)) (t : ℕ) (z : ℤ × ℤ)
    (hz : (t : ℤ) < z.1 ∨ z.1 < -(t : ℤ) ∨ (t : ℤ) < z.2 ∨ z.2 < -(t : ℤ)) :
    ((step moore w b tie)^[t] single) z = C := by
  induction t generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply]
    unfold single
    rw [if_neg]
    rintro rfl
    simp at hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply step_of_all_C
    intro y hy
    rw [mem_nbhd_moore] at hy
    apply ih
    push_cast at hz
    omega

theorem lightCone_abs (w b : ℝ) (tie : TieRule (ℤ × ℤ)) (t : ℕ) (z : ℤ × ℤ)
    (hD : ((step moore w b tie)^[t] single) z = D) : |z.1| ≤ t ∧ |z.2| ≤ t := by
  by_contra hcon
  have : (t : ℤ) < z.1 ∨ z.1 < -(t : ℤ) ∨ (t : ℤ) < z.2 ∨ z.2 < -(t : ℤ) := by
    rw [abs_le, abs_le] at hcon
    omega
  rw [lightCone w b tie t z this] at hD
  exact absurd hD (by decide)

end Kaleidoscopes
