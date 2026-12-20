import Kaleidoscopes.ChamberD
import Kaleidoscopes.ChamberGame

/-!
# The groups of types `A`, `B`, `D` on the lattice `ℤ^n` with `3^n - 1` neighbors

`mooreN n` is the graph on `Fin n → ℤ` with an edge between two distinct points at distance at most
one in each coordinate. Every individual has `3^n - 1` neighbors. Adjacency is invariant under every
element of the groups `WA ℤ n`, `WB ℤ n`, and `WD ℤ n` (`WA_adj`, `WB_adj`, `WD_adj`). The three
statements have the form of the hypothesis `hH` of `OrbitGraph.lean` and `ChamberGame.lean`.

In the last three theorems, `chamber_conjugacy` is applied to the three groups. On `ℤ^n` with
`3^n - 1` neighbors, the game on the states invariant under `WA ℤ n`, `WB ℤ n`, or `WD ℤ n` is the
chamber game on the closed chamber of the group (Proposition 2).
-/

namespace Kaleidoscopes

section Moore

variable {n : ℕ}

/-- The lattice `ℤ^n` with `3^n - 1` neighbors. Two distinct points are adjacent if the two points
differ by at most one in each coordinate. -/
def mooreN (n : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ 1
  symm := ⟨fun x y h => ⟨h.1.symm, fun i => by rw [abs_sub_comm]; exact h.2 i⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem mooreN_adj_iff {x y : Fin n → ℤ} :
    (mooreN n).Adj x y ↔ x ≠ y ∧ ∀ i, |x i - y i| ≤ 1 := Iff.rfl

/-- The set of permutations of `ℤ^n` with adjacency in `mooreN n` invariant is a subgroup. -/
def mooreAutSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ℤ)) where
  carrier := {g | ∀ x y, (mooreN n).Adj (g x) (g y) ↔ (mooreN n).Adj x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro g h hg hh x y
    have hg' : ∀ x y, (mooreN n).Adj (g x) (g y) ↔ (mooreN n).Adj x y := hg
    have hh' : ∀ x y, (mooreN n).Adj (h x) (h y) ↔ (mooreN n).Adj x y := hh
    show (mooreN n).Adj (g (h x)) (g (h y)) ↔ (mooreN n).Adj x y
    exact (hg' (h x) (h y)).trans (hh' x y)
  inv_mem' := by
    intro g hg x y
    have hg' : ∀ x y, (mooreN n).Adj (g x) (g y) ↔ (mooreN n).Adj x y := hg
    have h := hg' (g⁻¹ x) (g⁻¹ y)
    have hx : g (g⁻¹ x) = x := Equiv.apply_symm_apply g x
    have hy : g (g⁻¹ y) = y := Equiv.apply_symm_apply g y
    rw [hx, hy] at h
    exact h.symm

/-- Let `g` be a permutation of `ℤ^n` with `|g x k - g y k| = |x (σ k) - y (σ k)|` for a
rearrangement `σ`. Then adjacency in `mooreN n` is invariant under `g`. -/
theorem mem_mooreAutSubgroup_of_coord {g : Equiv.Perm (Fin n → ℤ)} (σ : Equiv.Perm (Fin n))
    (h : ∀ x y k, |g x k - g y k| = |x (σ k) - y (σ k)|) : g ∈ mooreAutSubgroup n := by
  show ∀ x y, (mooreN n).Adj (g x) (g y) ↔ (mooreN n).Adj x y
  intro x y
  show (g x ≠ g y ∧ ∀ k, |g x k - g y k| ≤ 1) ↔ (x ≠ y ∧ ∀ k, |x k - y k| ≤ 1)
  refine and_congr g.injective.ne_iff ⟨fun hk k => ?_, fun hk k => ?_⟩
  · have h1 := hk (σ.symm k)
    rw [h, Equiv.apply_symm_apply] at h1
    exact h1
  · rw [h]
    exact hk (σ k)

theorem swapCoord_mem_mooreAutSubgroup (i j : Fin n) :
    (swapCoord i j : Equiv.Perm (Fin n → ℤ)) ∈ mooreAutSubgroup n :=
  mem_mooreAutSubgroup_of_coord (Equiv.swap i j) (fun _ _ _ => rfl)

theorem negCoord_mem_mooreAutSubgroup (i : Fin n) :
    (negCoord i : Equiv.Perm (Fin n → ℤ)) ∈ mooreAutSubgroup n := by
  refine mem_mooreAutSubgroup_of_coord 1 (fun x y k => ?_)
  show |negCoord i x k - negCoord i y k| = |x k - y k|
  rw [negCoord_apply, negCoord_apply]
  by_cases hk : k = i
  · rw [ite_eq_left hk, ite_eq_left hk, neg_sub_neg, abs_sub_comm]
  · rw [ite_eq_right hk, ite_eq_right hk]

theorem negSwapCoord_mem_mooreAutSubgroup (i j : Fin n) :
    (negSwapCoord i j : Equiv.Perm (Fin n → ℤ)) ∈ mooreAutSubgroup n := by
  refine mem_mooreAutSubgroup_of_coord (Equiv.swap i j) (fun x y k => ?_)
  rw [negSwapCoord_apply, negSwapCoord_apply]
  by_cases hi : k = i
  · rw [ite_eq_left hi, ite_eq_left hi, hi, Equiv.swap_apply_left, neg_sub_neg, abs_sub_comm]
  · by_cases hj : k = j
    · rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right hi, ite_eq_left hj, hj,
        Equiv.swap_apply_right, neg_sub_neg, abs_sub_comm]
    · rw [ite_eq_right hi, ite_eq_right hj, ite_eq_right hi, ite_eq_right hj,
        Equiv.swap_apply_of_ne_of_ne hi hj]

theorem WB_le_mooreAutSubgroup : WB ℤ n ≤ mooreAutSubgroup n := by
  apply (Subgroup.closure_le (K := mooreAutSubgroup n)).mpr
  rintro g (⟨i, j, rfl⟩ | ⟨i, rfl⟩)
  · exact swapCoord_mem_mooreAutSubgroup i j
  · exact negCoord_mem_mooreAutSubgroup i

theorem WD_le_mooreAutSubgroup : WD ℤ n ≤ mooreAutSubgroup n := by
  apply (Subgroup.closure_le (K := mooreAutSubgroup n)).mpr
  rintro g (⟨i, j, rfl⟩ | ⟨i, j, _, rfl⟩)
  · exact swapCoord_mem_mooreAutSubgroup i j
  · exact negSwapCoord_mem_mooreAutSubgroup i j

/-- Every signed permutation of the coordinates is an automorphism of `mooreN n`. -/
theorem WB_adj (g : WB ℤ n) (x y : Fin n → ℤ) :
    (mooreN n).Adj (g • x) (g • y) ↔ (mooreN n).Adj x y :=
  WB_le_mooreAutSubgroup g.2 x y

/-- Every permutation of the coordinates is an automorphism of `mooreN n`. -/
theorem WA_adj (g : WA ℤ n) (x y : Fin n → ℤ) :
    (mooreN n).Adj (g • x) (g • y) ↔ (mooreN n).Adj x y :=
  WB_le_mooreAutSubgroup (WA_le_WB g.2) x y

/-- Every signed permutation of the coordinates with an even number of sign changes is an
automorphism of `mooreN n`. -/
theorem WD_adj (g : WD ℤ n) (x y : Fin n → ℤ) :
    (mooreN n).Adj (g • x) (g • y) ↔ (mooreN n).Adj x y :=
  WD_le_mooreAutSubgroup g.2 x y

/-! ### The graph `mooreN n` is locally finite -/

/-- The cube of side three centered at `x`. -/
def boxN (x : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (x i - 1) (x i + 1)

theorem mem_boxN {x y : Fin n → ℤ} : y ∈ boxN x ↔ ∀ i, |x i - y i| ≤ 1 := by
  unfold boxN
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor <;> intro h <;> omega

instance mooreN_fintype (x : Fin n → ℤ) : Fintype ((mooreN n).neighborSet x) :=
  Fintype.ofFinset ((boxN x).erase x) (by
    intro y
    rw [Finset.mem_erase, mem_boxN, SimpleGraph.mem_neighborSet, mooreN_adj_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨Ne.symm h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Ne.symm h, h'⟩)

instance : (mooreN n).LocallyFinite := fun x => mooreN_fintype x

/-! ### The chamber game on `ℤ^n` for the three groups -/

/-- Proposition 2 for the group of type `A` on `ℤ^n` with `3^n - 1` neighbors. -/
theorem chamber_conjugacy_A (w b : ℝ) (tie : TieRule (Fin n → ℤ)) (s : (Fin n → ℤ) → Strat)
    (hs : IsInvariant (WA ℤ n) s) (hno : ∀ x, NoTieAt (mooreN n) w b s x) :
    IsInvariant (WA ℤ n) (step (mooreN n) w b tie s) ∧
      (fun x : chamberA ℤ n => step (mooreN n) w b tie s x) =
        chamberStep (mooreN n) (slice_A (R := ℤ) (n := n)) w b tie
          (fun x : chamberA ℤ n => s x) :=
  chamber_conjugacy slice_A WA_adj w b tie s hs hno

/-- Proposition 2 for the group of type `B` on `ℤ^n` with `3^n - 1` neighbors. -/
theorem chamber_conjugacy_B (w b : ℝ) (tie : TieRule (Fin n → ℤ)) (s : (Fin n → ℤ) → Strat)
    (hs : IsInvariant (WB ℤ n) s) (hno : ∀ x, NoTieAt (mooreN n) w b s x) :
    IsInvariant (WB ℤ n) (step (mooreN n) w b tie s) ∧
      (fun x : chamberB ℤ n => step (mooreN n) w b tie s x) =
        chamberStep (mooreN n) (slice_B (R := ℤ) (n := n)) w b tie
          (fun x : chamberB ℤ n => s x) :=
  chamber_conjugacy slice_B WB_adj w b tie s hs hno

/-- Proposition 2 for the group of type `D` on `ℤ^n` with `3^n - 1` neighbors. -/
theorem chamber_conjugacy_D (w b : ℝ) (tie : TieRule (Fin n → ℤ)) (s : (Fin n → ℤ) → Strat)
    (hs : IsInvariant (WD ℤ n) s) (hno : ∀ x, NoTieAt (mooreN n) w b s x) :
    IsInvariant (WD ℤ n) (step (mooreN n) w b tie s) ∧
      (fun x : chamberD ℤ n => step (mooreN n) w b tie s x) =
        chamberStep (mooreN n) (slice_D (R := ℤ) (n := n)) w b tie
          (fun x : chamberD ℤ n => s x) :=
  chamber_conjugacy slice_D WD_adj w b tie s hs hno

end Moore

end Kaleidoscopes
