import Mathlib

/-!
# The expanding front and the edge map (Lemma S2)

* `S m j` holds if the binomial coefficient `C(m, j)` is odd. The set `S_m` of the Letter is
  `S m` as a predicate on ℤ.
* `E P` is the edge map `L(P)` of the SI, the set of points at distance at most 1 from an end of
  `P`.
* `frontSet t` is the expanding front `P_t` of the Letter,
  `P_t = ⋃_{j ∈ S_m} [2(2j - m) - r_t, 2(2j - m) + r_t]` with `m = ⌊(t-1)/2⌋`, `r_t = 1` for odd
  `t`, and `r_t = 2` for even `t`.

We prove Lemma S2, `L(P_{2m+1}) = P_{2m+2}` and `L(P_{2m+2}) = P_{2m+3}`, point by point in the
shifted coordinate `u = x + 2m`. In the shifted coordinate, the centers of the blocks are the
multiples of 4.
-/

namespace Kaleidoscopes

/-- `S_m = {j : C(m, j) odd}` as a predicate on ℤ. -/
def S (m : ℕ) (j : ℤ) : Prop := ∃ n : ℕ, (n : ℤ) = j ∧ Odd (m.choose n)

/-- The edge map `L` of the SI, written `E` in Lean. A point `x` is in `E(P)` if `|x - e| ≤ 1` for
some end `e` of `P`. An end of `P` is a point `e ∈ P` with `e - 1 ∉ P` or `e + 1 ∉ P`. -/
def E (P : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ e, P e ∧ (¬ P (e - 1) ∨ ¬ P (e + 1)) ∧ |x - e| ≤ 1

/-- The expanding front `P_t` of the Letter. -/
def frontSet (t : ℕ) : Set ℤ :=
  {x | ∃ j : ℕ, Odd (((t - 1) / 2).choose j) ∧
    |x - 2 * (2 * (j : ℤ) - (((t - 1) / 2 : ℕ) : ℤ))| ≤ (if t % 2 = 1 then 1 else 2)}

/-- Blocks of three points centered at the multiples `4j` with `j ∈ A`. -/
def oddRow (A : ℤ → Prop) (u : ℤ) : Prop := ∃ j, A j ∧ |u - 4 * j| ≤ 1

/-- Blocks of five points centered at the multiples `4j` with `j ∈ A`. -/
def evenRow (A : ℤ → Prop) (u : ℤ) : Prop := ∃ j, A j ∧ |u - 4 * j| ≤ 2

theorem E_congr {P P' : ℤ → Prop} (h : ∀ x, P x ↔ P' x) (x : ℤ) : E P x ↔ E P' x := by
  simp only [E, h]

theorem oddRow_congr {A A' : ℤ → Prop} (h : ∀ j, A j ↔ A' j) (u : ℤ) :
    oddRow A u ↔ oddRow A' u := by
  simp only [oddRow, h]

theorem E_shift (P : ℤ → Prop) (c x : ℤ) : E (fun y => P (y + c)) x ↔ E P (x + c) := by
  constructor
  · rintro ⟨e, he, hend, hx⟩
    refine ⟨e + c, he, ?_, ?_⟩
    · rcases hend with h | h
      · left
        intro h'
        apply h
        have : e - 1 + c = e + c - 1 := by ring
        rw [this]
        exact h'
      · right
        intro h'
        apply h
        have : e + 1 + c = e + c + 1 := by ring
        rw [this]
        exact h'
    · rw [abs_le] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
  · rintro ⟨e, he, hend, hx⟩
    refine ⟨e - c, by simpa using he, ?_, ?_⟩
    · rcases hend with h | h
      · left
        intro h'
        apply h
        have : e - c - 1 + c = e - 1 := by ring
        rw [this] at h'
        exact h'
      · right
        intro h'
        apply h
        have : e - c + 1 + c = e + 1 := by ring
        rw [this] at h'
        exact h'
    · rw [abs_le] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]

/-- From odd to even `t`. The ends of separated blocks of three points are the outer points of the
blocks. -/
theorem E_oddRow (A : ℤ → Prop) (u : ℤ) : E (oddRow A) u ↔ evenRow A u := by
  constructor
  · rintro ⟨e, ⟨j, hj, hej⟩, _, hue⟩
    refine ⟨j, hj, ?_⟩
    rw [abs_le] at hej hue ⊢
    omega
  · rintro ⟨j, hj, huj⟩
    rw [abs_le] at huj
    by_cases hu : u ≤ 4 * j
    · refine ⟨4 * j - 1, ⟨j, hj, by rw [abs_le]; omega⟩, Or.inl ?_, by rw [abs_le]; omega⟩
      rintro ⟨i, _, hi⟩
      rw [abs_le] at hi
      omega
    · refine ⟨4 * j + 1, ⟨j, hj, by rw [abs_le]; omega⟩, Or.inr ?_, by rw [abs_le]; omega⟩
      rintro ⟨i, _, hi⟩
      rw [abs_le] at hi
      omega

/-- From even to odd `t`. The image of overlapping blocks of five points under the edge map is a
set of blocks of three points, at the indices `j` with exactly one of `j - 1` and `j` in `A`. -/
theorem E_evenRow (A : ℤ → Prop) (u : ℤ) :
    E (evenRow A) u ↔ oddRow (fun j => (A (j - 1) ∧ ¬ A j) ∨ (¬ A (j - 1) ∧ A j)) (u + 2) := by
  constructor
  · rintro ⟨e, ⟨j, hj, hej⟩, hend, hue⟩
    rw [abs_le] at hej hue
    rcases hend with h | h
    · have he : e = 4 * j - 2 := by
        by_contra hne
        apply h
        exact ⟨j, hj, by rw [abs_le]; omega⟩
      have hA : ¬ A (j - 1) := by
        intro hA
        apply h
        exact ⟨j - 1, hA, by rw [abs_le]; omega⟩
      exact ⟨j, Or.inr ⟨hA, hj⟩, by rw [abs_le]; omega⟩
    · have he : e = 4 * j + 2 := by
        by_contra hne
        apply h
        exact ⟨j, hj, by rw [abs_le]; omega⟩
      have hA : ¬ A (j + 1) := by
        intro hA
        apply h
        exact ⟨j + 1, hA, by rw [abs_le]; omega⟩
      refine ⟨j + 1, Or.inl ⟨by simpa using hj, hA⟩, by rw [abs_le]; omega⟩
  · rintro ⟨j, hj, huj⟩
    rw [abs_le] at huj
    rcases hj with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
    · refine ⟨4 * j - 2, ⟨j - 1, hA1, by rw [abs_le]; omega⟩, Or.inr ?_, by rw [abs_le]; omega⟩
      rintro ⟨i, hi, hie⟩
      rw [abs_le] at hie
      have : i = j := by omega
      subst this
      exact hA2 hi
    · refine ⟨4 * j - 2, ⟨j, hA2, by rw [abs_le]; omega⟩, Or.inl ?_, by rw [abs_le]; omega⟩
      rintro ⟨i, hi, hie⟩
      rw [abs_le] at hie
      have : i = j - 1 := by omega
      subst this
      exact hA1 hi

/-- Pascal's rule modulo 2. The index `j` is in `S_{m+1}` exactly when one and only one of `j - 1`
and `j` is in `S_m`. -/
theorem S_succ (m : ℕ) (j : ℤ) :
    S (m + 1) j ↔ (S m (j - 1) ∧ ¬ S m j) ∨ (¬ S m (j - 1) ∧ S m j) := by
  have key : ∀ n : ℕ, Odd ((m + 1).choose (n + 1)) ↔
      (Odd (m.choose n) ∧ ¬ Odd (m.choose (n + 1))) ∨
        (¬ Odd (m.choose n) ∧ Odd (m.choose (n + 1))) := by
    intro n
    rw [Nat.choose_succ_succ', Nat.odd_add, ← Nat.not_odd_iff_even]
    tauto
  constructor
  · rintro ⟨n, rfl, hn⟩
    cases n with
    | zero =>
      right
      refine ⟨?_, ⟨0, rfl, by simp⟩⟩
      rintro ⟨k, hk, _⟩
      omega
    | succ k =>
      rcases (key k).mp hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨⟨k, by push_cast; ring, h1⟩, ?_⟩
        rintro ⟨k', hk', h'⟩
        have : k' = k + 1 := by exact_mod_cast hk'
        subst this
        exact h2 h'
      · right
        refine ⟨?_, ⟨k + 1, rfl, h2⟩⟩
        rintro ⟨k', hk', h'⟩
        have : k' = k := by push_cast at hk'; omega
        subst this
        exact h1 h'
  · rintro (⟨⟨n, hn, h1⟩, h2⟩ | ⟨h1, ⟨n, hn, h2⟩⟩)
    · refine ⟨n + 1, by push_cast; omega, ?_⟩
      apply (key n).mpr
      left
      exact ⟨h1, fun h => h2 ⟨n + 1, by push_cast; omega, h⟩⟩
    · cases n with
      | zero => exact ⟨0, hn, by simp⟩
      | succ k =>
        refine ⟨k + 1, hn, ?_⟩
        apply (key k).mpr
        right
        exact ⟨fun h => h1 ⟨k, by push_cast at hn ⊢; omega, h⟩, h2⟩

theorem S_zero_right (m : ℕ) : S m 0 := ⟨0, rfl, by simp⟩

theorem S_self (m : ℕ) : S m m := ⟨m, rfl, by simp⟩

theorem S_nonneg {m : ℕ} {j : ℤ} (h : S m j) : 0 ≤ j := by
  obtain ⟨n, rfl, _⟩ := h
  exact Int.natCast_nonneg n

theorem S_le {m : ℕ} {j : ℤ} (h : S m j) : j ≤ m := by
  obtain ⟨n, rfl, hn⟩ := h
  by_contra hlt
  have : m < n := by omega
  rw [Nat.choose_eq_zero_of_lt this] at hn
  exact absurd hn (by decide)

theorem S_zero_iff (j : ℤ) : S 0 j ↔ j = 0 := by
  constructor
  · rintro ⟨n, rfl, hn⟩
    cases n with
    | zero => rfl
    | succ k =>
      rw [Nat.choose_zero_succ] at hn
      exact absurd hn (by decide)
  · rintro rfl
    exact S_zero_right 0

/-! ### The expanding front in the shifted coordinate -/

theorem frontSet_odd (m : ℕ) (x : ℤ) : x ∈ frontSet (2 * m + 1) ↔ oddRow (S m) (x + 2 * m) := by
  have h1 : (2 * m + 1 - 1) / 2 = m := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  show (∃ j : ℕ, Odd (((2 * m + 1 - 1) / 2).choose j) ∧
    |x - 2 * (2 * (j : ℤ) - (((2 * m + 1 - 1) / 2 : ℕ) : ℤ))| ≤
      (if (2 * m + 1) % 2 = 1 then 1 else 2)) ↔ _
  rw [h1, h2, if_pos rfl]
  constructor
  · rintro ⟨j, hj, hx⟩
    refine ⟨j, ⟨j, rfl, hj⟩, ?_⟩
    have : x + 2 * (m : ℤ) - 4 * (j : ℤ) = x - 2 * (2 * (j : ℤ) - (m : ℤ)) := by ring
    rw [this]
    exact hx
  · rintro ⟨_, ⟨j, rfl, hj⟩, hx⟩
    refine ⟨j, hj, ?_⟩
    have : x + 2 * (m : ℤ) - 4 * (j : ℤ) = x - 2 * (2 * (j : ℤ) - (m : ℤ)) := by ring
    rw [← this]
    exact hx

theorem frontSet_even (m : ℕ) (x : ℤ) :
    x ∈ frontSet (2 * m + 2) ↔ evenRow (S m) (x + 2 * m) := by
  have h1 : (2 * m + 2 - 1) / 2 = m := by omega
  have h2 : (2 * m + 2) % 2 = 0 := by omega
  show (∃ j : ℕ, Odd (((2 * m + 2 - 1) / 2).choose j) ∧
    |x - 2 * (2 * (j : ℤ) - (((2 * m + 2 - 1) / 2 : ℕ) : ℤ))| ≤
      (if (2 * m + 2) % 2 = 1 then 1 else 2)) ↔ _
  rw [h1, h2, if_neg (by decide)]
  constructor
  · rintro ⟨j, hj, hx⟩
    refine ⟨j, ⟨j, rfl, hj⟩, ?_⟩
    have : x + 2 * (m : ℤ) - 4 * (j : ℤ) = x - 2 * (2 * (j : ℤ) - (m : ℤ)) := by ring
    rw [this]
    exact hx
  · rintro ⟨_, ⟨j, rfl, hj⟩, hx⟩
    refine ⟨j, hj, ?_⟩
    have : x + 2 * (m : ℤ) - 4 * (j : ℤ) = x - 2 * (2 * (j : ℤ) - (m : ℤ)) := by ring
    rw [← this]
    exact hx

/-- Lemma S2 for odd `t = 2m + 1`, `L(P_{2m+1}) = P_{2m+2}`. -/
theorem block_odd (m : ℕ) (x : ℤ) :
    E (fun y => y ∈ frontSet (2 * m + 1)) x ↔ x ∈ frontSet (2 * m + 2) := by
  rw [frontSet_even, E_congr (fun y => frontSet_odd m y)]
  rw [E_shift (oddRow (S m)) (2 * (m : ℤ)) x]
  exact E_oddRow _ _

/-- Lemma S2 for even `t = 2m + 2`, `L(P_{2m+2}) = P_{2m+3}`. -/
theorem block_even (m : ℕ) (x : ℤ) :
    E (fun y => y ∈ frontSet (2 * m + 2)) x ↔ x ∈ frontSet (2 * m + 3) := by
  have h3 : 2 * m + 3 = 2 * (m + 1) + 1 := by ring
  rw [h3, frontSet_odd, E_congr (fun y => frontSet_even m y)]
  rw [E_shift (evenRow (S m)) (2 * (m : ℤ)) x, E_evenRow]
  have : x + 2 * (m : ℤ) + 2 = x + 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this]
  exact oddRow_congr (fun j => (S_succ m j).symm) _

/-- **Lemma S2.** For every `t ≥ 1`, `L(P_t) = P_{t+1}`. -/
theorem block (t : ℕ) (ht : 1 ≤ t) (x : ℤ) :
    E (fun y => y ∈ frontSet t) x ↔ x ∈ frontSet (t + 1) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' t
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : t = 2 * m + 2 := by omega
    have h2 : t + 1 = 2 * m + 3 := by omega
    rw [h2]
    subst h1
    exact block_even m x
  · have h2 : t + 1 = 2 * k + 2 := by omega
    rw [h2]
    subst hk
    exact block_odd k x

theorem frontSet_one (x : ℤ) : x ∈ frontSet 1 ↔ -1 ≤ x ∧ x ≤ 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, frontSet_odd]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [S_zero_iff] at hj
    subst hj
    rw [abs_le] at hx
    push_cast at hx
    omega
  · intro hx
    refine ⟨0, S_zero_right 0, ?_⟩
    rw [abs_le]
    push_cast
    omega

/-- For every `t ≥ 1`, the points `t` and `-t` are in `P_t`, because `0` and `m` are in `S_m`. -/
theorem self_mem_frontSet (t : ℕ) (ht : 1 ≤ t) :
    (t : ℤ) ∈ frontSet t ∧ -(t : ℤ) ∈ frontSet t := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' t
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : t = 2 * m + 2 := by omega
    subst h1
    refine ⟨(frontSet_even m _).mpr ⟨m, S_self m, ?_⟩,
      (frontSet_even m _).mpr ⟨0, S_zero_right m, ?_⟩⟩
    · rw [abs_le]; push_cast; omega
    · rw [abs_le]; push_cast; omega
  · subst hk
    refine ⟨(frontSet_odd k _).mpr ⟨k, S_self k, ?_⟩,
      (frontSet_odd k _).mpr ⟨0, S_zero_right k, ?_⟩⟩
    · rw [abs_le]; push_cast; omega
    · rw [abs_le]; push_cast; omega

/-- `P_t ⊆ [-t, t]`. -/
theorem frontSet_subset (t : ℕ) (ht : 1 ≤ t) (x : ℤ) (hx : x ∈ frontSet t) :
    -(t : ℤ) ≤ x ∧ x ≤ t := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' t
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : t = 2 * m + 2 := by omega
    subst h1
    obtain ⟨j, hj, hxj⟩ := (frontSet_even m x).mp hx
    have h0 := S_nonneg hj
    have hm := S_le hj
    rw [abs_le] at hxj
    push_cast
    omega
  · subst hk
    obtain ⟨j, hj, hxj⟩ := (frontSet_odd k x).mp hx
    have h0 := S_nonneg hj
    have hm := S_le hj
    rw [abs_le] at hxj
    push_cast
    omega

end Kaleidoscopes
