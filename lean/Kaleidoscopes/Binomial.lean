import Kaleidoscopes.Pascal

/-!
# Parity of binomial coefficients

Lucas' theorem modulo 2 in one step, from `Choose.choose_modEq_choose_mod_mul_choose_div_nat` of
Mathlib, and two consequences.

* Every `m.choose j` with `j ≤ m` is odd if and only if `m + 1` is a power of two. The statement is
  a step of the proof of Corollary S8.
* For `m' < 2^k`, Pascal's triangle modulo two has the self-similarity
  `S_{2^k + m'} = S_{m'} ∪ (S_{m'} + 2^k)`. The self-similarity is a sentence of the Letter.
-/

namespace Kaleidoscopes

theorem odd_choose_small (a c : ℕ) (ha : a < 2) (hc : c < 2) : Odd (a.choose c) ↔ c ≤ a := by
  interval_cases a <;> interval_cases c <;> decide

/-- Lucas' theorem modulo 2, one binary digit at a time. -/
theorem odd_choose_iff (n k : ℕ) :
    Odd (n.choose k) ↔ k % 2 ≤ n % 2 ∧ Odd ((n / 2).choose (k / 2)) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2)
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, h, ← Nat.odd_iff, Nat.odd_mul,
    odd_choose_small _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]

/-- All entries of row `m` of Pascal's triangle are odd if and only if `m + 1` is a power of
two. A step of the proof of Corollary S8. -/
theorem all_odd_iff (m : ℕ) : (∀ j, j ≤ m → Odd (m.choose j)) ↔ ∃ k : ℕ, m + 1 = 2 ^ k := by
  constructor
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hall
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact ⟨0, by rw [h0]; norm_num⟩
      have hodd : Odd m := by
        have := hall 1 hpos
        rwa [Nat.choose_one_right] at this
      obtain ⟨r, hr⟩ := hodd
      have hlt : r < m := by omega
      have hall' : ∀ j, j ≤ r → Odd (r.choose j) := by
        intro j hj
        have h := (odd_choose_iff m (2 * j)).mp (hall (2 * j) (by omega))
        have e1 : m / 2 = r := by omega
        have e2 : 2 * j / 2 = j := by omega
        rw [e1, e2] at h
        exact h.2
      obtain ⟨k, hk⟩ := ih r hlt hall'
      exact ⟨k + 1, by rw [pow_succ]; omega⟩
  · rintro ⟨k, hk⟩
    induction k generalizing m with
    | zero =>
      intro j hj
      have hm : m = 0 := by
        rw [pow_zero] at hk
        omega
      subst hm
      have hj0 : j = 0 := by omega
      subst hj0
      decide
    | succ k ih =>
      intro j hj
      have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hpos : 0 < 2 ^ k := by positivity
      have e1 : m % 2 = 1 := by omega
      have e2 : m / 2 + 1 = 2 ^ k := by omega
      rw [odd_choose_iff, e1]
      exact ⟨by omega, ih (m / 2) e2 (j / 2) (by omega)⟩

/-- The self-similarity of Pascal's triangle modulo 2 at the scale `2^k`, for natural indices. -/
theorem odd_choose_two_pow_add (k : ℕ) : ∀ m j : ℕ, m < 2 ^ k →
    (Odd ((2 ^ k + m).choose j) ↔
      Odd (m.choose j) ∨ (2 ^ k ≤ j ∧ Odd (m.choose (j - 2 ^ k)))) := by
  induction k with
  | zero =>
    intro m j hm
    have hm0 : m = 0 := by
      rw [pow_zero] at hm
      omega
    subst hm0
    simp only [pow_zero, add_zero]
    rcases j with _ | _ | j
    · simp
    · simp [Nat.odd_iff]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1)]
      simp [Nat.odd_iff]
  | succ k ih =>
    intro m j hm
    have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h1 : (2 ^ (k + 1) + m) % 2 = m % 2 := by omega
    have h2 : (2 ^ (k + 1) + m) / 2 = 2 ^ k + m / 2 := by omega
    have hm2 : m / 2 < 2 ^ k := by omega
    rw [odd_choose_iff, h1, h2, ih (m / 2) (j / 2) hm2, odd_choose_iff m j]
    by_cases hj : 2 ^ (k + 1) ≤ j
    · have hj2 : 2 ^ k ≤ j / 2 := by omega
      have e1 : (j - 2 ^ (k + 1)) % 2 = j % 2 := by omega
      have e2 : (j - 2 ^ (k + 1)) / 2 = j / 2 - 2 ^ k := by omega
      rw [odd_choose_iff m (j - 2 ^ (k + 1)), e1, e2]
      simp only [hj, hj2, true_and]
      tauto
    · have hj2 : ¬ 2 ^ k ≤ j / 2 := by omega
      simp only [hj, hj2, false_and, or_false]

/-- **Self-similarity of Pascal's triangle modulo two.** For `m' < 2^k`,
`S_{2^k + m'} = S_{m'} ∪ (S_{m'} + 2^k)`. The statement is a sentence of the Letter. -/
theorem S_two_pow_add (k m : ℕ) (hm : m < 2 ^ k) (j : ℤ) :
    S (2 ^ k + m) j ↔ S m j ∨ S m (j - 2 ^ k) := by
  constructor
  · rintro ⟨n, rfl, hn⟩
    rcases (odd_choose_two_pow_add k m n hm).mp hn with h | ⟨hle, h⟩
    · exact Or.inl ⟨n, rfl, h⟩
    · refine Or.inr ⟨n - 2 ^ k, ?_, h⟩
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  · rintro (⟨n, rfl, h⟩ | ⟨n, hn, h⟩)
    · exact ⟨n, rfl, (odd_choose_two_pow_add k m n hm).mpr (Or.inl h)⟩
    · refine ⟨n + 2 ^ k, ?_, (odd_choose_two_pow_add k m (n + 2 ^ k) hm).mpr
        (Or.inr ⟨Nat.le_add_left _ _, by rw [Nat.add_sub_cancel]; exact h⟩)⟩
      push_cast
      linarith

/-- The symmetry `j ↦ m - j` of row `m`. -/
theorem S_symm {m : ℕ} {j : ℤ} (h : S m j) : S m (m - j) := by
  obtain ⟨n, rfl, hn⟩ := h
  have hle : (n : ℤ) ≤ m := S_le ⟨n, rfl, hn⟩
  have hle' : n ≤ m := by exact_mod_cast hle
  refine ⟨m - n, by rw [Nat.cast_sub hle'], ?_⟩
  rw [Nat.choose_symm hle']
  exact hn

end Kaleidoscopes
