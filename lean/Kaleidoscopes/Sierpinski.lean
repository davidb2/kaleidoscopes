import Kaleidoscopes.Binomial

/-!
# The recursion of the rescaled points of Pascal's triangle modulo two

For the set `A_k = {(m / 2^k, j / 2^k) : 0 ≤ m < 2^k, C(m, j) odd}`, `A_0 = {(0, 0)}` and
`A_{k+1} = f₁(A_k) ∪ f₂(A_k) ∪ f₃(A_k)` for three similarities of ratio `1/2`. The set `A_k` equals
the set `Π_k` of the proof of Corollary S9 for `d = 2`, with the two coordinates exchanged. The
recursion is not stated in the paper. The limit of `A_k`, the Sierpinski triangle, and the
Hausdorff dimension of the limit are not formalized.
-/

namespace Kaleidoscopes

/-- The rescaled points of Pascal's triangle modulo two,
`A_k = {(m / 2^k, j / 2^k) : 0 ≤ m < 2^k, C(m, j) odd}`. -/
def Apts (k : ℕ) : Set (ℚ × ℚ) :=
  {q | ∃ m j : ℕ, m < 2 ^ k ∧ Odd (m.choose j) ∧ q = ((m : ℚ) / 2 ^ k, (j : ℚ) / 2 ^ k)}

/-- `f₁(u, v) = (u/2, v/2)`. -/
def sf1 (q : ℚ × ℚ) : ℚ × ℚ := (q.1 / 2, q.2 / 2)

/-- `f₂(u, v) = (u/2 + 1/2, v/2)`. -/
def sf2 (q : ℚ × ℚ) : ℚ × ℚ := (q.1 / 2 + 1 / 2, q.2 / 2)

/-- `f₃(u, v) = (u/2 + 1/2, v/2 + 1/2)`. -/
def sf3 (q : ℚ × ℚ) : ℚ × ℚ := (q.1 / 2 + 1 / 2, q.2 / 2 + 1 / 2)

theorem le_of_odd_choose {m j : ℕ} (h : Odd (m.choose j)) : j ≤ m := by
  by_contra hlt
  rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt), Nat.odd_iff] at h
  omega

theorem scale_half (k a : ℕ) : (a : ℚ) / 2 ^ k / 2 = (a : ℚ) / 2 ^ (k + 1) := by
  rw [pow_succ, div_div]

theorem scale_half_add (k a : ℕ) :
    (a : ℚ) / 2 ^ (k + 1) + 1 / 2 = ((2 ^ k + a : ℕ) : ℚ) / 2 ^ (k + 1) := by
  have hne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_div, pow_succ, ← div_div, ← div_div,
    div_self hne]
  ring

/-- `A_0 = {(0, 0)}`. -/
theorem Apts_zero : Apts 0 = {(0, 0)} := by
  ext q
  constructor
  · rintro ⟨m, j, hm, hodd, rfl⟩
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    have hj0 : j = 0 := by
      have := le_of_odd_choose hodd
      omega
    subst hj0
    simp
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨0, 0, by norm_num, by simp, by simp⟩

/-- **The recursion of the rescaled points of Pascal's triangle modulo two.**
`A_{k+1} = f₁(A_k) ∪ f₂(A_k) ∪ f₃(A_k)`. Not stated in the paper. -/
theorem Apts_succ (k : ℕ) :
    Apts (k + 1) = sf1 '' Apts k ∪ sf2 '' Apts k ∪ sf3 '' Apts k := by
  have hk : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  ext q
  constructor
  · rintro ⟨m', j', hm', hodd, rfl⟩
    by_cases hmk : m' < 2 ^ k
    · refine Set.mem_union_left _ (Set.mem_union_left _
        ⟨((m' : ℚ) / 2 ^ k, (j' : ℚ) / 2 ^ k), ⟨m', j', hmk, hodd, rfl⟩, ?_⟩)
      simp only [sf1, scale_half]
    · obtain ⟨m, rfl⟩ : ∃ m, m' = 2 ^ k + m := ⟨m' - 2 ^ k, by omega⟩
      have hm : m < 2 ^ k := by omega
      rcases (odd_choose_two_pow_add k m j' hm).mp hodd with h | ⟨hle, h⟩
      · refine Set.mem_union_left _ (Set.mem_union_right _
          ⟨((m : ℚ) / 2 ^ k, (j' : ℚ) / 2 ^ k), ⟨m, j', hm, h, rfl⟩, ?_⟩)
        simp only [sf2, scale_half, scale_half_add]
      · obtain ⟨j, rfl⟩ : ∃ j, j' = 2 ^ k + j := ⟨j' - 2 ^ k, by omega⟩
        rw [Nat.add_sub_cancel_left] at h
        refine Set.mem_union_right _
          ⟨((m : ℚ) / 2 ^ k, (j : ℚ) / 2 ^ k), ⟨m, j, hm, h, rfl⟩, ?_⟩
        simp only [sf3, scale_half, scale_half_add]
  · rintro ((⟨_, ⟨m, j, hm, hodd, rfl⟩, rfl⟩ | ⟨_, ⟨m, j, hm, hodd, rfl⟩, rfl⟩) |
      ⟨_, ⟨m, j, hm, hodd, rfl⟩, rfl⟩)
    · refine ⟨m, j, by omega, hodd, ?_⟩
      simp only [sf1, scale_half]
    · refine ⟨2 ^ k + m, j, by omega, (odd_choose_two_pow_add k m j hm).mpr (Or.inl hodd), ?_⟩
      simp only [sf2, scale_half, scale_half_add]
    · refine ⟨2 ^ k + m, 2 ^ k + j, by omega,
        (odd_choose_two_pow_add k m (2 ^ k + j) hm).mpr (Or.inr ⟨by omega, ?_⟩), ?_⟩
      · rw [Nat.add_sub_cancel_left]
        exact hodd
      · simp only [sf3, scale_half, scale_half_add]

end Kaleidoscopes
