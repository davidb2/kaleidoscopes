import Kaleidoscopes.Corollaries

/-!
# The number of odd entries of a row of Pascal's triangle, `|S_m| = 2^{σ(m)}`

`σ(m)` is the number of ones in the binary expansion of `m`. By Lucas' theorem modulo 2 in one step
(`odd_choose_iff`), the map `j ↦ (j mod 2, ⌊j/2⌋)` is a bijection from `S_m` onto
`{0, …, m mod 2} × S_{⌊m/2⌋}`. Hence `|S_m| = (1 + m mod 2) |S_{⌊m/2⌋}| = 2^{σ(m)}`. With the
formula, the counts of `Corollaries.lean` have closed forms. The formula and the closed forms are
not stated in the paper.
-/

namespace Kaleidoscopes

/-- `σ(m)`, the number of ones in the binary expansion of `m`. -/
def sigma2 (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem sigma2_rec (m : ℕ) : sigma2 m = m % 2 + sigma2 (m / 2) := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    simp [sigma2]
  · unfold sigma2
    rw [Nat.digits_def' (by norm_num : 1 < 2) hm, List.sum_cons]

theorem one_le_sigma2 : ∀ m : ℕ, 1 ≤ m → 1 ≤ sigma2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [sigma2_rec]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have := ih (m / 2) (by omega) (by omega)
      omega
    · omega

/-- The indices of the odd entries of row `m` of Pascal's triangle, as natural numbers. -/
def oddFin (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter (fun j => Odd (m.choose j))

theorem mem_oddFin {m j : ℕ} : j ∈ oddFin m ↔ Odd (m.choose j) := by
  unfold oddFin
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (by omega : m < j)] at h
    exact absurd h (by decide)

theorem card_oddFin_rec (m : ℕ) :
    (oddFin m).card = (m % 2 + 1) * (oddFin (m / 2)).card := by
  have h : (oddFin m).card = (Finset.range (m % 2 + 1) ×ˢ oddFin (m / 2)).card := by
    refine Finset.card_bij' (fun j _ => (j % 2, j / 2)) (fun p _ => 2 * p.2 + p.1)
      ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_oddFin, odd_choose_iff] at hj
      show (j % 2, j / 2) ∈ Finset.range (m % 2 + 1) ×ˢ oddFin (m / 2)
      rw [Finset.mem_product, Finset.mem_range, mem_oddFin]
      exact ⟨by show j % 2 < m % 2 + 1; omega, hj.2⟩
    · rintro ⟨a, c⟩ hp
      rw [Finset.mem_product, Finset.mem_range, mem_oddFin] at hp
      have ha : a < m % 2 + 1 := hp.1
      have hc : Odd ((m / 2).choose c) := hp.2
      show 2 * c + a ∈ oddFin m
      rw [mem_oddFin, odd_choose_iff]
      have e1 : (2 * c + a) % 2 = a := by omega
      have e2 : (2 * c + a) / 2 = c := by omega
      rw [e1, e2]
      exact ⟨by omega, hc⟩
    · intro j _
      show 2 * (j / 2) + j % 2 = j
      omega
    · rintro ⟨a, c⟩ hp
      rw [Finset.mem_product, Finset.mem_range] at hp
      have ha : a < m % 2 + 1 := hp.1
      exact Prod.ext (by show (2 * c + a) % 2 = a; omega) (by show (2 * c + a) / 2 = c; omega)
  rw [h, Finset.card_product, Finset.card_range]

/-- Row `m` of Pascal's triangle has `2^{σ(m)}` odd entries (natural indices). -/
theorem card_oddFin (m : ℕ) : (oddFin m).card = 2 ^ sigma2 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      have h1 : oddFin 0 = {0} := by
        ext j
        rw [mem_oddFin, Finset.mem_singleton]
        constructor
        · intro h
          by_contra hj
          rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)] at h
          exact absurd h (by decide)
        · rintro rfl
          decide
      rw [h1, Finset.card_singleton]
      simp [sigma2]
    · rw [card_oddFin_rec, ih (m / 2) (by omega), sigma2_rec m, pow_add]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> ring

/-- `|S_m| = 2^{σ(m)}`. -/
theorem card_Sz_eq (m : ℕ) : (Sz m).card = 2 ^ sigma2 m := by
  rw [← card_oddFin]
  symm
  refine Finset.card_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_
  · intro j hj
    rw [mem_Sz]
    exact ⟨j, rfl, mem_oddFin.mp hj⟩
  · intro a _ c _ h
    exact Nat.cast_injective h
  · intro z hz
    obtain ⟨n, rfl, hn⟩ := mem_Sz.mp hz
    exact ⟨n, mem_oddFin.mpr hn, rfl⟩

/-- `∑_{m < 2^k} 2^{σ(m)} = 3^k`. -/
theorem sum_pow_sigma2 (k : ℕ) : ∑ m ∈ Finset.range (2 ^ k), 2 ^ sigma2 m = 3 ^ k := by
  rw [← sum_card_Sz k]
  exact Finset.sum_congr rfl (fun m _ => (card_Sz_eq m).symm)

/-- Count of the expanding front at odd `t`, `|P_{2m+1}| = 3 · 2^{σ(m)}`. Not stated in the
paper. -/
theorem card_frontSet_odd_pow (m : ℕ) :
    (frontSet (2 * m + 1)).ncard = 3 * 2 ^ sigma2 m := by
  rw [card_frontSet_odd, card_Sz_eq]

/-- Count of the expanding front at even `t`, `|P_{2m+2}| = 4 · 2^{σ(m)} + 2^{σ(m+1) - 1}`. Not
stated in the paper. -/
theorem card_frontSet_even_pow (m : ℕ) :
    (frontSet (2 * m + 2)).ncard = 4 * 2 ^ sigma2 m + 2 ^ (sigma2 (m + 1) - 1) := by
  have h2 := two_mul_card_frontSet_even m
  rw [card_Sz_eq, card_Sz_eq] at h2
  have hs : 1 ≤ sigma2 (m + 1) := one_le_sigma2 (m + 1) (by omega)
  have hp : 2 ^ sigma2 (m + 1) = 2 * 2 ^ (sigma2 (m + 1) - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

end Kaleidoscopes
