import Kaleidoscopes.Front
import Kaleidoscopes.Binomial

/-!
# The boundary of the square (Corollary S8 for d = 2) and counts of the expanding fronts

* `ring_full_iff` is Corollary S8 for `d = 2`. Every individual on the boundary of `[-t, t]²` is a
  defector in generation `t` if and only if `t` is a power of two.
* `second_ring_full`, not stated in the paper. In the generations `t = 2^k`, every individual on
  the boundary of `[-(t-1), t-1]²` is a defector as well.
* Counts of the expanding fronts, not stated in the paper. `|P_{2m+1}| = 3 |S_m|`,
  `2 |P_{2m+2}| = 8 |S_m| + |S_{m+1}|`, and `∑_{t=1}^{2^n} |P_t| = (5 · 3^n + 1) / 2`.

Here `S_m = {j : C(m, j) odd}`. The proof of the sum formula has the step
`∑_{m < 2^k} |S_m| = 3^k`, a consequence of the self-similarity `S_two_pow_add`.
-/

namespace Kaleidoscopes

open Strat

open Classical

/-! ### The finite sets `S_m` and the ends of the maximal segments -/

open Classical in
/-- `S_m` as a finite set of integers. -/
noncomputable def Sz (m : ℕ) : Finset ℤ := (Finset.Icc 0 (m : ℤ)).filter (S m)

open Classical in
/-- The right ends of the maximal segments of consecutive integers in `S_m`. -/
noncomputable def endsz (m : ℕ) : Finset ℤ := (Sz m).filter (fun j => ¬ S m (j + 1))

open Classical in
/-- The left ends of the maximal segments of consecutive integers in `S_m`. -/
noncomputable def startsz (m : ℕ) : Finset ℤ := (Sz m).filter (fun j => ¬ S m (j - 1))

theorem mem_Sz {m : ℕ} {j : ℤ} : j ∈ Sz m ↔ S m j := by
  unfold Sz
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨S_nonneg h, S_le h⟩, h⟩

theorem mem_endsz {m : ℕ} {j : ℤ} : j ∈ endsz m ↔ S m j ∧ ¬ S m (j + 1) := by
  unfold endsz
  rw [Finset.mem_filter, mem_Sz]

theorem mem_startsz {m : ℕ} {j : ℤ} : j ∈ startsz m ↔ S m j ∧ ¬ S m (j - 1) := by
  unfold startsz
  rw [Finset.mem_filter, mem_Sz]

theorem card_Sz_zero : (Sz 0).card = 1 := by
  have : Sz 0 = {0} := by
    ext j
    rw [mem_Sz, S_zero_iff, Finset.mem_singleton]
  rw [this, Finset.card_singleton]

/-- Pascal's rule on the maximal segments, in cardinalities. The set `S_{m+1}` is the union of the
left ends of the maximal segments of `S_m` and of the points `q + 1` for the right ends `q`. -/
theorem card_Sz_succ (m : ℕ) : (Sz (m + 1)).card = (endsz m).card + (startsz m).card := by
  have hsplit : Sz (m + 1) = (endsz m).image (· + 1) ∪ startsz m := by
    ext j
    rw [Finset.mem_union, Finset.mem_image, mem_Sz, mem_startsz, S_succ]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        refine ⟨j - 1, mem_endsz.mpr ⟨h1, ?_⟩, by ring⟩
        rw [sub_add_cancel]
        exact h2
      · right
        exact ⟨h2, h1⟩
    · rintro (⟨i, hi, hij⟩ | ⟨h1, h2⟩)
      · rw [mem_endsz] at hi
        left
        have : i = j - 1 := by omega
        subst this
        rw [sub_add_cancel] at hi
        exact hi
      · right
        exact ⟨h2, h1⟩
  have hdisj : Disjoint ((endsz m).image (· + 1)) (startsz m) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, hij⟩ := hj
    rw [mem_endsz] at hi
    rw [mem_startsz] at hj'
    have : i + 1 = j := hij
    rw [← this] at hj'
    exact hi.2 hj'.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective (1 : ℤ))]

/-- Under the reflection `j ↦ m - j`, the left ends and the right ends are exchanged. Hence the
number of left ends equals the number of right ends. -/
theorem card_startsz (m : ℕ) : (startsz m).card = (endsz m).card := by
  have h : startsz m = (endsz m).image (fun j => (m : ℤ) - j) := by
    ext j
    rw [mem_startsz, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨m - j, mem_endsz.mpr ⟨S_symm h1, ?_⟩, by ring⟩
      intro h3
      apply h2
      have := S_symm h3
      rwa [show (m : ℤ) - (m - j + 1) = j - 1 by ring] at this
    · rintro ⟨i, hi, rfl⟩
      rw [mem_endsz] at hi
      refine ⟨S_symm hi.1, ?_⟩
      intro h3
      apply hi.2
      have := S_symm h3
      rwa [show (m : ℤ) - ((m : ℤ) - i - 1) = i + 1 by ring] at this
  rw [h, Finset.card_image_of_injective _ (sub_right_injective)]

/-- `|S_{m+1}| = 2 ρ_m` with `ρ_m` the number of maximal segments of `S_m`. -/
theorem two_mul_card_endsz (m : ℕ) : 2 * (endsz m).card = (Sz (m + 1)).card := by
  rw [card_Sz_succ, card_startsz]
  ring

/-- Self-similarity in cardinalities, `|S_{2^k + m}| = 2 |S_m|` for `m < 2^k`. -/
theorem card_Sz_two_pow_add (k m : ℕ) (hm : m < 2 ^ k) :
    (Sz (2 ^ k + m)).card = 2 * (Sz m).card := by
  have hm' : (m : ℤ) < 2 ^ k := by exact_mod_cast hm
  have hsplit : Sz (2 ^ k + m) = Sz m ∪ (Sz m).image (· + 2 ^ k) := by
    ext j
    rw [Finset.mem_union, Finset.mem_image, mem_Sz, mem_Sz, S_two_pow_add k m hm]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨j - 2 ^ k, mem_Sz.mpr h, by ring⟩
    · rintro (h | ⟨i, hi, hij⟩)
      · exact Or.inl h
      · right
        rw [← hij, add_sub_cancel_right]
        exact mem_Sz.mp hi
  have hdisj : Disjoint (Sz m) ((Sz m).image (· + 2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_image] at hj'
    obtain ⟨i, hi, hij⟩ := hj'
    have h1 := S_le (mem_Sz.mp hj)
    have h2 := S_nonneg (mem_Sz.mp hi)
    have h3 : i + 2 ^ k = j := hij
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective _)]
  ring

theorem card_Sz_two_pow (k : ℕ) : (Sz (2 ^ k)).card = 2 := by
  have := card_Sz_two_pow_add k 0 (by positivity)
  rw [add_zero, card_Sz_zero] at this
  omega

/-- `∑_{m < 2^k} |S_m| = 3^k`. -/
theorem sum_card_Sz (k : ℕ) : ∑ m ∈ Finset.range (2 ^ k), (Sz m).card = 3 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Finset.sum_range_one, card_Sz_zero]
  | succ k ih =>
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add, ih,
      Finset.sum_congr rfl (fun x hx => card_Sz_two_pow_add k x (Finset.mem_range.mp hx)),
      ← Finset.mul_sum, ih]
    ring

/-! ### Cardinalities of the expanding fronts -/

theorem frontSet_odd_eq (m : ℕ) :
    frontSet (2 * m + 1) =
      ↑((Sz m ×ˢ Finset.Icc (-1 : ℤ) 1).image (fun p => 4 * p.1 - 2 * (m : ℤ) + p.2)) := by
  ext x
  rw [Finset.mem_coe, Finset.mem_image, frontSet_odd]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [abs_le] at hx
    refine ⟨(j, x + 2 * m - 4 * j), Finset.mem_product.mpr ⟨mem_Sz.mpr hj, ?_⟩, ?_⟩
    · rw [Finset.mem_Icc]
      show -1 ≤ x + 2 * (m : ℤ) - 4 * j ∧ x + 2 * (m : ℤ) - 4 * j ≤ 1
      omega
    · show 4 * j - 2 * (m : ℤ) + (x + 2 * m - 4 * j) = x
      ring
  · rintro ⟨⟨j, d⟩, hp, hx⟩
    rw [Finset.mem_product] at hp
    have hj : S m j := mem_Sz.mp hp.1
    obtain ⟨h1, h2⟩ : -1 ≤ d ∧ d ≤ 1 := Finset.mem_Icc.mp hp.2
    have hx' : 4 * j - 2 * (m : ℤ) + d = x := hx
    refine ⟨j, hj, ?_⟩
    rw [abs_le]
    constructor <;> omega

/-- Count of the expanding front at odd `t`, `|P_{2m+1}| = 3 |S_m|`. Not stated in the paper. -/
theorem card_frontSet_odd (m : ℕ) : (frontSet (2 * m + 1)).ncard = 3 * (Sz m).card := by
  have hI : (Finset.Icc (-1 : ℤ) 1).card = 3 := by
    rw [Int.card_Icc]
    rfl
  rw [frontSet_odd_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_product, hI,
    mul_comm]
  rintro ⟨j, d⟩ hp ⟨j', d'⟩ hp' heq
  rw [Finset.mem_coe, Finset.mem_product] at hp hp'
  have hd : -1 ≤ d ∧ d ≤ 1 := Finset.mem_Icc.mp hp.2
  have hd' : -1 ≤ d' ∧ d' ≤ 1 := Finset.mem_Icc.mp hp'.2
  have heq' : 4 * j - 2 * (m : ℤ) + d = 4 * j' - 2 * (m : ℤ) + d' := heq
  have e1 : j = j' := by omega
  have e2 : d = d' := by omega
  rw [e1, e2]

theorem frontSet_even_eq (m : ℕ) :
    frontSet (2 * m + 2) =
      ↑((Sz m ×ˢ Finset.Icc (-2 : ℤ) 1).image (fun p => 4 * p.1 - 2 * (m : ℤ) + p.2) ∪
        (endsz m).image (fun j => 4 * j - 2 * (m : ℤ) + 2)) := by
  ext x
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image, frontSet_even]
  constructor
  · rintro ⟨j, hj, hx⟩
    rw [abs_le] at hx
    by_cases hd : x + 2 * (m : ℤ) - 4 * j ≤ 1
    · left
      refine ⟨(j, x + 2 * m - 4 * j), Finset.mem_product.mpr ⟨mem_Sz.mpr hj, ?_⟩, ?_⟩
      · rw [Finset.mem_Icc]
        show -2 ≤ x + 2 * (m : ℤ) - 4 * j ∧ x + 2 * (m : ℤ) - 4 * j ≤ 1
        omega
      · show 4 * j - 2 * (m : ℤ) + (x + 2 * m - 4 * j) = x
        ring
    · by_cases hnext : S m (j + 1)
      · left
        refine ⟨(j + 1, -2), Finset.mem_product.mpr ⟨mem_Sz.mpr hnext, ?_⟩, ?_⟩
        · rw [Finset.mem_Icc]
          norm_num
        · show 4 * (j + 1) - 2 * (m : ℤ) + -2 = x
          omega
      · right
        refine ⟨j, mem_endsz.mpr ⟨hj, hnext⟩, ?_⟩
        show 4 * j - 2 * (m : ℤ) + 2 = x
        omega
  · rintro (⟨⟨j, d⟩, hp, hx⟩ | ⟨j, hj, hx⟩)
    · rw [Finset.mem_product] at hp
      have hj : S m j := mem_Sz.mp hp.1
      obtain ⟨h1, h2⟩ : -2 ≤ d ∧ d ≤ 1 := Finset.mem_Icc.mp hp.2
      have hx' : 4 * j - 2 * (m : ℤ) + d = x := hx
      refine ⟨j, hj, ?_⟩
      rw [abs_le]
      constructor <;> omega
    · rw [mem_endsz] at hj
      have hx' : 4 * j - 2 * (m : ℤ) + 2 = x := hx
      refine ⟨j, hj.1, ?_⟩
      rw [abs_le]
      constructor <;> omega

/-- Count of the expanding front at even `t`, `|P_{2m+2}| = 4 |S_m| + ρ_m` with `ρ_m` the number of
maximal segments of `S_m`. Not stated in the paper. -/
theorem card_frontSet_even (m : ℕ) :
    (frontSet (2 * m + 2)).ncard = 4 * (Sz m).card + (endsz m).card := by
  have hdisj : Disjoint ((Sz m ×ˢ Finset.Icc (-2 : ℤ) 1).image
      (fun p => 4 * p.1 - 2 * (m : ℤ) + p.2))
      ((endsz m).image (fun j => 4 * j - 2 * (m : ℤ) + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨⟨j, d⟩, hp, hjx⟩ := hx
    obtain ⟨j', hj', hj'x⟩ := hx'
    rw [Finset.mem_product] at hp
    have hj : S m j := mem_Sz.mp hp.1
    obtain ⟨h1, h2⟩ : -2 ≤ d ∧ d ≤ 1 := Finset.mem_Icc.mp hp.2
    have e1 : 4 * j - 2 * (m : ℤ) + d = x := hjx
    have e2 : 4 * j' - 2 * (m : ℤ) + 2 = x := hj'x
    rw [mem_endsz] at hj'
    have : j = j' + 1 := by omega
    rw [this] at hj
    exact hj'.2 hj
  have hinj1 : Set.InjOn (fun p : ℤ × ℤ => 4 * p.1 - 2 * (m : ℤ) + p.2)
      ↑(Sz m ×ˢ Finset.Icc (-2 : ℤ) 1) := by
    rintro ⟨j, d⟩ hp ⟨j', d'⟩ hp' heq
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    have hd : -2 ≤ d ∧ d ≤ 1 := Finset.mem_Icc.mp hp.2
    have hd' : -2 ≤ d' ∧ d' ≤ 1 := Finset.mem_Icc.mp hp'.2
    have heq' : 4 * j - 2 * (m : ℤ) + d = 4 * j' - 2 * (m : ℤ) + d' := heq
    have e1 : j = j' := by omega
    have e2 : d = d' := by omega
    rw [e1, e2]
  have hinj2 : Function.Injective (fun j : ℤ => 4 * j - 2 * (m : ℤ) + 2) := by
    intro j j' h
    have h' : 4 * j - 2 * (m : ℤ) + 2 = 4 * j' - 2 * (m : ℤ) + 2 := h
    omega
  have hI : (Finset.Icc (-2 : ℤ) 1).card = 4 := by
    rw [Int.card_Icc]
    rfl
  rw [frontSet_even_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_product, hI]
  ring

/-- Count of the expanding front at even `t`, `2 |P_{2m+2}| = 8 |S_m| + |S_{m+1}|`. Not stated in
the paper. -/
theorem two_mul_card_frontSet_even (m : ℕ) :
    2 * (frontSet (2 * m + 2)).ncard = 8 * (Sz m).card + (Sz (m + 1)).card := by
  rw [card_frontSet_even, ← two_mul_card_endsz m]
  ring

/-! ### The sum of the counts -/

theorem sum_Icc_pairs (f : ℕ → ℕ) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 (2 * N), f t = ∑ m ∈ Finset.range N, (f (2 * m + 1) + f (2 * m + 2)) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero, Finset.sum_range_zero, Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0),
      Finset.sum_empty]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (show 1 ≤ 2 * N + 1 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 2 * N + 1 by omega), ih, Finset.sum_range_succ,
      show 2 * N + 1 + 1 = 2 * N + 2 by omega]
    ring

/-- **Sum of the counts of the expanding fronts.** `∑_{t=1}^{2^n} |P_t| = (5 · 3^n + 1) / 2`. Not
stated in the paper. -/
theorem sum_card_frontSet (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 (2 ^ n), (frontSet t).ncard = (5 * 3 ^ n + 1) / 2 := by
  suffices h : 2 * ∑ t ∈ Finset.Icc 1 (2 ^ n), (frontSet t).ncard = 5 * 3 ^ n + 1 by omega
  cases n with
  | zero =>
    have h1 : (frontSet 1).ncard = 3 := by
      have := card_frontSet_odd 0
      rw [card_Sz_zero] at this
      simpa using this
    simp [h1]
  | succ k =>
    have key : ∀ m, 2 * ((frontSet (2 * m + 1)).ncard + (frontSet (2 * m + 2)).ncard) =
        14 * (Sz m).card + (Sz (m + 1)).card := by
      intro m
      rw [card_frontSet_odd, card_frontSet_even, ← two_mul_card_endsz]
      ring
    have hshift : ∑ m ∈ Finset.range (2 ^ k), (Sz (m + 1)).card + (Sz 0).card =
        ∑ m ∈ Finset.range (2 ^ k + 1), (Sz m).card :=
      (Finset.sum_range_succ' (fun m => (Sz m).card) (2 ^ k)).symm
    rw [Finset.sum_range_succ, sum_card_Sz, card_Sz_two_pow, card_Sz_zero] at hshift
    rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring, sum_Icc_pairs, Finset.mul_sum,
      Finset.sum_congr rfl (fun m _ => key m), Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_card_Sz, pow_succ]
    omega

/-! ### The boundary of the square (Corollary S8 for d = 2) -/

theorem max_abs_eq_iff (a c t : ℤ) :
    max |a| |c| = t ↔ (-t ≤ a ∧ a ≤ t ∧ -t ≤ c ∧ c ≤ t) ∧ (a = t ∨ a = -t ∨ c = t ∨ c = -t) := by
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
    rw [ha, hc, max_def] <;> split_ifs <;> constructor <;> intro h <;> omega

/-- `P_t = [-t, t]` if and only if `t` is a power of two. -/
theorem frontSet_full_iff (t : ℕ) (ht : 1 ≤ t) :
    (∀ x : ℤ, -(t : ℤ) ≤ x → x ≤ t → x ∈ frontSet t) ↔ ∃ k : ℕ, t = 2 ^ k := by
  obtain ⟨m, hm | hm⟩ : ∃ m, t = 2 * m + 1 ∨ t = 2 * m + 2 := ⟨(t - 1) / 2, by omega⟩
  · subst hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine ⟨fun _ => ⟨0, rfl⟩, fun _ x h1 h2 => (frontSet_one x).mpr ?_⟩
      exact ⟨by omega, by omega⟩
    · constructor
      · intro hall
        exfalso
        have hx := hall (-2 * (m : ℤ) + 2) (by omega) (by omega)
        rw [frontSet_odd] at hx
        obtain ⟨j, _, hj⟩ := hx
        rw [abs_le] at hj
        omega
      · rintro ⟨k, hk⟩
        exfalso
        cases k with
        | zero => rw [pow_zero] at hk; omega
        | succ k => rw [pow_succ] at hk; omega
  · subst hm
    have step1 : (∀ x : ℤ, -((2 * m + 2 : ℕ) : ℤ) ≤ x → x ≤ ((2 * m + 2 : ℕ) : ℤ) →
        x ∈ frontSet (2 * m + 2)) ↔ ∀ j, j ≤ m → Odd (m.choose j) := by
      constructor
      · intro hall j hj
        have hx := hall (4 * (j : ℤ) - 2 * m) (by omega) (by omega)
        rw [frontSet_even] at hx
        obtain ⟨j', hj', hjj⟩ := hx
        rw [abs_le] at hjj
        have : j' = j := by omega
        rw [this] at hj'
        obtain ⟨n, hn, hodd⟩ := hj'
        have : n = j := by exact_mod_cast hn
        rw [← this]
        exact hodd
      · intro hall x h1 h2
        rw [frontSet_even]
        by_cases hu : x + 2 * (m : ℤ) = 4 * m + 2
        · refine ⟨m, S_self m, ?_⟩
          rw [hu, abs_le]
          constructor <;> omega
        · have hq0 : 0 ≤ (x + 2 * (m : ℤ) + 2) / 4 := by omega
          obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = (x + 2 * (m : ℤ) + 2) / 4 :=
            ⟨((x + 2 * (m : ℤ) + 2) / 4).toNat, Int.toNat_of_nonneg hq0⟩
          have hqm : q ≤ m := by
            have : (q : ℤ) ≤ m := by omega
            exact_mod_cast this
          refine ⟨q, ⟨q, rfl, hall q hqm⟩, ?_⟩
          rw [abs_le]
          constructor <;> omega
    rw [step1, all_odd_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rw [pow_succ]; omega⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [pow_zero] at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        exact ⟨k, by omega⟩

variable {w b : ℝ}

/-- **Corollary S8 for d = 2.** Assume the strip condition. For every tie rule, every individual on
the boundary `max(|x|, |y|) = t` of `[-t, t]²` is a defector in generation `t` if and only if `t` is
a power of two. -/
theorem ring_full_iff (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (t : ℕ) (ht : 1 ≤ t) :
    (∀ z : ℤ × ℤ, max |z.1| |z.2| = t → latticeState w b tie t z = D) ↔
      ∃ k : ℕ, t = 2 ^ k := by
  obtain ⟨_, hT, hB, hR, hL⟩ := front_theorem h5 h3 tie t ht
  rw [← frontSet_full_iff t ht]
  constructor
  · intro hring x h1 h2
    apply ((hT x).1).mp
    apply hring
    exact (max_abs_eq_iff x t t).mpr
      ⟨⟨h1, h2, by omega, le_rfl⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro hfull z hz
    obtain ⟨a, c⟩ := z
    have hz' := (max_abs_eq_iff a c t).mp hz
    obtain ⟨⟨h1, h2, h3', h4⟩, hc | hc | hc | hc⟩ := hz'
    · subst hc
      exact ((hR c).1).mpr (hfull c h3' h4)
    · subst hc
      exact ((hL c).1).mpr (hfull c h3' h4)
    · subst hc
      exact ((hT a).1).mpr (hfull a h1 h2)
    · subst hc
      exact ((hB a).1).mpr (hfull a h1 h2)

/-- In the generations `t = 2^k`, every individual with `max(|x|, |y|) = t - 1` is a defector as
well. Not stated in the paper. -/
theorem second_ring_full (h5 : w + 8 < 5 * b) (h3 : 3 * b < w + 5) (tie : TieRule (ℤ × ℤ))
    (k : ℕ) (z : ℤ × ℤ) (hz : max |z.1| |z.2| = ((2 ^ k : ℕ) : ℤ) - 1) :
    latticeState w b tie (2 ^ k) z = D := by
  have ht : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨_, hT, hB, hR, hL⟩ := front_theorem h5 h3 tie (2 ^ k) ht
  have hfull := (frontSet_full_iff (2 ^ k) ht).mpr ⟨k, rfl⟩
  obtain ⟨a, c⟩ := z
  have hz' := (max_abs_eq_iff a c _).mp hz
  obtain ⟨⟨h1, h2, h3', h4⟩, hc | hc | hc | hc⟩ := hz'
  · subst hc
    exact ((hR c).2).mpr (hfull c (by omega) (by omega))
  · rw [show a = -((2 ^ k : ℕ) : ℤ) + 1 by omega]
    exact ((hL c).2).mpr (hfull c (by omega) (by omega))
  · subst hc
    exact ((hT a).2).mpr (hfull a (by omega) (by omega))
  · rw [show c = -((2 ^ k : ℕ) : ℤ) + 1 by omega]
    exact ((hB a).2).mpr (hfull a (by omega) (by omega))

end Kaleidoscopes
