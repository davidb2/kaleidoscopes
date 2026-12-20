import Kaleidoscopes

/-! Axiom audit. Every main theorem depends only on `propext`, `Classical.choice`, and
`Quot.sound`. -/

open Kaleidoscopes

-- 1. Equivariance (Lemma S10) and symmetric states in every generation
#print axioms Kaleidoscopes.equivariance_step
#print axioms Kaleidoscopes.equivariance
#print axioms Kaleidoscopes.invariant_iterate
#print axioms Kaleidoscopes.noTie_of_generic
#print axioms Kaleidoscopes.invariant_iterate_of_generic
#print axioms Kaleidoscopes.iterate_step_comp_equiv
-- 2. The orbit game (Proposition S11) and two statements not in the paper
#print axioms Kaleidoscopes.invEquiv
#print axioms Kaleidoscopes.W_orb
#print axioms Kaleidoscopes.W_pos_symm
#print axioms Kaleidoscopes.orbit_step
#print axioms Kaleidoscopes.orbit_conjugacy
#print axioms Kaleidoscopes.orbit_conjugacy_iterate
#print axioms Kaleidoscopes.W_double_count
#print axioms Kaleidoscopes.sym_step
#print axioms Kaleidoscopes.sym_grows
-- 3. The chamber of I_2(p) in the plane and of I_2(4) on the square board (Lemma S12)
#print axioms Kaleidoscopes.slice
#print axioms Kaleidoscopes.square_slice
#print axioms Kaleidoscopes.board_slice
#print axioms Kaleidoscopes.card_triFinset
#print axioms Kaleidoscopes.tri_count_n
#print axioms Kaleidoscopes.card_orbits_board
-- 4. The expanding front (Lemma S2, and Lemma S5 and Theorem 1 for d = 2)
#print axioms Kaleidoscopes.two_row
#print axioms Kaleidoscopes.block
#print axioms Kaleidoscopes.topSide
#print axioms Kaleidoscopes.front_theorem
#print axioms Kaleidoscopes.corners
-- 5. Pascal's triangle modulo two, Corollary S8 for d = 2, and counts of the expanding fronts
#print axioms Kaleidoscopes.all_odd_iff
#print axioms Kaleidoscopes.S_two_pow_add
#print axioms Kaleidoscopes.ring_full_iff
#print axioms Kaleidoscopes.second_ring_full
#print axioms Kaleidoscopes.card_frontSet_odd
#print axioms Kaleidoscopes.card_frontSet_even
#print axioms Kaleidoscopes.two_mul_card_frontSet_even
#print axioms Kaleidoscopes.sum_card_Sz
#print axioms Kaleidoscopes.sum_card_frontSet
#print axioms Kaleidoscopes.card_Sz_eq
#print axioms Kaleidoscopes.sum_pow_sigma2
#print axioms Kaleidoscopes.card_frontSet_odd_pow
#print axioms Kaleidoscopes.card_frontSet_even_pow
-- 6. Sharpness of the interval of Theorem 1 for d = 2
#print axioms Kaleidoscopes.sharpness
#print axioms Kaleidoscopes.sharpness_w_one
-- 7. No ties at w = 1 (Lemma S1) and the finite board
#print axioms Kaleidoscopes.regime_generic
#print axioms Kaleidoscopes.regime_same_step
#print axioms Kaleidoscopes.regime_same_iterate
#print axioms Kaleidoscopes.board_eq_lattice
#print axioms Kaleidoscopes.board_eq_lattice_w_one
-- 8. Further statements of the Letter and the SI
#print axioms Kaleidoscopes.mirror_wall
#print axioms Kaleidoscopes.slice
#print axioms Kaleidoscopes.lightCone
#print axioms Kaleidoscopes.lightCone_abs
#print axioms Kaleidoscopes.step_of_all_C
#print axioms Kaleidoscopes.block_odd
#print axioms Kaleidoscopes.block_even
#print axioms Kaleidoscopes.Wt_smul
#print axioms Kaleidoscopes.invariant_step
#print axioms Kaleidoscopes.equivariance_payoff
#print axioms Kaleidoscopes.Apts_zero
#print axioms Kaleidoscopes.Apts_succ
-- 9. Chambers of the groups A_{n-1}, B_n, D_n (Lemma S12)
#print axioms Kaleidoscopes.sliceEquiv
#print axioms Kaleidoscopes.IsSlice.wall
#print axioms Kaleidoscopes.isSlice_Dp
#print axioms Kaleidoscopes.slice_A
#print axioms Kaleidoscopes.slice_B
#print axioms Kaleidoscopes.slice_D
#print axioms Kaleidoscopes.slice_D'
#print axioms Kaleidoscopes.mem_chamberD_iff
-- 10. The chamber game (Proposition 2)
#print axioms Kaleidoscopes.IsSlice.rho_smul
#print axioms Kaleidoscopes.invariant_apply_rho
#print axioms Kaleidoscopes.payoff_rho
#print axioms Kaleidoscopes.invariant_eq_of_eqOn
#print axioms Kaleidoscopes.chamberExt_isInvariant
#print axioms Kaleidoscopes.chamberExt_restrict
#print axioms Kaleidoscopes.chamberStateEquiv
#print axioms Kaleidoscopes.numC_chamberExt
#print axioms Kaleidoscopes.chamberStep_eq_imitate
#print axioms Kaleidoscopes.chamber_conjugacy
#print axioms Kaleidoscopes.chamber_conjugacy_iterate
-- 11. The lattice ℤ^n with 3^n - 1 neighbors
#print axioms Kaleidoscopes.WA_adj
#print axioms Kaleidoscopes.WB_adj
#print axioms Kaleidoscopes.WD_adj
#print axioms Kaleidoscopes.chamber_conjugacy_A
#print axioms Kaleidoscopes.chamber_conjugacy_B
#print axioms Kaleidoscopes.chamber_conjugacy_D
-- 12. The stochastic rule (Lemmas S13 and S15, Proposition S14, Corollary 4, finite graphs)
#print axioms Kaleidoscopes.adoptProb_automorphism
#print axioms Kaleidoscopes.error_prob_le
#print axioms Kaleidoscopes.kernel_sum
#print axioms Kaleidoscopes.kernel_equiv
#print axioms Kaleidoscopes.dist_sum
#print axioms Kaleidoscopes.dist_symm
#print axioms Kaleidoscopes.runProb_eq
#print axioms Kaleidoscopes.step_congr_of_near
#print axioms Kaleidoscopes.diff_near_error
#print axioms Kaleidoscopes.card_diff_le
#print axioms Kaleidoscopes.Pdiff_succ_le
#print axioms Kaleidoscopes.prob_diff_le
#print axioms Kaleidoscopes.asymNum_le
#print axioms Kaleidoscopes.mean_asym_le
#print axioms Kaleidoscopes.noTie_of_gap
#print axioms Kaleidoscopes.mean_asym_le_of_gap
-- 13. Theorem 3 (finite graphs)
#print axioms Kaleidoscopes.adoptProb_congr_of_near
#print axioms Kaleidoscopes.Pdiff_succ_le_dev
#print axioms Kaleidoscopes.Pdiff_le_dev
#print axioms Kaleidoscopes.mean_asym_le_det
#print axioms Kaleidoscopes.mean_asym_le_det_of_gap
