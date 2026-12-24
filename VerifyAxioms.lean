-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Solution
import Wave8Apex

/-!
# Axiom Verification Audit (`VerifyAxioms.lean`)

Audits `#print axioms` across all 15 Palomar `Solution` crowns, all headline theorems from
Pillars 1–5, and all 12 non-vacuity/negative controls (`82` audited targets total).
Every target must depend strictly on standard Lean 4 kernel axioms within
`[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

-- 15 Palomar Solution Crowns
#print axioms Solution.solve_C1
#print axioms Solution.solve_C2
#print axioms Solution.solve_C3
#print axioms Solution.solve_C4
#print axioms Solution.solve_C5
#print axioms Solution.solve_C6
#print axioms Solution.solve_C7
#print axioms Solution.solve_C8
#print axioms Solution.solve_C9
#print axioms Solution.solve_C10
#print axioms Solution.solve_C11
#print axioms Solution.solve_C12
#print axioms Solution.solve_C13
#print axioms Solution.solve_C14
#print axioms Solution.solve_C15

-- Pillar 1: Kelley–Meka & Sanders on F_5^n
#print axioms Wave8Apex.km_weighted_spectral_positivity_all_k
#print axioms Wave8Apex.km_global_conv_le_corr
#print axioms Wave8Apex.km_binomial_unbalancing_all_m
#print axioms Wave8Apex.km_heavy_correlation_set_size
#print axioms Wave8Apex.khintchine_rademacher_int
#print axioms Wave8Apex.mz_symmetrized_moment_int
#print axioms Wave8Apex.croot_sisask_l2m_finab
#print axioms Wave8Apex.plancherel_f5
#print axioms Wave8Apex.ap3_fourier_f5
#print axioms Wave8Apex.chang_spectral_theorem_f5
#print axioms Wave8Apex.km_spectral_density_increment_f5
#print axioms Wave8Apex.sanders_quasipolynomial_bogolyubov_ruzsa_f5

-- Pillar 2: Green–Tao (2012) Quadratic Factors on F_5^n
#print axioms Wave8Apex.f5_quad_form_exact_normSq2
#print axioms Wave8Apex.f5_quad_form_bias_rank
#print axioms Wave8Apex.quad_factor_rank_regularize_f5
#print axioms Wave8Apex.quad_factor_atom_equidist_f5
#print axioms Wave8Apex.quad_factor_ap4_counting_f5
#print axioms Wave8Apex.gowersU2F5_eq_fourier4
#print axioms Wave8Apex.gowersU3F5_eq_deriv_fourier
#print axioms Wave8Apex.u3_phase_energy_f5
#print axioms Wave8Apex.ruzsa_freiman_f5
#print axioms Wave8Apex.u3_popular_diff_sanders_subspace_f5
#print axioms Wave8Apex.quad_phase_density_increment_f5

-- Pillar 3: Weyl, Nil-Bohr & Higher Gowers
#print axioms Wave8Apex.gowers_us_monotone_finab
#print axioms Wave8Apex.weyl_differencing_all_d
#print axioms Wave8Apex.weyl_poly_phase_us_eq_one_f5
#print axioms Wave8Apex.heisenberg_nilchar_flat_fourier_f5
#print axioms Wave8Apex.heisenberg_nilchar_u3_vs_u2_f5
#print axioms Wave8Apex.gvn_linform_finab
#print axioms Wave8Apex.gvn_ap_all_k_finab
#print axioms Wave8Apex.heisenberg_graph_all_odd_prime
#print axioms Wave8Apex.cubic_third_diff_int
#print axioms Wave8Apex.cubic_fourth_diff_and_ap5_int
#print axioms Wave8Apex.cubic_phase_f7_u3_vs_u4_separation

-- Pillar 4: All-k SA(2) vs Lasserre & Pure-Kernel 5-AP Extremals
#print axioms Wave8Apex.sa2_ap_k_upper_bound
#print axioms Wave8Apex.sa2_ap_k_tight_witness
#print axioms Wave8Apex.lasserre_sa2_universal_identity
#print axioms Wave8Apex.lasserre1_refutes_sa2_all_k
#print axioms Wave8Apex.lasserre1_ap_k_upper_bound
#print axioms Wave8Apex.lasserre_deg4_energy_lower_bound
#print axioms Wave8Apex.r5_cyclic_upper_7
#print axioms Wave8Apex.r5_cyclic_upper_11
#print axioms Wave8Apex.r5_cyclic_upper_13
#print axioms Wave8Apex.r5_cyclic_lower_5_to_13
#print axioms Wave8Apex.f5_shockwave_lower_9
#print axioms Wave8Apex.f5_shockwave_lower_14
#print axioms Wave8Apex.f5_shockwave_exact_witnesses
#print axioms Wave8Apex.offdiag_5ap_z7_overtake
#print axioms Wave8Apex.offdiag_5ap_all_N

-- Pillar 5: Unified All-1-mod-4 Shannon Capacity, C_115..C_129 & Erdos #160
#print axioms Wave8Apex.hales_odd_cycle_d8_all_odd
#print axioms Wave8Apex.infinite_d8_shannon_family_16t_plus_1
#print axioms Wave8Apex.infinite_d8_shannon_family_16t_plus_5
#print axioms Wave8Apex.infinite_d8_shannon_family_16t_plus_9
#print axioms Wave8Apex.infinite_d8_shannon_family_16t_plus_13
#print axioms Wave8Apex.all_1mod4_d8_shannon_beats_hales
#print axioms Wave8Apex.c105_shannon_d8_sharpened
#print axioms Wave8Apex.shannon_c115_to_c129_d8_records
#print axioms Wave8Apex.atLeast3Colors_iff_distinctCount4
#print axioms Wave8Apex.erdos160_pair_packing_lower_int
#print axioms Wave8Apex.erdos160_pair_packing_lower_finab
#print axioms Wave8Apex.erdos160_exact_r4_table_4_to_14
#print axioms Wave8Apex.erdos160_exact_first_jump_h12_eq_3_h13_eq_4
#print axioms Wave8Apex.erdos160_f5n_lower_ge_4
#print axioms Wave8Apex.erdos160_asymptotic_bridge_reduction

-- 12 Non-Vacuity Witnesses & Negative Controls
#print axioms Wave8Apex.control_p1_sanders_f5_nonvac
#print axioms Wave8Apex.control_p1_3ap_and_conv_negative
#print axioms Wave8Apex.control_p2_quad_rank_and_bias_nonvac
#print axioms Wave8Apex.control_p2_zero_rank_negative
#print axioms Wave8Apex.control_p2_quad_factor_equidist_nonvac
#print axioms Wave8Apex.control_p3_heisenberg_and_cubic_f7
#print axioms Wave8Apex.control_p4_sa2_vs_lasserre1_k4
#print axioms Wave8Apex.control_p4_k5_and_z7_negative
#print axioms Wave8Apex.control_p5_1mod4_threshold_and_negative
#print axioms Wave8Apex.control_p5_erdos160_strict_pair_packing_gap
#print axioms Wave8Apex.control_p5_erdos160_f5_and_reduction_negative
#print axioms Wave8Apex.control_p13_weyl_and_gowers_nonvac
