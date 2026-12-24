-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Challenge
import Wave8Apex

/-!
# Palomar Solution Witness (`Solution.lean`)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

Discharges all 15 Wave-8 Apex crown challenge suites (`C1`–`C15`) from `Wave8Apex` with
zero `sorry`, zero `native_decide`, zero Mathlib, and axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Solution

open Wave8Apex

theorem solve_C1 : Challenge.C1_KM_Positivity_And_AllM_Unbalancing :=
  ⟨fun G w f k => km_weighted_spectral_positivity_all_k G w f k,
   fun hN G f k => km_global_conv_le_corr hN G f k,
   fun hN G hHalf A h3ap m hm hDense hScale =>
     km_binomial_unbalancing_all_m hN G hHalf A h3ap m hm hDense hScale,
   fun hN G hHalf A h3ap m hm hDense hScale =>
     km_heavy_correlation_set_size hN G hHalf A h3ap m hm hDense hScale⟩

theorem solve_C2 : Challenge.C2_Khintchine_And_CrootSisask_FinAb :=
  ⟨khintchine_rademacher_int,
   fun hN G U S hU01 hS01 hSpos k m hk hm =>
     croot_sisask_l2m_finab hN G U S hU01 hS01 hSpos k m hk hm⟩

theorem solve_C3 : Challenge.C3_Chang_KM_DensityInc_And_Sanders_F5 :=
  ⟨fun n A hA01 hApos R hR hDens num den hnum hden L hli hspec =>
     chang_spectral_theorem_f5 n A hA01 hApos R hR hDens num den hnum hden L hli hspec,
   fun n A B hA01 hB01 hApos hBpos RB hRB hBDens p num den hp hnum hden hPScale hCorr =>
     km_spectral_density_increment_f5 n A B hA01 hB01 hApos hBpos RB hRB hBDens p num den hp hnum hden hPScale hCorr,
   fun n A hA01 hApos R hR hDens =>
     sanders_quasipolynomial_bogolyubov_ruzsa_f5 n A hA01 hApos R hR hDens⟩

theorem solve_C4 : Challenge.C4_QuadForm_Bias_And_Rank_Regularize_F5 :=
  ⟨fun n M hM r => f5_quad_form_bias_rank n M hM r,
   fun n R d2 L Qs hlen hsym => quad_factor_rank_regularize_f5 n R d2 L Qs hlen hsym⟩

theorem solve_C5 : Challenge.C5_QuadFactor_Equidist_And_AP4_Counting_F5 :=
  ⟨fun n R L hli Qs hsym hreg a b ha hb =>
     quad_factor_atom_equidist_f5 n R L hli Qs hsym hreg a b ha hb,
   fun n R L hli Qs hsym hreg a b ha hb =>
     quad_factor_ap4_counting_f5 n R L hli Qs hsym hreg a b ha hb⟩

theorem solve_C6 : Challenge.C6_GowersU3_Energy_RuzsaFreiman_And_QuadInc_F5 :=
  ⟨gowersU3F5_eq_deriv_fourier,
   fun n f hf num den R hnum hden hR hScale hU3 =>
     u3_popular_diff_sanders_subspace_f5 n f hf num den R hnum hden hR hScale hU3,
   fun n R A hA01 hApos M hM r num den hnum hden hCorr =>
     quad_phase_density_increment_f5 n R A hA01 hApos M hM r num den hnum hden hCorr⟩

theorem solve_C7 : Challenge.C7_AllOrder_Gowers_Weyl_And_GvN_AllK :=
  ⟨fun G s f => gowers_us_monotone_finab G s f,
   fun G f s hs => weyl_differencing_all_d G f s hs,
   fun n s P hvan => weyl_poly_phase_us_eq_one_f5 n s P hvan,
   fun G k hk hinv fs hbd => gvn_ap_all_k_finab G k hk hinv fs hbd⟩

theorem solve_C8 : Challenge.C8_Heisenberg_NilChar_And_Graph_AllOddPrime :=
  ⟨heisenberg_nilchar_u3_vs_u2_f5,
   heisenberg_graph_all_odd_prime⟩

theorem solve_C9 : Challenge.C9_Cubic_FourthDiff_And_F7_U3_vs_U4 :=
  ⟨cubic_fourth_diff_and_ap5_int,
   cubic_phase_f7_u3_vs_u4_separation⟩

theorem solve_C10 : Challenge.C10_AllK_SA2_Upper_And_Tight_Witness :=
  ⟨fun G k hk hN hReg y0 y1 y2 hF => sa2_ap_k_upper_bound G k hk hN hReg y0 y1 y2 hF,
   fun G k hk hReg => sa2_ap_k_tight_witness G k hk hReg⟩

theorem solve_C11 : Challenge.C11_Lasserre1_Universal_Refutation_And_Deg4 :=
  ⟨lasserre_sa2_universal_identity,
   lasserre1_refutes_sa2_all_k,
   fun G k hk hN hReg y0 y1 y2 hF hPSD => lasserre1_ap_k_upper_bound G k hk hN hReg y0 y1 y2 hF hPSD,
   fun G y0 hy0 e1 e2 hPSD hDiag => lasserre_deg4_energy_lower_bound G y0 hy0 e1 e2 hPSD hDiag⟩

theorem solve_C12 : Challenge.C12_PureKernel_5AP_Cyclic_Shockwave_And_OffDiag :=
  ⟨⟨fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_5 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_6 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_7 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_8 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_9 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_10 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_11 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_12 A h hf,
    fun A hf => Nat.le_of_not_lt fun h => r5_cyclic_upper_13 A h hf⟩,
   ⟨r5_cyclic_lower_5_to_13.1,
    r5_cyclic_lower_5_to_13.2.2.1,
    r5_cyclic_lower_5_to_13.2.2.2.2.2.1,
    r5_cyclic_lower_5_to_13.2.2.2.2.2.2.1,
    r5_cyclic_lower_5_to_13.2.2.2.2.2.2.2.1,
    r5_cyclic_lower_5_to_13.2.2.2.2.2.2.2.2⟩,
   ⟨f5_shockwave_lower_9, f5_shockwave_lower_10, f5_shockwave_lower_14⟩,
   offdiag_5ap_z7_overtake⟩

theorem solve_C13 : Challenge.C13_Unified_All_1Mod4_D8_Shannon_Beats_Hales :=
  ⟨hales_odd_cycle_d8_all_odd,
   all_1mod4_d8_shannon_beats_hales,
   c105_shannon_d8_sharpened⟩

theorem solve_C14 : Challenge.C14_Eight_New_Shannon_Records_C115_to_C129 :=
  ⟨⟨c115_shannon_d8_record.1, c115_shannon_d8_record.2.1⟩,
   ⟨c117_shannon_d8_record.1, c117_shannon_d8_record.2.1⟩,
   ⟨c119_shannon_d8_record.1, c119_shannon_d8_record.2.1⟩,
   ⟨c121_shannon_d8_record.1, c121_shannon_d8_record.2.1⟩,
   ⟨c123_shannon_d8_record.1, c123_shannon_d8_record.2.1⟩,
   ⟨c125_shannon_d8_record.1, c125_shannon_d8_record.2.1⟩,
   ⟨c127_shannon_d8_record.1, c127_shannon_d8_record.2.1⟩,
   ⟨c129_shannon_d8_record.1, c129_shannon_d8_record.2.1⟩⟩

theorem solve_C15 : Challenge.C15_Erdos160_PairPacking_ExactJump_F5n_And_Bridge :=
  ⟨fun hN col hcol hR => erdos160_pair_packing_lower_int hN col hcol hR,
   fun G hh col hcol hR => erdos160_pair_packing_lower_finab G hh col hcol hR,
   erdos160_exact_first_jump_h12_eq_3_h13_eq_4.1,
   erdos160_exact_first_jump_h12_eq_3_h13_eq_4.2.1,
   erdos160_exact_first_jump_h12_eq_3_h13_eq_4.2.2,
   erdos160_f5n_lower_ge_4,
   erdos160_asymptotic_bridge_reduction⟩

end Solution
