# Claims Ledger & Epistemic Classification (`CLAIMS.md`)

**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, Washington, USA
**Review Status:** **Not peer reviewed.**
**Grand Mega-Atlas Problems Retired:** **0 / 2,000.**
**Verification Basis:** Zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`,
0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, `leanchecker --fresh Wave8Apex`,
`leanchecker --fresh Solution`, 91 audited `#print axioms` targets, AST zero-float Python oracle,
and live negative kernel tamper test).

---

## Epistemic Status Summary

Every claim in this repository is explicitly separated into one of four rigorous categories:

- **Class B (`NEW_THEOREM`):** Original finite, algebraic, or infinite-family mathematical theorems
  proved unconditionally in Lean 4 (e.g., all-$k$ Lasserre-1 universal refutation of SA(2),
  unified all-$n \equiv 1 \pmod 4$ ($n \ge 17$) $D=8$ Shannon capacity closure across all four
  mod-16 classes, sharpened $C_{105}$ and 8 consecutive new $D=8$ records $C_{115}\text{--}C_{129}$,
  pure-kernel cyclic 5-AP double phase dip, integer 5-AP shockwaves, off-diagonal 5-AP overtake,
  pure-kernel Erdős #160 exact jump $h(4\text{--}12) = 3 < 4 = h(13)$ strictly beating pair-packing,
  and $h(\mathbb{F}_5^n) \ge 4$).
- **Class E (`KNOWN_RESULT_FORMALIZED`):** Classical and modern literature theorems formalized
  from scratch in zero-Mathlib Lean 4 with explicit integer constants and zero floating-point
  operations (Kelley–Meka positivity/unbalancing, Khintchine, Croot–Sisask $L^{2m}$, Chang on
  $\mathbb{F}_5^n$, Sanders quasipolynomial Bogolyubov–Ruzsa on $\mathbb{F}_5^n$, Green–Tao 2012
  quadratic Gauss-sum bias/rank regularization/atom equidistribution/4-AP counting/$U^3$
  derivative-Fourier energy/Ruzsa–Freiman/quadratic phase density increment, all-order Gowers
  monotonicity, Weyl differencing, all-$k$ Generalized von Neumann, Heisenberg nilcharacter &
  graph laws, cubic $\mathbb{F}_7$ $U^3/U^4$ separation, Hales all-odd $D=2/D=8$ baseline,
  and Erdős #160 pair-packing lower bounds).
- **Class `REDUCTION_ONLY`:** Explicitly conditional reduction theorem
  (`erdos160_asymptotic_bridge_reduction`) proving $r_4(N)/N \to 0 \implies h(N) \to \infty$
  without discharging Szemerédi's asymptotic $k=4$ theorem over $\mathbb{Z}$.
- **Explicitly OPEN WORLDWIDE (NOT Claimed Solved):** Erdős Problem #142 (\$10,000),
  quasipolynomial upper bounds on $r_4(N)$ over $\mathbb{Z}$, Rudin's Conjecture, optimal
  asymptotics of Erdős Problem #160 $h(N)$, and exact Shannon capacity $\Theta(C_n)$ for all
  odd $n \ge 7$.

---

## Pillar-by-Pillar Verified Claims Table

| Pillar | Lean Module | Primary Theorem(s) | Epistemic Class | Quantitative / Structural Summary |
| :--- | :--- | :--- | :--- | :--- |
| **Core** | `Wave8Apex/Core.lean` | `cauchy_schwarz_int`, `nat_weighted_holder`, `FinAbGroup`, `ZSqrt5`, `Z5`, `z5_gauss_sum_normSq2` | Infrastructure | Zero-Mathlib exact integer inequalities, arbitrary `FinAbGroup N`, exact $\mathbb{Z}[\sqrt{5}]$ and $\mathbb{Z}[\zeta_5]$ cyclotomic rings (`1,502` L). |
| **Pillar 1** | `Wave8Apex/KelleyMekaAndSandersF5.lean` | `km_weighted_spectral_positivity_all_k`, `km_global_conv_le_corr`, `km_binomial_unbalancing_all_m`, `km_heavy_correlation_set_size`, `khintchine_rademacher_int`, `croot_sisask_l2m_finab`, `chang_spectral_theorem_f5`, `km_spectral_density_increment_f5`, `sanders_quasipolynomial_bogolyubov_ruzsa_f5` | `KNOWN_RESULT_FORMALIZED` | Complete zero-Mathlib Kelley–Meka spectral positivity & all-$m$ unbalancing, Croot–Sisask $L^{2m}$ on arbitrary `FinAbGroup`, Chang's theorem on $\mathbb{F}_5^n$, KM spectral density increment, and Sanders $O(R^4)$ codimension Bogolyubov–Ruzsa on $\mathbb{F}_5^n$ (`6,402` L). |
| **Pillar 2** | `Wave8Apex/GreenTaoF5QuadraticFactors.lean` | `f5_quad_form_bias_rank`, `quad_factor_rank_regularize_f5`, `quad_factor_atom_equidist_f5`, `quad_factor_ap4_counting_f5`, `gowersU3F5_eq_deriv_fourier`, `u3_phase_energy_f5`, `ruzsa_freiman_f5`, `u3_popular_diff_sanders_subspace_f5`, `quad_phase_density_increment_f5` | `KNOWN_RESULT_FORMALIZED` | Zero-Mathlib Green–Tao (2012) $\mathbb{F}_5^n$ quadratic factor architecture: Gauss-sum rank bias, finite-step rank regularization, atom equidistribution, 4-AP counting, $U^3$ derivative-Fourier energy, Ruzsa–Freiman on $\mathbb{F}_5^n$, and quadratic phase density increment (`4,535` L). |
| **Pillar 3** | `Wave8Apex/WeylNilBohrAndHigherGowers.lean` | `gowers_us_monotone_finab`, `weyl_differencing_all_d`, `weyl_poly_phase_us_eq_one_f5`, `heisenberg_nilchar_u3_vs_u2_f5`, `gvn_ap_all_k_finab`, `heisenberg_graph_all_odd_prime`, `cubic_fourth_diff_and_ap5_int`, `cubic_phase_f7_u3_vs_u4_separation` | `KNOWN_RESULT_FORMALIZED` + `NEW_THEOREM` | All-order Gowers monotonicity, all-degree Weyl differencing ($2^s - s - 1$), all-$k$ GvN on arbitrary `FinAbGroup`, infinite $\mathbb{F}_5^{2m}$ Heisenberg nilcharacter ($U^2 = 5^{4m}$ vs $U^3 = 5^{8m}$), all-odd-prime $\mathrm{Heis}_3(\mathbb{F}_p)$ graph laws ($|A_H|=p^2$, $E=p^5+p^4-p^3$, $U^2=p^7(p-1)$, $\mathrm{AP}_3=\mathrm{AP}_4=p^2(2p-1)$, $U^3 \ge p^9(p-1)^4$), and pure-kernel $\mathbb{F}_7$ cubic separation ($U^2=91$, $U^3=637$, $U^4=16{,}807$) (`3,153` L). |
| **Pillar 4** | `Wave8Apex/AllKSA2LasserreAnd5APExtremals.lean` | `sa2_ap_k_upper_bound`, `sa2_ap_k_tight_witness`, `lasserre_sa2_universal_identity`, `lasserre1_refutes_sa2_all_k`, `lasserre1_ap_k_upper_bound`, `lasserre_deg4_energy_lower_bound`, `r5_cyclic_upper_5..13`, `r5_cyclic_lower_5_to_13`, `f5_shockwave_lower_9..14`, `offdiag_5ap_z7_overtake`, `offdiag_5ap_all_N` | `NEW_THEOREM` | Universal all-$k \ge 3$ SA(2) bound $(k-1)^2/(k^2-k+1)$ + tight witness; universal Lasserre-1 refutation $(k-2)(k^2-k+1)-(k-1)^3 = -1$ for every $N > k^2-k+1$; degree-4 energy lower bound; pure-kernel exact cyclic 5-AP double phase dip $r_5(\mathbb{Z}/5\text{--}13\mathbb{Z}) = 4,4,4,6,6,8,6,8,7$; integer 5-AP shockwaves; and off-diagonal 5-AP overtake $2{,}268 > 4^5 = 1{,}024$ (`1,895` L). |
| **Pillar 5a** | `Wave8Apex/ShannonAll1Mod4AndErdos160.lean` | `hales_odd_cycle_d8_all_odd`, `all_1mod4_d8_shannon_beats_hales`, `c105_shannon_d8_sharpened`, `shannon_c115_to_c129_d8_records` | `NEW_THEOREM` | Unified ALL-$n \equiv 1 \pmod 4$ ($n \ge 17$, all four mod-16 classes) $D=8$ Shannon capacity theorem strictly beating Hales; sharpened $C_{105}$ ($M=465{,}465$, $56.57756\text{T}$); 8 consecutive new $D=8$ records $C_{115}\text{--}C_{129}$ shattering $294.9295\text{T}$ at $C_{129}$ ($\Theta(C_{129}) \ge 64.374634975943$). |
| **Pillar 5b** | `Wave8Apex/ShannonAll1Mod4AndErdos160.lean` | `erdos160_pair_packing_lower_int`, `erdos160_pair_packing_lower_finab`, `erdos160_exact_r4_table_4_to_14`, `erdos160_exact_first_jump_h12_eq_3_h13_eq_4`, `erdos160_f5n_lower_ge_4`, `erdos160_asymptotic_bridge_reduction` | `NEW_THEOREM` + `REDUCTION_ONLY` | Universal pair-packing $2N \le h \cdot r_4(N)$ on $[0,N)$ and arbitrary `FinAbGroup`; pure-kernel exact $r_4(4\text{--}14) = 3,4,5,5,6,7,8,8,8,9,9$; exact first jump $h(4\text{--}12)=3 < 4=h(13)$ strictly beating pair-packing ceiling $\lceil 26/9 \rceil = 3$; all-$n \ge 1$ $h(\mathbb{F}_5^n) \ge 4$; and explicitly labeled `REDUCTION_ONLY` asymptotic bridge (`2,252` L total for Pillar 5). |
| **Controls** | `Wave8Apex/NonVacuityAndControls.lean` | 12 paired controls (`control_p1_sanders_f5_nonvac` .. `control_p13_weyl_and_gowers_nonvac`) | Audit / Controls | Non-vacuity witnesses and strict negative controls across all five pillars (`226` L). |
