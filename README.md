# Wave-8 Apex: Kelley–Meka & Sanders over $\mathbb{F}_5^n$, Green–Tao Quadratic Factors, Higher Gowers & Heisenberg Obstructions, Universal All-$k$ SA(2)/Lasserre Separation, Unified $1 \bmod 4$ Shannon Capacity, and Erdős Problem \#160 in Zero-Mathlib Lean 4

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
**Affiliation:** Independent Researcher, Spokane, Washington, USA · `0_0@0thernes.art` · [github.com/0thernes](https://github.com/0thernes)
**Toolchain:** Zero-Mathlib Lean `v4.36.0` (`autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**)
**Verification:** `lake build Wave8Apex Challenge Solution VerifyAxioms` · `lake env leanchecker --fresh Wave8Apex` · `lake env leanchecker --fresh Solution` · AST zero-float Python oracle (`scripts/verify_wave8_apex.py`) + live negative kernel tamper test
**Licenses:** Code (`Wave8Apex/`, `*.lean`, `scripts/`, `.github/`) under **Apache-2.0** (`LICENSE`); manuscripts & documentation (`paper/`, `dist/`, `*.md`) under **CC-BY-4.0** (`LICENSE-DOCS`).

> **Epistemic Status & Transparency Notice:** **Not peer reviewed.** Grand Mega-Atlas problems retired: **0 / 2,000**. Erdős Problem \#142 (\$10,000), quasipolynomial upper bounds on $r_4(N)$ over $\mathbb{Z}$, Rudin's Conjecture, optimal asymptotics of Erdős Problem \#160 $h(N)$, and exact Shannon capacity $\Theta(C_n)$ for odd $n \ge 7$ remain **OPEN WORLDWIDE**. See [`CLAIMS.md`](CLAIMS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), and [`LIMITATIONS.md`](LIMITATIONS.md) for the exact scope and boundary of every theorem.

---

## Five Zero-Overlap Machine-Checked Pillars (`20,586` Lines · `11` Lean Files · `15` Palomar Crowns · `12` Controls)

1. **Pillar 1 (`Wave8Apex/KelleyMekaAndSandersF5.lean`, `6,402` L) — Kelley–Meka Positivity/Unbalancing, Croot–Sisask $L^{2m}$ on Arbitrary `FinAbGroup`, Chang & Sanders Quasipolynomial Bogolyubov–Ruzsa over $\mathbb{F}_5^n$:**
   - Exact integer Kelley–Meka weighted spectral positivity (`km_weighted_spectral_positivity_all_k`), global convolution dominance (`km_global_conv_le_corr`), all-$m$ binomial unbalancing (`km_binomial_unbalancing_all_m`), and heavy correlation set sizing (`km_heavy_correlation_set_size`).
   - Exact Rademacher Khintchine (`khintchine_rademacher_int`), Marcinkiewicz–Zygmund symmetrization (`mz_symmetrized_moment_int`), and Croot–Sisask $L^{2m}$ almost-periodicity on arbitrary `FinAbGroup N` (`croot_sisask_l2m_finab`).
   - Full exact cyclotomic $\mathbb{Z}[\zeta_5]$ Fourier algebra on $\mathbb{F}_5^n$ (`plancherel_f5`, `ap3_fourier_f5`), Chang's spectral theorem (`chang_spectral_theorem_f5`), Kelley–Meka spectral density increment (`km_spectral_density_increment_f5`), and Sanders's quasipolynomial $O(R^4)$ codimension Bogolyubov–Ruzsa theorem (`sanders_quasipolynomial_bogolyubov_ruzsa_f5`).
2. **Pillar 2 (`Wave8Apex/GreenTaoF5QuadraticFactors.lean`, `4,535` L) — Green–Tao (2012) $\mathbb{F}_5^n$ Quadratic Factor Architecture:**
   - Symmetric bilinear forms and exact quadratic Gauss-sum rank bias (`f5_quad_form_exact_normSq2`, `f5_quad_form_bias_rank`).
   - Finite-step quadratic factor rank regularization (`quad_factor_rank_regularize_f5`), rank-regular atom equidistribution (`quad_factor_atom_equidist_f5`), and 4-AP counting on quadratic atoms (`quad_factor_ap4_counting_f5`).
   - Exact $U^3$ derivative-Fourier identity (`gowersU3F5_eq_deriv_fourier`), $U^3$ phase-graph energy (`u3_phase_energy_f5`), Ruzsa–Freiman on $\mathbb{F}_5^n$ (`ruzsa_freiman_f5`), popular-difference Sanders subspace extraction (`u3_popular_diff_sanders_subspace_f5`), and quadratic phase density increment (`quad_phase_density_increment_f5`).
3. **Pillar 3 (`Wave8Apex/WeylNilBohrAndHigherGowers.lean`, `3,153` L) — All-Order Gowers Monotonicity, Weyl Differencing, All-$k$ GvN, Heisenberg Obstructions & $\mathbb{F}_7$ Cubic Separation:**
   - All-order Gowers monotonicity (`gowers_us_monotone_finab`), all-degree Weyl differencing with exact exponent $2^s - s - 1$ (`weyl_differencing_all_d`), polynomial-phase saturation (`weyl_poly_phase_us_eq_one_f5`), and all-$k \ge 2$ Generalized von Neumann on arbitrary `FinAbGroup N` (`gvn_ap_all_k_finab`).
   - Infinite $\mathbb{F}_5^{2m}$ Heisenberg nilcharacter tower (`heisenberg_nilchar_u3_vs_u2_f5`: flat Fourier spectrum $|\widehat{\psi_m}(r)|^2 = 5^{2m}$, unnormalized $U^2 = 5^{4m}$ vs $U^3 = 5^{8m}$).
   - All-odd-prime $\mathrm{Heis}_3(\mathbb{F}_p)$ graph master theorem (`heisenberg_graph_all_odd_prime`: $|A_H| = p^2$, $E(A_H) = p^5 + p^4 - p^3$, centered $U^2 = p^7(p-1)$, $\mathrm{AP}_3 = \mathrm{AP}_4 = p^2(2p-1)$, unconditional $U^3 \ge p^9(p-1)^4$, and direct $k=4$ GvN lower bound for $p \ge 5$).
   - Exact cubic 4th-difference annihilation (`cubic_fourth_diff_and_ap5_int`) and pure-kernel $\mathbb{Z}[\zeta_7]$ separation (`cubic_phase_f7_u3_vs_u4_separation`: $U^2 = 91$, $U^3 = 637$, $U^4 = 16{,}807 = 7^5$, 5-AP correlation $= 49$).
4. **Pillar 4 (`Wave8Apex/AllKSA2LasserreAnd5APExtremals.lean`, `1,895` L) — Universal All-$k$ SA(2) vs. Lasserre-1 Separation & Pure-Kernel 5-AP Extremals:**
   - Universal all-$k \ge 3$ Sherali–Adams Round-2 upper bound $(k-1)^2/(k^2-k+1)$ and tight symmetric witness (`sa2_ap_k_upper_bound`, `sa2_ap_k_tight_witness`).
   - Universal algebraic refutation identity $(k-2)(k^2-k+1) - (k-1)^3 = -1$ (`lasserre_sa2_universal_identity`), refuting the SA(2) optimum under Lasserre-1 PSD for EVERY $k \ge 3$ and $N > k^2 - k + 1$ (`lasserre1_refutes_sa2_all_k`), sharp Lasserre-1 upper bound `((k-2)N+1)/(k-1)` (`lasserre1_ap_k_upper_bound`), and degree-4 moment energy lower bound (`lasserre_deg4_energy_lower_bound`).
   - Pure-kernel (`0 native_decide`) exact cyclic 5-AP double phase dip $r_5(\mathbb{Z}/5\text{--}13\mathbb{Z}) = 4, 4, 4, 6, 6, 8, 6, 8, 7$, integer 5-AP supersaturation shockwaves ($N = 9\text{--}14$), and off-diagonal 5-AP overtake on $\mathbb{Z}/7\mathbb{Z}$ ($2{,}268 > 4^5 = 1{,}024$, plus universal all-$N \ge 5$ construction).
5. **Pillar 5 (`Wave8Apex/ShannonAll1Mod4AndErdos160.lean`, `2,252` L) — Unified All-$n \equiv 1 \pmod 4$ $D=8$ Shannon Capacity Closure, Eight New Records $C_{115}\text{--}C_{129}$, and Erdős Problem \#160:**
   - **Unified ALL-$n \equiv 1 \pmod 4$ ($n \ge 17$) $D = 8$ Closure (`all_1mod4_d8_shannon_beats_hales`):** Covers all four mod-16 classes ($16t+1, 16t+5, 16t+9, 16t+13$, $t \ge 1$) with a single 6-piece constant-quotient cover strictly beating Hales's $D=2$ 4th power for every $q \ge 4$.
   - **Sharpened $C_{105}$ & Eight Consecutive New $D = 8$ Records $C_{115}\text{--}C_{129}$ (`c105_shannon_d8_sharpened`, `shannon_c115_to_c129_d8_records`):** Sharpens $C_{105}$ to $M = 465{,}465$ ($56{,}577{,}561{,}665{,}625$, $\Theta(C_{105}) \ge 52.369753332653$) and certifies $C_{115}\text{--}C_{129}$ (reaching $294{,}929{,}514{,}414{,}144$ and $\Theta(C_{129}) \ge 64.374634975943$ at $C_{129}$).
   - **Erdős Problem \#160 ($h(N)$):** Exact fidelity equivalence `atLeast3Colors_iff_distinctCount4`, universal pair-packing bounds $2N \le h \cdot r_4(N)$ on $[0, N)$ and arbitrary `FinAbGroup`, pure-kernel exact $r_4(4\text{--}14) = 3,4,5,5,6,7,8,8,8,9,9$, exact first jump **$h(4\text{--}12) = 3 < 4 = h(13)$** (strictly beating the pair-packing ceiling $\lceil 26/9 \rceil = 3$), unconditional all-$n \ge 1$ lower bound **$h(\mathbb{F}_5^n) \ge 4$**, and explicitly labeled `REDUCTION_ONLY` asymptotic bridge `erdos160_asymptotic_bridge_reduction`.

---

## Quick Replay

```bash
lake build Wave8Apex Challenge Solution VerifyAxioms
lake env leanchecker --fresh Wave8Apex
lake env leanchecker --fresh Solution
python3 scripts/check_readme_axioms.py
python3 scripts/verify_wave8_apex.py
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim `#print axioms` Audit (`91` Audited Declarations — Strictly Standard Axioms)

<!-- VERIFY_AXIOMS_START -->
```text
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.km_weighted_spectral_positivity_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.km_global_conv_le_corr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.km_binomial_unbalancing_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.km_heavy_correlation_set_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.khintchine_rademacher_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.mz_symmetrized_moment_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.croot_sisask_l2m_finab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.plancherel_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.ap3_fourier_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.chang_spectral_theorem_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.km_spectral_density_increment_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.sanders_quasipolynomial_bogolyubov_ruzsa_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.f5_quad_form_exact_normSq2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.f5_quad_form_bias_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.quad_factor_rank_regularize_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.quad_factor_atom_equidist_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.quad_factor_ap4_counting_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.gowersU2F5_eq_fourier4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.gowersU3F5_eq_deriv_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.u3_phase_energy_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.ruzsa_freiman_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.u3_popular_diff_sanders_subspace_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.quad_phase_density_increment_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.gowers_us_monotone_finab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.weyl_differencing_all_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.weyl_poly_phase_us_eq_one_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.heisenberg_nilchar_flat_fourier_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.heisenberg_nilchar_u3_vs_u2_f5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.gvn_linform_finab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.gvn_ap_all_k_finab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.heisenberg_graph_all_odd_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.cubic_third_diff_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.cubic_fourth_diff_and_ap5_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.cubic_phase_f7_u3_vs_u4_separation' depends on axioms: [propext, Quot.sound]
'Wave8Apex.sa2_ap_k_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.sa2_ap_k_tight_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.lasserre_sa2_universal_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.lasserre1_refutes_sa2_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.lasserre1_ap_k_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.lasserre_deg4_energy_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.r5_cyclic_upper_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.r5_cyclic_upper_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.r5_cyclic_upper_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.r5_cyclic_lower_5_to_13' depends on axioms: [propext, Quot.sound]
'Wave8Apex.f5_shockwave_lower_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.f5_shockwave_lower_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.f5_shockwave_exact_witnesses' depends on axioms: [propext, Quot.sound]
'Wave8Apex.offdiag_5ap_z7_overtake' depends on axioms: [propext, Quot.sound]
'Wave8Apex.offdiag_5ap_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.hales_odd_cycle_d8_all_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.infinite_d8_shannon_family_16t_plus_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.infinite_d8_shannon_family_16t_plus_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.infinite_d8_shannon_family_16t_plus_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.infinite_d8_shannon_family_16t_plus_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.all_1mod4_d8_shannon_beats_hales' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.c105_shannon_d8_sharpened' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.shannon_c115_to_c129_d8_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.atLeast3Colors_iff_distinctCount4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_pair_packing_lower_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_pair_packing_lower_finab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_exact_r4_table_4_to_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_exact_first_jump_h12_eq_3_h13_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_f5n_lower_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.erdos160_asymptotic_bridge_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p1_sanders_f5_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p1_3ap_and_conv_negative' depends on axioms: [propext]
'Wave8Apex.control_p2_quad_rank_and_bias_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p2_zero_rank_negative' depends on axioms: [propext, Quot.sound]
'Wave8Apex.control_p2_quad_factor_equidist_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p3_heisenberg_and_cubic_f7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p4_sa2_vs_lasserre1_k4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p4_k5_and_z7_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p5_1mod4_threshold_and_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p5_erdos160_strict_pair_packing_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p5_erdos160_f5_and_reduction_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.control_p13_weyl_and_gowers_nonvac' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- VERIFY_AXIOMS_END -->

---

## AI-Assistance Disclosure

AI assistance (Antigravity / Gemini) was used for Lean 4 formalization engineering, independent
verification scripting, and AMS-LaTeX monograph typesetting. All theorems are independently
machine-checked by the Lean 4.36.0 kernel (`leanchecker --fresh`) and an AST zero-float Python
oracle with live negative tamper testing; the human author takes full scholarly responsibility.
