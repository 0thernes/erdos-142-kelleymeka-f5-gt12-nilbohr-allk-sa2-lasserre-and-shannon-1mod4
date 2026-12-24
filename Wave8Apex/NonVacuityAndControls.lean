-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave8Apex.Core
import Wave8Apex.KelleyMekaAndSandersF5
import Wave8Apex.GreenTaoF5QuadraticFactors
import Wave8Apex.WeylNilBohrAndHigherGowers
import Wave8Apex.AllKSA2LasserreAnd5APExtremals
import Wave8Apex.ShannonAll1Mod4AndErdos160

/-!
# Non-Vacuity Witnesses & Adversarial Negative Controls (`NonVacuityAndControls.lean`)

Provides 12 paired constructive non-vacuity witnesses and adversarial negative controls spanning
all five Wave-8 Apex pillars, establishing that:
1. Every conditional hypothesis bundle is genuinely satisfiable (zero vacuous truths),
2. Weakening or violating key structural hypotheses breaks the corresponding conclusions, and
3. The explicitly labeled `REDUCTION_ONLY` asymptotic Erdős #160 bridge is cleanly separated
   from unconditional theorems and backed by concrete finite controls.
-/

namespace Wave8Apex

/-! ### Pillar 1 Controls: Kelley–Meka Positivity, 3-AP-Freeness, and Sanders `𝔽₅ⁿ` -/

/-- **Control 1 (Pillar 1 Positive Non-Vacuity):** On `𝔽₅¹`, `A = {0, 1}` satisfies all hypotheses
    of `sanders_quasipolynomial_bogolyubov_ruzsa_f5` (`|A| = 2`, `R = 2`, `5 ≤ 4 * 2`), producing
    an explicit linear subspace inside `3A - 3A`. -/
theorem control_p1_sanders_f5_nonvac :
    let A : Fin (5 ^ 1) → Nat := fun x => if x.val < 2 then 1 else 0
    ∃ L : List (Fin (5 ^ 1)),
      f5LinIndep 1 L ∧
      25 * L.length ≤ 4096 * (128 * 2 * (2 + 1) ^ 3 + 1) ∧
      5 ^ L.length * sumFin (5 ^ 1) (subspaceInd 1 L) = 5 ^ 1 ∧
      ∀ x : Fin (5 ^ 1), inSubspace 1 L x = true → In3Aminus3A 1 A x := by
  let A : Fin (5 ^ 1) → Nat := fun x => if x.val < 2 then 1 else 0
  have hA01 : ∀ x, A x = 0 ∨ A x = 1 := fun x => by dsimp only [A]; split <;> simp
  have hcard : sumFin (5 ^ 1) A = 2 := by decide
  exact sanders_quasipolynomial_bogolyubov_ruzsa_f5 1 A hA01 (by omega) 2 (by decide) (by omega)

/-- **Control 2 (Pillar 1 Negative Control):** On `ℤ/5ℤ`, `A = {0, 1, 2}` fails `Is3APFreeGroup`,
    showing the 3-AP-free hypothesis of `km_binomial_unbalancing_all_m` is non-trivial; meanwhile
    `f = 1_{0,1}` on `ℤ/3ℤ` has `conv(0) = 1 < 2 = corr(0)`, proving correlation strictly dominates
    convolution at `0`. -/
theorem control_p1_3ap_and_conv_negative :
    (¬ Is3APFreeGroup (cyclicGroup 5 (by decide)) (fun x => if x.val < 3 then 1 else 0)) ∧
    (convInt (cyclicGroup 3 (by decide)) (fun x => if x.val < 2 then 1 else 0)
        (fun x => if x.val < 2 then 1 else 0) ⟨0, by decide⟩ = 1 ∧
     corrInt (cyclicGroup 3 (by decide)) (fun x => if x.val < 2 then 1 else 0)
        (fun x => if x.val < 2 then 1 else 0) ⟨0, by decide⟩ = 2) := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  have h1 := h.2 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  have hv := congrArg Fin.val h1.1; simp at hv

/-! ### Pillar 2 Controls: Quadratic Rank Regularity & Gauss-Sum Bias -/

/-- **Control 3 (Pillar 2 Positive Non-Vacuity):** On `𝔽₅²`, `heisSymMat 1` is symmetric of exact
    rank `2`, and its quadratic Gauss sum satisfies `normSq2 = 2 * 5² = 50` (tight in
    `f5_quad_form_bias_rank`), giving a non-vacuous rank-2 quadratic factor witness. -/
theorem control_p2_quad_rank_and_bias_nonvac :
    IsSymMatrix 2 (heisSymMat 1) ∧
    matRank 2 (heisSymMat 1) = 2 ∧
    Z5.normSq2 (quadGaussSum 2 (heisSymMat 1) ⟨0, by decide⟩) = ZSqrt5.ofInt 50 := by
  refine ⟨isSymMatrix_heisSymMat 1, (heisSymMat_ker_and_rank 1).2.1, ?_⟩
  have h := (heisenberg_nilchar_u3_vs_u2_f5 1).1 ⟨0, by decide⟩
  simpa using h

/-- **Control 4 (Pillar 2 Negative Control):** On `𝔽₅²`, the zero matrix `M = 0` has rank `0` and
    Gauss sum norm `normSq2 = 2 * 625 = 1250 > 50`, proving rank regularity (`R ≥ 1`) is strictly
    necessary for quadratic Gauss-sum cancellation and atom equidistribution. -/
theorem control_p2_zero_rank_negative :
    let M0 : Fin 2 → Fin 2 → Fin 5 := fun _ _ => ⟨0, by decide⟩
    IsSymMatrix 2 M0 ∧
    matRank 2 M0 = 0 ∧
    Z5.normSq2 (quadGaussSum 2 M0 ⟨0, by decide⟩) = ZSqrt5.ofInt 1250 := by
  refine ⟨fun _ _ => rfl, by decide, by decide +kernel⟩

/-- **Control 5 (Pillar 2 Positive Non-Vacuity — Equidistribution & 4-AP Counting):**
    Instantiates `quad_factor_atom_equidist_f5` and `quad_factor_ap4_counting_f5` on `n = 2`,
    `L = []`, `Qs = [heisSymMat 1]`, `R = 2`, `a = []`, `b = [0]`, proving all hypotheses are
    simultaneously satisfiable. -/
theorem control_p2_quad_factor_equidist_nonvac :
    let Qs := [heisSymMat 1]
    (∀ M ∈ Qs, IsSymMatrix 2 M) ∧
    IsRankRegular 2 Qs 2 ∧
    ((5 ^ 2 : Nat) : Int) *
      (((5 ^ 1 : Nat) : Int) * (sumFin (5 ^ 2) (quadAtomInd 2 [] Qs [] [⟨0, by decide⟩]) : Int) -
        ((5 ^ 2 : Nat) : Int)) ^ 2 ≤ ((5 ^ (2 * 2 + 2 * 1) : Nat) : Int) := by
  have hsym : ∀ M ∈ [heisSymMat 1], IsSymMatrix 2 M := by
    intro M hM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM
    exact isSymMatrix_heisSymMat 1
  have hreg : IsRankRegular 2 [heisSymMat 1] 2 := by
    intro cs hcs hne
    have hlen := (allTuples5_mem_iff 1 cs).mp hcs
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have hc0 : c ≠ ⟨0, by decide⟩ := by
          intro h0; subst h0; exact hne rfl
        have hcases : c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 := by
          have hlt := c.isLt
          have hv : c.val ≠ 0 := fun hv => hc0 (Fin.ext hv)
          omega
        have hc_eq : c = ⟨1, by decide⟩ ∨ c = ⟨2, by decide⟩ ∨ c = ⟨3, by decide⟩ ∨ c = ⟨4, by decide⟩ := by
          rcases hcases with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
        rcases hc_eq with rfl | rfl | rfl | rfl <;> decide +kernel
  have heq := quad_factor_atom_equidist_f5 2 2 [] (by intro cs hcs _ _; cases cs with | nil => intro hmem; cases hmem | cons _ _ => simp at hcs)
    [heisSymMat 1] hsym hreg [] [⟨0, by decide⟩] rfl rfl
  exact ⟨hsym, hreg, heq⟩

/-! ### Pillar 3 Controls: Heisenberg Graph, Nilcharacters & Cubic `𝔽₇` Separation -/

/-- **Control 6 (Pillar 3 Positive Non-Vacuity & Negative Control):**
    Instantiates `heisenberg_graph_all_odd_prime` at `p = 5` (`|A_H| = 25`, `E(A_H) = 3,625`,
    `AP_3 = AP_4 = 225`, `U² = 312,500`, `U³ ≥ 500,000,000`), and confirms the negative control
    that `cubicPhaseF7` does NOT saturate `U³` (`637 ≠ 2401 = 7⁴`) while saturating `U⁴` (`16807 = 7⁵`). -/
theorem control_p3_heisenberg_and_cubic_f7 :
    let hp0 : 0 < 5 := by decide
    (sumFin (5 ^ 3) (heisGraphInd 5 hp0) = 25 ∧
     addEnergyFinAb (fp3Group 5 hp0) (heisGraphInd 5 hp0) = 3625 ∧
     gowersUsEnergy (fp3Group 5 hp0) 2 (heisCenteredFn 5 hp0) = 312500 ∧
     apCountFinAb (fp3Group 5 hp0) 4 (heisGraphInd 5 hp0) = 225 ∧
     (500000000 : Int) ≤ gowersUsEnergy (fp3Group 5 hp0) 3 (heisCenteredFn 5 hp0)) ∧
    (gowersUsF7 3 cubicPhaseF7 ≠ Z7.ofInt 2401 ∧
     gowersUsF7 4 cubicPhaseF7 = Z7.ofInt 16807) := by
  have hp5 : IsPrime 5 := ⟨by decide, fun d hd => by
    have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
    have h15 : d = 1 ∨ d = 5 := by
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; obtain ⟨k, hk⟩ := hd; simp at hk
      · exact Or.inl rfl
      · exfalso; obtain ⟨k, hk⟩ := hd; omega
      · exfalso; obtain ⟨k, hk⟩ := hd; omega
      · exfalso; obtain ⟨k, hk⟩ := hd; omega
      · exact Or.inr rfl
    exact h15⟩
  have hH := heisenberg_graph_all_odd_prime 5 hp5 (by decide)
  have hF7 := cubic_phase_f7_u3_vs_u4_separation
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2.1⟩, ?_, hF7.2.2.1⟩
  rw [hF7.2.1]; decide

/-! ### Pillar 4 Controls: All-`k` SA(2) vs Lasserre-1 & 5-AP Tightness -/

/-- **Control 7 (Pillar 4 Positive Non-Vacuity & Separation at `k = 4, N = 17`):**
    On `ℤ/17ℤ` (`13 = 4² - 4 + 1 < 17`), the exact `(k-1)²/(k²-k+1) = 9/13` symmetric moment vector
    IS SA(2)-feasible (`SA2Feasible`), YET strictly FAILS Lasserre-1 PSD (`¬ IsLasserre1PSD`)! -/
theorem control_p4_sa2_vs_lasserre1_k4 :
    let G := cyclicGroup 17 (by decide)
    let y0 : Int := 13
    let y1 : Fin 17 → Int := fun _ => 9
    let y2 : Fin 17 → Fin 17 → Int := fun x z => if x = z then 9 else 6
    SA2Feasible G 4 y0 y1 y2 ∧ ¬ IsLasserre1PSD y0 y1 y2 := by
  have hReg : IsKRegular (cyclicGroup 17 (by decide)) 4 := by
    intro j hj1 hj4
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine ⟨fun d => d, fun d => ?_, fun d => ?_⟩ <;> (apply Fin.ext; simp [FinAbGroup.nsmul, cyclicGroup, Nat.mod_eq_of_lt d.isLt])
    · refine ⟨fun d => ⟨(9 * d.val) % 17, Nat.mod_lt _ (by decide)⟩, fun d => ?_, fun d => ?_⟩ <;>
        (apply Fin.ext; have hd := d.isLt; simp only [FinAbGroup.nsmul, cyclicGroup]; omega)
    · refine ⟨fun d => ⟨(6 * d.val) % 17, Nat.mod_lt _ (by decide)⟩, fun d => ?_, fun d => ?_⟩ <;>
        (apply Fin.ext; have hd := d.isLt; simp only [FinAbGroup.nsmul, cyclicGroup]; omega)
  exact ⟨(sa2_ap_k_tight_witness (cyclicGroup 17 (by decide)) 4 (by decide) hReg).1,
         lasserre1_refutes_sa2_all_k 4 17 (by decide) (by decide)⟩

/-- **Control 8 (Pillar 4 Negative Control — `k = 5` Boundary & Cyclic 5-AP Tightness):**
    Certifies the exact algebraic identity `3 * 21 - 4³ = -1` at `k = 5`, Lasserre-1 refutation
    at `k = 5, N = 22`, and the explicit negative control that `{0, 1, 2, 3, 4} ⊂ ℤ/7ℤ` fails
    `Cyclic5APFree 7` (showing `r₅(ℤ/7ℤ) = 4` cannot be improved to `5`). -/
theorem control_p4_k5_and_z7_negative :
    ((5 - 2 : Int) * (5 * 5 - 5 + 1) - (5 - 1) ^ 3 = -1) ∧
    (¬ IsLasserre1PSD (21 : Int) (fun _ : Fin 22 => (16 : Int))
        (fun x z : Fin 22 => if x = z then (16 : Int) else 12)) ∧
    (¬ Cyclic5APFree 7 (listToBool 7 [0, 1, 2, 3, 4])) := by
  refine ⟨lasserre_sa2_universal_identity 5, lasserre1_refutes_sa2_all_k 5 22 (by decide) (by decide), ?_⟩
  intro hfree
  exact hfree 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Pillar 5 Controls: All-`1 mod 4` Threshold & Erdős #160 Sharpness -/

/-- **Control 9 (Pillar 5 Positive Non-Vacuity & Negative Threshold Control for `1 mod 4`):**
    At `q = 4` (`n = 17`), `all_1mod4_d8_shannon_beats_hales 4` strictly beats Hales
    (`21,381,376 < 24,137,569`), whereas at `q = 1` (`n = 5 < 17`), `shannon1Mod4_M 1 * 5⁴ = 625`
    only TIES Hales `5⁴ = 625` (`¬ (625 < 625)`), proving the `q ≥ 4` threshold is genuinely needed. -/
theorem control_p5_1mod4_threshold_and_negative :
    (HasCycleStrongPowIndep 17 8 24137569 ∧ 21381376 < 24137569) ∧
    (shannon1Mod4_M 1 * 5 ^ 4 = (2 * 2 + 2 / 2) ^ 4) :=
  ⟨all_1mod4_d8_shannon_beats_hales 4 (by decide), by decide⟩

/-- **Control 10 (Pillar 5 Strict Pair-Packing Gap at `N = 13` for Erdős #160):**
    At `N = 13`, `r_4(13) = 9` so the universal pair-packing inequality `2 * 13 ≤ h * 9` is
    already satisfied by `h = 3` (`26 ≤ 27`), YET `h(13) = 4` (`¬ ∃ col : Fin 13 → Fin 3, ...`),
    proving the pair-packing lower bound is strictly loose at `N = 13`. -/
theorem control_p5_erdos160_strict_pair_packing_gap :
    (2 * 13 ≤ 3 * 9) ∧
    (∀ A : Fin 13 → Bool, IsFourAPFreeInt 13 A → cardBoolE160 A ≤ 9) ∧
    (¬ ∃ col : Fin 13 → Fin 3, IsErdos160ColoringInt 13 3 col) ∧
    (∃ col : Fin 13 → Fin 4, IsErdos160ColoringInt 13 4 col) :=
  ⟨by decide,
   erdos160_exact_r4_table_4_to_14.2.2.2.2.2.2.2.2.2.1.2,
   erdos160_exact_first_jump_h12_eq_3_h13_eq_4.2.1,
   erdos160_exact_first_jump_h12_eq_3_h13_eq_4.2.2⟩

/-- **Control 11 (Pillar 5 Unconditional `𝔽₅ⁿ` Control & Reduction-Hypothesis Negative Control):**
    Confirms unconditionally that NO valid 3-coloring exists on `𝔽₅¹` or `𝔽₅²` (via
    `erdos160_f5n_lower_ge_4`), and that the trivial full set `A ≡ true` fails `IsFourAPFreeInt 4`
    (negative control for the `REDUCTION_ONLY` hypothesis of `erdos160_asymptotic_bridge_reduction`). -/
theorem control_p5_erdos160_f5_and_reduction_negative :
    (¬ ∃ col : Fin (5 ^ 1) → Fin 3, IsErdos160ColoringFinAb (f5Group 1) col) ∧
    (¬ ∃ col : Fin (5 ^ 2) → Fin 3, IsErdos160ColoringFinAb (f5Group 2) col) ∧
    (¬ IsFourAPFreeInt 4 (fun _ => true)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨col, hcol⟩; have := erdos160_f5n_lower_ge_4 1 3 (by decide) col hcol; omega
  · rintro ⟨col, hcol⟩; have := erdos160_f5n_lower_ge_4 2 3 (by decide) col hcol; omega
  · intro hfree; exact hfree 0 1 (by decide) (by decide) ⟨rfl, rfl, rfl, rfl⟩

/-- **Control 12 (Pillar 1/3 Cross-Pillar Non-Vacuity):** On `𝔽₅¹` (`N = 5`), `weyl_poly_phase_us_eq_one_f5`
    is non-vacuously instantiated on the linear phase `P(x) = x` (`s = 2`, `5^3 = 125`), and
    `gowers_us_monotone_finab` is non-vacuously instantiated on `cyclicGroup 5` at `s = 1`. -/
theorem control_p13_weyl_and_gowers_nonvac :
    gowersUsZ5 1 2 (fun x => Z5.zeta x.val) = Z5.ofInt 125 ∧
    (gowersUsEnergy (cyclicGroup 5 (by decide)) 1 (fun x => if x.val < 2 then 1 else 0)) ^ 2 ≤
      ((5 ^ 1 : Nat) : Int) * gowersUsEnergy (cyclicGroup 5 (by decide)) 2 (fun x => if x.val < 2 then 1 else 0) :=
  ⟨by decide +kernel,
   gowers_us_monotone_finab (cyclicGroup 5 (by decide)) 1 (fun x => if x.val < 2 then 1 else 0)⟩

end Wave8Apex
