-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave8Apex.Core
import Wave8Apex.KelleyMekaAndSandersF5
import Wave8Apex.GreenTaoF5QuadraticFactors
import Wave8Apex.WeylNilBohrAndHigherGowers
import Wave8Apex.AllKSA2LasserreAnd5APExtremals
import Wave8Apex.ShannonAll1Mod4AndErdos160

/-!
# Palomar Challenge Specification Interface (`Challenge.lean`)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

Declares 15 self-contained zero-Mathlib pure-`Prop` crown challenge suites (`C1`–`C15`, three
per pillar) covering all five Wave-8 Apex pillars, discharged in `Solution.lean` and audited
by `VerifyAxioms.lean` and `lake env leanchecker --fresh Solution`.
-/

namespace Challenge

open Wave8Apex

/-- Crown C1 (Pillar 1a — Kelley–Meka Weighted Positivity, Convolution Dominance & All-`m` Unbalancing). -/
def C1_KM_Positivity_And_AllM_Unbalancing : Prop :=
  (∀ {N : Nat} (G : FinAbGroup N) (w f : Fin N → Int) (k : Nat),
    0 ≤ sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k)) ∧
  (∀ {N : Nat} (_hN : 0 < N) (G : FinAbGroup N) (f : Fin N → Int) (k : Nat),
    -(sumFinInt N (fun d => (corrInt G f f d) ^ k)) ≤ sumFinInt N (fun z => (convInt G f f z) ^ k) ∧
    sumFinInt N (fun z => (convInt G f f z) ^ k) ≤ sumFinInt N (fun d => (corrInt G f f d) ^ k)) ∧
  (∀ {N : Nat} (_hN : 0 < N) (G : FinAbGroup N) (_hHalf : HasHalving G)
      (A : Fin N → Nat) (_h3ap : Is3APFreeGroup G A) (m : Nat) (_hm : 1 ≤ m)
      (_hDense : 2 * N ≤ (sumFin N A) ^ 2) (_hScale : N ≤ 2 ^ m * sumFin N A),
    9 ^ (8 * m) * N * (sumFin N A) ^ (16 * m) ≤
    8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) ∧
  (∀ {N : Nat} (_hN : 0 < N) (G : FinAbGroup N) (_hHalf : HasHalving G)
      (A : Fin N → Nat) (_h3ap : Is3APFreeGroup G A) (m : Nat) (_hm : 2 ≤ m)
      (_hDense : 2 * N ≤ (sumFin N A) ^ 2) (_hScale : N ≤ 2 ^ m * sumFin N A),
    let S : Fin N → Nat := fun d => if 17 * (sumFin N A) ^ 2 ≤ 16 * N * corrNat G A A d then 1 else 0
    18 ^ (8 * m) * N * (sumFin N A) ^ (16 * m) ≤
    2 * sumFin N S * (16 * N * sumFin N A) ^ (8 * m))

/-- Crown C2 (Pillar 1b — Exact Integer Khintchine & Croot–Sisask `L^{2m}` Almost-Periodicity on `FinAbGroup`). -/
def C2_Khintchine_And_CrootSisask_FinAb : Prop :=
  (∀ (xs : List Int) (m : Nat),
    sumInt (signLists xs.length) (fun ε => (dotInt ε xs) ^ (2 * m)) ≤
    (2 ^ xs.length : Int) * (doubleFact m : Int) * (sumSqList xs) ^ m) ∧
  (∀ {N : Nat} (_hN : 0 < N) (G : FinAbGroup N) (U S : Fin N → Nat)
      (_hU01 : ∀ x, U x = 0 ∨ U x = 1) (_hS01 : ∀ x, S x = 0 ∨ S x = 1)
      (_hSpos : 0 < sumFin N S) (k m : Nat) (_hk : 1 ≤ k) (_hm : 1 ≤ m),
    ∃ T : Fin N → Nat,
      (∀ t, T t = 0 ∨ T t = 1) ∧
      (∀ t, T t = 1 → S t = 1) ∧
      (sumFin N S) ^ k ≤ 2 * sumFin N T * N ^ (k - 1) ∧
      ∀ t₁ t₂ : Fin N, T t₁ = 1 → T t₂ = 1 →
        (k : Int) ^ (2 * m) * csShiftError G U S m (G.sub t₁ t₂) ≤
        (2 ^ (2 * m + 1) : Int) * (N : Int) * (doubleFact m : Int) *
          (4 * (k : Int) * (sumFin N S : Int) ^ 2) ^ m)

/-- Crown C3 (Pillar 1c — Chang Spectral Theorem, KM Spectral Increment & Sanders Bogolyubov–Ruzsa on `𝔽₅ⁿ`). -/
def C3_Chang_KM_DensityInc_And_Sanders_F5 : Prop :=
  (∀ (n : Nat) (A : Fin (5 ^ n) → Nat),
    (∀ x, A x = 0 ∨ A x = 1) → 0 < sumFin (5 ^ n) A →
    ∀ (R : Nat), 1 ≤ R → 5 ^ n ≤ 2 ^ R * sumFin (5 ^ n) A →
    ∀ (num den : Nat), 1 ≤ num → 1 ≤ den →
    ∀ (L : List (Fin (5 ^ n))), f5LinIndep n L →
    (∀ r ∈ L, inLargeSpecF5 n A num den r) →
    25 * num ^ 2 * L.length ≤ 1024 * R * den ^ 2) ∧
  (∀ (n : Nat) (A B : Fin (5 ^ n) → Nat),
    (∀ x, A x = 0 ∨ A x = 1) → (∀ x, B x = 0 ∨ B x = 1) →
    0 < sumFin (5 ^ n) A → 0 < sumFin (5 ^ n) B →
    ∀ (RB : Nat), 1 ≤ RB → 5 ^ n ≤ 2 ^ RB * sumFin (5 ^ n) B →
    ∀ (p num den : Nat), 1 ≤ p → 1 ≤ num → 1 ≤ den →
    2 * den * 5 ^ n ≤ 4 ^ p * num * sumFin (5 ^ n) A →
    ((den + num : Nat) : Int) * (sumFin (5 ^ n) A : Int) ^ 2 * (sumFin (5 ^ n) B : Int) ^ (2 * p) ≤
      (den : Int) * ((5 ^ n : Nat) : Int) *
        sumFinInt (5 ^ n) (fun d =>
          corrInt (f5Group n) (fun x => (A x : Int)) (fun x => (A x : Int)) d *
          corrPowF5 n (fun x => (B x : Int)) p d) →
    ∃ (L : List (Fin (5 ^ n))) (x : Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * RB ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      A x = 1 ∧
      (2 * den + num) * sumFin (5 ^ n) A * sumFin (5 ^ n) (subspaceInd n L) ≤
      2 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) ∧
  (∀ (n : Nat) (A : Fin (5 ^ n) → Nat),
    (∀ x, A x = 0 ∨ A x = 1) → 0 < sumFin (5 ^ n) A →
    ∀ (R : Nat), 1 ≤ R → 5 ^ n ≤ 2 ^ R * sumFin (5 ^ n) A →
    ∃ L : List (Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1) ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      ∀ x : Fin (5 ^ n), inSubspace n L x = true → In3Aminus3A n A x)

/-- Crown C4 (Pillar 2a — `𝔽₅ⁿ` Quadratic Gauss-Sum Bias & Factor Rank Regularization). -/
def C4_QuadForm_Bias_And_Rank_Regularize_F5 : Prop :=
  (∀ (n : Nat) (M : Fin n → Fin n → Fin 5), IsSymMatrix n M →
    ∀ (r : Fin (5 ^ n)),
      ZSqrt5.le
        (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ matRank n M : Nat) : Int)) (Z5.normSq2 (quadGaussSum n M r)))
        (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int)))) ∧
  (∀ (n R d2 : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5)),
    Qs.length = d2 → (∀ M ∈ Qs, IsSymMatrix n M) →
    ∃ (L' : List (Fin (5 ^ n))) (Qs' : List (Fin n → Fin n → Fin 5)),
      (∀ M ∈ Qs', IsSymMatrix n M) ∧
      IsRankRegular n Qs' R ∧
      Qs'.length ≤ Qs.length ∧
      L'.length ≤ L.length + Qs.length * R ∧
      QuadFactorRefines n L' Qs' L Qs)

/-- Crown C5 (Pillar 2b — Rank-Regular Quadratic Factor Atom Equidistribution & 4-AP Counting on `𝔽₅ⁿ`). -/
def C5_QuadFactor_Equidist_And_AP4_Counting_F5 : Prop :=
  (∀ (n R : Nat) (L : List (Fin (5 ^ n))), f5LinIndep n L →
    ∀ (Qs : List (Fin n → Fin n → Fin 5)), (∀ M ∈ Qs, IsSymMatrix n M) →
    IsRankRegular n Qs R →
    ∀ (a b : List (Fin 5)), a.length = L.length → b.length = Qs.length →
    ((5 ^ R : Nat) : Int) *
      (((5 ^ (L.length + Qs.length) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
        ((5 ^ n : Nat) : Int)) ^ 2 ≤
    ((5 ^ (2 * n + 2 * (L.length + Qs.length)) : Nat) : Int)) ∧
  (∀ (n R : Nat) (L : List (Fin (5 ^ n))), f5LinIndep n L →
    ∀ (Qs : List (Fin n → Fin n → Fin 5)), (∀ M ∈ Qs, IsSymMatrix n M) →
    IsRankRegular n Qs R →
    ∀ (a b : List (Fin 5)), a.length = L.length → b.length = Qs.length →
    ((5 ^ R : Nat) : Int) *
      (((5 ^ (2 * L.length + 3 * Qs.length) : Nat) : Int) * (quadAtomAP4Count n L Qs a b : Int) -
        ((5 ^ (2 * n) : Nat) : Int)) ^ 2 ≤
    ((5 ^ (4 * n + 4 * L.length + 6 * Qs.length) : Nat) : Int))

/-- Crown C6 (Pillar 2c — `U³` Derivative-Fourier Energy, Ruzsa–Freiman & Quadratic Phase Density Increment on `𝔽₅ⁿ`). -/
def C6_GowersU3_Energy_RuzsaFreiman_And_QuadInc_F5 : Prop :=
  (∀ (n : Nat) (f : Fin (5 ^ n) → Int),
    ZSqrt5.sumList (List.finRange (5 ^ n)) (fun h =>
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
        ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
          (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))) =
    ZSqrt5.ofInt (4 * ((5 ^ n : Nat) : Int) * gowersU3F5 n f)) ∧
  (∀ (n : Nat) (f : Fin (5 ^ n) → Int), (∀ x, -(1 : Int) ≤ f x ∧ f x ≤ 1) →
    ∀ (num den R : Nat), 1 ≤ num → 1 ≤ den → 1 ≤ R → 2 * den ≤ 2 ^ R * num →
    (num : Int) * ((5 ^ (4 * n) : Nat) : Int) ≤ (den : Int) * gowersU3F5 n f →
    let H : Fin (5 ^ n) → Nat := fun h => if hasLargeDerivFourierF5 n num den f h then 1 else 0
    let ξ := extractDerivPhaseF5 n num den f
    num * 5 ^ n ≤ 2 * den * sumFin (5 ^ n) H ∧
    num ^ 8 * 5 ^ (3 * n) ≤ 256 * den ^ 8 * phaseGraphEnergyF5 n H ξ ∧
    ∃ L : List (Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1) ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      ∀ v : Fin (5 ^ n), inSubspace n L v = true → In3Aminus3A n H v) ∧
  (∀ (n R : Nat) (A : Fin (5 ^ n) → Nat), (∀ x, A x = 0 ∨ A x = 1) → 0 < sumFin (5 ^ n) A →
    ∀ (M : Fin n → Fin n → Fin 5), IsSymMatrix n M → ∀ (r : Fin (5 ^ n)) (num den : Nat),
    1 ≤ num → 1 ≤ den →
    ZSqrt5.le
      (ZSqrt5.ofInt (2 * (num : Int) ^ 2 * (((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) A : Int)) ^ 2))
      (ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) ^ 2))
        (Z5.normSq2 (Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.ofInt (((5 ^ n : Nat) : Int) * (A x : Int) - (sumFin (5 ^ n) A : Int)) *
            Z5.zeta (evalQuad n M x + f5Dot n r x))))) →
    let cardA := sumFin (5 ^ n) A
    let levelInd : Fin 5 → Fin (5 ^ n) → Nat := fun t x =>
      if (evalQuad n M x + f5Dot n r x) % 5 = t.val then 1 else 0
    (∃ t : Fin 5,
      ((num * 5 ^ n * cardA : Nat) : Int) ≤
      10 * (den : Int) * (((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) (fun x => A x * levelInd t x) : Int) -
        (cardA : Int) * (sumFin (5 ^ n) (levelInd t) : Int))) ∧
    (R ≤ matRank n M ∨
      ∃ (L' : List (Fin (5 ^ n))) (x0 : Fin (5 ^ n)),
        f5LinIndep n L' ∧ L'.length ≤ R ∧
        5 ^ L'.length * sumFin (5 ^ n) (subspaceInd n L') = 5 ^ n ∧
        (10 * den + num) * cardA * sumFin (5 ^ n) (subspaceInd n L') ≤
        10 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A (f5Add n x0 y) * subspaceInd n L' y)))

/-- Crown C7 (Pillar 3a — All-Order Gowers Monotonicity, Weyl Differencing & All-`k` Generalized von Neumann). -/
def C7_AllOrder_Gowers_Weyl_And_GvN_AllK : Prop :=
  (∀ {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int),
    (gowersUsEnergy G s f) ^ 2 ≤ ((N ^ s : Nat) : Int) * gowersUsEnergy G (s + 1) f) ∧
  (∀ {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (s : Nat), 1 ≤ s →
    (sumFinInt N f) ^ (2 ^ s) ≤ ((N ^ (2 ^ s - s - 1) : Nat) : Int) * gowersUsEnergy G s f) ∧
  (∀ (n s : Nat) (P : Fin (5 ^ n) → Nat),
    (∀ (x : Fin (5 ^ n)) (hs : List (Fin (5 ^ n))), hs.length = s → iterAddDiffF5 n P x hs = 0) →
    gowersUsZ5 n s (fun x => Z5.zeta (P x)) = Z5.ofInt (((5 ^ ((s + 1) * n) : Nat) : Int))) ∧
  (∀ {N : Nat} (G : FinAbGroup N) (k : Nat) (_hk : 2 ≤ k),
    (∀ m : Nat, 1 ≤ m → m < k → HasInvMul G m) →
    ∀ (fs : Fin k → Fin N → Int),
    (∀ (j : Fin k), j.val + 1 < k → ∀ x, -(1 : Int) ≤ fs j x ∧ fs j x ≤ 1) →
    (linFormSum G (apLinFormList k fs)) ^ (2 ^ (k - 1)) ≤
    ((N ^ (2 ^ k - k) : Nat) : Int) * gowersUsEnergy G (k - 1) (fs ⟨k - 1, by omega⟩))

/-- Crown C8 (Pillar 3b — Infinite `𝔽₅^{2m}` Heisenberg Nilcharacter & All-Odd-Prime `Heis₃(𝔽_p)` Graph). -/
def C8_Heisenberg_NilChar_And_Graph_AllOddPrime : Prop :=
  (∀ m : Nat,
    (∀ r : Fin (5 ^ (2 * m)),
      Z5.normSq2 (quadGaussSum (2 * m) (heisSymMat m) r) = ZSqrt5.ofInt (2 * ((5 ^ (2 * m) : Nat) : Int))) ∧
    gowersUsZ5 (2 * m) 2 (heisNilChar m) = Z5.ofInt (((5 ^ (4 * m) : Nat) : Int)) ∧
    gowersUsZ5 (2 * m) 3 (heisNilChar m) = Z5.ofInt (((5 ^ (8 * m) : Nat) : Int))) ∧
  (∀ (p : Nat), IsPrime p → (_hodd : 3 ≤ p) →
    let hp0 : 0 < p := by omega
    let G := fp3Group p hp0
    let A := heisGraphInd p hp0
    let f := heisCenteredFn p hp0
    sumFin (p ^ 3) A = p ^ 2 ∧
    addEnergyFinAb G A = p ^ 5 + p ^ 4 - p ^ 3 ∧
    gowersUsEnergy G 2 f = ((p ^ 7 * (p - 1) : Nat) : Int) ∧
    apCountFinAb G 3 A = p ^ 2 * (2 * p - 1) ∧
    apCountFinAb G 4 A = p ^ 2 * (2 * p - 1) ∧
    ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) ≤ gowersUsEnergy G 3 f ∧
    (5 ≤ p → (((p - 1) * (2 * p - 1)) ^ 8 : Nat) ≤ (p ^ 20 : Int) * gowersUsEnergy G 3 f))

/-- Crown C9 (Pillar 3c — Exact Cubic 4th-Difference Annihilation & Pure-Kernel `𝔽₇` `U³` vs `U⁴` Separation). -/
def C9_Cubic_FourthDiff_And_F7_U3_vs_U4 : Prop :=
  (∀ x d h1 h2 h3 h4 : Int,
    ((x ^ 3 - (x + h1) ^ 3 - (x + h2) ^ 3 - (x + h3) ^ 3 +
      (x + h1 + h2) ^ 3 + (x + h1 + h3) ^ 3 + (x + h2 + h3) ^ 3 - (x + h1 + h2 + h3) ^ 3) -
     ((x + h4) ^ 3 - (x + h4 + h1) ^ 3 - (x + h4 + h2) ^ 3 - (x + h4 + h3) ^ 3 +
      (x + h4 + h1 + h2) ^ 3 + (x + h4 + h1 + h3) ^ 3 + (x + h4 + h2 + h3) ^ 3 - (x + h4 + h1 + h2 + h3) ^ 3) = 0) ∧
    (x ^ 3 - 4 * (x + d) ^ 3 + 6 * (x + 2 * d) ^ 3 - 4 * (x + 3 * d) ^ 3 + (x + 4 * d) ^ 3 = 0)) ∧
  (gowersUsF7 2 cubicPhaseF7 = Z7.ofInt 91 ∧
   gowersUsF7 3 cubicPhaseF7 = Z7.ofInt 637 ∧
   gowersUsF7 4 cubicPhaseF7 = Z7.ofInt 16807 ∧
   ap5QuarticCorrF7 cubicPhaseF7 = Z7.ofInt 49)

/-- Crown C10 (Pillar 4a — Universal All-`k` Sherali–Adams Round-2 `((k-1)²/(k²-k+1))` Bound & Tight Witness). -/
def C10_AllK_SA2_Upper_And_Tight_Witness : Prop :=
  (∀ {N : Nat} (G : FinAbGroup N) (k : Nat), 3 ≤ k → k < N → IsKRegular G k →
    ∀ (y0 : Int) (y1 : Fin N → Int) (y2 : Fin N → Fin N → Int),
    SA2Feasible G k y0 y1 y2 →
    ((k * k - k + 1 : Nat) : Int) * sumFinInt N y1 ≤ ((k - 1 : Nat) : Int) ^ 2 * (N : Int) * y0) ∧
  (∀ {N : Nat} (G : FinAbGroup N) (k : Nat), 3 ≤ k → IsKRegular G k →
    let y0 : Int := ((k * k - k + 1 : Nat) : Int)
    let y1 : Fin N → Int := fun _ => ((k - 1 : Nat) : Int) ^ 2
    let y2 : Fin N → Fin N → Int := fun x z =>
      if x = z then ((k - 1 : Nat) : Int) ^ 2 else ((k - 2 : Nat) : Int) * ((k - 1 : Nat) : Int)
    SA2Feasible G k y0 y1 y2 ∧
    ((k * k - k + 1 : Nat) : Int) * sumFinInt N y1 = ((k - 1 : Nat) : Int) ^ 2 * (N : Int) * y0)

/-- Crown C11 (Pillar 4b — Universal All-`k` Lasserre-1 Refutation of SA(2), `((k-2)N+1)/(k-1)` Bound & Deg-4 Energy). -/
def C11_Lasserre1_Universal_Refutation_And_Deg4 : Prop :=
  (∀ k : Int, (k - 2) * (k * k - k + 1) - (k - 1) ^ 3 = -1) ∧
  (∀ (k N : Nat), 3 ≤ k → k * k - k + 1 < N →
    let y0 : Int := ((k * k - k + 1 : Nat) : Int)
    let y1 : Fin N → Int := fun _ => ((k - 1 : Nat) : Int) ^ 2
    let y2 : Fin N → Fin N → Int := fun x z =>
      if x = z then ((k - 1 : Nat) : Int) ^ 2 else ((k - 2 : Nat) : Int) * ((k - 1 : Nat) : Int)
    ¬ IsLasserre1PSD y0 y1 y2) ∧
  (∀ {N : Nat} (G : FinAbGroup N) (k : Nat), 3 ≤ k → 2 ≤ N → IsKRegular G k →
    ∀ (y0 : Int) (y1 : Fin N → Int) (y2 : Fin N → Fin N → Int),
    SA2Feasible G k y0 y1 y2 → IsLasserre1PSD y0 y1 y2 →
    ((k - 1 : Nat) : Int) * sumFinInt N y1 ≤ (((k - 2 : Nat) : Int) * (N : Int) + 1) * y0) ∧
  (∀ {N : Nat} (_G : FinAbGroup N) (y0 : Int), 0 < y0 →
    ∀ (e1 : Fin N → Int) (e2 : Fin N → Fin N → Int),
    (∀ (c0 : Int) (c : Fin N → Int),
      0 ≤ c0 ^ 2 * y0 + 2 * c0 * sumFinInt N (fun d => c d * e1 d) +
          sumFinInt N (fun d₁ => sumFinInt N (fun d₂ => c d₁ * c d₂ * e2 d₁ d₂))) →
    (∀ d₁ d₂ : Fin N, d₁ ≠ d₂ → e2 d₁ d₂ = 0) →
    (sumFinInt N e1) ^ 2 ≤ (N : Int) * y0 * sumFinInt N (fun d => e2 d d))

/-- Crown C12 (Pillar 4c — Pure-Kernel Cyclic `r₅(ℤ/5..13ℤ)`, Integer 5-AP Shockwaves & Off-Diagonal 5-AP Overtake). -/
def C12_PureKernel_5AP_Cyclic_Shockwave_And_OffDiag : Prop :=
  ((∀ A : Fin 5 → Bool, Cyclic5APFree 5 A → cardBool 5 A ≤ 4) ∧
   (∀ A : Fin 6 → Bool, Cyclic5APFree 6 A → cardBool 6 A ≤ 4) ∧
   (∀ A : Fin 7 → Bool, Cyclic5APFree 7 A → cardBool 7 A ≤ 4) ∧
   (∀ A : Fin 8 → Bool, Cyclic5APFree 8 A → cardBool 8 A ≤ 6) ∧
   (∀ A : Fin 9 → Bool, Cyclic5APFree 9 A → cardBool 9 A ≤ 6) ∧
   (∀ A : Fin 10 → Bool, Cyclic5APFree 10 A → cardBool 10 A ≤ 8) ∧
   (∀ A : Fin 11 → Bool, Cyclic5APFree 11 A → cardBool 11 A ≤ 6) ∧
   (∀ A : Fin 12 → Bool, Cyclic5APFree 12 A → cardBool 12 A ≤ 8) ∧
   (∀ A : Fin 13 → Bool, Cyclic5APFree 13 A → cardBool 13 A ≤ 7)) ∧
  ((∃ A : Fin 5 → Bool, cardBool 5 A = 4 ∧ Cyclic5APFree 5 A) ∧
   (∃ A : Fin 7 → Bool, cardBool 7 A = 4 ∧ Cyclic5APFree 7 A) ∧
   (∃ A : Fin 10 → Bool, cardBool 10 A = 8 ∧ Cyclic5APFree 10 A) ∧
   (∃ A : Fin 11 → Bool, cardBool 11 A = 6 ∧ Cyclic5APFree 11 A) ∧
   (∃ A : Fin 12 → Bool, cardBool 12 A = 8 ∧ Cyclic5APFree 12 A) ∧
   (∃ A : Fin 13 → Bool, cardBool 13 A = 7 ∧ Cyclic5APFree 13 A)) ∧
  ((∀ A : Fin 9 → Bool, 9 ≤ cardBool 9 A → 6 ≤ int5APCountBool 9 A) ∧
   (∀ A : Fin 10 → Bool, 9 ≤ cardBool 10 A → 2 ≤ int5APCountBool 10 A) ∧
   (∀ A : Fin 14 → Bool, 13 ≤ cardBool 14 A → 9 ≤ int5APCountBool 14 A)) ∧
  (∃ A₀ A₁ A₂ A₃ A₄ : Fin 7 → Bool,
    OffDiag5APFree 7 A₀ A₁ A₂ A₃ A₄ ∧
    cardBool 7 A₀ * cardBool 7 A₁ * cardBool 7 A₂ * cardBool 7 A₃ * cardBool 7 A₄ = 2268 ∧
    cardBool 7 A₀ + cardBool 7 A₁ + cardBool 7 A₂ + cardBool 7 A₃ + cardBool 7 A₄ = 25 ∧
    4 ^ 5 < cardBool 7 A₀ * cardBool 7 A₁ * cardBool 7 A₂ * cardBool 7 A₃ * cardBool 7 A₄)

/-- Crown C13 (Pillar 5a — Unified ALL-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8` Shannon Capacity Closure & Sharpened `C_105`). -/
def C13_Unified_All_1Mod4_D8_Shannon_Beats_Hales : Prop :=
  (∀ m : Nat, 2 ≤ m → HasCycleStrongPowIndep (2 * m + 1) 8 ((m * m + m / 2) ^ 4)) ∧
  (∀ q : Nat, 4 ≤ q →
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧ (m * m + m / 2) ^ 4 < M * n ^ 4) ∧
  (HasCycleStrongPowIndep 105 8 56577561665625 ∧
   52369753332653 ^ 8 ≤ 56577561665625 * (10 ^ 12) ^ 8 ∧
   56577440115000 < 56577561665625)

/-- Crown C14 (Pillar 5b — Eight Consecutive New `D = 8` Shannon Records `C_115..C_129`, Shattering 294.9T). -/
def C14_Eight_New_Shannon_Records_C115_to_C129 : Prop :=
  (HasCycleStrongPowIndep 115 8 113339977515625 ∧ 57121274675864 ^ 8 ≤ 113339977515625 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 117 8 134791705234836 ∧ 58372446519805 ^ 8 ≤ 134791705234836 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 119 8 149135071708490 ∧ 59114969986172 ^ 8 ≤ 149135071708490 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 121 8 176439223668862 ∧ 60370447107282 ^ 8 ≤ 176439223668862 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 123 8 194678388069345 ∧ 61117378482626 ^ 8 ≤ 194678388069345 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 125 8 228942871093750 ∧ 62368584940927 ^ 8 ≤ 228942871093750 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 127 8 251950605097782 ∧ 63119627280731 ^ 8 ≤ 251950605097782 * (10 ^ 12) ^ 8) ∧
  (HasCycleStrongPowIndep 129 8 294929514414144 ∧ 64374634975943 ^ 8 ≤ 294929514414144 * (10 ^ 12) ^ 8)

/-- Crown C15 (Pillar 5c — Erdős #160 Pair-Packing, Exact `r_4(4..14)`, First Jump `h(4..12) = 3 < 4 = h(13)`,
    `h(𝔽₅ⁿ) ≥ 4`, and `REDUCTION_ONLY` Asymptotic Bridge). -/
def C15_Erdos160_PairPacking_ExactJump_F5n_And_Bridge : Prop :=
  (∀ {N h R : Nat}, 4 ≤ N → ∀ (col : Fin N → Fin h), IsErdos160ColoringInt N h col →
    (∀ A : Fin N → Bool, IsFourAPFreeInt N A → cardBoolE160 A ≤ R) → 3 ≤ h ∧ 2 * N ≤ h * R) ∧
  (∀ {N h R : Nat} (G : FinAbGroup N), 2 ≤ h → ∀ (col : Fin N → Fin h), IsErdos160ColoringFinAb G col →
    (∀ A : Fin N → Bool, IsFourAPFreeFinAb G A → cardBoolE160 A ≤ R) → 2 * N ≤ h * R) ∧
  (∀ N : Nat, 4 ≤ N → N ≤ 12 →
    (∃ col : Fin N → Fin 3, IsErdos160ColoringInt N 3 col) ∧
    (∀ h : Nat, h < 3 → ¬ ∃ col : Fin N → Fin h, IsErdos160ColoringInt N h col)) ∧
  (¬ ∃ col : Fin 13 → Fin 3, IsErdos160ColoringInt 13 3 col) ∧
  (∃ col : Fin 13 → Fin 4, IsErdos160ColoringInt 13 4 col) ∧
  (∀ (n h : Nat), 1 ≤ n → ∀ (col : Fin (5 ^ n) → Fin h), IsErdos160ColoringFinAb (f5Group n) col → 4 ≤ h) ∧
  ((∀ m : Nat, 1 ≤ m → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∀ A : Fin N → Bool, IsFourAPFreeInt N A → m * cardBoolE160 A < N) →
    ∀ K : Nat, ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∀ h : Nat, (∃ col : Fin N → Fin h, IsErdos160ColoringInt N h col) → K < h)

end Challenge
