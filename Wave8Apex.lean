-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave8Apex.Core
import Wave8Apex.KelleyMekaAndSandersF5
import Wave8Apex.GreenTaoF5QuadraticFactors
import Wave8Apex.WeylNilBohrAndHigherGowers
import Wave8Apex.AllKSA2LasserreAnd5APExtremals
import Wave8Apex.ShannonAll1Mod4AndErdos160
import Wave8Apex.NonVacuityAndControls

/-!
# Wave-8 Apex Master Barrel (`Wave8Apex.lean`)

Zero-Mathlib Lean 4.36.0 formalization uniting all five zero-overlap Erdős #142 frontier pillars:
1. `Wave8Apex.KelleyMekaAndSandersF5` — Kelley–Meka spectral positivity, all-`m` binomial
   unbalancing, Croot–Sisask `L^{2m}` almost-periodicity on arbitrary `FinAbGroup`, Chang's
   theorem on `𝔽₅ⁿ`, KM spectral density increment, and Sanders quasipolynomial Bogolyubov–Ruzsa
   on `𝔽₅ⁿ`.
2. `Wave8Apex.GreenTaoF5QuadraticFactors` — Green–Tao (2012) `𝔽₅ⁿ` quadratic Gauss-sum bias,
   rank regularization, atom equidistribution, 4-AP counting, `U³` derivative-Fourier energy,
   Ruzsa–Freiman on `𝔽₅ⁿ`, and quadratic phase density increment.
3. `Wave8Apex.WeylNilBohrAndHigherGowers` — All-order Gowers monotonicity, all-degree Weyl
   differencing, all-`k` Generalized von Neumann on arbitrary `FinAbGroup`, infinite `𝔽₅^{2m}`
   Heisenberg nilcharacter `U³`/`U²` separation, all-odd-prime `Heis₃(𝔽_p)` graph theorem, and
   exact `𝔽₇` cubic `U³`/`U⁴` separation.
4. `Wave8Apex.AllKSA2LasserreAnd5APExtremals` — Universal all-`k` SA(2) `((k-1)²/(k²-k+1))`
   upper bound & tight witness, universal Lasserre-1 refutation `(k-2)(k²-k+1)-(k-1)³ = -1`,
   degree-4 energy lower bound, pure-kernel cyclic 5-AP extremals `r₅(ℤ/5..13ℤ)`, integer 5-AP
   supersaturation shockwave (`N = 9..14`), and off-diagonal 5-AP overtake (`2268 > 1024`).
5. `Wave8Apex.ShannonAll1Mod4AndErdos160` — Unified ALL-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8`
   Shannon capacity closure across all four mod-16 classes, sharpened `C_105`, eight new records
   `C_115..C_129` (shattering 294.9 trillion at `C_129`), and Erdős Problem #160 (pair-packing,
   exact `r_4(4..14)`, exact jump `h(4..12) = 3 < 4 = h(13)`, `h(𝔽₅ⁿ) ≥ 4`, and `REDUCTION_ONLY`
   asymptotic bridge).
6. `Wave8Apex.NonVacuityAndControls` — 12 paired positive witnesses and negative controls.
-/
