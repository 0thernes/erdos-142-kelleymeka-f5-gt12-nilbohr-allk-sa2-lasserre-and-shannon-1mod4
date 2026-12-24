# Limitations, Open Boundaries & Epistemic Scope (`LIMITATIONS.md`)

**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, Washington, USA
**Review Status:** **Not peer reviewed.**

This document records explicitly what this formalization **does NOT prove**, ensuring complete
epistemic honesty and preventing over-interpretation:

1. **Erdős Problem #142 (\$10,000) Remains OPEN WORLDWIDE:**
   Nothing in this repository proves or disproves $\sum_{n \in A} 1/n = \infty \implies A$
   contains arbitrarily long arithmetic progressions, nor does it improve the asymptotic
   world-record density bounds for $r_k(N)$ over $\mathbb{Z}$ ($k \ge 3$). Grand Mega-Atlas
   problems retired: **0 / 2,000**.
2. **Finite-Field vs. Integer-Interval Boundaries (Pillars 1 & 2):**
   - Pillar 1 proves the exact Kelley–Meka spectral positivity/unbalancing engine and Croot–Sisask
     $L^{2m}$ almost-periodicity on arbitrary `FinAbGroup N`, and completes Chang's spectral
     theorem, the Kelley–Meka spectral density increment, and Sanders's quasipolynomial
     Bogolyubov–Ruzsa theorem over $\mathbb{F}_5^n$ (not over regular Bohr sets in $\mathbb{Z}/N\mathbb{Z}$,
     where full Kelley–Meka $r_3(N) \le N \exp(-c(\log N)^{1/12})$ requires Bohr-set regularity
     and sifting machinery).
   - Pillar 2 formalizes the finite-field Green–Tao (2012) $\mathbb{F}_5^n$ quadratic factor
     engine (Gauss-sum rank bias, rank regularization, atom equidistribution, 4-AP counting, $U^3$
     derivative-Fourier energy, Ruzsa–Freiman, and quadratic phase density increment), NOT the
     full iterated $r_4(\mathbb{F}_5^n) \le 5^n / n^c$ energy-decrement induction nor the integer
     Green–Tao (2017) polylogarithmic $r_4(N)$ bound. Quasipolynomial $r_4(N)$ over $\mathbb{Z}$
     remains **OPEN WORLDWIDE**.
3. **Higher-Order Gowers & Nilsequences (Pillar 3):**
   - Pillar 3 proves all-order Gowers monotonicity, Weyl differencing, all-$k$ Generalized von
     Neumann on `FinAbGroup`, infinite $\mathbb{F}_5^{2m}$ Heisenberg nilcharacter $U^3/U^2$
     separation, all-odd-prime $\mathrm{Heis}_3(\mathbb{F}_p)$ graph laws, and $\mathbb{F}_7$
     cubic $U^3/U^4$ separation. It does NOT formalize the Leng–Sah–Sawhney (2024) quasipolynomial
     $U^{s+1}[N]$ inverse theorem over $\mathbb{Z}$ or equidistribution on general nilmanifolds.
4. **Sherali–Adams / Lasserre & Finite 5-AP Extremals (Pillar 4):**
   - Pillar 4 proves universal all-$k$ SA(2) vs. Lasserre-1 separation and degree-4 moment
     energy lower bounds, plus exact pure-kernel cyclic 5-AP extremals for $N = 5\text{--}13$ and
     integer 5-AP shockwaves for $N = 9\text{--}14$. Higher Lasserre rounds ($r \ge 2$) for
     $k$-AP-free sets and asymptotic $r_5(N)$ bounds remain open.
5. **Odd-Cycle Shannon Capacity (Pillar 5a):**
   - Pillar 5a unconditionally closes ALL $n \equiv 1 \pmod 4$ ($n \ge 17$) in dimension $D = 8$
     strictly above Hales's $D = 2$ baseline, sharpens $C_{105}$, and extends the verified $D=8$
     frontier through $C_{129}$. However, for $n \equiv 3 \pmod 4$ ($C_{115}, C_{119}, C_{123}, C_{127}$),
     the 4-coordinate cyclic-quotient $D = 8$ packings remain slightly below Hales's $D = 2$
     4th power (so both are certified explicitly), and exact Shannon capacity $\Theta(C_n)$
     for every odd $n \ge 7$ remains **OPEN WORLDWIDE**.
6. **Erdős Problem #160 (Pillar 5b):**
   - Pillar 5b proves exact pair-packing bounds, exact $r_4(4\text{--}14)$, the exact first jump
     $h(4\text{--}12) = 3 < 4 = h(13)$, and $h(\mathbb{F}_5^n) \ge 4$ unconditionally. The
     asymptotic implication `erdos160_asymptotic_bridge_reduction` ($r_4(N)/N \to 0 \implies h(N) \to \infty$)
     is explicitly classified `REDUCTION_ONLY`, and determining the true asymptotic growth rate of
     $h(N)$ (e.g., whether $h(N) \ge N^c$ or $\exp(c(\log N)^\alpha)$) remains **OPEN WORLDWIDE**.
7. **AI-Assistance Disclosure:**
   - AI assistance (Antigravity / Gemini) was used to accelerate Lean 4 proof engineering,
     verification scripting, and LaTeX typesetting. Every mathematical theorem is independently
     verified by the Lean 4.36.0 type-checker (`leanchecker --fresh`), an AST zero-float Python
     oracle, and live negative kernel tamper testing, with human author oversight and responsibility.
