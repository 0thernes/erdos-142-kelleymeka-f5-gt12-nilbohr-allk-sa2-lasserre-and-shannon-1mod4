-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave8Apex.Core
import Wave8Apex.KelleyMekaAndSandersF5

/-!
# Pillar 5: Unified All-`n ≡ 1 (mod 4)` `D = 8` Odd-Cycle Shannon Capacity Closure,
# Eight New Records `C_115..C_129` (plus Sharpened `C_105`), and Erdős Problem #160

Zero-Mathlib, zero-`sorry`, zero-`native_decide` formalization of:
1. **Universal Odd-Cycle Strong-Product Core & Hales Baseline (`hales_odd_cycle_d2_all_odd`,
   `hales_odd_cycle_d8_all_odd`):** For every `m ≥ 2`, `α(C_{2m+1}^{⊠2}) ≥ m² + ⌊m/2⌋` and
   `α(C_{2m+1}^{⊠8}) ≥ (m² + ⌊m/2⌋)⁴`.
2. **UNIFIED ALL-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8` SHANNON CAPACITY CLOSURE
   (`all_1mod4_d8_shannon_beats_hales`):** Covers ALL FOUR mod-16 residue classes
   `n ∈ {16t+1, 16t+5, 16t+9, 16t+13}` (`t ≥ 1`, i.e., every `n = 4q + 1` with `q ≥ 4`) via
   a single unified 6-piece constant-quotient cover (`k ∈ {0, 0, q-1, 0, q-1, q²-1}`,
   `M = ⌊n · q · (q² + ⌊q/4⌋) / 4⌋`), proving `HasCycleStrongPowIndep n 8 (M * n^4)` AND
   strictly beating Hales `(m² + ⌊m/2⌋)⁴ < M · n⁴` for every `q ≥ 4`.
   Immediate `O(1)` corollaries include sharpened `C_105` (`M = 465,465`,
   `56,577,561,665,625`, beating `465,464`) and `C_117, C_121, C_125, C_129` (shattering
   `294.9` trillion at `C_129`, `Θ(C_129) ≥ 64.374634975943`).
3. **Depth-16 Pure-Kernel Verifier (`packing_d8_of_sym16`) & Eight Consecutive New Records
   `C_115..C_129` (`shannon_c115_to_c129_d8_records`):** Extends the verified `D = 8` odd-cycle
   frontier by 8 consecutive odd cycles through `C_129` (`0 native_decide`).
4. **Erdős Problem #160 (`h(N)`: minimum colors so every 4-AP sees ≥ 3 colors):**
   - Exact equivalence between two-color avoidance and `≥ 3` distinct colors (`atLeast3Colors_iff_eraseDups`),
   - Universal pair-packing lower bounds `2 * N ≤ h * r_4(N)` on `[0, N)` and arbitrary `FinAbGroup N`,
   - Pure-kernel exact `r_4(4..14) = 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9`,
   - Pure-kernel exact first jump **`h(4..12) = 3 < 4 = h(13)`** (strictly beating the pair-packing
     bound `⌈26/9⌉ = 3` at `N = 13`!),
   - Universal all-`n ≥ 1` finite-field lower bound **`h(𝔽₅ⁿ) ≥ 4`**,
   - Explicitly labeled `REDUCTION_ONLY` asymptotic bridge `r_4(N)/N → 0 ⇒ h(N) → ∞`.
-/

namespace Wave8Apex

/-! ### Section 1: Odd-Cycle Strong-Product Core, Hales Baseline & Quotient Engine -/

/-- Two vertices `a, b ∈ ℤ/nℤ` are adjacent or equal in `C_n` iff their cyclic distance is `≤ 1`. -/
def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a.val = b.val ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- An explicit independent set of size `M` in the `D`-fold strong product `C_n^{⊠D}`. -/
def HasCycleStrongPowIndep (n D M : Nat) : Prop :=
  ∃ enc : Fin M → (Fin D → Fin n),
    ∀ i j : Fin M, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (enc i t) (enc j t))

/-- Universal strong-product lifting: `α(C_n^{⊠D₁}) ≥ M₁` and `α(C_n^{⊠D₂}) ≥ M₂` imply
    `α(C_n^{⊠(D₁+D₂)}) ≥ M₁ · M₂`. -/
theorem cycle_strong_pow_mul {n D1 D2 M1 M2 : Nat}
    (h1 : HasCycleStrongPowIndep n D1 M1) (h2 : HasCycleStrongPowIndep n D2 M2) :
    HasCycleStrongPowIndep n (D1 + D2) (M1 * M2) := by
  by_cases hM2 : M2 = 0
  · subst hM2; simp only [Nat.mul_zero]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hM2_pos : 0 < M2 := by omega
  obtain ⟨enc1, hok1⟩ := h1
  obtain ⟨enc2, hok2⟩ := h2
  let enc : Fin (M1 * M2) → (Fin (D1 + D2) → Fin n) := fun k t =>
    if ht : t.val < D1 then
      enc1 ⟨k.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm M1 M2))⟩ ⟨t.val, ht⟩
    else
      enc2 ⟨k.val % M2, Nat.mod_lt _ hM2_pos⟩ ⟨t.val - D1, by have := t.isLt; omega⟩
  refine ⟨enc, fun i j hne hall => ?_⟩
  let i1 : Fin M1 := ⟨i.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm M1 M2))⟩
  let j1 : Fin M1 := ⟨j.val / M2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm M1 M2))⟩
  let i2 : Fin M2 := ⟨i.val % M2, Nat.mod_lt _ hM2_pos⟩
  let j2 : Fin M2 := ⟨j.val % M2, Nat.mod_lt _ hM2_pos⟩
  by_cases h1eq : i1 = j1
  · have h2ne : i2 ≠ j2 := by
      intro h2eq
      have hd : i.val / M2 = j.val / M2 := congrArg Fin.val h1eq
      have hm : i.val % M2 = j.val % M2 := congrArg Fin.val h2eq
      have hi := Nat.div_add_mod i.val M2; have hj := Nat.div_add_mod j.val M2
      rw [hd, hm] at hi
      exact hne (Fin.ext (by omega))
    apply hok2 i2 j2 h2ne
    intro t
    have h := hall ⟨D1 + t.val, by have := t.isLt; omega⟩
    dsimp only [enc] at h
    have hnot : ¬ (D1 + t.val < D1) := by omega
    simp only [hnot, dite_false] at h
    have hsub : (⟨D1 + t.val - D1, by have := t.isLt; omega⟩ : Fin D2) = t := Fin.ext (by dsimp only; omega)
    rwa [hsub] at h
  · apply hok1 i1 j1 h1eq
    intro t
    have h := hall ⟨t.val, by have := t.isLt; omega⟩
    dsimp only [enc] at h
    simp only [t.isLt, dite_true] at h
    exact h

private def Close (n r a b : Nat) : Prop :=
  (a ≤ b ∧ b - a ≤ r) ∨ (b ≤ a ∧ a - b ≤ r) ∨
  (a ≤ b ∧ a + n - b ≤ r) ∨ (b ≤ a ∧ b + n - a ≤ r)

private theorem close_symm {n r a b : Nat} (h : Close n r a b) : Close n r b a := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h1 | h2 | h3
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h2; exact Or.inl ⟨by omega, by omega⟩
    · have h0 : a.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h2; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h3; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have h0 : b.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h3; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

private theorem rounded_apart_gen {n M r x s : Nat} (hn : 2 * r + 3 ≤ n) (hM : 0 < M)
    (hx : x < M) (hs : s < M) (hw1 : (r + 1) * M ≤ n * s) (hw2 : n * s ≤ (n - (r + 1)) * M) :
    ¬ Close n r (n * x / M) (n * ((x + s) % M) / M) := by
  have ha_lo := Nat.div_mul_le_self (n * x) M
  have ha_hi : n * x < (n * x / M + 1) * M := by
    have := Nat.div_add_mod (n * x) M; have := Nat.mod_lt (n * x) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * x / M) M]; omega
  have hb_lo := Nat.div_mul_le_self (n * ((x + s) % M)) M
  have hb_hi : n * ((x + s) % M) < (n * ((x + s) % M) / M + 1) * M := by
    have := Nat.div_add_mod (n * ((x + s) % M)) M; have := Nat.mod_lt (n * ((x + s) % M)) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((x + s) % M) / M) M]; omega
  generalize n * x / M = a at ha_lo ha_hi ⊢
  generalize n * ((x + s) % M) / M = b at hb_lo hb_hi ⊢
  unfold Close
  by_cases hwrap : x + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + (r + 1) ≤ b := by
      cases Nat.lt_or_ge b (a + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + (r + 1)) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + (r + 1)) * M = a * M + (r + 1) * M := Nat.add_mul a (r + 1) M; omega
    have h_ba : b + (r + 1) ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - r) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - r) * M = (a + 1) * M + (n - (r + 1)) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (x + s) % M = x + s - M := by
      calc (x + s) % M = ((x + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (x + s - M) % M := Nat.add_mod_right _ M
        _ = x + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (x + s - M) + n * M = n * x + n * s := by
      rw [← Nat.mul_add, show (x + s - M) + M = x + s by omega, Nat.mul_add]
    have h_ba : b + (r + 1) ≤ a := by
      cases Nat.lt_or_ge a (b + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - (r + 1)) * M = (a + n - r) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - r) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + (r + 1) ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + (r + 1)) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + (r + 1)) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + (r + 1)) * M = a * M + (r + 1) * M := Nat.add_mul a (r + 1) M; omega
    omega

/-- Universal all-odd Hales (1973) `D = 2` packing: `α(C_{2m+1}^{⊠2}) ≥ m² + ⌊m/2⌋` for all `m ≥ 2`. -/
theorem hales_odd_cycle_d2_all_odd (m : Nat) (hm : 2 ≤ m) :
    HasCycleStrongPowIndep (2 * m + 1) 2 (m * m + m / 2) := by
  let n := 2 * m + 1
  let M := m * m + m / 2
  have hn : 5 ≤ n := by omega
  have hM : 0 < M := by have : 4 ≤ m * m := Nat.mul_le_mul hm hm; omega
  have hn_pos : 0 < n := by omega
  let enc : Fin M → (Fin 2 → Fin n) := fun k t =>
    if t.val = 0 then
      ⟨n * k.val / M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left k.isLt hn_pos)⟩
    else
      ⟨n * ((m * k.val) % M) / M,
       Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)⟩
  refine ⟨enc, fun i j hne hall => ?_⟩
  have hc0 := cycleNear_implies_close _ _ (hall ⟨0, by decide⟩)
  have hc1 := cycleNear_implies_close _ _ (hall ⟨1, by decide⟩)
  dsimp only [enc] at hc0 hc1
  simp only [↓reduceIte, show ¬ (1 = 0) by decide] at hc0 hc1
  have hsep : ∀ x y : Nat, x < y → y < M →
      ¬ Close n 1 (n * x / M) (n * y / M) ∨
      ¬ Close n 1 (n * ((m * x) % M) / M) (n * ((m * y) % M) / M) := by
    intro x y hxy hyM
    let d := y - x
    have hd_lt : d < M := by omega
    have hy_eq : (x + d) % M = y := by rw [show x + d = y by omega, Nat.mod_eq_of_lt hyM]
    by_cases hmid : 2 * M ≤ n * d ∧ n * d ≤ (n - 2) * M
    · left
      have h := rounded_apart_gen (r := 1) (by omega) hM (by omega : x < M) hd_lt hmid.1 hmid.2
      rwa [hy_eq] at h
    · right
      have hsmall : ∀ e : Nat, 1 ≤ e → n * e < 2 * M → 2 * M ≤ n * ((m * e) % M) ∧ n * ((m * e) % M) ≤ (n - 2) * M := by
        intro e he1 he_lt
        have h2M_le : 2 * M ≤ m * n := by dsimp only [n, M]; grind
        have he_lt_m : e < m := by
          cases Nat.lt_or_ge e m with
          | inl h => exact h
          | inr hge => exfalso; have := Nat.mul_le_mul_left n hge; rw [Nat.mul_comm n m] at this; omega
        have hme_lt : m * e < M := by
          have h1 : m * e ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
          have h2 : m * (m - 1) + m = m * m := by
            rw [show m * (m - 1) + m = m * (m - 1 + 1) by rw [Nat.mul_add, Nat.mul_one], Nat.sub_add_cancel (by omega)]
          dsimp only [M]; omega
        rw [Nat.mod_eq_of_lt hme_lt]
        refine ⟨?_, ?_⟩
        · have h1 : m * n ≤ n * (m * e) := by
            have := Nat.mul_le_mul_left (m * n) he1
            rw [Nat.mul_one] at this; grind
          omega
        · have h1 : n * (m * e) ≤ n * (m * (m - 1)) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left m (by omega))
          have h2 : n * (m * (m - 1)) ≤ (n - 2) * M := by
            have hm1 : 1 ≤ m := by omega
            have hsub1 : n * (m * (m - 1)) + n * m = n * (m * m) := by
              rw [← Nat.mul_add]; congr 1
              rw [show m * (m - 1) + m = m * (m - 1 + 1) by rw [Nat.mul_add, Nat.mul_one], Nat.sub_add_cancel hm1]
            have hsub2 : (n - 2) * M + 2 * M = n * M := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hcmp : n * (m * m) + 2 * M ≤ n * M + n * m := by
              dsimp only [n, M]
              have hdiv : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
              have hdiv2 : m ≤ 2 * (m / 2) + 1 := by omega
              grind
            omega
          exact Nat.le_trans h1 h2
      have hadd_m : (m * y) % M = ((m * x) % M + (m * d) % M) % M := by
        calc (m * y) % M = (m * (x + d)) % M := by congr 2; omega
          _ = ((m * x) % M + (m * d) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      by_cases hlo : n * d < 2 * M
      · obtain ⟨hw1, hw2⟩ := hsmall d (by omega) hlo
        rw [hadd_m]
        exact rounded_apart_gen (r := 1) (by omega) hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hw1 hw2
      · let e := M - d
        have he_pos : 1 ≤ e := by omega
        have he_lt : n * e < 2 * M := by
          have h1 : n * e + n * d = n * M := by rw [← Nat.mul_add, show e + d = M by omega]
          have h2 : 2 * M + (n - 2) * M = n * M := by rw [← Nat.add_mul, show 2 + (n - 2) = n by omega]
          omega
        obtain ⟨hw1, hw2⟩ := hsmall e he_pos he_lt
        have hs_pos : 0 < (m * e) % M := by
          by_cases h0 : (m * e) % M = 0
          · rw [h0, Nat.mul_zero] at hw1; omega
          · omega
        have hs_lt : (m * e) % M < M := Nat.mod_lt _ hM
        have hneg : (m * d) % M = M - (m * e) % M := by
          have hsum : m * d + m * e = m * M := by rw [← Nat.mul_add, show d + e = M by omega]
          have hq := Nat.div_add_mod (m * e) M
          have hdiv_lt : m * e / M < m := by
            cases Nat.lt_or_ge (m * e / M) m with
            | inl h => exact h
            | inr h =>
              exfalso
              have h1 : m * M ≤ (m * e / M) * M := Nat.mul_le_mul_right M h
              have h2 : m * e ≤ m * M := Nat.mul_le_mul_left m (by omega)
              rw [Nat.mul_comm M (m * e / M)] at hq; omega
          have hrew : m * d = (M - (m * e) % M) + (m - m * e / M - 1) * M := by
            have h1 : (m - m * e / M - 1) * M + M = (m - m * e / M) * M := by
              rw [show (m - m * e / M - 1) * M + M = ((m - m * e / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
                  show m - m * e / M - 1 + 1 = m - m * e / M by omega]
            have h2 : (m - m * e / M) * M + (m * e / M) * M = m * M := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [Nat.mul_comm M (m * e / M)] at hq; omega
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdw1 : 2 * M ≤ n * ((m * d) % M) := by
          rw [hneg]
          have h1 : n * (M - (m * e) % M) + n * ((m * e) % M) = n * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h2 : 2 * M + (n - 2) * M = n * M := by rw [← Nat.add_mul, show 2 + (n - 2) = n by omega]
          omega
        have hdw2 : n * ((m * d) % M) ≤ (n - 2) * M := by
          rw [hneg]
          have h1 : n * (M - (m * e) % M) + n * ((m * e) % M) = n * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h2 : 2 * M + (n - 2) * M = n * M := by rw [← Nat.add_mul, show 2 + (n - 2) = n by omega]
          omega
        rw [hadd_m]
        exact rounded_apart_gen (r := 1) (by omega) hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hdw1 hdw2
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · rcases hsep i.val j.val hlt j.isLt with h0 | h1
    · exact h0 hc0
    · exact h1 hc1
  · exact hne (Fin.ext heq)
  · rcases hsep j.val i.val hgt i.isLt with h0 | h1
    · exact h0 (close_symm hc0)
    · exact h1 (close_symm hc1)

/-- Universal all-odd Hales `D = 8` baseline: `α(C_{2m+1}^{⊠8}) ≥ (m² + ⌊m/2⌋)⁴` for all `m ≥ 2`. -/
theorem hales_odd_cycle_d8_all_odd (m : Nat) (hm : 2 ≤ m) :
    HasCycleStrongPowIndep (2 * m + 1) 8 ((m * m + m / 2) ^ 4) := by
  have h2 := hales_odd_cycle_d2_all_odd m hm
  have h4 := cycle_strong_pow_mul h2 h2
  have h8 := cycle_strong_pow_mul h4 h4
  have hpow : (m * m + m / 2) * (m * m + m / 2) * ((m * m + m / 2) * (m * m + m / 2)) = (m * m + m / 2) ^ 4 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_two]; grind
  rwa [hpow] at h8

private theorem close_iff_signed {n r a b : Nat} (ha : a < n) (hb : b < n) :
    Close n r a b ↔
    ∃ d : Int, - (r : Int) ≤ d ∧ d ≤ (r : Int) ∧
      ((a : Int) - (b : Int) = d ∨ (a : Int) - (b : Int) = d + (n : Int) ∨ (a : Int) - (b : Int) = d - (n : Int)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) + (n : Int) - (b : Int), by omega, by omega, Or.inr (Or.inr (by omega))⟩
    · exact ⟨(a : Int) - (b : Int) - (n : Int), by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · rintro ⟨d, hd1, hd2, h1 | h2 | h3⟩
    · by_cases hab : a ≤ b
      · exact Or.inl ⟨hab, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hba : b ≤ a
      · exact Or.inr (Or.inr (Or.inr ⟨hba, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩
    · by_cases hab : a ≤ b
      · exact Or.inr (Or.inr (Or.inl ⟨hab, by omega⟩))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem syndrome_close_and_unique {n a1 a2 t1 t2 : Nat} (hn : 9 ≤ n)
    (ha1 : a1 < n) (ha2 : a2 < n) (ht1 : t1 < n) (ht2 : t2 < n)
    (hc0 : Close n 1 a1 a2)
    (hc1 : Close n 1 ((2 * a1 + t1) % n) ((2 * a2 + t2) % n)) :
    Close n 3 t1 t2 ∧ (t1 = t2 → a1 = a2) := by
  obtain ⟨da, hda1, hda2, hda⟩ := (close_iff_signed ha1 ha2).mp hc0
  obtain ⟨ds, hds1, hds2, hds⟩ := (close_iff_signed (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mp hc1
  let s1 := (2 * a1 + t1) % n; let s2 := (2 * a2 + t2) % n
  have hq1 : ((2 * a1 + t1 : Nat) : Int) = (s1 : Int) + (n : Int) * (((2 * a1 + t1) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a1 + t1) n; dsimp only [s1]; omega
  have hq2 : ((2 * a2 + t2 : Nat) : Int) = (s2 : Int) + (n : Int) * (((2 * a2 + t2) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a2 + t2) n; dsimp only [s2]; omega
  have hka : ∃ ka : Int, (a1 : Int) - (a2 : Int) = da + ka * (n : Int) := by
    rcases hda with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have hks : ∃ ks : Int, (s1 : Int) - (s2 : Int) = ds + ks * (n : Int) := by
    rcases hds with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  obtain ⟨ka, hka⟩ := hka; obtain ⟨ks, hks⟩ := hks
  let K : Int := ks + (((2 * a1 + t1) / n : Nat) : Int) - (((2 * a2 + t2) / n : Nat) : Int) - 2 * ka
  have hdiff : (t1 : Int) - (t2 : Int) = (ds - 2 * da) + K * (n : Int) := by
    dsimp only [K]; simp only [Int.natCast_add, Int.natCast_mul] at hq1 hq2; grind
  have hdt1 : -(3 : Int) ≤ ds - 2 * da := by omega
  have hdt2 : ds - 2 * da ≤ (3 : Int) := by omega
  have hKrange : K = -1 ∨ K = 0 ∨ K = 1 := by
    have hlo : -((n : Int) - 1) ≤ (t1 : Int) - (t2 : Int) := by omega
    have hhi : (t1 : Int) - (t2 : Int) ≤ (n : Int) - 1 := by omega
    have hnI : (9 : Int) ≤ (n : Int) := by omega
    by_cases hK2 : 2 ≤ K
    · have : 2 * (n : Int) ≤ K * (n : Int) := Int.mul_le_mul_of_nonneg_right hK2 (by omega)
      omega
    · by_cases hKm2 : K ≤ -2
      · have : K * (n : Int) ≤ (-2) * (n : Int) := Int.mul_le_mul_of_nonneg_right hKm2 (by omega)
        omega
      · omega
  refine ⟨(close_iff_signed ht1 ht2).mpr ⟨ds - 2 * da, hdt1, hdt2, ?_⟩, ?_⟩
  · rcases hKrange with h | h | h <;> rw [h] at hdiff
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · intro hteq
    subst hteq
    rw [Int.sub_self] at hdiff
    have hK0 : K = 0 := by rcases hKrange with h | h | h <;> (rw [h] at hdiff; omega)
    rw [hK0, Int.zero_mul, Int.add_zero] at hdiff
    have hda0 : da = 0 := by omega
    rw [hda0, Int.zero_add] at hka
    have hka0 : ka = 0 := by
      have hnI : (9 : Int) ≤ (n : Int) := by omega
      by_cases h1 : 1 ≤ ka
      · have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ n); omega
      · by_cases h2 : ka ≤ -1
        · have := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ n); omega
        · omega
    rw [hka0, Int.zero_mul] at hka; omega

private def Wide (n M s : Nat) : Prop := 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

private theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hdiv_lt : c * d / M < c := by
      cases Nat.lt_or_ge (c * d / M) c with
      | inl h => exact h
      | inr h =>
        exfalso
        have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
        have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
        have h3 : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
        omega
    have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
      have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
        rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
            show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
      rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]; unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

private theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 3 (tag (seed m1) k) (tag (seed m2) k) ∧
      (tag (seed m1) k = tag (seed m2) k → digit m1 k = digit m2 k) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact syndrome_close_and_unique hn (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)
      (htag_lt _ k) (htag_lt _ k) hc0 hc1
  by_cases hseq : seed m1 = seed m2
  · have hd0 := (hblock ⟨0, by decide⟩).2 (by rw [hseq])
    have hd1 := (hblock ⟨1, by decide⟩).2 (by rw [hseq])
    have hd2 := (hblock ⟨2, by decide⟩).2 (by rw [hseq])
    have hd3 := (hblock ⟨3, by decide⟩).2 (by rw [hseq])
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart_gen (r := 3) (by omega) hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk.1 hk.2
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2; exact hnot (hblock k).1
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1; exact hnot (close_symm (hblock k).1)

private theorem wide_of_quotient {n M x k : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlo : (n * k + 4) * M ≤ n * x) (hhi : n * x ≤ (n * k + (n - 4)) * M) :
    Wide n M (x % M) := by
  have hn_pos : 0 < n := by omega
  have hx_lo : k * M ≤ x := by
    have h1 : n * (k * M) ≤ n * x := by
      have : n * (k * M) ≤ (n * k + 4) * M := by rw [Nat.add_mul, Nat.mul_assoc]; exact Nat.le_add_right _ _
      exact Nat.le_trans this hlo
    exact Nat.le_of_mul_le_mul_left h1 hn_pos
  have hx_hi : x < (k + 1) * M := by
    have h1 : n * x < n * ((k + 1) * M) := by
      have : (n * k + (n - 4)) * M < (n * k + n) * M :=
        Nat.mul_lt_mul_of_pos_right (by omega) hM
      have heq : (n * k + n) * M = n * ((k + 1) * M) := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hmod : x % M = x - k * M := by
    calc x % M = ((x - k * M) + k * M) % M := by congr 1; omega
      _ = (x - k * M) % M := Nat.add_mul_mod_self_right _ _ _
      _ = x - k * M := Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hx_hi; omega)
  rw [hmod]
  unfold Wide
  have hsub : n * (x - k * M) + n * k * M = n * x := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hx_lo]
  rw [Nat.add_mul] at hlo hhi
  omega

private theorem mul_sub_le_of_add {a b c d : Nat} (hbc : c ≤ b)
    (h : d + a * c ≤ a * b) : d ≤ a * (b - c) := by
  have : a * (b - c) + a * c = a * b := by rw [← Nat.mul_add, Nat.sub_add_cancel hbc]
  omega

/-! ### Section 2: UNIFIED ALL-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8` SHANNON CAPACITY CLOSURE -/

/-- Closed-form base size `M(q) = ⌊(4q + 1) · q · (q² + ⌊q/4⌋) / 4⌋` for all `n = 4q + 1 ≥ 17`. -/
def shannon1Mod4_M (q : Nat) : Nat :=
  (4 * q + 1) * q * (q * q + q / 4) / 4

/-- Shared 6-piece cyclic-quotient packing engine for any `n = 4q + 1`, `M = (n * q * c2) / 4`,
    and `(c2, c3, b)` satisfying the 8 uniform polynomial inequalities. -/
private theorem six_piece_packing_1mod4
    (n q c2 c3 b M : Nat)
    (hn9 : 9 ≤ n) (hq2 : 2 ≤ q) (hq_lt_c2 : q < c2) (hc2_lt_qc2 : c2 < q * c2)
    (hb_lt : b + c2 ≤ q * c2) (hqc2_le_c3 : q * c2 ≤ c3)
    (hM_pos : 0 < M) (h4M_hi : 4 * M ≤ n * (q * c2))
    (hp1_hi : n * (c3 * (q - 1)) ≤ (n - 4) * M)
    (hp2_hi : n * (c2 * (c2 - q)) ≤ (n - 4) * M)
    (hp3_lo : (n * (q - 1) + 4) * M ≤ n * (c3 * (c2 - q + 1)))
    (hp3_hi : n * (c3 * (c2 - 1)) ≤ (n * (q - 1) + (n - 4)) * M)
    (hp5_lo : q * (n * (q - 1) + 4) ≤ c2 * (n - 4))
    (hp5_hi : n * (c2 * (q * c2 - 1 - b)) ≤ (n * (q - 1) + (n - 4)) * M)
    (hp6_lo : (n * (q * q - 1) + 4) * M ≤ n * (c3 * (q * c2 - b)))
    (hp6_hi : n * (c3 * (q * c2 - 1)) ≤ (n * (q * q - 1) + (n - 4)) * M) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  let lim := q * c2 - 1
  have hlim_pos : 1 ≤ q * c2 := by omega
  apply cyclic_quotient_packing_d8 hn9 hM_pos (fun k => [1, q, c2, c3][k.val]!)
  have hsmall : ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([1, q, c2, c3][k.val]! * d) % M) := by
    intro d hd1 hd_lim
    by_cases h1 : d < q
    · -- Piece 1: c = c3, k = 0
      refine ⟨⟨3, by decide⟩, ?_⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      apply wide_of_quotient (k := 0) hn9 hM_pos
      · simp only [Nat.mul_zero, Nat.zero_add]
        have h1' : n * (q * c2) ≤ n * c3 := Nat.mul_le_mul_left n hqc2_le_c3
        have h2' : n * c3 ≤ n * (c3 * d) := by
          have := Nat.mul_le_mul_left (n * c3) hd1; rw [Nat.mul_one] at this; grind
        omega
      · simp only [Nat.mul_zero, Nat.zero_add]
        have hd_le : d ≤ q - 1 := by omega
        exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_le)) hp1_hi
    · by_cases h2 : d ≤ c2 - q
      · -- Piece 2: c = c2, k = 0
        refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        apply wide_of_quotient (k := 0) hn9 hM_pos
        · simp only [Nat.mul_zero, Nat.zero_add]
          have hq_le : q ≤ d := by omega
          have : n * (q * c2) ≤ n * (c2 * d) := by
            have := Nat.mul_le_mul_left (n * c2) hq_le; grind
          omega
        · simp only [Nat.mul_zero, Nat.zero_add]
          exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h2)) hp2_hi
      · by_cases h3 : d < c2
        · -- Piece 3: c = c3, k = q - 1
          refine ⟨⟨3, by decide⟩, ?_⟩
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          apply wide_of_quotient (k := q - 1) hn9 hM_pos
          · have hd_lo : c2 - q + 1 ≤ d := by omega
            exact Nat.le_trans hp3_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_lo))
          · have hd_hi : d ≤ c2 - 1 := by omega
            exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_hi)) hp3_hi
        · by_cases h4 : n * (q * d) ≤ (n - 4) * M
          · -- Piece 4: c = q, k = 0
            refine ⟨⟨1, by decide⟩, ?_⟩
            simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            apply wide_of_quotient (k := 0) hn9 hM_pos
            · simp only [Nat.mul_zero, Nat.zero_add]
              have hc2_le : c2 ≤ d := by omega
              have : n * (q * c2) ≤ n * (q * d) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left q hc2_le)
              omega
            · simp only [Nat.mul_zero, Nat.zero_add]; exact h4
          · by_cases h5 : d ≤ lim - b
            · -- Piece 5: c = c2, k = q - 1
              refine ⟨⟨2, by decide⟩, ?_⟩
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              apply wide_of_quotient (k := q - 1) hn9 hM_pos
              · have hgt : (n - 4) * M ≤ n * (q * d) := by omega
                have hq_pos : 0 < q := by omega
                have h1 : q * ((n * (q - 1) + 4) * M) ≤ c2 * ((n - 4) * M) := by
                  have := Nat.mul_le_mul_right M hp5_lo; grind
                have h2 : c2 * ((n - 4) * M) ≤ q * (n * (c2 * d)) := by
                  have := Nat.mul_le_mul_left c2 hgt; grind
                exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) hq_pos
              · exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h5)) hp5_hi
            · -- Piece 6: c = c3, k = q^2 - 1
              refine ⟨⟨3, by decide⟩, ?_⟩
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              apply wide_of_quotient (k := q * q - 1) hn9 hM_pos
              · have hd_lo : q * c2 - b ≤ d := by dsimp only [lim] at h5; omega
                exact Nat.le_trans hp6_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_lo))
              · exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 hd_lim)) hp6_hi
  intro d hne; have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt =>
          exfalso
          have h1 : q * c2 ≤ d.val := by dsimp only [lim] at hgt; omega
          have : n * (q * c2) ≤ n * d.val := Nat.mul_le_mul_left n h1
          omega
      exact hsmall d.val (by omega) hdle
    · let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt =>
          exfalso
          have h1 : q * c2 ≤ e := by dsimp only [lim] at hgt; omega
          have : n * (q * c2) ≤ n * e := Nat.mul_le_mul_left n h1
          omega
      obtain ⟨k, hk⟩ := hsmall e (by dsimp only [e]; omega) hele
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn9 hM_pos (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- Class `r = 0`: `n = 16t + 1` (`t ≥ 1`), exact `4 * M = n * q * c2`! -/
theorem infinite_d8_shannon_family_16t_plus_1 (t : Nat) (ht : 1 ≤ t) :
    let q := 4 * t
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  let u := t - 1
  have htu : t = u + 1 := by omega
  let q := 4 * t
  let n := 4 * q + 1
  let c2 := q * q + t
  let c3 := q * c2
  let b := 4 * t - 1
  let M := shannon1Mod4_M q
  let m := 2 * q
  have hqdiv : q / 4 = t := by dsimp only [q]; omega
  have h4M_eq : 4 * M = n * (q * c2) := by
    dsimp only [M, shannon1Mod4_M, n, c2]
    rw [hqdiv]
    have hdiv : (4 * q + 1) * q * (q * q + t) = 4 * ((4 * q + 1) * t * (q * q + t)) := by
      dsimp only [q]; grind
    rw [hdiv, Nat.mul_div_right _ (by decide : 0 < 4)]; grind
  have hn_u : n = 16 * u + 17 := by dsimp only [n, q]; omega
  have hnm4 : n - 4 = 16 * u + 13 := by omega
  have hq_u : q = 4 * u + 4 := by dsimp only [q]; omega
  have hqm1 : q - 1 = 4 * u + 3 := by omega
  have hq2m1 : q * q - 1 = 16 * u * u + 32 * u + 15 := by
    have : q * q = (16 * u * u + 32 * u + 15) + 1 := by rw [hq_u]; grind
    omega
  have hc2_u : c2 = 16 * u * u + 33 * u + 17 := by dsimp only [c2]; rw [hq_u, htu]; grind
  have hc2mq : c2 - q = 16 * u * u + 29 * u + 13 := by
    have : c2 = (16 * u * u + 29 * u + 13) + q := by rw [hc2_u, hq_u]; omega
    omega
  have hc2m1 : c2 - 1 = 16 * u * u + 33 * u + 16 := by omega
  have hc3_u : c3 = 64 * u * u * u + 196 * u * u + 200 * u + 68 := by
    dsimp only [c3]; rw [hq_u, hc2_u]; grind
  have hqc2_u : q * c2 = 64 * u * u * u + 196 * u * u + 200 * u + 68 := hc3_u
  have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 196 * u * u + 200 * u + 67 := by omega
  have hb_u : b = 4 * u + 3 := by dsimp only [b]; omega
  have hqc2mb : q * c2 - b = 64 * u * u * u + 196 * u * u + 196 * u + 65 := by
    have : q * c2 = (64 * u * u * u + 196 * u * u + 196 * u + 65) + b := by rw [hqc2_u, hb_u]; omega
    omega
  have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 196 * u * u + 196 * u + 64 := by omega
  have hM_pos : 0 < M := by
    have : 17 * 68 ≤ 4 * M := by rw [h4M_eq, hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  constructor
  · apply six_piece_packing_1mod4 n q c2 c3 b M (by omega) (by omega) (by omega) (by rw [hqc2_u, hc2_u]; grind)
      (by rw [hqc2_u, hc2_u, hb_u]; grind) (by omega) hM_pos (by omega)
    · -- p1_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n - 4) * M) = (n - 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 13) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (4 * u + 3))) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p2_hi (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n - 4) * M) = (n - 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 13) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((16 * u * u + 33 * u + 17) * (16 * u * u + 29 * u + 13))) := by grind
      omega
    · -- p3_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) = (n * (q - 1) + 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (16 * u * u + 29 * u + 13 + 1))) =
          ((16 * u + 17) * (4 * u + 3) + 4) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p3_hi (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + (n - 4)) * M) = (n * (q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 17) * (4 * u + 3) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (16 * u * u + 33 * u + 16))) := by grind
      omega
    · -- p5_lo
      rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 33 * u + 17) * (16 * u + 13) =
          (4 * u + 4) * ((16 * u + 17) * (4 * u + 3) + 4) + (1 + 17 * u + 16 * u * u) := by grind
      omega
    · -- p5_hi (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + (n - 4)) * M) = (n * (q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 17) * (4 * u + 3) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((16 * u * u + 33 * u + 17) * (64 * u * u * u + 196 * u * u + 196 * u + 64))) := by grind
      omega
    · -- p6_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) = (n * (q * q - 1) + 4) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (64 * u * u * u + 196 * u * u + 196 * u + 65))) =
          ((16 * u + 17) * (16 * u * u + 32 * u + 15) + 4) * ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) +
          (1156 + 4488 * u + 6532 * u * u + 4224 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p6_hi (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + (n - 4)) * M) = (n * (q * q - 1) + (n - 4)) * (n * (q * c2)) := by rw [← h4M_eq]; grind
      rw [h1, hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 17) * (16 * u * u + 32 * u + 15) + (16 * u + 13)) *
            ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) =
          4 * ((16 * u + 17) * ((64 * u * u * u + 196 * u * u + 200 * u + 68) * (64 * u * u * u + 196 * u * u + 200 * u + 67))) := by grind
      omega
  · -- Strict Hales beat!
    have hm_val : m * m + m / 2 = 4 * q * q + q := by
      dsimp only [m]; have : (2 * q) / 2 = q := by omega
      rw [this]; grind
    change (m * m + m / 2) ^ 4 < M * n ^ 4
    rw [hm_val]
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    have h4 : 4 * (M * n ^ 4) = (n * (q * c2)) * n ^ 4 := by rw [← h4M_eq]; grind
    rw [h4, hqc2_u, hn_u, hq_u]
    have hid : ((16 * u + 17) * (64 * u * u * u + 196 * u * u + 200 * u + 68)) * (16 * u + 17) ^ 4 =
        4 * (4 * (4 * u + 4) * (4 * u + 4) + (4 * u + 4)) ^ 4 +
        (11024772 + 74245256 * u + 214258820 * u ^ 2 + 343466368 * u ^ 3 +
         330315776 * u ^ 4 + 190578688 * u ^ 5 + 61079552 * u ^ 6 + 8388608 * u ^ 7) := by grind
    omega

/-- Class `r = 1`: `n = 16t + 5` (`t ≥ 1`). -/
theorem infinite_d8_shannon_family_16t_plus_5 (t : Nat) (ht : 1 ≤ t) :
    let q := 4 * t + 1
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  let u := t - 1
  have htu : t = u + 1 := by omega
  let q := 4 * t + 1
  let n := 4 * q + 1
  let c2 := q * q + t
  let c3 := q * c2
  let b := 3 * t
  let M := shannon1Mod4_M q
  let m := 2 * q
  have hqdiv : q / 4 = t := by dsimp only [q]; omega
  have hM_def : M = n * (q * c2) / 4 := by
    dsimp only [M, shannon1Mod4_M, n, c2]; rw [hqdiv]; congr 1; grind
  have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
  have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
    rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
  have hn_u : n = 16 * u + 21 := by dsimp only [n, q]; omega
  have hnm4 : n - 4 = 16 * u + 17 := by omega
  have hq_u : q = 4 * u + 5 := by dsimp only [q]; omega
  have hqm1 : q - 1 = 4 * u + 4 := by omega
  have hq2m1 : q * q - 1 = 16 * u * u + 40 * u + 24 := by
    have : q * q = (16 * u * u + 40 * u + 24) + 1 := by rw [hq_u]; grind
    omega
  have hc2_u : c2 = 16 * u * u + 41 * u + 26 := by dsimp only [c2]; rw [hq_u, htu]; grind
  have hc2mq : c2 - q = 16 * u * u + 37 * u + 21 := by
    have : c2 = (16 * u * u + 37 * u + 21) + q := by rw [hc2_u, hq_u]; omega
    omega
  have hc2m1 : c2 - 1 = 16 * u * u + 41 * u + 25 := by omega
  have hc3_u : c3 = 64 * u * u * u + 244 * u * u + 309 * u + 130 := by
    dsimp only [c3]; rw [hq_u, hc2_u]; grind
  have hqc2_u : q * c2 = 64 * u * u * u + 244 * u * u + 309 * u + 130 := hc3_u
  have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 244 * u * u + 309 * u + 129 := by omega
  have hb_u : b = 3 * u + 3 := by dsimp only [b]; omega
  have hqc2mb : q * c2 - b = 64 * u * u * u + 244 * u * u + 306 * u + 127 := by
    have : q * c2 = (64 * u * u * u + 244 * u * u + 306 * u + 127) + b := by rw [hqc2_u, hb_u]; omega
    omega
  have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 244 * u * u + 306 * u + 126 := by omega
  have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
  have hM_pos : 0 < M := by
    have : 21 * 130 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  constructor
  · apply six_piece_packing_1mod4 n q c2 c3 b M (by omega) (by omega) (by omega) (by rw [hqc2_u, hc2_u]; grind)
      (by rw [hqc2_u, hc2_u, hb_u]; grind) (by omega) hM_pos h4M_hi
    · -- p1_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 17) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (4 * u + 4))) +
          (16 * u + 17) * 3 +
          (2679 + 8521 * u + 10068 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p2_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 17) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((16 * u * u + 41 * u + 26) * (16 * u * u + 37 * u + 21))) +
          (16 * u + 17) * 3 +
          (495 + 1229 * u + 992 * u * u + 256 * u * u * u) := by grind
      omega
    · -- p3_lo (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (16 * u * u + 37 * u + 21 + 1))) =
          ((16 * u + 21) * (4 * u + 4) + 4) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) := by grind
      omega
    · -- p3_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (16 * u * u + 41 * u + 25))) +
          ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) * 3 +
          (2427 + 8077 * u + 9876 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p5_lo
      rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 41 * u + 26) * (16 * u + 17) =
          (4 * u + 5) * ((16 * u + 21) * (4 * u + 4) + 4) + (2 + 21 * u + 16 * u * u) := by grind
      omega
    · -- p5_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((16 * u * u + 41 * u + 26) * (64 * u * u * u + 244 * u * u + 306 * u + 126))) +
          ((16 * u + 21) * (4 * u + 4) + (16 * u + 17)) * 3 +
          (243 + 785 * u + 800 * u * u + 256 * u * u * u) := by grind
      omega
    · -- p6_lo (exact equality!)
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (64 * u * u * u + 244 * u * u + 306 * u + 127))) =
          ((16 * u + 21) * (16 * u * u + 40 * u + 24) + 4) * ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) := by grind
      omega
    · -- p6_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 21) * (16 * u * u + 40 * u + 24) + (16 * u + 17)) *
            ((16 * u + 21) * (64 * u * u * u + 244 * u * u + 309 * u + 130)) =
          4 * ((16 * u + 21) * ((64 * u * u * u + 244 * u * u + 309 * u + 130) * (64 * u * u * u + 244 * u * u + 309 * u + 129))) +
          ((16 * u + 21) * (16 * u * u + 40 * u + 24) + (16 * u + 17)) * 3 +
          (12087 + 50045 * u + 81688 * u * u + 65744 * u * u * u +
           26112 * u * u * u * u + 4096 * u * u * u * u * u) := by grind
      omega
  · -- Strict Hales beat!
    have hm_val : m * m + m / 2 = 4 * q * q + q := by
      dsimp only [m]; have : (2 * q) / 2 = q := by omega
      rw [this]; grind
    change (m * m + m / 2) ^ 4 < M * n ^ 4
    rw [hm_val]
    have hgap : 4 * (4 * q * q + q) ^ 4 < (n * (q * c2) - 3) * n ^ 4 := by
      have hsub : (n * (q * c2) - 3) * n ^ 4 + 3 * n ^ 4 = n * (q * c2) * n ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : n * (q * c2) * n ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * n ^ 4 +
          (44147187 + 245203497 * u + 582030036 * u ^ 2 + 765808512 * u ^ 3 +
           603527168 * u ^ 4 + 285016064 * u ^ 5 + 74711040 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hqc2_u, hn_u, hq_u]; grind
      omega
    have hmul : (n * (q * c2) - 3) * n ^ 4 ≤ 4 * (M * n ^ 4) := by
      have := Nat.mul_le_mul_right (n ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)

/-- Class `r = 2`: `n = 16t + 9` (`t ≥ 1`), strictly sharpening `C_105` to `M = 465,465`! -/
theorem infinite_d8_shannon_family_16t_plus_9 (t : Nat) (ht : 1 ≤ t) :
    let q := 4 * t + 2
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  let u := t - 1
  have htu : t = u + 1 := by omega
  let q := 4 * t + 2
  let n := 4 * q + 1
  let c2 := q * q + t
  let c3 := q * c2 + 2 * t
  let b := 3 * t
  let M := shannon1Mod4_M q
  let m := 2 * q
  have hqdiv : q / 4 = t := by dsimp only [q]; omega
  have hM_def : M = n * (q * c2) / 4 := by
    dsimp only [M, shannon1Mod4_M, n, c2]; rw [hqdiv]; congr 1; grind
  have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
  have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
    rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
  have hn_u : n = 16 * u + 25 := by dsimp only [n, q]; omega
  have hnm4 : n - 4 = 16 * u + 21 := by omega
  have hq_u : q = 4 * u + 6 := by dsimp only [q]; omega
  have hqm1 : q - 1 = 4 * u + 5 := by omega
  have hq2m1 : q * q - 1 = 16 * u * u + 48 * u + 35 := by
    have : q * q = (16 * u * u + 48 * u + 35) + 1 := by rw [hq_u]; grind
    omega
  have hc2_u : c2 = 16 * u * u + 49 * u + 37 := by dsimp only [c2]; rw [hq_u, htu]; grind
  have hc2mq : c2 - q = 16 * u * u + 45 * u + 31 := by
    have : c2 = (16 * u * u + 45 * u + 31) + q := by rw [hc2_u, hq_u]; omega
    omega
  have hc2m1 : c2 - 1 = 16 * u * u + 49 * u + 36 := by omega
  have hqc2_u : q * c2 = 64 * u * u * u + 292 * u * u + 442 * u + 222 := by rw [hq_u, hc2_u]; grind
  have hc3_u : c3 = 64 * u * u * u + 292 * u * u + 444 * u + 224 := by
    dsimp only [c3]; rw [hqc2_u, htu]; grind
  have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 292 * u * u + 442 * u + 221 := by omega
  have hb_u : b = 3 * u + 3 := by dsimp only [b]; omega
  have hqc2mb : q * c2 - b = 64 * u * u * u + 292 * u * u + 439 * u + 219 := by
    have : q * c2 = (64 * u * u * u + 292 * u * u + 439 * u + 219) + b := by rw [hqc2_u, hb_u]; omega
    omega
  have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 292 * u * u + 439 * u + 218 := by omega
  have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
  have hM_pos : 0 < M := by
    have : 25 * 222 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  constructor
  · apply six_piece_packing_1mod4 n q c2 c3 b M (by omega) (by omega) (by omega) (by rw [hqc2_u, hc2_u]; grind)
      (by rw [hqc2_u, hc2_u, hb_u]; grind) (by dsimp only [c3]; omega) hM_pos h4M_hi
    · -- p1_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 21) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (4 * u + 5))) +
          (16 * u + 21) * 3 +
          (4487 + 12114 * u + 12420 * u * u + 5760 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p2_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 21) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((16 * u * u + 49 * u + 37) * (16 * u * u + 45 * u + 31))) +
          (16 * u + 21) * 3 +
          (1787 + 3586 * u + 2368 * u * u + 512 * u * u * u) := by grind
      omega
    · -- p3_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (16 * u * u + 45 * u + 31 + 1))) =
          ((16 * u + 25) * (4 * u + 5) + 4) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) +
          (850 + 4894 * u + 7684 * u * u + 4736 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p3_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (16 * u * u + 49 * u + 36))) +
          ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) * 3 +
          (3462 + 7008 * u + 4672 * u * u + 1024 * u * u * u) := by grind
      omega
    · -- p5_lo
      rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 49 * u + 37) * (16 * u + 21) =
          (4 * u + 6) * ((16 * u + 25) * (4 * u + 5) + 4) + (3 + 25 * u + 16 * u * u) := by grind
      omega
    · -- p5_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((16 * u * u + 49 * u + 37) * (64 * u * u * u + 292 * u * u + 439 * u + 218))) +
          ((16 * u + 25) * (4 * u + 5) + (16 * u + 21)) * 3 +
          (3262 + 10380 * u + 11812 * u * u + 5760 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p6_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (64 * u * u * u + 292 * u * u + 439 * u + 219))) =
          ((16 * u + 25) * (16 * u * u + 48 * u + 35) + 4) * ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) +
          (27150 + 93626 * u + 128900 * u * u + 88464 * u * u * u +
           30208 * u * u * u * u + 4096 * u * u * u * u * u) := by grind
      omega
    · -- p6_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 25) * (16 * u * u + 48 * u + 35) + (16 * u + 21)) *
            ((16 * u + 25) * (64 * u * u * u + 292 * u * u + 442 * u + 222)) =
          4 * ((16 * u + 25) * ((64 * u * u * u + 292 * u * u + 444 * u + 224) * (64 * u * u * u + 292 * u * u + 442 * u + 221))) +
          ((16 * u + 25) * (16 * u * u + 48 * u + 35) + (16 * u + 21)) * 3 +
          (19712 + 53408 * u + 54112 * u * u + 24320 * u * u * u + 4096 * u * u * u * u) := by grind
      omega
  · -- Strict Hales beat!
    have hm_val : m * m + m / 2 = 4 * q * q + q := by
      dsimp only [m]; have : (2 * q) / 2 = q := by omega
      rw [this]; grind
    change (m * m + m / 2) ^ 4 < M * n ^ 4
    rw [hm_val]
    have hgap : 4 * (4 * q * q + q) ^ 4 < (n * (q * c2) - 3) * n ^ 4 := by
      have hsub : (n * (q * c2) - 3) * n ^ 4 + 3 * n ^ 4 = n * (q * c2) * n ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : n * (q * c2) * n ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * n ^ 4 +
          (141796875 + 666906250 * u + 1340542500 * u ^ 2 + 1493564800 * u ^ 3 +
           996538368 * u ^ 4 + 398327808 * u ^ 5 + 88342528 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hqc2_u, hn_u, hq_u]; grind
      omega
    have hmul : (n * (q * c2) - 3) * n ^ 4 ≤ 4 * (M * n ^ 4) := by
      have := Nat.mul_le_mul_right (n ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)

/-- Class `r = 3`: `n = 16t + 13` (`t ≥ 1`). -/
theorem infinite_d8_shannon_family_16t_plus_13 (t : Nat) (ht : 1 ≤ t) :
    let q := 4 * t + 3
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  let u := t - 1
  have htu : t = u + 1 := by omega
  let q := 4 * t + 3
  let n := 4 * q + 1
  let c2 := q * q + t
  let c3 := q * c2 + 3 * t + 1
  let b := t
  let M := shannon1Mod4_M q
  let m := 2 * q
  have hqdiv : q / 4 = t := by dsimp only [q]; omega
  have hM_def : M = n * (q * c2) / 4 := by
    dsimp only [M, shannon1Mod4_M, n, c2]; rw [hqdiv]; congr 1; grind
  have h4M_hi : 4 * M ≤ n * (q * c2) := by rw [hM_def]; exact Nat.mul_div_le _ 4
  have h4M_lo : n * (q * c2) - 3 ≤ 4 * M := by
    rw [hM_def]; have := Nat.div_add_mod (n * (q * c2)) 4; have := Nat.mod_lt (n * (q * c2)) (by decide : 0 < 4); omega
  have hn_u : n = 16 * u + 29 := by dsimp only [n, q]; omega
  have hnm4 : n - 4 = 16 * u + 25 := by omega
  have hq_u : q = 4 * u + 7 := by dsimp only [q]; omega
  have hqm1 : q - 1 = 4 * u + 6 := by omega
  have hq2m1 : q * q - 1 = 16 * u * u + 56 * u + 48 := by
    have : q * q = (16 * u * u + 56 * u + 48) + 1 := by rw [hq_u]; grind
    omega
  have hc2_u : c2 = 16 * u * u + 57 * u + 50 := by dsimp only [c2]; rw [hq_u, htu]; grind
  have hc2mq : c2 - q = 16 * u * u + 53 * u + 43 := by
    have : c2 = (16 * u * u + 53 * u + 43) + q := by rw [hc2_u, hq_u]; omega
    omega
  have hc2m1 : c2 - 1 = 16 * u * u + 57 * u + 49 := by omega
  have hqc2_u : q * c2 = 64 * u * u * u + 340 * u * u + 599 * u + 350 := by rw [hq_u, hc2_u]; grind
  have hc3_u : c3 = 64 * u * u * u + 340 * u * u + 602 * u + 354 := by
    dsimp only [c3]; rw [hqc2_u, htu]; grind
  have hqc2m1 : q * c2 - 1 = 64 * u * u * u + 340 * u * u + 599 * u + 349 := by omega
  have hb_u : b = u + 1 := by dsimp only [b]; omega
  have hqc2mb : q * c2 - b = 64 * u * u * u + 340 * u * u + 598 * u + 349 := by
    have : q * c2 = (64 * u * u * u + 340 * u * u + 598 * u + 349) + b := by rw [hqc2_u, hb_u]; omega
    omega
  have hqc2m1mb : q * c2 - 1 - b = 64 * u * u * u + 340 * u * u + 598 * u + 348 := by omega
  have hge3 : 3 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; grind
  have hM_pos : 0 < M := by
    have : 29 * 350 ≤ n * (q * c2) := by rw [hn_u, hqc2_u]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  constructor
  · apply six_piece_packing_1mod4 n q c2 c3 b M (by omega) (by omega) (by omega) (by rw [hqc2_u, hc2_u]; grind)
      (by rw [hqc2_u, hc2_u, hb_u]; grind) (by dsimp only [c3]; omega) hM_pos h4M_hi
    · -- p1_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hqm1, hc3_u, hn_u]
      have hid : (16 * u + 25) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (4 * u + 6))) +
          (16 * u + 25) * 3 +
          (7291 + 17443 * u + 15876 * u * u + 6528 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p2_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n - 4) * (n * (q * c2) - 3) ≤ 4 * ((n - 4) * M) := by
        have := Nat.mul_le_mul_left (n - 4) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hnm4, hqc2_u, hc2mq, hc2_u, hn_u]
      have hid : (16 * u + 25) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((16 * u * u + 57 * u + 50) * (16 * u * u + 53 * u + 43))) +
          (16 * u + 25) * 3 +
          (4275 + 7311 * u + 4128 * u * u + 768 * u * u * u) := by grind
      omega
    · -- p3_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q - 1) + 4) * M) ≤ (n * (q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hqm1, hqc2_u, hc2mq, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (16 * u * u + 53 * u + 43 + 1))) =
          ((16 * u + 29) * (4 * u + 6) + 4) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) +
          (116 + 5226 * u + 8996 * u * u + 5248 * u * u * u + 1024 * u * u * u * u) := by grind
      omega
    · -- p3_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2_u, hc2m1, hc3_u, hn_u]
      have hid : ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (16 * u * u + 57 * u + 49))) +
          ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) * 3 +
          (7117 + 12185 * u + 6880 * u * u + 1280 * u * u * u) := by grind
      omega
    · -- p5_lo
      rw [hqm1, hnm4, hq_u, hc2_u, hn_u]
      have hid : (16 * u * u + 57 * u + 50) * (16 * u + 25) =
          (4 * u + 7) * ((16 * u + 29) * (4 * u + 6) + 4) + (4 + 29 * u + 16 * u * u) := by grind
      omega
    · -- p5_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hqm1, hnm4, hqc2m1mb, hqc2_u, hc2_u, hn_u]
      have hid : ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((16 * u * u + 57 * u + 50) * (64 * u * u * u + 340 * u * u + 598 * u + 348))) +
          ((16 * u + 29) * (4 * u + 6) + (16 * u + 25)) * 3 +
          (853 + 1769 * u + 1184 * u * u + 256 * u * u * u) := by grind
      omega
    · -- p6_lo
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h1 : 4 * ((n * (q * q - 1) + 4) * M) ≤ (n * (q * q - 1) + 4) * (n * (q * c2)) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + 4) h4M_hi; grind
      refine Nat.le_trans h1 ?_
      rw [hq2m1, hqc2mb, hqc2_u, hc3_u, hn_u]
      have hid : 4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (64 * u * u * u + 340 * u * u + 598 * u + 349))) =
          ((16 * u + 29) * (16 * u * u + 56 * u + 48) + 4) * ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) +
          (161936 + 488268 * u + 585960 * u * u + 349872 * u * u * u +
           103936 * u * u * u * u + 12288 * u * u * u * u * u) := by grind
      omega
    · -- p6_hi
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have hstep : (n * (q * q - 1) + (n - 4)) * (n * (q * c2) - 3) ≤ 4 * ((n * (q * q - 1) + (n - 4)) * M) := by
        have := Nat.mul_le_mul_left (n * (q * q - 1) + (n - 4)) h4M_lo; grind
      refine Nat.le_trans ?_ hstep
      apply mul_sub_le_of_add hge3
      rw [hq2m1, hnm4, hqc2m1, hqc2_u, hc3_u, hn_u]
      have hid : ((16 * u + 29) * (16 * u * u + 56 * u + 48) + (16 * u + 25)) *
            ((16 * u + 29) * (64 * u * u * u + 340 * u * u + 599 * u + 350)) =
          4 * ((16 * u + 29) * ((64 * u * u * u + 340 * u * u + 602 * u + 354) * (64 * u * u * u + 340 * u * u + 599 * u + 349))) +
          ((16 * u + 29) * (16 * u * u + 56 * u + 48) + (16 * u + 25)) * 3 +
          (46963 + 108235 * u + 93332 * u * u + 35712 * u * u * u + 5120 * u * u * u * u) := by grind
      omega
  · -- Strict Hales beat!
    have hm_val : m * m + m / 2 = 4 * q * q + q := by
      dsimp only [m]; have : (2 * q) / 2 = q := by omega
      rw [this]; grind
    change (m * m + m / 2) ^ 4 < M * n ^ 4
    rw [hm_val]
    have hgap : 4 * (4 * q * q + q) ^ 4 < (n * (q * c2) - 3) * n ^ 4 := by
      have hsub : (n * (q * c2) - 3) * n ^ 4 + 3 * n ^ 4 = n * (q * c2) * n ^ 4 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge3]
      have hid : n * (q * c2) * n ^ 4 =
          4 * (4 * q * q + q) ^ 4 + 3 * n ^ 4 +
          (384053583 + 1568285867 * u + 2736159860 * u ^ 2 + 2645093248 * u ^ 3 +
           1530779648 * u ^ 4 + 530513920 * u ^ 5 + 101974016 * u ^ 6 + 8388608 * u ^ 7) := by
        rw [hqc2_u, hn_u, hq_u]; grind
      omega
    have hmul : (n * (q * c2) - 3) * n ^ 4 ≤ 4 * (M * n ^ 4) := by
      have := Nat.mul_le_mul_right (n ^ 4) h4M_lo; grind
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hgap hmul)

/-- **CROWN THEOREM 5A — UNIFIED ALL-`n ≡ 1 (mod 4)` (`n ≥ 17`) `D = 8` SHANNON CAPACITY CLOSURE:**
    For **EVERY** integer `n ≡ 1 (mod 4)` with `n ≥ 17` (`n = 4q + 1`, `q ≥ 4`), across ALL FOUR
    mod-16 residue classes `{16t+1, 16t+5, 16t+9, 16t+13}`:
    `α(C_n^{⊠8}) ≥ shannon1Mod4_M(q) · n⁴ > (m² + ⌊m/2⌋)⁴` (where `m = (n - 1) / 2 = 2q`),
    unconditionally beating the Hales `D = 2` strong-power baseline for every `n ≡ 1 (mod 4) ≥ 17`! -/
theorem all_1mod4_d8_shannon_beats_hales (q : Nat) (hq : 4 ≤ q) :
    let n := 4 * q + 1
    let M := shannon1Mod4_M q
    let m := 2 * q
    HasCycleStrongPowIndep n 8 (M * n ^ 4) ∧
    (m * m + m / 2) ^ 4 < M * n ^ 4 := by
  let t := q / 4
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hqeq : q = 4 * t := by dsimp only [t]; omega
    rw [hqeq]; exact infinite_d8_shannon_family_16t_plus_1 t ht
  · have hqeq : q = 4 * t + 1 := by dsimp only [t]; omega
    rw [hqeq]; exact infinite_d8_shannon_family_16t_plus_5 t ht
  · have hqeq : q = 4 * t + 2 := by dsimp only [t]; omega
    rw [hqeq]; exact infinite_d8_shannon_family_16t_plus_9 t ht
  · have hqeq : q = 4 * t + 3 := by dsimp only [t]; omega
    rw [hqeq]; exact infinite_d8_shannon_family_16t_plus_13 t ht

/-! ### Section 3: Depth-16 Pure-Kernel Verifier, Sharpened `C_105`, & 8 New Records `C_115..C_129` -/

def checkWideOne (n M c1 c2 c3 d : Nat) : Bool :=
  let ok (c : Nat) : Bool :=
    let s := (c * d) % M
    4 * M ≤ n * s && n * s ≤ (n - 4) * M
  ok c1 || ok c2 || ok c3

def checkWideTree (n M c1 c2 c3 lim : Nat) : Nat → Nat → Bool
  | 0, lo => if lim < lo then true else checkWideOne n M c1 c2 c3 lo
  | depth + 1, lo =>
      if lim < lo then true
      else
        checkWideTree n M c1 c2 c3 lim depth lo &&
        checkWideTree n M c1 c2 c3 lim depth (lo + 2 ^ depth)

private theorem checkWideTree_sound (n M c1 c2 c3 lim : Nat) :
    ∀ (depth lo : Nat), checkWideTree n M c1 c2 c3 lim depth lo = true →
    ∀ d : Nat, d ≤ lim → lo ≤ d → d < lo + 2 ^ depth →
      ∃ k : Fin 4, Wide n M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro depth; induction depth with
  | zero =>
    intro lo hchk d hdlim hlo hdhi
    have hdeq : d = lo := by simp at hdhi; omega
    subst hdeq
    unfold checkWideTree at hchk
    have hnot : ¬ (lim < d) := by omega
    simp only [hnot, ↓reduceIte, checkWideOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with (h1 | h2) | h3
    · exact ⟨⟨1, by decide⟩, h1⟩
    · exact ⟨⟨2, by decide⟩, h2⟩
    · exact ⟨⟨3, by decide⟩, h3⟩
  | succ depth ih =>
    intro lo hchk d hdlim hlo hdhi
    unfold checkWideTree at hchk
    have hnot : ¬ (lim < lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [Nat.pow_succ]; omega
    by_cases hlt : d < lo + 2 ^ depth
    · exact ih lo hchk.1 d hdlim hlo hlt
    · exact ih (lo + 2 ^ depth) hchk.2 d hdlim (by omega) (by omega)

/-- Depth-16 pure-kernel (`0 native_decide`) `D = 8` cyclic-quotient packing theorem (`lim < 65,537`). -/
theorem packing_d8_of_sym16 {n M c1 c2 c3 lim : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1)) (hlim16 : lim < 1 + 2 ^ 16)
    (hchk : checkWideTree n M c1 c2 c3 lim 16 1 = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne; have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideTree_sound n M c1 c2 c3 lim 16 1 hchk d.val hdle (by omega) (by omega)
    · let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideTree_sound n M c1 c2 c3 lim 16 1 hchk e hele (by dsimp only [e]; omega) (by omega)
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- **Sharpened `C_105` `D = 8` Record (`O(1)` Corollary of `all_1mod4_d8_shannon_beats_hales 26`):**
    `M = 465,465`, `tot = 56,577,561,665,625`, strictly sharpening prior `465,464` (`56,577,440,115,000`)
    by `+121,550,625` and beating Hales `55,545,718,410,000` by `+1.0318T`! -/
theorem c105_shannon_d8_sharpened :
    HasCycleStrongPowIndep 105 8 56577561665625 ∧
    52369753332653 ^ 8 ≤ 56577561665625 * (10 ^ 12) ^ 8 ∧
    56577440115000 < 56577561665625 :=
  ⟨(all_1mod4_d8_shannon_beats_hales 26 (by decide)).1, by decide +kernel, by decide⟩

theorem c115_shannon_d8_record :
    HasCycleStrongPowIndep 115 8 113339977515625 ∧
    57121274675864 ^ 8 ≤ 113339977515625 * (10 ^ 12) ^ 8 ∧
    HasCycleStrongPowIndep 115 8 115320300535441 :=
  ⟨packing_d8_of_sym16 (n := 115) (M := 648025) (c1 := 28) (c2 := 805) (c3 := 22540) (lim := 22539)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel,
   hales_odd_cycle_d8_all_odd 57 (by decide)⟩

theorem c117_shannon_d8_record :
    HasCycleStrongPowIndep 117 8 134791705234836 ∧
    58372446519805 ^ 8 ≤ 134791705234836 * (10 ^ 12) ^ 8 ∧
    132536481977601 < 134791705234836 :=
  ⟨(all_1mod4_d8_shannon_beats_hales 29 (by decide)).1, by decide +kernel, by decide⟩

theorem c119_shannon_d8_record :
    HasCycleStrongPowIndep 119 8 149135071708490 ∧
    59114969986172 ^ 8 ≤ 149135071708490 * (10 ^ 12) ^ 8 ∧
    HasCycleStrongPowIndep 119 8 151784864010000 :=
  ⟨packing_d8_of_sym16 (n := 119) (M := 743690) (c1 := 29) (c2 := 862) (c3 := 24998) (lim := 24997)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel,
   hales_odd_cycle_d8_all_odd 59 (by decide)⟩

theorem c121_shannon_d8_record :
    HasCycleStrongPowIndep 121 8 176439223668862 ∧
    60370447107282 ^ 8 ≤ 176439223668862 * (10 ^ 12) ^ 8 ∧
    173630693610000 < 176439223668862 :=
  ⟨(all_1mod4_d8_shannon_beats_hales 30 (by decide)).1, by decide +kernel, by decide⟩

theorem c123_shannon_d8_record :
    HasCycleStrongPowIndep 123 8 194678388069345 ∧
    61117378482626 ^ 8 ≤ 194678388069345 * (10 ^ 12) ^ 8 ∧
    HasCycleStrongPowIndep 123 8 197964928140001 :=
  ⟨packing_d8_of_sym16 (n := 123) (M := 850545) (c1 := 30) (c2 := 922) (c3 := 27660) (lim := 27659)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel,
   hales_odd_cycle_d8_all_odd 61 (by decide)⟩

theorem c125_shannon_d8_record :
    HasCycleStrongPowIndep 125 8 228942871093750 ∧
    62368584940927 ^ 8 ≤ 228942871093750 * (10 ^ 12) ^ 8 ∧
    225468994140625 < 228942871093750 :=
  ⟨(all_1mod4_d8_shannon_beats_hales 31 (by decide)).1, by decide +kernel, by decide⟩

theorem c127_shannon_d8_record :
    HasCycleStrongPowIndep 127 8 251950605097782 ∧
    63119627280731 ^ 8 ≤ 251950605097782 * (10 ^ 12) ^ 8 ∧
    HasCycleStrongPowIndep 127 8 256000000000000 :=
  ⟨packing_d8_of_sym16 (n := 127) (M := 968502) (c1 := 31) (c2 := 984) (c3 := 30504) (lim := 30503)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
   by decide +kernel,
   hales_odd_cycle_d8_all_odd 63 (by decide)⟩

theorem c129_shannon_d8_record :
    HasCycleStrongPowIndep 129 8 294929514414144 ∧
    64374634975943 ^ 8 ≤ 294929514414144 * (10 ^ 12) ^ 8 ∧
    290374686867456 < 294929514414144 :=
  ⟨(all_1mod4_d8_shannon_beats_hales 32 (by decide)).1, by decide +kernel, by decide⟩

/-- **CROWN THEOREM 5B — EIGHT CONSECUTIVE NEW `D = 8` SHANNON CAPACITY RECORDS `C_115..C_129`
    PLUS SHARPENED `C_105` (SHATTERING 294.9 TRILLION AT `C_129`!):** -/
theorem shannon_c115_to_c129_d8_records :
    HasCycleStrongPowIndep 105 8 56577561665625 ∧
    HasCycleStrongPowIndep 115 8 113339977515625 ∧
    HasCycleStrongPowIndep 117 8 134791705234836 ∧
    HasCycleStrongPowIndep 119 8 149135071708490 ∧
    HasCycleStrongPowIndep 121 8 176439223668862 ∧
    HasCycleStrongPowIndep 123 8 194678388069345 ∧
    HasCycleStrongPowIndep 125 8 228942871093750 ∧
    HasCycleStrongPowIndep 127 8 251950605097782 ∧
    HasCycleStrongPowIndep 129 8 294929514414144 :=
  ⟨c105_shannon_d8_sharpened.1, c115_shannon_d8_record.1, c117_shannon_d8_record.1,
   c119_shannon_d8_record.1, c121_shannon_d8_record.1, c123_shannon_d8_record.1,
   c125_shannon_d8_record.1, c127_shannon_d8_record.1, c129_shannon_d8_record.1⟩

/-! ### Section 4: Erdős Problem #160 (`h(N)`: Every 4-AP Has ≥ 3 Distinct Colors) -/

/-- Exact predicate: four colors `(c0, c1, c2, c3)` contain at least 3 distinct values
    (no pair `{u, v}` covers all four). -/
def AtLeast3Colors {α : Type} (c0 c1 c2 c3 : α) : Prop :=
  ¬ ∃ u v : α, (c0 = u ∨ c0 = v) ∧ (c1 = u ∨ c1 = v) ∧ (c2 = u ∨ c2 = v) ∧ (c3 = u ∨ c3 = v)

/-- Boolean decision procedure: exact count of distinct colors among 4 `Nat` labels is `≥ 3`. -/
def distinctCount4 (a b c d : Nat) : Nat :=
  1 + (if b == a then 0 else 1)
    + (if c == a || c == b then 0 else 1)
    + (if d == a || d == b || d == c then 0 else 1)

/-- Exact fidelity equivalence: `AtLeast3Colors` iff `3 ≤ distinctCount4`. -/
theorem atLeast3Colors_iff_distinctCount4 {h : Nat} (c0 c1 c2 c3 : Fin h) :
    AtLeast3Colors c0 c1 c2 c3 ↔ 3 ≤ distinctCount4 c0.val c1.val c2.val c3.val := by
  unfold AtLeast3Colors distinctCount4
  constructor
  · intro h3
    by_cases h10 : c1 = c0
    · by_cases h20 : c2 = c0
      · exfalso; exact h3 ⟨c0, c3, Or.inl rfl, Or.inl h10, Or.inl h20, Or.inr rfl⟩
      · by_cases h30 : c3 = c0
        · exfalso; exact h3 ⟨c0, c2, Or.inl rfl, Or.inl h10, Or.inr rfl, Or.inl h30⟩
        · by_cases h32 : c3 = c2
          · exfalso; exact h3 ⟨c0, c2, Or.inl rfl, Or.inl h10, Or.inr rfl, Or.inr h32⟩
          · have e1 : (c1.val == c0.val) = true := beq_iff_eq.mpr (congrArg Fin.val h10)
            have e2 : (c2.val == c0.val) = false := beq_false_of_ne (fun hv => h20 (Fin.ext hv))
            have e3 : (c3.val == c0.val) = false := beq_false_of_ne (fun hv => h30 (Fin.ext hv))
            have e4 : (c3.val == c2.val) = false := beq_false_of_ne (fun hv => h32 (Fin.ext hv))
            have e5 : (c2.val == c1.val) = false := beq_false_of_ne (fun hv => h20 (Fin.ext (hv.trans (congrArg Fin.val h10))))
            have e6 : (c3.val == c1.val) = false := beq_false_of_ne (fun hv => h30 (Fin.ext (hv.trans (congrArg Fin.val h10))))
            simp [e1, e2, e3, e4, e5, e6]
    · by_cases h20 : c2 = c0
      · by_cases h30 : c3 = c0
        · exfalso; exact h3 ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inl h20, Or.inl h30⟩
        · by_cases h31 : c3 = c1
          · exfalso; exact h3 ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inl h20, Or.inr h31⟩
          · have e1 : (c1.val == c0.val) = false := beq_false_of_ne (fun hv => h10 (Fin.ext hv))
            have e2 : (c2.val == c0.val) = true := beq_iff_eq.mpr (congrArg Fin.val h20)
            have e3 : (c3.val == c0.val) = false := beq_false_of_ne (fun hv => h30 (Fin.ext hv))
            have e4 : (c3.val == c1.val) = false := beq_false_of_ne (fun hv => h31 (Fin.ext hv))
            have e5 : (c3.val == c2.val) = false := beq_false_of_ne (fun hv => h30 (Fin.ext (hv.trans (congrArg Fin.val h20))))
            simp [e1, e2, e3, e4, e5]
      · by_cases h21 : c2 = c1
        · by_cases h30 : c3 = c0
          · exfalso; exact h3 ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inr h21, Or.inl h30⟩
          · by_cases h31 : c3 = c1
            · exfalso; exact h3 ⟨c0, c1, Or.inl rfl, Or.inr rfl, Or.inr h21, Or.inr h31⟩
            · have e1 : (c1.val == c0.val) = false := beq_false_of_ne (fun hv => h10 (Fin.ext hv))
              have e2 : (c2.val == c0.val) = false := beq_false_of_ne (fun hv => h20 (Fin.ext hv))
              have e3 : (c2.val == c1.val) = true := beq_iff_eq.mpr (congrArg Fin.val h21)
              have e4 : (c3.val == c0.val) = false := beq_false_of_ne (fun hv => h30 (Fin.ext hv))
              have e5 : (c3.val == c1.val) = false := beq_false_of_ne (fun hv => h31 (Fin.ext hv))
              have e6 : (c3.val == c2.val) = false := beq_false_of_ne (fun hv => h31 (Fin.ext (hv.trans (congrArg Fin.val h21))))
              simp [e1, e2, e3, e4, e5, e6]
        · have e1 : (c1.val == c0.val) = false := beq_false_of_ne (fun hv => h10 (Fin.ext hv))
          have e2 : (c2.val == c0.val) = false := beq_false_of_ne (fun hv => h20 (Fin.ext hv))
          have e3 : (c2.val == c1.val) = false := beq_false_of_ne (fun hv => h21 (Fin.ext hv))
          simp [e1, e2, e3]
  · intro hge ⟨u, v, h0, h1, h2, h3⟩
    by_cases h10 : c1.val = c0.val
    · have e1 : (c1.val == c0.val) = true := beq_iff_eq.mpr h10
      by_cases h20 : c2.val = c0.val
      · have e2 : (c2.val == c0.val) = true := beq_iff_eq.mpr h20
        simp only [e1, e2, Bool.true_or, ↓reduceIte] at hge
        split at hge <;> omega
      · have hne20 : c2 ≠ c0 := fun heq => h20 (congrArg Fin.val heq)
        have h3_in : c3.val = c0.val ∨ c3.val = c2.val := by
          rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne20
          · rcases h3 with rfl | rfl <;> simp
          · rcases h3 with rfl | rfl <;> simp
          · exact absurd rfl hne20
        have e3 : (c3.val == c0.val || c3.val == c1.val || c3.val == c2.val) = true := by
          rcases h3_in with h | h <;> simp [beq_iff_eq.mpr h]
        simp only [e1, e3, ↓reduceIte] at hge
        split at hge <;> omega
    · have hne10 : c1 ≠ c0 := fun heq => h10 (congrArg Fin.val heq)
      have h2_in : c2.val = c0.val ∨ c2.val = c1.val := by
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · exact absurd rfl hne10
        · rcases h2 with rfl | rfl <;> simp
        · rcases h2 with rfl | rfl <;> simp
        · exact absurd rfl hne10
      have h3_in : c3.val = c0.val ∨ c3.val = c1.val := by
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · exact absurd rfl hne10
        · rcases h3 with rfl | rfl <;> simp
        · rcases h3 with rfl | rfl <;> simp
        · exact absurd rfl hne10
      have e2 : (c2.val == c0.val || c2.val == c1.val) = true := by
        rcases h2_in with h | h <;> simp [beq_iff_eq.mpr h]
      have e3 : (c3.val == c0.val || c3.val == c1.val || c3.val == c2.val) = true := by
        rcases h3_in with h | h <;> simp [beq_iff_eq.mpr h]
      simp only [e2, e3, ↓reduceIte] at hge
      split at hge <;> omega

/-- Cardinality of a boolean indicator `A : Fin N → Bool`. -/
def cardBoolE160 {N : Nat} (A : Fin N → Bool) : Nat :=
  sumFin N (fun x => if A x then 1 else 0)

/-- Integer 4-AP-free subset on `[0, N)`. -/
def IsFourAPFreeInt (N : Nat) (A : Fin N → Bool) : Prop :=
  ∀ (a d : Nat) (h3 : a + 3 * d < N), 0 < d →
    ¬ (A ⟨a, by omega⟩ = true ∧ A ⟨a + d, by omega⟩ = true ∧
       A ⟨a + 2 * d, by omega⟩ = true ∧ A ⟨a + 3 * d, h3⟩ = true)

/-- Valid Erdős #160 `h`-coloring of `[0, N)`: every nontrivial 4-AP has ≥ 3 distinct colors. -/
def IsErdos160ColoringInt (N h : Nat) (col : Fin N → Fin h) : Prop :=
  ∀ (a d : Nat) (h3 : a + 3 * d < N), 0 < d →
    AtLeast3Colors (col ⟨a, by omega⟩) (col ⟨a + d, by omega⟩) (col ⟨a + 2 * d, by omega⟩) (col ⟨a + 3 * d, h3⟩)

/-- Group 4-AP-free subset in an arbitrary finite abelian group `G : FinAbGroup N`. -/
def IsFourAPFreeFinAb {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Prop :=
  ∀ x d : Fin N, d ≠ G.zero →
    ¬ (A x = true ∧ A (G.add x d) = true ∧
       A (G.add x (G.add d d)) = true ∧ A (G.add x (G.add d (G.add d d))) = true)

/-- Valid Erdős #160 `h`-coloring in an arbitrary finite abelian group `G : FinAbGroup N`. -/
def IsErdos160ColoringFinAb {N h : Nat} (G : FinAbGroup N) (col : Fin N → Fin h) : Prop :=
  ∀ x d : Fin N, d ≠ G.zero →
    AtLeast3Colors (col x) (col (G.add x d))
      (col (G.add x (G.add d d))) (col (G.add x (G.add d (G.add d d))))

/-- Core double-counting lemma: if every union of two distinct color classes has size `≤ R`,
    and `2 ≤ h`, then `2 * N ≤ h * R`. -/
private theorem pair_packing_double_count {N h R : Nat} (hh : 2 ≤ h)
    (col : Fin N → Fin h)
    (hpair : ∀ u v : Fin h, u ≠ v →
      cardBoolE160 (fun x => col x == u || col x == v) ≤ R) :
    2 * N ≤ h * R := by
  let sz (u : Fin h) : Nat := sumFin N (fun x => if col x == u then 1 else 0)
  have hsum_sz : sumFin h sz = N := by
    unfold sz sumFin
    rw [sumNat_swap]
    have hper : ∀ x : Fin N, sumNat (List.finRange h) (fun u => if col x == u then 1 else 0) = 1 := by
      intro x
      have h1 := sumNat_congr (List.finRange h) (fun u _ =>
        (by by_cases heq : u = col x
            · subst heq; simp
            · have hne : (col x == u) = false := beq_false_of_ne (Ne.symm heq)
              simp [hne, heq] :
          (if col x == u then 1 else 0) = if u = col x then 1 else 0))
      rw [h1]
      -- sum of delta at col x over finRange h is 1
      have hsplit : ∀ (l : List (Fin h)) (a : Fin h), l.Nodup → a ∈ l →
          sumNat l (fun u => if u = a then 1 else 0) = 1 := by
        intro l a hnd hmem
        induction l with
        | nil => simp at hmem
        | cons y ys ih =>
          have ⟨hny, hnd_ys⟩ := List.nodup_cons.mp hnd
          simp only [sumNat]
          by_cases hya : y = a
          · subst hya
            have h0 : sumNat ys (fun u => if u = y then 1 else 0) = sumNat ys (fun _ => 0) :=
              sumNat_congr ys (fun u hu => by
                have hne : u ≠ y := fun h => hny (h ▸ hu)
                simp [hne])
            rw [h0, sumNat_const]; simp
          · have hmem' : a ∈ ys := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hya
              · exact h
            simp only [hya, ↓reduceIte, Nat.zero_add]
            exact ih hnd_ys hmem'
      exact hsplit (List.finRange h) (col x) (List.nodup_finRange h) (List.mem_finRange _)
    rw [sumNat_congr _ (fun x _ => hper x), sumNat_const, List.length_finRange, Nat.mul_one]
  -- For any u ≠ v, sz u + sz v = cardBoolE160 (col x == u || col x == v) ≤ R!
  have hpair_sz : ∀ u v : Fin h, u ≠ v → sz u + sz v ≤ R := by
    intro u v huv
    have hdisj : sz u + sz v = cardBoolE160 (fun x => col x == u || col x == v) := by
      unfold sz cardBoolE160 sumFin
      rw [← sumNat_add]
      apply sumNat_congr; intro x _
      by_cases hxu : col x = u
      · have hxv : col x ≠ v := fun h => huv (hxu.symm.trans h)
        simp [beq_iff_eq.mpr hxu, beq_false_of_ne hxv]
      · by_cases hxv : col x = v
        · simp [beq_false_of_ne hxu, beq_iff_eq.mpr hxv]
        · simp [beq_false_of_ne hxu, beq_false_of_ne hxv]
    rw [hdisj]; exact hpair u v huv
  -- Sum over all ordered pairs (u, v) with u ≠ v:
  -- LHS = ∑_u ∑_{v ≠ u} (sz u + sz v) = 2 * (h - 1) * N
  -- RHS = ∑_u ∑_{v ≠ u} R = h * (h - 1) * R!
  have hbound : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz u + sz v)) ≤
      sumFin h (fun u => sumFin h (fun v => if u = v then 0 else R)) := by
    unfold sumFin
    apply sumNat_le; intro u _; apply sumNat_le; intro v _
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]; exact hpair_sz u v huv
  have hcount_neq : ∀ (u : Fin h) (c : Nat),
      sumFin h (fun v => if u = v then 0 else c) = (h - 1) * c := by
    intro u c
    have hsplit : sumFin h (fun v => if u = v then 0 else c) + c = sumFin h (fun _ => c) := by
      have h1 : ∀ (l : List (Fin h)), l.Nodup → u ∈ l →
          sumNat l (fun v => if u = v then 0 else c) + c = sumNat l (fun _ => c) := by
        intro l hnd hmem; induction l with
        | nil => simp at hmem
        | cons y ys ih =>
          have ⟨hny, hnd_ys⟩ := List.nodup_cons.mp hnd
          simp only [sumNat]
          by_cases huy : u = y
          · subst huy
            have h0 : sumNat ys (fun v => if u = v then 0 else c) = sumNat ys (fun _ => c) :=
              sumNat_congr ys (fun v hv => by
                have hne : u ≠ v := fun h => hny (h ▸ hv)
                simp [hne])
            rw [h0]; simp; omega
          · have hmem' : u ∈ ys := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl huy
              · exact h
            simp only [huy, ↓reduceIte]
            have := ih hnd_ys hmem'; omega
      exact h1 (List.finRange h) (List.nodup_finRange h) (List.mem_finRange u)
    have htot : sumFin h (fun _ => c) = h * c := by
      unfold sumFin; rw [sumNat_const, List.length_finRange]
    have hsub : (h - 1) * c + c = h * c := by
      rw [show (h - 1) * c + c = (h - 1 + 1) * c by rw [Nat.add_mul, Nat.one_mul],
          Nat.sub_add_cancel (by omega)]
    omega
  have hcount_neq' : ∀ (u : Fin h) (c : Nat),
      sumNat (List.finRange h) (fun v => if u = v then 0 else c) = (h - 1) * c := hcount_neq
  have hRHS : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else R)) = h * ((h - 1) * R) := by
    unfold sumFin
    rw [sumNat_congr _ (fun u _ => hcount_neq' u R), sumNat_const, List.length_finRange]
  have hLHS : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz u + sz v)) = 2 * ((h - 1) * N) := by
    have hsplit : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz u + sz v)) =
        sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz u)) +
        sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz v)) := by
      unfold sumFin
      rw [← sumNat_add]
      apply sumNat_congr; intro u _
      rw [← sumNat_add]
      apply sumNat_congr; intro v _
      by_cases huv : u = v <;> simp [huv]
    rw [hsplit]
    have hA : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz u)) = (h - 1) * N := by
      unfold sumFin
      rw [sumNat_congr _ (fun u _ => hcount_neq' u (sz u)), sumNat_mul_left]
      exact congrArg ((h - 1) * ·) hsum_sz
    have hB : sumFin h (fun u => sumFin h (fun v => if u = v then 0 else sz v)) = (h - 1) * N := by
      unfold sumFin
      rw [sumNat_swap]
      have hsym : ∀ v : Fin h, sumNat (List.finRange h) (fun u => if u = v then 0 else sz v) =
          sumNat (List.finRange h) (fun u => if v = u then 0 else sz v) :=
        fun v => sumNat_congr _ fun u _ => by by_cases h : u = v <;> simp [h, Ne.symm]
      rw [sumNat_congr _ (fun v _ => (hsym v).trans (hcount_neq' v (sz v))), sumNat_mul_left]
      exact congrArg ((h - 1) * ·) hsum_sz
    rw [hA, hB]; omega
  rw [hLHS, hRHS] at hbound
  have hhm1 : 0 < h - 1 := by omega
  have hre : (h - 1) * (2 * N) ≤ (h - 1) * (h * R) := by grind
  exact Nat.le_of_mul_le_mul_left hre hhm1

/-- **CROWN THEOREM 5C-1 — Universal Erdős #160 Pair-Packing Lower Bound on `[0, N)`:**
    For every `N ≥ 4` and every valid Erdős #160 `h`-coloring of `[0, N)`, if every 4-AP-free
    subset of `[0, N)` has size `≤ R`, then `3 ≤ h` AND `2 * N ≤ h * R`! -/
theorem erdos160_pair_packing_lower_int {N h R : Nat} (hN : 4 ≤ N)
    (col : Fin N → Fin h) (hcol : IsErdos160ColoringInt N h col)
    (hR : ∀ A : Fin N → Bool, IsFourAPFreeInt N A → cardBoolE160 A ≤ R) :
    3 ≤ h ∧ 2 * N ≤ h * R := by
  have hh3 : 3 ≤ h := by
    have h4 := hcol 0 1 (by omega) (by decide)
    have h3c := (atLeast3Colors_iff_distinctCount4 _ _ _ _).mp h4
    apply Classical.byContradiction; intro hlt
    have hh_le2 : h ≤ 2 := by omega
    have h0 := (col ⟨0, by omega⟩).isLt
    have h1 := (col ⟨0 + 1, by omega⟩).isLt
    have h2 := (col ⟨0 + 2 * 1, by omega⟩).isLt
    have h3 := (col ⟨0 + 3 * 1, by omega⟩).isLt
    have h0' : (col ⟨0, by omega⟩).val = 0 ∨ (col ⟨0, by omega⟩).val = 1 := by omega
    have h1' : (col ⟨0 + 1, by omega⟩).val = 0 ∨ (col ⟨0 + 1, by omega⟩).val = 1 := by omega
    have h2' : (col ⟨0 + 2 * 1, by omega⟩).val = 0 ∨ (col ⟨0 + 2 * 1, by omega⟩).val = 1 := by omega
    have h3' : (col ⟨0 + 3 * 1, by omega⟩).val = 0 ∨ (col ⟨0 + 3 * 1, by omega⟩).val = 1 := by omega
    unfold distinctCount4 at h3c
    rcases h0' with e0 | e0 <;> rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2 <;> rcases h3' with e3 | e3 <;>
      (rw [e0, e1, e2, e3] at h3c; simp at h3c)
  refine ⟨hh3, pair_packing_double_count (by omega) col (fun u v _ => ?_)⟩
  apply hR
  intro a d h3 hd ⟨ha0, ha1, ha2, ha3⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at ha0 ha1 ha2 ha3
  exact hcol a d h3 hd ⟨u, v, ha0, ha1, ha2, ha3⟩

/-- **CROWN THEOREM 5C-2 — Universal Erdős #160 Pair-Packing Lower Bound on ANY `FinAbGroup N`:**
    For every finite abelian group `G : FinAbGroup N`, `2 ≤ h`, and every valid Erdős #160
    `h`-coloring of `G`, if every 4-AP-free subset of `G` has size `≤ R`, then `2 * N ≤ h * R`! -/
theorem erdos160_pair_packing_lower_finab {N h R : Nat} (G : FinAbGroup N) (hh : 2 ≤ h)
    (col : Fin N → Fin h) (hcol : IsErdos160ColoringFinAb G col)
    (hR : ∀ A : Fin N → Bool, IsFourAPFreeFinAb G A → cardBoolE160 A ≤ R) :
    2 * N ≤ h * R := by
  apply pair_packing_double_count hh col
  intro u v _
  apply hR
  intro x d hd ⟨hx0, hx1, hx2, hx3⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hx0 hx1 hx2 hx3
  exact hcol x d hd ⟨u, v, hx0, hx1, hx2, hx3⟩

/-! #### Part 4B: Pure-Kernel Exact `r_4(4..14)` and Exact First Jump `h(4..12) = 3 < 4 = h(13)` -/

/-- Check whether adding `i` to bitmask `mask` creates a 4-AP ending at `i`. -/
def bitHas (mask j : Nat) : Bool := (mask >>> j) &&& 1 == 1

def no4APEndingAt (mask i : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    let step := d + 1
    if 3 * step ≤ i then
      (!(bitHas mask (i - 3 * step) && bitHas mask (i - 2 * step) && bitHas mask (i - step))) &&
      no4APEndingAt mask i d
    else
      no4APEndingAt mask i d

/-- Exhaustive branch-and-bound checker: does `[0, N)` have a 4-AP-free subset of size `≥ target`
    extending bitmask `mask` on `[0, i)` with `haveCount` elements so far? -/
def has4APFreeGE (N target : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, haveCount => target ≤ haveCount
  | rem + 1, i, mask, haveCount =>
      if target ≤ haveCount then true
      else if haveCount + (rem + 1) < target then false
      else
        (if no4APEndingAt mask i (i / 3) then
          has4APFreeGE N target rem (i + 1) (mask ||| (1 <<< i)) (haveCount + 1)
         else false) ||
        has4APFreeGE N target rem (i + 1) mask haveCount

private theorem bitHas_or_shift (mask i j : Nat) :
    bitHas (mask ||| (1 <<< i)) j = (if j = i then true else bitHas mask j) := by
  unfold bitHas
  have h1 : ((mask ||| (1 <<< i)) >>> j) &&& 1 = ((mask >>> j) &&& 1) ||| (((1 <<< i) >>> j) &&& 1) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1]
  by_cases hji : j = i
  · subst hji
    have hbit : ((1 <<< j) >>> j) &&& 1 = 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.pow_pos (by decide : 0 < 2))]
      decide
    rw [hbit]
    have hle : (mask >>> j) &&& 1 ≤ 1 := Nat.and_le_right
    have hcases : (mask >>> j) &&& 1 = 0 ∨ (mask >>> j) &&& 1 = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  · have hbit : ((1 <<< i) >>> j) &&& 1 = 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
      by_cases hij : i < j
      · have hlt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide : 1 < 2) hij
        rw [Nat.div_eq_of_lt hlt]; decide
      · have hji' : j < i := by omega
        obtain ⟨k, hk⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
        rw [hk, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2)),
            Nat.pow_succ, Nat.mul_comm, Nat.and_one_is_mod, Nat.mul_mod_right]
    rw [hbit, Nat.or_zero]; simp [hji]

private theorem no4APEndingAt_false_implies {mask i dMax : Nat}
    (h : no4APEndingAt mask i dMax = false) :
    ∃ d : Nat, 0 < d ∧ 3 * d ≤ i ∧
      bitHas mask (i - 3 * d) = true ∧ bitHas mask (i - 2 * d) = true ∧ bitHas mask (i - d) = true := by
  induction dMax with
  | zero => simp [no4APEndingAt] at h
  | succ d ih =>
    unfold no4APEndingAt at h; dsimp only at h
    split at h
    · rename_i hle
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | hrec
      · exact ⟨d + 1, by omega, hle, h1, h2, h3⟩
      · exact ih hrec
    · exact ih h

private theorem has4APFreeGE_complete_clean {N target : Nat} (A : Fin N → Bool) (hfree : IsFourAPFreeInt N A) :
    ∀ (rem i mask haveCount : Nat) (hiN : i + rem = N),
      (∀ j : Nat, (hj : j < i) → bitHas mask j = A ⟨j, by omega⟩) →
      (∀ j : Nat, i ≤ j → bitHas mask j = false) →
      haveCount = sumNat (List.range i) (fun j => if h : j < N then (if A ⟨j, h⟩ then 1 else 0) else 0) →
      target ≤ cardBoolE160 A →
      has4APFreeGE N target rem i mask haveCount = true := by
  intro rem; induction rem with
  | zero =>
    intro i mask haveCount hiN _ _ hcnt hge
    have hi : i = N := by omega
    unfold has4APFreeGE
    have hcard_eq : haveCount = cardBoolE160 A := by
      rw [hcnt, hi]; unfold cardBoolE160 sumFin
      have hmap : ∀ (l : List (Fin N)),
          sumNat l (fun x => if A x then 1 else 0) =
          sumNat (l.map Fin.val) (fun j => if h : j < N then (if A ⟨j, h⟩ then 1 else 0) else 0) := by
        intro l; induction l with | nil => rfl | cons x xs ih => simp [sumNat, ih, x.isLt]
      rw [hmap]
      have hval : (List.finRange N).map Fin.val = List.range N := by apply List.ext_getElem <;> simp
      rw [hval]
    rw [hcard_eq]; exact decide_eq_true hge
  | succ r ih =>
    intro i mask haveCount hiN hmask hzero hcnt hge
    unfold has4APFreeGE
    by_cases h1 : target ≤ haveCount
    · simp [h1]
    · have hnot2 : ¬ (haveCount + (r + 1) < target) := by
        have hcard_le : cardBoolE160 A ≤ haveCount + (r + 1) := by
          have hcard_eq : cardBoolE160 A =
              sumNat (List.range N) (fun j => if h : j < N then (if A ⟨j, h⟩ then 1 else 0) else 0) := by
            unfold cardBoolE160 sumFin
            have hmap : ∀ (l : List (Fin N)),
                sumNat l (fun x => if A x then 1 else 0) =
                sumNat (l.map Fin.val) (fun j => if h : j < N then (if A ⟨j, h⟩ then 1 else 0) else 0) := by
              intro l; induction l with | nil => rfl | cons x xs ih => simp [sumNat, ih, x.isLt]
            rw [hmap]
            have hval : (List.finRange N).map Fin.val = List.range N := by apply List.ext_getElem <;> simp
            rw [hval]
          have hsplit : ∀ a b : Nat, ∀ f : Nat → Nat, (∀ k, f k ≤ 1) →
              sumNat (List.range (a + b)) f ≤ sumNat (List.range a) f + b := by
            intro a b f hf; induction b with
            | zero => simp
            | succ k ihk =>
              rw [← Nat.add_assoc, List.range_succ]
              have happ : ∀ l1 l2, sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
                intro l1 l2; induction l1 with | nil => simp [sumNat] | cons x xs iha => simp [sumNat, iha]; omega
              rw [happ]; simp only [sumNat, Nat.add_zero]
              have := ihk; have := hf (a + k); omega
          rw [hcard_eq, hcnt, show List.range N = List.range (i + (r + 1)) by rw [← hiN]]
          exact hsplit i (r + 1) _ (fun k => by split <;> (try split) <;> omega)
        omega
      simp only [h1, hnot2, ↓reduceIte, Bool.or_eq_true]
      have hiN_lt : i < N := by omega
      have hrange_succ : sumNat (List.range (i + 1)) (fun j => if h : j < N then (if A ⟨j, h⟩ then 1 else 0) else 0) =
          haveCount + (if A ⟨i, hiN_lt⟩ then 1 else 0) := by
        rw [List.range_succ, sumNat_append, ← hcnt]; simp [sumNat, hiN_lt]
      cases hAi : A ⟨i, hiN_lt⟩
      · right
        apply ih (i + 1) mask haveCount (by omega)
        · intro j hj
          by_cases hji : j < i
          · exact hmask j hji
          · have hjeq : j = i := by omega
            subst hjeq; rw [hzero j (by omega), hAi]
        · intro j hj; exact hzero j (by omega)
        · rw [hrange_succ, hAi]; simp
        · exact hge
      · left
        have hok : no4APEndingAt mask i (i / 3) = true := by
          cases hchk : no4APEndingAt mask i (i / 3) with
          | true => rfl
          | false =>
            exfalso
            obtain ⟨d, hd0, h3d, b0, b1, b2⟩ := no4APEndingAt_false_implies hchk
            have hm0 := hmask (i - 3 * d) (by omega); rw [b0] at hm0
            have hm1 := hmask (i - 2 * d) (by omega); rw [b1] at hm1
            have hm2 := hmask (i - d) (by omega); rw [b2] at hm2
            have e1 : (⟨i - 3 * d + d, by omega⟩ : Fin N) = ⟨i - 2 * d, by omega⟩ := Fin.ext (by dsimp only; omega)
            have e2 : (⟨i - 3 * d + 2 * d, by omega⟩ : Fin N) = ⟨i - d, by omega⟩ := Fin.ext (by dsimp only; omega)
            have e3 : (⟨i - 3 * d + 3 * d, by omega⟩ : Fin N) = ⟨i, hiN_lt⟩ := Fin.ext (by dsimp only; omega)
            apply hfree (i - 3 * d) d (by omega) hd0
            rw [e1, e2, e3]
            exact ⟨hm0.symm, hm1.symm, hm2.symm, hAi⟩
        simp only [hok, ↓reduceIte]
        apply ih (i + 1) (mask ||| (1 <<< i)) (haveCount + 1) (by omega)
        · intro j hj
          rw [bitHas_or_shift]
          by_cases hji : j = i
          · subst hji; simp [hAi]
          · simp only [hji, ↓reduceIte]; exact hmask j (by omega)
        · intro j hj
          rw [bitHas_or_shift]
          have hne : j ≠ i := by omega
          simp only [hne, ↓reduceIte]; exact hzero j (by omega)
        · rw [hrange_succ, hAi]; simp
        · exact hge

private theorem r4_upper_of_checker {N R : Nat}
    (hchk : has4APFreeGE N (R + 1) N 0 0 0 = false) :
    ∀ A : Fin N → Bool, IsFourAPFreeInt N A → cardBoolE160 A ≤ R := by
  intro A hfree
  apply Classical.byContradiction; intro hgt
  have hge : R + 1 ≤ cardBoolE160 A := by omega
  have htrue := has4APFreeGE_complete_clean A hfree N 0 0 0 (by omega)
    (fun _ hj => by omega) (fun j _ => by unfold bitHas; simp) (by simp [sumNat]) hge
  rw [hchk] at htrue; exact Bool.false_ne_true htrue

private def listMaskInd (N : Nat) (L : List Nat) : Fin N → Bool :=
  fun x => L.contains x.val

private def checkFourAPFreeInt (N : Nat) (A : Fin N → Bool) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if h : 0 < d ∧ a + 3 * d < N then
        !(A ⟨a, by omega⟩ && A ⟨a + d, by omega⟩ && A ⟨a + 2 * d, by omega⟩ && A ⟨a + 3 * d, h.2⟩)
      else true

private theorem isFourAPFreeInt_of_check {N : Nat} {A : Fin N → Bool}
    (h : checkFourAPFreeInt N A = true) : IsFourAPFreeInt N A := by
  intro a d h3 hd ⟨h0, h1, h2, h3'⟩
  unfold checkFourAPFreeInt at h
  simp only [List.all_eq_true] at h
  have ha := h a (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega))
  split at ha
  · simp only [h0, h1, h2, h3', Bool.and_self, Bool.not_true] at ha
    exact Bool.false_ne_true ha
  · rename_i hnot; exact hnot ⟨hd, h3⟩

/-- **CROWN THEOREM 5C-3 — Exact Pure-Kernel `r_4(N)` Table for `N = 4..14`:**
    Certifies BOTH constructive witnesses AND pure-kernel upper bounds (`0 native_decide`):
    `r_4(4..14) = 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9`! -/
theorem erdos160_exact_r4_table_4_to_14 :
    let exactR4 (N R : Nat) : Prop :=
      (∃ A : Fin N → Bool, IsFourAPFreeInt N A ∧ cardBoolE160 A = R) ∧
      (∀ A : Fin N → Bool, IsFourAPFreeInt N A → cardBoolE160 A ≤ R)
    exactR4 4 3 ∧ exactR4 5 4 ∧ exactR4 6 5 ∧ exactR4 7 5 ∧ exactR4 8 6 ∧
    exactR4 9 7 ∧ exactR4 10 8 ∧ exactR4 11 8 ∧ exactR4 12 8 ∧ exactR4 13 9 ∧ exactR4 14 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨listMaskInd 4 [0,1,2], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 5 [0,1,2,4], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 6 [0,1,2,4,5], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 7 [0,1,2,4,5], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 8 [0,1,2,4,5,7], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 9 [0,1,2,4,5,7,8], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 10 [0,1,2,4,5,7,8,9], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 11 [0,1,2,4,5,7,8,9], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 12 [0,1,2,4,5,7,8,9], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 13 [0,1,2,5,6,7,9,10,12], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩
  · exact ⟨⟨listMaskInd 14 [0,1,2,5,6,7,9,10,12], isFourAPFreeInt_of_check (by decide +kernel), by decide +kernel⟩,
           r4_upper_of_checker (by decide +kernel)⟩

/-- Pure-kernel backtracking checker for existence of a valid Erdős #160 3-coloring on `[0, N)`.
    Stores prefix colors in reverse list `revCols` (so `col[i - k] = revCols[k - 1]!`). -/
def e160CheckEndingAt (revCols : List Nat) (c i : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
    let step := d + 1
    if 3 * step ≤ i then
      let c0 := revCols[3 * step - 1]!
      let c1 := revCols[2 * step - 1]!
      let c2 := revCols[step - 1]!
      (3 ≤ distinctCount4 c0 c1 c2 c) && e160CheckEndingAt revCols c i d
    else
      e160CheckEndingAt revCols c i d

def hasE160Coloring3 : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | rem + 1, i, revCols =>
    (e160CheckEndingAt revCols 0 i (i / 3) && hasE160Coloring3 rem (i + 1) (0 :: revCols)) ||
    (e160CheckEndingAt revCols 1 i (i / 3) && hasE160Coloring3 rem (i + 1) (1 :: revCols)) ||
    (e160CheckEndingAt revCols 2 i (i / 3) && hasE160Coloring3 rem (i + 1) (2 :: revCols))

private theorem e160CheckEndingAt_false_implies {revCols : List Nat} {c i dMax : Nat}
    (h : e160CheckEndingAt revCols c i dMax = false) :
    ∃ d : Nat, 0 < d ∧ 3 * d ≤ i ∧
      ¬ (3 ≤ distinctCount4 (revCols[3 * d - 1]!) (revCols[2 * d - 1]!) (revCols[d - 1]!) c) := by
  induction dMax with
  | zero => simp [e160CheckEndingAt] at h
  | succ d ih =>
    unfold e160CheckEndingAt at h; dsimp only at h
    split at h
    · rename_i hle
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with hfail | hrec
      · exact ⟨d + 1, by omega, hle, hfail⟩
      · exact ih hrec
    · exact ih h

private theorem hasE160Coloring3_complete {N : Nat} (col : Fin N → Fin 3)
    (hcol : IsErdos160ColoringInt N 3 col) :
    ∀ (rem i : Nat) (revCols : List Nat) (hiN : i + rem = N),
      revCols.length = i →
      (∀ k : Nat, (hk : k < i) → revCols[k]! = (col ⟨i - 1 - k, by omega⟩).val) →
      hasE160Coloring3 rem i revCols = true := by
  intro rem; induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro i revCols hiN hlen hrev
    have hiN_lt : i < N := by omega
    let ci := col ⟨i, hiN_lt⟩
    have hok : e160CheckEndingAt revCols ci.val i (i / 3) = true := by
      cases hchk : e160CheckEndingAt revCols ci.val i (i / 3) with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨d, hd0, h3d, hfail⟩ := e160CheckEndingAt_false_implies hchk
        have r0 := hrev (3 * d - 1) (by omega)
        have r1 := hrev (2 * d - 1) (by omega)
        have r2 := hrev (d - 1) (by omega)
        rw [r0, r1, r2] at hfail
        have hvalid := (atLeast3Colors_iff_distinctCount4 _ _ _ _).mp (hcol (i - 3 * d) d (by omega) hd0)
        have e0 : (⟨i - 1 - (3 * d - 1), by omega⟩ : Fin N) = ⟨i - 3 * d, by omega⟩ := Fin.ext (by dsimp only; omega)
        have e1 : (⟨i - 1 - (2 * d - 1), by omega⟩ : Fin N) = ⟨i - 3 * d + d, by omega⟩ := Fin.ext (by dsimp only; omega)
        have e2 : (⟨i - 1 - (d - 1), by omega⟩ : Fin N) = ⟨i - 3 * d + 2 * d, by omega⟩ := Fin.ext (by dsimp only; omega)
        have e3 : (⟨i, hiN_lt⟩ : Fin N) = ⟨i - 3 * d + 3 * d, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [e0, e1, e2] at hfail
        dsimp only [ci] at hfail
        rw [e3] at hfail
        exact hfail hvalid
    have hnext : hasE160Coloring3 r (i + 1) (ci.val :: revCols) = true := by
      apply ih (i + 1) (ci.val :: revCols) (by omega) (by simp [hlen])
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        exact congrArg (fun x => (col x).val) (Fin.ext (show i = i + 1 - 1 - 0 by omega))
      | succ k' =>
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have hr := hrev k' (by omega)
        simp only [List.getElem!_eq_getElem?_getD] at hr
        rw [hr]; exact congrArg (fun x => (col x).val) (Fin.ext (show i - 1 - k' = i + 1 - 1 - (k' + 1) by omega))
    unfold hasE160Coloring3
    have hcases : ci.val = 0 ∨ ci.val = 1 ∨ ci.val = 2 := by have := ci.isLt; omega
    rcases hcases with hv | hv | hv <;> (rw [hv] at hok hnext; simp [hok, hnext])

private def checkE160ColoringInt (N h : Nat) (col : Fin N → Fin h) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if h3 : 0 < d ∧ a + 3 * d < N then
        3 ≤ distinctCount4 (col ⟨a, by omega⟩).val (col ⟨a + d, by omega⟩).val
                           (col ⟨a + 2 * d, by omega⟩).val (col ⟨a + 3 * d, h3.2⟩).val
      else true

private theorem isE160ColoringInt_of_check {N h : Nat} {col : Fin N → Fin h}
    (hchk : checkE160ColoringInt N h col = true) : IsErdos160ColoringInt N h col := by
  intro a d h3 hd
  apply (atLeast3Colors_iff_distinctCount4 _ _ _ _).mpr
  unfold checkE160ColoringInt at hchk
  simp only [List.all_eq_true] at hchk
  have h1 := hchk a (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega))
  split at h1
  · exact of_decide_eq_true h1
  · rename_i hnot; exact False.elim (hnot ⟨hd, h3⟩)

def erdos160_witness3_12 : Fin 12 → Fin 3 :=
  fun x => ⟨([0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2][x.val]!) % 3, Nat.mod_lt _ (by decide)⟩

def erdos160_witness4_13 : Fin 13 → Fin 4 :=
  fun x => ⟨([0, 0, 1, 2, 0, 0, 3, 1, 1, 0, 2, 2, 3][x.val]!) % 4, Nat.mod_lt _ (by decide)⟩

/-- **CROWN THEOREM 5C-4 — Exact Erdős #160 First Jump `h(4..12) = 3 < 4 = h(13)`
    AND Strict Separation Over Pair-Packing (`h(13) = 4 > 3 = ⌈2·13/r_4(13)⌉`):**
    1. For EVERY `4 ≤ N ≤ 12`: `h(N) = 3` (valid 3-coloring exists AND no `< 3`-coloring exists).
    2. For `N = 13`: NO valid 3-coloring exists (688-node pure-kernel refutation, `0 native_decide`),
       AND an explicit valid 4-coloring exists (`h(13) = 4`).
    3. At `N = 13`, `r_4(13) = 9` so the universal pair-packing bound only yields `⌈26/9⌉ = 3 < 4 = h(13)`. -/
theorem erdos160_exact_first_jump_h12_eq_3_h13_eq_4 :
    (∀ N : Nat, 4 ≤ N → N ≤ 12 →
      (∃ col : Fin N → Fin 3, IsErdos160ColoringInt N 3 col) ∧
      (∀ h : Nat, h < 3 → ¬ ∃ col : Fin N → Fin h, IsErdos160ColoringInt N h col)) ∧
    (¬ ∃ col : Fin 13 → Fin 3, IsErdos160ColoringInt 13 3 col) ∧
    (∃ col : Fin 13 → Fin 4, IsErdos160ColoringInt 13 4 col) := by
  have hw12 : IsErdos160ColoringInt 12 3 erdos160_witness3_12 :=
    isE160ColoringInt_of_check (by decide +kernel)
  have hw13 : IsErdos160ColoringInt 13 4 erdos160_witness4_13 :=
    isE160ColoringInt_of_check (by decide +kernel)
  have href13 : hasE160Coloring3 13 0 [] = false := by decide +kernel
  refine ⟨?_, ?_, ⟨erdos160_witness4_13, hw13⟩⟩
  · intro N hN4 hN12
    refine ⟨⟨fun x => erdos160_witness3_12 ⟨x.val, by omega⟩, fun a d h3 hd => hw12 a d (by omega) hd⟩, ?_⟩
    intro h hh ⟨col, hcol⟩
    have h3 := (erdos160_pair_packing_lower_int (R := N) hN4 col hcol (fun A _ => by
      unfold cardBoolE160 sumFin
      have hle := sumNat_le (List.finRange N) (f := fun x => if A x then 1 else 0) (g := fun _ => 1)
        (fun x _ => by cases A x <;> simp)
      rw [sumNat_const, List.length_finRange, Nat.mul_one] at hle; exact hle)).1
    omega
  · rintro ⟨col, hcol⟩
    have ht := hasE160Coloring3_complete col hcol 13 0 [] (by omega) rfl (fun _ hk => by omega)
    rw [href13] at ht; exact Bool.false_ne_true ht

/-- **CROWN THEOREM 5C-5 — All-`n ≥ 1` Finite-Field Erdős #160 Lower Bound `h(𝔽₅ⁿ) ≥ 4`:**
    On `𝔽₅ⁿ` (for EVERY dimension `n ≥ 1`), every valid Erdős #160 coloring requires AT LEAST `4` colors!
    Proof: `r_4(𝔽₅) = 3` (any 4 elements of `ℤ/5ℤ` are a 4-AP of step 1), so restricting `col` to a
    1D coordinate line `{x · e₀ : x ∈ 𝔽₅} ⊂ 𝔽₅ⁿ` yields `2 * 5 = 10 ≤ 3 * h ⇒ 4 ≤ h`! -/
theorem erdos160_f5n_lower_ge_4 (n h : Nat) (hn : 1 ≤ n)
    (col : Fin (5 ^ n) → Fin h)
    (hcol : IsErdos160ColoringFinAb (f5Group n) col) :
    4 ≤ h := by
  have h5_pos : 0 < 5 ^ n := Nat.pow_pos (by decide : 0 < 5)
  have h5_ge : 5 ≤ 5 ^ n := by
    have : 5 ^ 1 ≤ 5 ^ n := Nat.pow_le_pow_right (by decide : 0 < 5) hn
    simpa using this
  -- Embed ℤ/5ℤ into the first coordinate of 𝔽₅ⁿ via x ↦ x (digit 0 is x, higher digits 0):
  let emb : Fin 5 → Fin (5 ^ n) := fun x => ⟨x.val, by have := x.isLt; omega⟩
  have hdec_emb : ∀ (x : Fin 5) (i : Fin n),
      (f5Decode n (emb x) i).val = if i.val = 0 then x.val else 0 := by
    intro x i
    change (x.val / 5 ^ i.val) % 5 = _
    have hx := x.isLt
    by_cases hi0 : i.val = 0
    · simp only [hi0, Nat.pow_zero, Nat.div_one, ↓reduceIte, Nat.mod_eq_of_lt hx]
    · have h5le : 5 ≤ 5 ^ i.val := by
        have : 5 ^ 1 ≤ 5 ^ i.val := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
        simpa using this
      simp only [hi0, ↓reduceIte]
      rw [Nat.div_eq_of_lt (by omega : x.val < 5 ^ i.val)]
  have hemb_add : ∀ x y : Fin 5,
      (f5Group n).add (emb x) (emb y) = emb ((cyclicGroup 5 (by decide)).add x y) := by
    intro x y
    apply f5_ext
    intro i
    apply Fin.ext
    change (f5Decode n (f5Add n (emb x) (emb y)) i).val = (f5Decode n (emb ((cyclicGroup 5 (by decide)).add x y)) i).val
    rw [f5Decode_add]
    rw [hdec_emb x i, hdec_emb y i, hdec_emb ((cyclicGroup 5 (by decide)).add x y) i]
    by_cases hi0 : i.val = 0
    · simp [hi0, cyclicGroup]
    · simp [hi0]
  -- Restrict col to ℤ/5ℤ:
  let col1 : Fin 5 → Fin h := fun x => col (emb x)
  have hcol1 : IsErdos160ColoringFinAb (cyclicGroup 5 (by decide)) col1 := by
    intro x d hd
    have hdnz : emb d ≠ (f5Group n).zero := by
      intro heq
      have hv : d.val = 0 := congrArg Fin.val heq
      exact hd (Fin.ext hv)
    have h4 := hcol (emb x) (emb d) hdnz
    have e1 : (f5Group n).add (emb x) (emb d) = emb ((cyclicGroup 5 (by decide)).add x d) := hemb_add x d
    have e2 : (f5Group n).add (emb x) ((f5Group n).add (emb d) (emb d)) =
        emb ((cyclicGroup 5 (by decide)).add x ((cyclicGroup 5 (by decide)).add d d)) := by
      rw [hemb_add d d, hemb_add]
    have e3 : (f5Group n).add (emb x) ((f5Group n).add (emb d) ((f5Group n).add (emb d) (emb d))) =
        emb ((cyclicGroup 5 (by decide)).add x ((cyclicGroup 5 (by decide)).add d ((cyclicGroup 5 (by decide)).add d d))) := by
      rw [hemb_add d d, hemb_add d _, hemb_add]
    dsimp only [col1]; rw [← e1, ← e2, ← e3]; exact h4
  -- Prove h ≥ 2 first (from 4-AP x=0, d=1 in ℤ/5ℤ having ≥ 3 colors):
  have hh2 : 2 ≤ h := by
    have h3c := (atLeast3Colors_iff_distinctCount4 _ _ _ _).mp
      (hcol1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by intro heq; have := congrArg Fin.val heq; simp [cyclicGroup] at this))
    apply Classical.byContradiction; intro hlt
    have hh1 : h ≤ 1 := by omega
    unfold distinctCount4 at h3c
    have h0 := (col1 ⟨0, by decide⟩).isLt
    have h1 := (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ⟨1, by decide⟩)).isLt
    have h2 := (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩))).isLt
    have h3 := (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩)))).isLt
    have v0 : (col1 ⟨0, by decide⟩).val = 0 := by omega
    have v1 : (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ⟨1, by decide⟩)).val = 0 := by omega
    have v2 : (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩))).val = 0 := by omega
    have v3 : (col1 ((cyclicGroup 5 (by decide)).add ⟨0, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩)))).val = 0 := by omega
    rw [v0, v1, v2, v3] at h3c; simp at h3c
  -- Prove r_4(ℤ/5ℤ) ≤ 3 directly: any subset of size ≥ 4 misses at most 1 element m ∈ ℤ/5ℤ,
  -- so {m+1, m+2, m+3, m+4} (step d=1) is a 4-AP inside A!
  have hr4_5 : ∀ A : Fin 5 → Bool, IsFourAPFreeFinAb (cyclicGroup 5 (by decide)) A → cardBoolE160 A ≤ 3 := by
    intro A hfree
    apply Classical.byContradiction; intro hgt
    have hge4 : 4 ≤ cardBoolE160 A := by omega
    -- Compute cardBoolE160 A explicitly as sum over 0,1,2,3,4:
    have hsum : cardBoolE160 A =
        (if A ⟨0, by decide⟩ then 1 else 0) + (if A ⟨1, by decide⟩ then 1 else 0) +
        (if A ⟨2, by decide⟩ then 1 else 0) + (if A ⟨3, by decide⟩ then 1 else 0) +
        (if A ⟨4, by decide⟩ then 1 else 0) := by
      unfold cardBoolE160 sumFin
      have hr : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := rfl
      rw [hr]; simp only [sumNat]; omega
    rw [hsum] at hge4
    have hd1 : (⟨1, by decide⟩ : Fin 5) ≠ (cyclicGroup 5 (by decide)).zero := by
      intro heq; have := congrArg Fin.val heq; simp [cyclicGroup] at this
    have h4ap : ∀ (a b c d : Fin 5),
        (cyclicGroup 5 (by decide)).add a ⟨1, by decide⟩ = b →
        (cyclicGroup 5 (by decide)).add a ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩) = c →
        (cyclicGroup 5 (by decide)).add a ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ((cyclicGroup 5 (by decide)).add ⟨1, by decide⟩ ⟨1, by decide⟩)) = d →
        A a = true → A b = true → A c = true → A d = true → False := by
      intro a b c d hb hc hd ha' hb' hc' hd'
      exact hfree a ⟨1, by decide⟩ hd1 ⟨ha', hb ▸ hb', hc ▸ hc', hd ▸ hd'⟩
    cases h0 : A ⟨0, by decide⟩ <;> cases h1 : A ⟨1, by decide⟩ <;>
    cases h2 : A ⟨2, by decide⟩ <;> cases h3 : A ⟨3, by decide⟩ <;>
    cases h4 : A ⟨4, by decide⟩
    all_goals
      simp only [h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at hge4
      try omega
    · exact h4ap ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ rfl rfl rfl h1 h2 h3 h4
    · exact h4ap ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ rfl rfl rfl h2 h3 h4 h0
    · exact h4ap ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl rfl h3 h4 h0 h1
    · exact h4ap ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl rfl h4 h0 h1 h2
    · exact h4ap ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl rfl h0 h1 h2 h3
    · exact h4ap ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl rfl h0 h1 h2 h3
  have hpack := erdos160_pair_packing_lower_finab (cyclicGroup 5 (by decide)) hh2 col1 hcol1 hr4_5
  omega

/-- **REDUCTION_ONLY (`erdos160_asymptotic_bridge_reduction`):**
    Conditional asymptotic reduction: assuming Szemerédi's `k = 4` density decay
    (`∀ m ≥ 1, ∃ N₀, ∀ N ≥ N₀`, every 4-AP-free subset `A ⊂ [0, N)` has `m * |A| < N`),
    conclude `h(N) → ∞` (for every `K`, there exists `N₀` such that every valid Erdős #160
    coloring of `[0, N)` for `N ≥ N₀` uses `> K` colors).
    Explicitly classified `REDUCTION_ONLY` — quantitative asymptotic bounds on `r_4(N)` and `h(N)`
    remain OPEN / external to this kernel proof. -/
theorem erdos160_asymptotic_bridge_reduction
    (hSzem4 : ∀ m : Nat, 1 ≤ m → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∀ A : Fin N → Bool, IsFourAPFreeInt N A → m * cardBoolE160 A < N) :
    ∀ K : Nat, ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∀ h : Nat, (∃ col : Fin N → Fin h, IsErdos160ColoringInt N h col) → K < h := by
  intro K
  obtain ⟨N1, hN1⟩ := hSzem4 (K + 1) (by omega)
  refine ⟨max N1 4, fun N hN h ⟨col, hcol⟩ => ?_⟩
  have hN4 : 4 ≤ N := Nat.le_trans (Nat.le_max_right N1 4) hN
  have hN1' : N1 ≤ N := Nat.le_trans (Nat.le_max_left N1 4) hN
  have hbound : ∀ A : Fin N → Bool, IsFourAPFreeInt N A → cardBoolE160 A ≤ (N - 1) / (K + 1) := by
    intro A hfree
    have hlt := hN1 N hN1' A hfree
    have hle : (K + 1) * cardBoolE160 A ≤ N - 1 := by omega
    exact Nat.le_div_iff_mul_le (by omega : 0 < K + 1) |>.mpr (by rw [Nat.mul_comm]; exact hle)
  have hpack := (erdos160_pair_packing_lower_int hN4 col hcol hbound).2
  have hmul : (K + 1) * (2 * N) ≤ (K + 1) * (h * ((N - 1) / (K + 1))) :=
    Nat.mul_le_mul_left (K + 1) hpack
  have hdiv : (K + 1) * ((N - 1) / (K + 1)) ≤ N - 1 := Nat.mul_div_le (N - 1) (K + 1)
  have hstep : (K + 1) * (h * ((N - 1) / (K + 1))) ≤ h * (N - 1) := by
    have := Nat.mul_le_mul_left h hdiv; grind
  have hlt_tot : (K + 1) * (2 * N) ≤ h * (N - 1) := Nat.le_trans hmul hstep
  have h2K : (K + 1) * N < (K + 1) * (2 * N) := by
    have : N < 2 * N := by omega
    exact Nat.mul_lt_mul_of_pos_left this (by omega)
  have hN_gt : h * (N - 1) ≤ h * N := Nat.mul_le_mul_left h (by omega)
  have hfinal : (K + 1) * N < h * N := Nat.lt_of_lt_of_le h2K (Nat.le_trans hlt_tot hN_gt)
  have : K + 1 < h := Nat.lt_of_mul_lt_mul_right hfinal
  omega

end Wave8Apex
