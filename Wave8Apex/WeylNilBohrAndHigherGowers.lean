import Wave8Apex.GreenTaoF5QuadraticFactors

/-!
# Pillar 3 — All-Degree Weyl Differencing, All-`m` `𝔽₅^{2m}` Heisenberg Nilcharacter,
  All-`k` Arbitrary-`FinAbGroup` GvN, All-Odd-Prime Heisenberg Graph `A_H ⊂ 𝔽_p^3` &
  Exact `Z7` (`ℤ[ζ₇]`) `k = 5` Cubic-Phase `U³`-vs-`U⁴` Separation

Zero-Mathlib Lean 4.36.0 formalization (`autoImplicit = false`, `warningAsError = true`,
0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms).

## Five Verified Main Results

1. **Exact All-Degree Weyl Differencing (`weyl_differencing_all_d`) & Polynomial-Phase `U^s = 1`
   (`weyl_poly_phase_us_eq_one_f5`):**
   For ANY finite abelian group `(G : FinAbGroup N)`, ANY `f : Fin N → Int`, and ANY order `s ≥ 1`:
   - Monotonicity: `(gowersUsEnergy G s f)^2 ≤ N^s * gowersUsEnergy G (s + 1) f`,
   - Classical Weyl differencing inequality with sharp exponent `2^s - s - 1`:
     `(∑_x f(x))^{2^s} ≤ N^{2^s - s - 1} * gowersUsEnergy G s f`.
   - Over `𝔽₅ⁿ`, any phase `φ(x) = ζ₅^{P(x)}` with vanishing `s`-fold discrete difference satisfies
     `gowersUsZ5 n s φ = Z5.ofInt (5^((s+1)*n))` (`‖φ‖_{U^s}^{2^s} = 1`).

2. **All-`m ≥ 1` Exact `𝔽₅^{2m}` Heisenberg Nilcharacter (`heisenberg_nilchar_u3_vs_u2_f5`):**
   Using the explicit full-rank symmetric Heisenberg matrix `M_Heis(m)` on `𝔽₅^{2m}` and invoking
   Pillar 2's `f5_quad_form_exact_normSq2`, we prove unconditionally for EVERY `m ≥ 1`:
   - Exact flat Fourier spectrum `normSq2 (quadGaussSum (2m) M_Heis(m) r) = 2 · 5^{2m}` for ALL `r`,
   - Exact exponential `U²` decay: `gowersUsZ5 (2m) 2 ψ_m = Z5.ofInt (5^{4m})`
     (normalized `‖ψ_m‖_{U²}^4 = 5^{4m} / 5^{6m} = 5^{-2m}`),
   - Exact unit `U³` norm: `gowersUsZ5 (2m) 3 ψ_m = Z5.ofInt (5^{8m})`
     (normalized `‖ψ_m‖_{U³}^8 = 5^{8m} / 5^{8m} = 1`).

3. **All-`k` Arbitrary-`FinAbGroup` Generalized von Neumann Inequality (`gvn_ap_all_k_finab`):**
   For ANY finite abelian group `(G : FinAbGroup N)` and ANY `k ≥ 2` where every nonzero
   integer step `1 ≤ m < k` acts invertibly on `G`, and any `f_0, ..., f_{k-1} : Fin N → Int`
   with `|f_j(x)| ≤ 1` for `j < k - 1`:
     `(∑_{x, d} ∏_{j=0}^{k-1} f_j(x + j·d))^{2^{k-1}} ≤ N^{2^k - k} * gowersUsEnergy G (k - 1) f_{k-1}`.

4. **All-Odd-Prime Heisenberg Graph `A_H = {(x, y, x y)} ⊂ 𝔽_p^3` (`heisenberg_graph_all_odd_prime`):**
   For EVERY odd prime `p ≥ 3` (`IsPrime p`, `3 ≤ p`), unconditionally in exact integer arithmetic:
   - Exact cardinality `|A_H| = p^2` (density `1 / p` inside `|𝔽_p^3| = p^3`),
   - Exact additive energy `E(A_H) = p^5 + p^4 - p^3`,
   - Exact centered `U²` energy `gowersUsEnergy (fp3Group p) 2 f_H = p^7 * (p - 1)` for `f_H = p·1_{A_H} - 1`
     (relative `‖1_{A_H} - 1/p‖_{U²}^4 / α^4 = (p - 1) / p^2 → 0`),
   - Exact 3-AP & 4-AP counts `AP_3(A_H) = AP_4(A_H) = p^2 * (2p - 1)` vs random expectation `p^2`
     (unbounded `(2p - 1)×` 4-AP enhancement despite vanishing `U²`),
   - Unconditional all-odd-prime `U³` explosion `p^9 * (p - 1)^4 ≤ gowersUsEnergy (fp3Group p) 3 f_H`
     (relative `‖1_{A_H} - 1/p‖_{U³}^8 / α^8 ≥ (p - 1)^4 / p^3 → ∞`) PLUS for every prime `p ≥ 5`
     the direct `k = 4` GvN lower bound `((p - 1) * (2p - 1))^8 ≤ p^20 * gowersUsEnergy (fp3Group p) 3 f_H`.

5. **All-Odd-Prime Cubic Hessian Law & Exact `Z7` (`ℤ[ζ₇]`) `k = 5` Cubic-Phase `U³`-vs-`U⁴` Separation:**
   - All-integer 3rd-difference identity `Δ_{h1, h2, h3}(x^3) = -6 h1 h2 h3`, vanishing 4th difference,
     and vanishing 5-AP 4th-difference combination `x^3 - 4(x+d)^3 + 6(x+2d)^3 - 4(x+3d)^3 + (x+4d)^3 = 0`.
   - Exact zero-float cyclotomic ring `Z7 = ℤ[ζ₇]` certifying for `φ_7(x) = ζ₇^{x^3}` on `𝔽₇`:
     `U²(φ_7) = 91` (`13/49 · 7^3`), `U³(φ_7) = 637` (`13/49 · 7^4`), `U⁴(φ_7) = 16807 = 7^5` (`1`),
     and exact 5-AP 4th-difference correlation `= 49 = 7^2`.
-/

namespace Wave8Apex

/-! ### Private Algebraic & List Helpers -/

private theorem z5_z5one_mul (z : Z5) : Z5.one * z = z := by
  rcases z with ⟨a, b, c, d⟩
  unfold Z5.one; change Z5.mk _ _ _ _ = Z5.mk a b c d; dsimp only; congr 1 <;> omega

private theorem z5_mul_z5one (z : Z5) : z * Z5.one = z := by
  rw [Z5.mul_comm]; exact z5_z5one_mul z

private theorem z5_mul_z5zero (z : Z5) : z * Z5.zero = Z5.zero := by
  rcases z with ⟨a, b, c, d⟩
  unfold Z5.zero; change Z5.mk _ _ _ _ = Z5.mk 0 0 0 0; dsimp only; congr 1 <;> grind

private theorem z5_add_z5zero (z : Z5) : z + Z5.zero = z := by
  rcases z with ⟨a, b, c, d⟩
  unfold Z5.zero; change Z5.mk _ _ _ _ = Z5.mk a b c d; dsimp only; congr 1 <;> omega

private theorem z5_z5zero_add (z : Z5) : Z5.zero + z = z := by
  rcases z with ⟨a, b, c, d⟩
  unfold Z5.zero; change Z5.mk _ _ _ _ = Z5.mk a b c d; dsimp only; congr 1 <;> omega

private theorem z5_sumList_append {α : Type} (l1 l2 : List α) (f : α → Z5) :
    Z5.sumList (l1 ++ l2) f = Z5.sumList l1 f + Z5.sumList l2 f := by
  induction l1 with
  | nil => exact (z5_z5zero_add _).symm
  | cons a t ih =>
    rw [List.cons_append, Z5.sumList, Z5.sumList, ih]
    exact (Z5.add_assoc _ _ _).symm

private theorem z5_sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Z5) :
    Z5.sumList (l.flatMap g) f = Z5.sumList l (fun a => Z5.sumList (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, z5_sumList_append, Z5.sumList, ih]; rfl

private theorem zsqrt5_sumList_congr {α : Type} (l : List α) {f g : α → ZSqrt5}
    (h : ∀ x ∈ l, f x = g x) : ZSqrt5.sumList l f = ZSqrt5.sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [ZSqrt5.sumList, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem z5_sumList_const {α : Type} (l : List α) (c : Z5) :
    Z5.sumList l (fun _ => c) = Z5.ofInt (l.length : Int) * c := by
  induction l with
  | nil =>
    change Z5.zero = Z5.zero * c
    rw [Z5.mul_comm, z5_mul_z5zero]
  | cons _ t ih =>
    change c + Z5.sumList t (fun _ => c) = Z5.ofInt ((t.length + 1 : Nat) : Int) * c
    rw [ih, Int.natCast_add, Int.ofNat_one]
    have hof : Z5.ofInt ((t.length : Int) + 1) = Z5.ofInt (t.length : Int) + Z5.one := by
      unfold Z5.ofInt Z5.one; change Z5.mk _ _ _ _ = Z5.mk _ _ _ _; dsimp only; congr 1
    rw [hof, Z5.add_mul, z5_z5one_mul, Z5.add_comm]

private theorem mod_add_cancel_right {p a b c : Nat} (hp : 0 < p) (ha : a < p) (hb : b < p)
    (h : (a + c) % p = (b + c) % p) : a = b := by
  have h1 : (a + c % p) % p = (b + c % p) % p := by
    rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact h
  have hc : c % p < p := Nat.mod_lt c hp
  by_cases ha1 : a + c % p < p
  · by_cases hb1 : b + c % p < p
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1; omega
    · have hb2 : (b + c % p) % p = b + c % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt ha1, hb2] at h1; omega
  · have ha2 : (a + c % p) % p = a + c % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hb1 : b + c % p < p
    · rw [ha2, Nat.mod_eq_of_lt hb1] at h1; omega
    · have hb2 : (b + c % p) % p = b + c % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha2, hb2] at h1; omega

private theorem z5_zeta_sub (a b : Nat) :
    Z5.zeta a * Z5.conj (Z5.zeta b) = Z5.zeta (a + 4 * b) := by
  have hc : Z5.conj (Z5.zeta b) = Z5.zeta (4 * b) := by
    have h1 : (b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4) := by omega
    rw [← Z5.zeta_mod b, ← Z5.zeta_mod (4 * b)]
    rcases h1 with h | h | h | h | h <;> (have h4 : (4 * b) % 5 = (4 * (b % 5)) % 5 := by omega) <;>
      rw [h4, h] <;> rfl
  rw [hc, Z5.zeta_add]

private theorem int_pow_nonneg_even (z : Int) (k : Nat) : 0 ≤ z ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e, Int.pow_add]
    exact Int.mul_nonneg ih (int_sq_nonneg z)

private theorem int_pow_le_pow_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    have hb : 0 ≤ b := Int.le_trans ha hab
    have ih := int_pow_le_pow_of_nonneg ha hab k
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg hb))

/-- Repeated squaring Cauchy–Schwarz on `Int`: for any list `l` and `f : α → Int` with `0 ≤ f x`,
    `(∑ f x)^{2^m} ≤ l.length^{2^m - 1} * ∑ (f x)^{2^m}`. -/
theorem int_sum_pow2_le {α : Type} (l : List α) (f : α → Int) (hf : ∀ x ∈ l, 0 ≤ f x) :
    ∀ m : Nat,
      (sumInt l f) ^ (2 ^ m) ≤ ((l.length : Int) ^ (2 ^ m - 1)) * sumInt l (fun x => (f x) ^ (2 ^ m))
  | 0 => by
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.pow_one, Int.one_mul]
    exact Int.le_refl _
  | m + 1 => by
    have ih := int_sum_pow2_le l f hf m
    have hsum_nn : 0 ≤ sumInt l f := sumInt_nonneg l hf
    have hL_nn : 0 ≤ (sumInt l f) ^ (2 ^ m) := Int.pow_nonneg hsum_nn
    have hsq := int_pow_le_pow_of_nonneg hL_nn ih 2
    have hcs := cauchy_schwarz_const_int l (fun x => (f x) ^ (2 ^ m))
    have hstep1 :
        ((l.length : Int) ^ (2 ^ m - 1) * sumInt l (fun x => (f x) ^ (2 ^ m))) ^ 2 ≤
        ((l.length : Int) ^ (2 ^ m - 1)) ^ 2 * ((l.length : Int) * sumInt l (fun x => ((f x) ^ (2 ^ m)) ^ 2)) := by
      rw [Int.mul_pow]
      exact Int.mul_le_mul_of_nonneg_left hcs (int_sq_nonneg _)
    have hcomb := Int.le_trans hsq hstep1
    have hpow2 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have hL_eq : ((sumInt l f) ^ (2 ^ m)) ^ 2 = (sumInt l f) ^ (2 ^ (m + 1)) := by
      rw [← Int.pow_mul, hpow2]
    have hexp : 2 ^ (m + 1) - 1 = (2 ^ m - 1) * 2 + 1 := by
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
    have hlen_eq :
        ((l.length : Int) ^ (2 ^ m - 1)) ^ 2 * (l.length : Int) = (l.length : Int) ^ (2 ^ (m + 1) - 1) := by
      rw [← Int.pow_mul, hexp, Int.pow_add, Int.pow_one]
    have hinner : sumInt l (fun x => ((f x) ^ (2 ^ m)) ^ 2) = sumInt l (fun x => (f x) ^ (2 ^ (m + 1))) :=
      sumInt_congr l (fun x _ => by rw [← Int.pow_mul, hpow2])
    rw [hL_eq, hinner, ← Int.mul_assoc, hlen_eq] at hcomb
    exact hcomb

/-! ## Section 1: Exact All-Degree Weyl Differencing & Polynomial-Phase `U^s` Identity -/

/-- All length-`s` tuples of elements of `Fin N` (exact list of length `N^s`). -/
def allFinTuples (N : Nat) : Nat → List (List (Fin N))
  | 0 => [[]]
  | s + 1 => (List.finRange N).flatMap (fun h => (allFinTuples N s).map (fun hs => h :: hs))

theorem allFinTuples_length (N : Nat) : ∀ s : Nat, (allFinTuples N s).length = N ^ s
  | 0 => rfl
  | s + 1 => by
    unfold allFinTuples
    have hflat : ∀ (l : List (Fin N)) (g : Fin N → List (List (Fin N))) (m : Nat),
        (∀ a ∈ l, (g a).length = m) → (l.flatMap g).length = l.length * m := by
      intro l g m h; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          h a (List.mem_cons_self ..), iht (fun b hb => h b (List.mem_cons_of_mem a hb))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat _ _ (N ^ s) (fun _ _ => by simp [allFinTuples_length N s]),
        List.length_finRange, Nat.pow_succ']

/-- Multiplicative discrete derivative along `h ∈ G`: `(Δ_h f)(x) = f(x) * f(x + h)`. -/
def multDerivFinAb {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (h : Fin N) : Fin N → Int :=
  fun x => f x * f (G.add x h)

/-- Iterated `s`-fold multiplicative cube product `∏_{ω ∈ {0,1}^s} f(x + ω · hs)` on `FinAbGroup N`. -/
def cubeProdFinAb {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) : Fin N → List (Fin N) → Int
  | x, [] => f x
  | x, h :: hs => cubeProdFinAb G f x hs * cubeProdFinAb G f (G.add x h) hs

theorem cubeProdFinAb_multDeriv {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (h : Fin N) :
    ∀ (hs : List (Fin N)) (x : Fin N),
      cubeProdFinAb G (multDerivFinAb G f h) x hs = cubeProdFinAb G f x (hs ++ [h])
  | [], x => rfl
  | h' :: hs, x => by
    simp only [List.cons_append, cubeProdFinAb, cubeProdFinAb_multDeriv G f h hs]

theorem cubeProdFinAb_cons_comm {N : Nat} (G : FinAbGroup N) (f : Fin N → Int)
    (h1 h2 : Fin N) (hs : List (Fin N)) (x : Fin N) :
    cubeProdFinAb G f x (h1 :: h2 :: hs) = cubeProdFinAb G f x (h2 :: h1 :: hs) := by
  simp only [cubeProdFinAb]
  have hcomm : G.add (G.add x h1) h2 = G.add (G.add x h2) h1 := by
    rw [G.add_assoc, G.add_comm h1 h2, ← G.add_assoc]
  rw [hcomm]; grind

theorem cubeProdFinAb_append_singleton {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (h : Fin N) :
    ∀ (hs : List (Fin N)) (x : Fin N),
      cubeProdFinAb G f x (hs ++ [h]) = cubeProdFinAb G f x (h :: hs)
  | [], _ => rfl
  | h' :: hs, x => by
    simp only [List.cons_append]
    have ih1 := cubeProdFinAb_append_singleton G f h hs x
    have ih2 := cubeProdFinAb_append_singleton G f h hs (G.add x h')
    calc cubeProdFinAb G f x (h' :: (hs ++ [h]))
        = cubeProdFinAb G f x (hs ++ [h]) * cubeProdFinAb G f (G.add x h') (hs ++ [h]) := rfl
      _ = cubeProdFinAb G f x (h :: hs) * cubeProdFinAb G f (G.add x h') (h :: hs) := by rw [ih1, ih2]
      _ = cubeProdFinAb G f x (h' :: h :: hs) := rfl
      _ = cubeProdFinAb G f x (h :: h' :: hs) := cubeProdFinAb_cons_comm G f h' h hs x

/-- Exact unnormalized integer Gowers `U^s` energy on an arbitrary finite abelian group `G`:
    `gowersUsEnergy G s f = ∑_{h_1,...,h_s ∈ G} ∑_{x ∈ G} cubeProdFinAb G f x [h_1,...,h_s]`. -/
def gowersUsEnergy {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int) : Int :=
  sumInt (allFinTuples N s) (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs))

/-- Key inductive identity: `gowersUsEnergy G (s + 1) f = ∑_{hs ∈ G^s} (∑_x cubeProd(x, hs))^2`! -/
theorem gowersUsEnergy_succ_eq_sum_sq {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int) :
    gowersUsEnergy G (s + 1) f =
    sumInt (allFinTuples N s) (fun hs => (sumFinInt N (fun x => cubeProdFinAb G f x hs)) ^ 2) := by
  change sumInt ((List.finRange N).flatMap (fun h => (allFinTuples N s).map (fun hs => h :: hs)))
      (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs)) = _
  rw [sumInt_flatMap]
  have hmap : ∀ h : Fin N,
      sumInt ((allFinTuples N s).map (fun hs => h :: hs)) (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs)) =
      sumInt (allFinTuples N s) (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs * cubeProdFinAb G f (G.add x h) hs)) :=
    fun h => sumInt_map _ _ _
  rw [sumInt_congr _ (fun h _ => hmap h), sumInt_swap]
  refine sumInt_congr _ (fun hs _ => ?_)
  unfold sumFinInt
  rw [sumInt_swap]
  have hinner : ∀ x : Fin N,
      sumInt (List.finRange N) (fun h => cubeProdFinAb G f x hs * cubeProdFinAb G f (G.add x h) hs) =
      cubeProdFinAb G f x hs * sumInt (List.finRange N) (fun y => cubeProdFinAb G f y hs) := by
    intro x
    rw [sumInt_mul_left]
    congr 1
    exact sumFinInt_eq_of_bijection (fun h => G.add x h) (fun y => G.sub y x)
      (fun h => by unfold FinAbGroup.sub; rw [G.add_comm x h, G.add_assoc, G.add_neg, G.add_zero])
      (fun y => by unfold FinAbGroup.sub; rw [G.add_comm x, G.add_assoc, G.neg_add, G.add_zero])
      (fun y => cubeProdFinAb G f y hs)
  rw [sumInt_congr _ (fun x _ => hinner x), sumInt_mul_right]
  grind

theorem gowersUsEnergy_nonneg {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int) :
    0 ≤ gowersUsEnergy G (s + 1) f := by
  rw [gowersUsEnergy_succ_eq_sum_sq]
  exact sumInt_nonneg _ (fun _ _ => int_sq_nonneg _)

/-- Exact derivative recursion: `gowersUsEnergy G (s + 1) f = ∑_h gowersUsEnergy G s (Δ_h f)`. -/
theorem gowersUsEnergy_succ_eq_sum_deriv {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int) :
    gowersUsEnergy G (s + 1) f =
    sumFinInt N (fun h => gowersUsEnergy G s (multDerivFinAb G f h)) := by
  change sumInt ((List.finRange N).flatMap (fun h => (allFinTuples N s).map (fun hs => h :: hs)))
      (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs)) =
    sumInt (List.finRange N) (fun h => sumInt (allFinTuples N s) (fun hs => sumFinInt N (fun x => cubeProdFinAb G (multDerivFinAb G f h) x hs)))
  rw [sumInt_flatMap]
  refine sumInt_congr _ (fun h _ => ?_)
  rw [sumInt_map]
  refine sumInt_congr _ (fun hs _ => ?_)
  refine sumInt_congr _ (fun x _ => ?_)
  rw [cubeProdFinAb_multDeriv, cubeProdFinAb_append_singleton]

/-- **Gowers `U^s` Monotonicity (`gowers_us_monotone_finab`)**:
    `(gowersUsEnergy G s f)^2 ≤ N^s * gowersUsEnergy G (s + 1) f`. -/
theorem gowers_us_monotone_finab {N : Nat} (G : FinAbGroup N) (s : Nat) (f : Fin N → Int) :
    (gowersUsEnergy G s f) ^ 2 ≤ ((N ^ s : Nat) : Int) * gowersUsEnergy G (s + 1) f := by
  rw [gowersUsEnergy_succ_eq_sum_sq]
  have hcs := cauchy_schwarz_const_int (allFinTuples N s) (fun hs => sumFinInt N (fun x => cubeProdFinAb G f x hs))
  rw [allFinTuples_length N s] at hcs
  exact hcs

/-- **Theorem 3A — Exact All-Degree Weyl Differencing Inequality (`weyl_differencing_all_d`)**:
    For EVERY finite abelian group `(G : FinAbGroup N)`, EVERY `f : Fin N → Int`, and EVERY
    order `s ≥ 1`, with the exact classical Weyl exponent `2^s - s - 1`:
      `(∑_{x ∈ G} f(x))^{2^s} ≤ N^{2^s - s - 1} * gowersUsEnergy G s f`! -/
theorem weyl_differencing_all_d {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) :
    ∀ s : Nat, 1 ≤ s →
      (sumFinInt N f) ^ (2 ^ s) ≤
      ((N ^ (2 ^ s - s - 1) : Nat) : Int) * gowersUsEnergy G s f
  | 0, h => absurd h (by decide)
  | 1, _ => by
    have h1 : gowersUsEnergy G 1 f = (sumFinInt N f) ^ 2 := by
      rw [gowersUsEnergy_succ_eq_sum_sq]
      change (sumFinInt N f) ^ 2 + 0 = (sumFinInt N f) ^ 2
      omega
    rw [h1]; simp only [Nat.pow_one]; change (sumFinInt N f) ^ 2 ≤ 1 * (sumFinInt N f) ^ 2; omega
  | s + 2, _ => by
    have ih := weyl_differencing_all_d G f (s + 1) (by omega)
    have hL_nn : 0 ≤ (sumFinInt N f) ^ (2 ^ (s + 1)) := by
      have e : 2 ^ (s + 1) = 2 * (2 ^ s) := by rw [Nat.pow_succ']
      rw [e]; exact int_pow_nonneg_even _ _
    have hsq := int_pow_le_pow_of_nonneg hL_nn ih 2
    have hmon := gowers_us_monotone_finab G (s + 1) f
    have hstep :
        (((N ^ (2 ^ (s + 1) - (s + 1) - 1) : Nat) : Int) * gowersUsEnergy G (s + 1) f) ^ 2 ≤
        (((N ^ (2 ^ (s + 1) - (s + 1) - 1) : Nat) : Int)) ^ 2 *
          (((N ^ (s + 1) : Nat) : Int) * gowersUsEnergy G (s + 2) f) := by
      rw [Int.mul_pow]
      exact Int.mul_le_mul_of_nonneg_left hmon (int_sq_nonneg _)
    have hcomb := Int.le_trans hsq hstep
    have hpow2 : 2 ^ (s + 2) = 2 ^ (s + 1) * 2 := by rw [Nat.pow_succ]
    have hL_eq : ((sumFinInt N f) ^ (2 ^ (s + 1))) ^ 2 = (sumFinInt N f) ^ (2 ^ (s + 2)) := by
      rw [← Int.pow_mul, hpow2]
    have hexp : 2 ^ (s + 2) - (s + 2) - 1 = (2 ^ (s + 1) - (s + 1) - 1) * 2 + (s + 1) := by
      have hp : ∀ k, k + 2 ≤ 2 ^ (k + 1) := by
        intro k; induction k with
        | zero => decide
        | succ k ihk => rw [Nat.pow_succ]; omega
      have hps := hp s
      rw [hpow2]; omega
    have hN_eq :
        (((N ^ (2 ^ (s + 1) - (s + 1) - 1) : Nat) : Int)) ^ 2 * ((N ^ (s + 1) : Nat) : Int) =
        ((N ^ (2 ^ (s + 2) - (s + 2) - 1) : Nat) : Int) := by
      rw [← Int.natCast_pow, ← Int.natCast_mul, ← Nat.pow_mul, ← Nat.pow_add, ← hexp]
    rw [hL_eq, ← Int.mul_assoc, hN_eq] at hcomb
    exact hcomb

/-! #### Cyclotomic `Z5` Gowers `U^s` Cube Sum & Polynomial-Phase Orthogonality over `𝔽₅ⁿ` -/

/-- Exact `Z5`-valued iterated cube product `∏_{ω ∈ {0,1}^s} conj^{|ω|}(φ(x + ω · hs))` on `𝔽₅ⁿ`. -/
def cubeProdZ5 (n : Nat) (φ : Fin (5 ^ n) → Z5) : Fin (5 ^ n) → List (Fin (5 ^ n)) → Z5
  | x, [] => φ x
  | x, h :: hs => cubeProdZ5 n φ x hs * Z5.conj (cubeProdZ5 n φ (f5Add n x h) hs)

/-- Exact `Z5`-valued unnormalized Gowers `U^s` cube sum on `𝔽₅ⁿ`. -/
def gowersUsZ5 (n s : Nat) (φ : Fin (5 ^ n) → Z5) : Z5 :=
  Z5.sumList (allFinTuples (5 ^ n) s) (fun hs =>
    Z5.sumList (List.finRange (5 ^ n)) (fun x => cubeProdZ5 n φ x hs))

/-- Iterated `s`-fold discrete additive difference `Δ_{h_1,...,h_s} P(x) (mod 5)` on `𝔽₅ⁿ`. -/
def iterAddDiffF5 (n : Nat) (P : Fin (5 ^ n) → Nat) : Fin (5 ^ n) → List (Fin (5 ^ n)) → Nat
  | x, [] => P x % 5
  | x, h :: hs => (iterAddDiffF5 n P x hs + 4 * iterAddDiffF5 n P (f5Add n x h) hs) % 5

theorem cubeProdZ5_phase (n : Nat) (P : Fin (5 ^ n) → Nat) :
    ∀ (hs : List (Fin (5 ^ n))) (x : Fin (5 ^ n)),
      cubeProdZ5 n (fun y => Z5.zeta (P y)) x hs = Z5.zeta (iterAddDiffF5 n P x hs)
  | [], x => by simp only [cubeProdZ5, iterAddDiffF5]; exact (Z5.zeta_mod (P x)).symm
  | h :: hs, x => by
    simp only [cubeProdZ5, iterAddDiffF5, cubeProdZ5_phase n P hs]
    rw [z5_zeta_sub, Z5.zeta_mod]

/-- **Polynomial-Phase `U^s = 1` Theorem over `𝔽₅ⁿ` (`weyl_poly_phase_us_eq_one_f5`)**:
    If `P : 𝔽₅ⁿ → ℕ` has vanishing `s`-fold discrete difference `iterAddDiffF5 n P x hs = 0`
    for all `x` and `hs` of length `s`, then `gowersUsZ5 n s (ζ₅^P) = Z5.ofInt (5^((s+1)*n))`. -/
theorem weyl_poly_phase_us_eq_one_f5 (n s : Nat) (P : Fin (5 ^ n) → Nat)
    (hvan : ∀ (x : Fin (5 ^ n)) (hs : List (Fin (5 ^ n))), hs.length = s → iterAddDiffF5 n P x hs = 0) :
    gowersUsZ5 n s (fun x => Z5.zeta (P x)) = Z5.ofInt (((5 ^ ((s + 1) * n) : Nat) : Int)) := by
  have hmem_len : ∀ (k : Nat) (hs : List (Fin (5 ^ n))), hs ∈ allFinTuples (5 ^ n) k → hs.length = k := by
    intro k; induction k with
    | zero => intro hs hm; simp only [allFinTuples, List.mem_singleton] at hm; rw [hm]; rfl
    | succ k ih =>
      intro hs hm
      unfold allFinTuples at hm
      obtain ⟨h, _, hm'⟩ := List.mem_flatMap.mp hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm'
      simp only [List.length_cons, ih t ht]
  unfold gowersUsZ5
  have hinner : ∀ hs ∈ allFinTuples (5 ^ n) s,
      Z5.sumList (List.finRange (5 ^ n)) (fun x => cubeProdZ5 n (fun y => Z5.zeta (P y)) x hs) =
      Z5.ofInt (((5 ^ n : Nat) : Int)) := by
    intro hs hhs
    have hpt : ∀ x ∈ List.finRange (5 ^ n), cubeProdZ5 n (fun y => Z5.zeta (P y)) x hs = Z5.one := by
      intro x _
      rw [cubeProdZ5_phase, hvan x hs (hmem_len s hs hhs)]; rfl
    rw [Z5.sumList_congr _ hpt, z5_sumList_const, List.length_finRange, z5_mul_z5one]
  rw [Z5.sumList_congr _ hinner, z5_sumList_const, allFinTuples_length, Z5.ofInt_mul]
  congr 1
  have e : (5 ^ n) ^ s * 5 ^ n = 5 ^ ((s + 1) * n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  rw [← Int.natCast_mul, e]

/-! ## Section 2: All-`m ≥ 1` Exact `𝔽₅^{2m}` Heisenberg Nilcharacter (`U³ = 1` vs `U² = 5^{-2m}`) -/

/-- Exact full-rank `2m × 2m` symmetric Heisenberg bilinear form matrix over `𝔽₅`:
    `M_Heis(m)_{i, j} = 1` iff `|i - j| = m` (so `x^T M x ≡ 2 ∑_{j=0}^{m-1} x_j x_{m+j} (mod 5)`). -/
def heisSymMat (m : Nat) : Fin (2 * m) → Fin (2 * m) → Fin 5 :=
  fun i j => if i.val + m = j.val ∨ j.val + m = i.val then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem isSymMatrix_heisSymMat (m : Nat) : IsSymMatrix (2 * m) (heisSymMat m) := by
  intro i j; unfold heisSymMat
  by_cases h1 : i.val + m = j.val ∨ j.val + m = i.val
  · have h2 : j.val + m = i.val ∨ i.val + m = j.val := h1.symm
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬(j.val + m = i.val ∨ i.val + m = j.val) := fun h => h1 h.symm
    simp only [h1, h2, ↓reduceIte]

/-- Coordinate involution swapping `j ↔ j + m` on `Fin (2 * m)`. -/
def heisFlip (m : Nat) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val < m then ⟨i.val + m, by omega⟩ else ⟨i.val - m, by omega⟩

theorem heisFlip_invol (m : Nat) (i : Fin (2 * m)) : heisFlip m (heisFlip m i) = i := by
  apply Fin.ext; unfold heisFlip
  by_cases h : i.val < m
  · simp only [h, ↓reduceDIte]
    have h2 : ¬(i.val + m < m) := by omega
    simp only [h2, ↓reduceDIte]; omega
  · simp only [h, ↓reduceDIte]
    have h2 : i.val - m < m := by omega
    simp only [h2, ↓reduceDIte]; omega

theorem f5Dot_heisMatRow (m : Nat) (i : Fin (2 * m)) (x : Fin (5 ^ (2 * m))) :
    f5Dot (2 * m) (matRow (2 * m) (heisSymMat m) i) x % 5 = (f5Decode (2 * m) x (heisFlip m i)).val := by
  unfold f5Dot sumFin
  have hdec : ∀ j : Fin (2 * m), f5Decode (2 * m) (matRow (2 * m) (heisSymMat m) i) j = heisSymMat m i j :=
    fun j => f5Decode_f5Encode (2 * m) (fun k => heisSymMat m i k) j
  have hsum_single : ∀ (l : List (Fin (2 * m))) (a : Fin (2 * m)) (g : Fin (2 * m) → Nat),
      l.Nodup → a ∈ l → (∀ j ∈ l, j ≠ a → g j = 0) → sumNat l g = g a := by
    intro l a g hnd ha h0
    induction l with
    | nil => cases ha
    | cons b t ih =>
      have ⟨hb_not, ht_nd⟩ := List.nodup_cons.mp hnd
      simp only [sumNat]
      cases ha with
      | head =>
        have ht0 : sumNat t g = 0 := by
          have : sumNat t g = sumNat t (fun _ => 0) :=
            sumNat_congr t (fun j hj => h0 j (List.mem_cons_of_mem a hj) (fun heq => hb_not (heq ▸ hj)))
          rw [this, sumNat_const, Nat.mul_zero]
        omega
      | tail _ ha' =>
        have hba : b ≠ a := fun heq => hb_not (heq ▸ ha')
        rw [h0 b (List.mem_cons_self ..) hba, Nat.zero_add]
        exact ih ht_nd ha' (fun j hj => h0 j (List.mem_cons_of_mem b hj))
  have hzero : ∀ j ∈ List.finRange (2 * m), j ≠ heisFlip m i →
      (f5Decode (2 * m) (matRow (2 * m) (heisSymMat m) i) j).val * (f5Decode (2 * m) x j).val = 0 := by
    intro j _ hne
    rw [hdec j]; unfold heisSymMat
    have hnot : ¬(i.val + m = j.val ∨ j.val + m = i.val) := by
      intro hor; apply hne; apply Fin.ext; unfold heisFlip
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte]; omega
      · simp only [h, ↓reduceDIte]; omega
    simp only [hnot, ↓reduceIte]; exact Nat.zero_mul _
  rw [hsum_single (List.finRange (2 * m)) (heisFlip m i) _ (List.nodup_finRange _) (List.mem_finRange _) hzero]
  rw [hdec (heisFlip m i)]; unfold heisSymMat
  have hcond : i.val + m = (heisFlip m i).val ∨ (heisFlip m i).val + m = i.val := by
    have hilt := i.isLt
    by_cases h : i.val < m
    · left; unfold heisFlip; simp only [h, ↓reduceDIte]
    · right; unfold heisFlip; simp only [h, ↓reduceDIte]; omega
  simp only [hcond, ↓reduceIte]
  change (1 * (f5Decode (2 * m) x (heisFlip m i)).val) % 5 = _
  rw [Nat.one_mul]
  exact Nat.mod_eq_of_lt (f5Decode (2 * m) x (heisFlip m i)).isLt

/-- Exact trivial kernel and full rank `2m` for `heisSymMat m` over `𝔽₅^{2m}`. -/
theorem heisSymMat_ker_and_rank (m : Nat) :
    sumFin (5 ^ (2 * m)) (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m))) = 1 ∧
    matRank (2 * m) (heisSymMat m) = 2 * m ∧
    ∀ r : Fin (5 ^ (2 * m)), inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r = true := by
  have hker_zero : ∀ x : Fin (5 ^ (2 * m)),
      inSubspace (2 * m) (rowBasis (2 * m) (heisSymMat m)) x = true ↔ x = f5Zero (2 * m) := by
    intro x; rw [← f5MatVec_eq_zero_iff_inSubspace_rowBasis]
    constructor
    · intro hz
      have hcoord : ∀ j : Fin (2 * m), f5Decode (2 * m) x j = f5Decode (2 * m) (f5Zero (2 * m)) j := by
        intro j
        have hi := congrArg (fun v => (f5Decode (2 * m) v (heisFlip m j)).val) hz
        rw [f5Decode_matVec, f5Decode_zero, f5Dot_heisMatRow, heisFlip_invol] at hi
        apply Fin.ext; rw [hi, f5Decode_zero]
      rw [← f5Encode_f5Decode (2 * m) x, ← f5Encode_f5Decode (2 * m) (f5Zero (2 * m))]
      congr 1; funext j; exact hcoord j
    · rintro rfl
      apply (f5Encode_f5Decode (2 * m) _).symm.trans
      rw [← f5Encode_f5Decode (2 * m) (f5Zero (2 * m))]
      congr 1; funext i; apply Fin.ext
      rw [f5Decode_matVec, f5Dot_heisMatRow, f5Encode_f5Decode, f5Decode_zero, f5Decode_zero]
  have hker_card : sumFin (5 ^ (2 * m)) (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m))) = 1 := by
    unfold sumFin
    have hpt : ∀ x ∈ List.finRange (5 ^ (2 * m)),
        subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x = if x = f5Zero (2 * m) then 1 else 0 := by
      intro x _; unfold subspaceInd
      by_cases hx : x = f5Zero (2 * m)
      · have ht := (hker_zero x).mpr hx; simp only [ht, ↓reduceIte]; simp only [hx, ↓reduceIte]
      · have hf : inSubspace (2 * m) (rowBasis (2 * m) (heisSymMat m)) x = false := by
          cases hc : inSubspace (2 * m) (rowBasis (2 * m) (heisSymMat m)) x
          · rfl
          · exact absurd ((hker_zero x).mp hc) hx
        simp only [hf, hx, Bool.false_eq_true, ↓reduceIte]
    rw [sumNat_congr _ hpt]
    have hsingle : ∀ (l : List (Fin (5 ^ (2 * m)))) (a : Fin (5 ^ (2 * m))),
        l.Nodup → a ∈ l → sumNat l (fun x => if x = a then 1 else 0) = 1 := by
      intro l a hnd ha; induction l with
      | nil => cases ha
      | cons b t ih =>
        have ⟨hb, ht⟩ := List.nodup_cons.mp hnd
        simp only [sumNat]
        cases ha with
        | head =>
          simp only [↓reduceIte]
          have ht0 : sumNat t (fun x => if x = a then 1 else 0) = 0 := by
            have : sumNat t (fun x => if x = a then 1 else 0) = sumNat t (fun _ => 0) :=
              sumNat_congr t (fun y hy => by
                have hne : y ≠ a := fun heq => hb (heq ▸ hy)
                simp only [hne, ↓reduceIte])
            rw [this, sumNat_const, Nat.mul_zero]
          omega
        | tail _ ha' =>
          have hne : b ≠ a := fun heq => hb (heq ▸ ha')
          simp only [hne, ↓reduceIte, Nat.zero_add]; exact ih ht ha'
    exact hsingle _ _ (List.nodup_finRange _) (List.mem_finRange _)
  have hrank : matRank (2 * m) (heisSymMat m) = 2 * m := by
    have hcard := matKer_card_eq (2 * m) (heisSymMat m)
    rw [hker_card, Nat.mul_one] at hcard
    have hpow_inj : ∀ a b : Nat, 5 ^ a = 5 ^ b → a = b := by
      intro a b hab
      by_cases hlt : a < b
      · exfalso
        have hle : 5 ^ (a + 1) ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hlt
        have hp : 0 < 5 ^ a := Nat.pow_pos (by decide)
        rw [Nat.pow_succ] at hle; omega
      · by_cases hgt : b < a
        · exfalso
          have hle : 5 ^ (b + 1) ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) hgt
          have hp : 0 < 5 ^ b := Nat.pow_pos (by decide)
          rw [Nat.pow_succ] at hle; omega
        · omega
    exact hpow_inj _ _ hcard
  have hspan_all : ∀ r : Fin (5 ^ (2 * m)), inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r = true := by
    have hlin := rowBasis_linIndep (2 * m) (heisSymMat m)
    have hspan_card : sumFin (5 ^ (2 * m)) (fun r => if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r then 1 else 0) =
        5 ^ (2 * m) := by
      have hbi := fourierF5_subspace (2 * m) (rowBasis (2 * m) (heisSymMat m)) hlin
      have hpar := parseval_f5 (2 * m) (fun x => (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int))
      have hL : sumFinInt (5 ^ (2 * m)) (fun x =>
            (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int) *
            (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int)) = 1 := by
        have hsq : ∀ x : Fin (5 ^ (2 * m)),
            (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int) *
            (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int) =
            (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int) := by
          intro x; unfold subspaceInd; cases inSubspace (2 * m) (rowBasis (2 * m) (heisSymMat m)) x <;> decide
        unfold sumFinInt
        rw [sumInt_congr _ (fun x _ => hsq x), ← sumInt_ofNat]
        change (sumFin (5 ^ (2 * m)) (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m))) : Int) = 1
        rw [hker_card]; rfl
      have hR : ZSqrt5.sumList (List.finRange (5 ^ (2 * m))) (fun r =>
            Z5.normSq2 (fourierF5 (2 * m) (fun x => (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int)) r)) =
          ZSqrt5.ofInt (2 * (sumFin (5 ^ (2 * m)) (fun r =>
            if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r then 1 else 0) : Int)) := by
        have hpt : ∀ r ∈ List.finRange (5 ^ (2 * m)),
            Z5.normSq2 (fourierF5 (2 * m) (fun x => (subspaceInd (2 * m) (rowBasis (2 * m) (heisSymMat m)) x : Int)) r) =
            ZSqrt5.ofInt (2 * ((if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r then (1 : Nat) else 0) : Int)) := by
          intro r _
          rw [hbi r, hker_card]
          cases inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r <;> rfl
        rw [zsqrt5_sumList_congr _ hpt]
        have haux : ∀ l : List (Fin (5 ^ (2 * m))),
            ZSqrt5.sumList l (fun r => ZSqrt5.ofInt (2 * ((if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r then (1 : Nat) else 0) : Int))) =
            ZSqrt5.ofInt (2 * (sumNat l (fun r => if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r then 1 else 0) : Int)) := by
          intro l; induction l with
          | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero sumNat; simp
          | cons a t ih =>
            simp only [ZSqrt5.sumList, ih, sumNat, Int.natCast_add]
            unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
        exact haux _
      rw [hL, hR] at hpar
      have hint := congrArg ZSqrt5.a hpar
      dsimp only [ZSqrt5.ofInt] at hint
      omega
    intro r
    cases hr : inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) r with
    | true => rfl
    | false =>
      exfalso
      have hlt : sumFin (5 ^ (2 * m)) (fun x => if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) x then 1 else 0) <
          5 ^ (2 * m) := by
        have hle_drop : ∀ (l : List (Fin (5 ^ (2 * m)))), l.Nodup → r ∈ l →
            sumNat l (fun x => if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) x then 1 else 0) < l.length := by
          intro l hnd hm; induction l with
          | nil => cases hm
          | cons a t ih =>
            have ⟨_, ht⟩ := List.nodup_cons.mp hnd
            simp only [sumNat, List.length_cons]
            cases hm with
            | head =>
              rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have htle : sumNat t (fun x => if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) x then 1 else 0) ≤ t.length := by
                have := sumNat_le t (fun x _ => show (if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) x then 1 else 0) ≤ 1 by
                  cases inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) x <;> decide)
                rw [sumNat_const, Nat.mul_one] at this; exact this
              omega
            | tail _ hm' =>
              have ha1 : (if inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) a then 1 else 0) ≤ 1 := by
                cases inSpanF5 (2 * m) (rowBasis (2 * m) (heisSymMat m)) a <;> decide
              have := ih ht hm'; omega
        have := hle_drop (List.finRange (5 ^ (2 * m))) (List.nodup_finRange _) (List.mem_finRange r)
        rw [List.length_finRange] at this; exact this
      omega
  exact ⟨hker_card, hrank, hspan_all⟩

/-- The `𝔽₅^{2m}` Heisenberg nilcharacter `ψ_m(x) = ζ₅^{x^T M_Heis(m) x}`. -/
def heisNilChar (m : Nat) : Fin (5 ^ (2 * m)) → Z5 :=
  fun x => Z5.zeta (evalQuad (2 * m) (heisSymMat m) x)

/-- Exact flat Fourier spectrum of `heisNilChar m`: for EVERY `r ∈ 𝔽₅^{2m}`,
    `normSq2 (quadGaussSum (2m) M_Heis(m) r) = 2 * 5^{2m}` (`|ψ_m^(r)|^2 = 5^{2m}`). -/
theorem heisenberg_nilchar_flat_fourier_f5 (m : Nat) (r : Fin (5 ^ (2 * m))) :
    Z5.normSq2 (quadGaussSum (2 * m) (heisSymMat m) r) = ZSqrt5.ofInt (2 * ((5 ^ (2 * m) : Nat) : Int)) := by
  have ⟨hker, _, hspan⟩ := heisSymMat_ker_and_rank m
  rw [f5_quad_form_exact_normSq2 (2 * m) (heisSymMat m) (isSymMatrix_heisSymMat m) r, hspan r, hker]
  simp only [↓reduceIte, Int.ofNat_one, Int.mul_one]

/-- **Theorem 3B — All-`m ≥ 1` Exponential `U³`-vs-`U²` Heisenberg Nilcharacter Separation
    (`heisenberg_nilchar_u3_vs_u2_f5`)**:
    For EVERY `m ≥ 1`, the `𝔽₅^{2m}` Heisenberg nilcharacter `ψ_m(x) = ζ₅^{x^T M_Heis(m) x}`
    simultaneously satisfies:
    1. Exact flat Fourier modulus: `∀ r, |ψ_m^(r)|^2 = 5^{2m}` (`normSq2 = 2 · 5^{2m}`),
    2. Exact exponential `U²` decay: `gowersUsZ5 (2m) 2 ψ_m = Z5.ofInt (5^{4m})`
       (out of `N^3 = 5^{6m}` cube terms, so normalized `‖ψ_m‖_{U²}^4 = 5^{-2m}`),
    3. Exact unit `U³` norm: `gowersUsZ5 (2m) 3 ψ_m = Z5.ofInt (5^{8m})`
       (out of `N^4 = 5^{8m}` cube terms, so normalized `‖ψ_m‖_{U³}^8 = 1`)! -/
theorem heisenberg_nilchar_u3_vs_u2_f5 (m : Nat) :
    (∀ r : Fin (5 ^ (2 * m)),
      Z5.normSq2 (quadGaussSum (2 * m) (heisSymMat m) r) = ZSqrt5.ofInt (2 * ((5 ^ (2 * m) : Nat) : Int))) ∧
    gowersUsZ5 (2 * m) 2 (heisNilChar m) = Z5.ofInt (((5 ^ (4 * m) : Nat) : Int)) ∧
    gowersUsZ5 (2 * m) 3 (heisNilChar m) = Z5.ofInt (((5 ^ (8 * m) : Nat) : Int)) := by
  have h2nd : ∀ x h1 h2 : Fin (5 ^ (2 * m)),
      iterAddDiffF5 (2 * m) (evalQuad (2 * m) (heisSymMat m)) x [h1, h2] =
      (2 * evalBilin (2 * m) (heisSymMat m) h1 h2) % 5 := by
    intro x h1 h2
    have hsym := isSymMatrix_heisSymMat m
    simp only [iterAddDiffF5]
    have hq1 := evalQuad_add (2 * m) (heisSymMat m) hsym x h2
    have hq2 := evalQuad_add (2 * m) (heisSymMat m) hsym x h1
    have hq12 := evalQuad_add (2 * m) (heisSymMat m) hsym (f5Add (2 * m) x h1) h2
    have hb_add := evalBilin_add_left (2 * m) (heisSymMat m) hsym x h1 h2
    have ha1 : (evalQuad (2 * m) (heisSymMat m) x % 5 + 4 * (evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) x h2) % 5)) % 5 =
        (evalQuad (2 * m) (heisSymMat m) x + 4 * (evalQuad (2 * m) (heisSymMat m) x +
          2 * evalBilin (2 * m) (heisSymMat m) x h2 + evalQuad (2 * m) (heisSymMat m) h2)) % 5 := by
      rw [hq1]; omega
    have ha2 : (evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) x h1) % 5 +
          4 * (evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) (f5Add (2 * m) x h1) h2) % 5)) % 5 =
        ((evalQuad (2 * m) (heisSymMat m) x + 2 * evalBilin (2 * m) (heisSymMat m) x h1 + evalQuad (2 * m) (heisSymMat m) h1) +
         4 * ((evalQuad (2 * m) (heisSymMat m) x + 2 * evalBilin (2 * m) (heisSymMat m) x h1 + evalQuad (2 * m) (heisSymMat m) h1) +
          2 * (evalBilin (2 * m) (heisSymMat m) x h2 + evalBilin (2 * m) (heisSymMat m) h1 h2) +
          evalQuad (2 * m) (heisSymMat m) h2)) % 5 := by
      have hq12' : evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) (f5Add (2 * m) x h1) h2) % 5 =
          ((evalQuad (2 * m) (heisSymMat m) x + 2 * evalBilin (2 * m) (heisSymMat m) x h1 + evalQuad (2 * m) (heisSymMat m) h1) +
           2 * (evalBilin (2 * m) (heisSymMat m) x h2 + evalBilin (2 * m) (heisSymMat m) h1 h2) +
           evalQuad (2 * m) (heisSymMat m) h2) % 5 := by
        rw [hq12]
        have hstep : (evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) x h1) +
            2 * evalBilin (2 * m) (heisSymMat m) (f5Add (2 * m) x h1) h2 +
            evalQuad (2 * m) (heisSymMat m) h2) % 5 =
          (evalQuad (2 * m) (heisSymMat m) (f5Add (2 * m) x h1) % 5 +
            2 * (evalBilin (2 * m) (heisSymMat m) (f5Add (2 * m) x h1) h2 % 5) +
            evalQuad (2 * m) (heisSymMat m) h2) % 5 := by omega
        rw [hstep, hq2, hb_add]; omega
      rw [hq2, hq12']; omega
    rw [ha1, ha2]; omega
  refine ⟨heisenberg_nilchar_flat_fourier_f5 m, ?_, ?_⟩
  · -- Part 2: Exact U² = 5^{4m}!
    change Z5.sumList ((List.finRange (5 ^ (2 * m))).flatMap (fun h1 =>
        ((List.finRange (5 ^ (2 * m))).flatMap (fun h2 => ([[]]).map (fun hs => h2 :: hs))).map (fun hs => h1 :: hs)))
        (fun hs => Z5.sumList (List.finRange (5 ^ (2 * m))) (fun x => cubeProdZ5 (2 * m) (fun y => Z5.zeta (evalQuad (2 * m) (heisSymMat m) y)) x hs)) = _
    rw [z5_sumList_flatMap]
    have hmap_rew : ∀ h1 ∈ List.finRange (5 ^ (2 * m)),
        Z5.sumList (((List.finRange (5 ^ (2 * m))).flatMap (fun h2 => ([[]]).map (fun hs => h2 :: hs))).map (fun hs => h1 :: hs))
          (fun hs => Z5.sumList (List.finRange (5 ^ (2 * m))) (fun x => cubeProdZ5 (2 * m) (fun y => Z5.zeta (evalQuad (2 * m) (heisSymMat m) y)) x hs)) =
        Z5.ofInt (((5 ^ (2 * m) : Nat) : Int)) *
          (if f5SMul (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1) = f5Zero (2 * m)
           then Z5.ofInt (((5 ^ (2 * m) : Nat) : Int)) else Z5.zero) := by
      intro h1 _
      have hmap_in : ∀ l : List (Fin (5 ^ (2 * m))),
          (l.flatMap (fun h2 => ([[]]).map (fun hs => h2 :: hs))).map (fun hs => h1 :: hs) =
          l.map (fun h2 => [h1, h2]) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.flatMap_cons, List.map_append, ih]; rfl
      have hsum_map : ∀ (l : List (Fin (5 ^ (2 * m)))) (g : List (Fin (5 ^ (2 * m))) → Z5),
          Z5.sumList (l.map (fun h2 => [h1, h2])) g = Z5.sumList l (fun h2 => g [h1, h2]) := by
        intro l g; induction l with
        | nil => rfl
        | cons a t ih => simp only [List.map_cons, Z5.sumList, ih]
      rw [hmap_in, hsum_map]
      have hper : ∀ h2 ∈ List.finRange (5 ^ (2 * m)),
          Z5.sumList (List.finRange (5 ^ (2 * m)))
            (fun x => cubeProdZ5 (2 * m) (fun y => Z5.zeta (evalQuad (2 * m) (heisSymMat m) y)) x [h1, h2]) =
          Z5.ofInt (((5 ^ (2 * m) : Nat) : Int)) * f5Char (2 * m) (f5SMul (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1)) h2 := by
        intro h2 _
        have hpt : ∀ x ∈ List.finRange (5 ^ (2 * m)),
            cubeProdZ5 (2 * m) (fun y => Z5.zeta (evalQuad (2 * m) (heisSymMat m) y)) x [h1, h2] =
            f5Char (2 * m) (f5SMul (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1)) h2 := by
          intro x _
          rw [cubeProdZ5_phase, h2nd x h1 h2]
          unfold f5Char
          rw [← Z5.zeta_mod (f5Dot _ _ _)]
          congr 1
          have hsm := f5Dot_smul_left (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1) h2
          have hmv : f5Dot (2 * m) (f5MatVec (2 * m) (heisSymMat m) h1) h2 % 5 =
              evalBilin (2 * m) (heisSymMat m) h1 h2 % 5 := by
            rw [f5Dot_comm, ← evalBilin_mod5_eq_dot_matVec, evalBilin_symm _ _ (isSymMatrix_heisSymMat m)]
          have h2v : (⟨2, by decide⟩ : Fin 5).val = 2 := rfl
          rw [hsm, h2v]
          have hmod : (2 * (f5Dot (2 * m) (f5MatVec (2 * m) (heisSymMat m) h1) h2 % 5)) % 5 =
              (2 * f5Dot (2 * m) (f5MatVec (2 * m) (heisSymMat m) h1) h2) % 5 := by omega
          rw [← hmod, hmv]; omega
        rw [Z5.sumList_congr _ hpt, z5_sumList_const, List.length_finRange]
      rw [Z5.sumList_congr _ hper, Z5.sumList_mul_left, f5_char_orthog]
    rw [Z5.sumList_congr _ hmap_rew]
    have hzero_iff : ∀ h1 : Fin (5 ^ (2 * m)),
        f5SMul (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1) = f5Zero (2 * m) ↔ h1 = f5Zero (2 * m) := by
      intro h1; constructor
      · intro hz
        have hcoord : ∀ j : Fin (2 * m), f5Decode (2 * m) h1 j = f5Decode (2 * m) (f5Zero (2 * m)) j := by
          intro j
          have hc := congrArg (fun v => (f5Decode (2 * m) v (heisFlip m j)).val) hz
          rw [f5Decode_smul, f5Decode_matVec, f5Decode_zero] at hc
          have hrow := f5Dot_heisMatRow m (heisFlip m j) h1
          rw [heisFlip_invol] at hrow
          have hlt := (f5Decode (2 * m) h1 j).isLt
          have h2v : (⟨2, by decide⟩ : Fin 5).val = 2 := rfl
          rw [h2v, hrow] at hc
          apply Fin.ext; rw [f5Decode_zero]; omega
        rw [← f5Encode_f5Decode (2 * m) h1, ← f5Encode_f5Decode (2 * m) (f5Zero (2 * m))]
        congr 1; funext j; exact hcoord j
      · rintro rfl
        apply (f5Encode_f5Decode (2 * m) _).symm.trans
        rw [← f5Encode_f5Decode (2 * m) (f5Zero (2 * m))]
        congr 1; funext i; apply Fin.ext
        rw [f5Decode_smul, f5Decode_matVec, f5Dot_heisMatRow, f5Encode_f5Decode, f5Decode_zero, f5Decode_zero]
        rfl
    have hpt0 : ∀ h1 ∈ List.finRange (5 ^ (2 * m)),
        Z5.ofInt (((5 ^ (2 * m) : Nat) : Int)) *
          (if f5SMul (2 * m) ⟨2, by decide⟩ (f5MatVec (2 * m) (heisSymMat m) h1) = f5Zero (2 * m)
           then Z5.ofInt (((5 ^ (2 * m) : Nat) : Int)) else Z5.zero) =
        if h1 = f5Zero (2 * m) then Z5.ofInt (((5 ^ (4 * m) : Nat) : Int)) else Z5.zero := by
      intro h1 _
      by_cases hz : h1 = f5Zero (2 * m)
      · have hL := (hzero_iff h1).mpr hz
        simp only [hL, ↓reduceIte]; simp only [hz, ↓reduceIte]
        rw [Z5.ofInt_mul]
        congr 1
        have e : 5 ^ (2 * m) * 5 ^ (2 * m) = 5 ^ (4 * m) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [← Int.natCast_mul, e]
      · have hL := mt (hzero_iff h1).mp hz
        simp only [hL, ↓reduceIte]; simp only [hz, ↓reduceIte]; exact z5_mul_z5zero _
    rw [Z5.sumList_congr _ hpt0]
    have hsingle : ∀ (l : List (Fin (5 ^ (2 * m)))) (a : Fin (5 ^ (2 * m))) (c : Z5),
        l.Nodup → a ∈ l → Z5.sumList l (fun x => if x = a then c else Z5.zero) = c := by
      intro l a c hnd ha; induction l with
      | nil => cases ha
      | cons b t ih =>
        have ⟨hb, ht⟩ := List.nodup_cons.mp hnd
        simp only [Z5.sumList]
        cases ha with
        | head =>
          simp only [↓reduceIte]
          have ht0 : Z5.sumList t (fun x => if x = a then c else Z5.zero) = Z5.zero := by
            have : Z5.sumList t (fun x => if x = a then c else Z5.zero) = Z5.sumList t (fun _ => Z5.zero) :=
              Z5.sumList_congr t (fun y hy => by
                have hne : y ≠ a := fun heq => hb (heq ▸ hy)
                simp only [hne, ↓reduceIte])
            rw [this, z5_sumList_const, z5_mul_z5zero]
          rw [ht0]; exact z5_add_z5zero c
        | tail _ ha' =>
          have hne : b ≠ a := fun heq => hb (heq ▸ ha')
          simp only [hne, ↓reduceIte]
          exact (z5_z5zero_add _).trans (ih ht ha')
    exact hsingle _ _ _ (List.nodup_finRange _) (List.mem_finRange _)
  · -- Part 3: Exact U³ = 5^{8m} via weyl_poly_phase_us_eq_one_f5!
    have hvan : ∀ (x : Fin (5 ^ (2 * m))) (hs : List (Fin (5 ^ (2 * m)))),
        hs.length = 3 → iterAddDiffF5 (2 * m) (evalQuad (2 * m) (heisSymMat m)) x hs = 0 := by
      intro x hs hlen
      match hs with
      | [h1, h2, h3] =>
        change (iterAddDiffF5 (2 * m) (evalQuad (2 * m) (heisSymMat m)) x [h2, h3] +
          4 * iterAddDiffF5 (2 * m) (evalQuad (2 * m) (heisSymMat m)) (f5Add (2 * m) x h1) [h2, h3]) % 5 = 0
        rw [h2nd x h2 h3, h2nd (f5Add (2 * m) x h1) h2 h3]; omega
    have h := weyl_poly_phase_us_eq_one_f5 (2 * m) 3 (evalQuad (2 * m) (heisSymMat m)) hvan
    have e : (3 + 1) * (2 * m) = 8 * m := by omega
    rw [e] at h; exact h

/-! ## Section 3: All-`k` Arbitrary-`FinAbGroup` Generalized von Neumann Inequality (`gvn_ap_all_k_finab`) -/

/-- Repeated `m`-fold addition `m • x` in an arbitrary finite abelian group `G`. -/
def finAbMul {N : Nat} (G : FinAbGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.zero
  | m + 1, x => G.add x (finAbMul G m x)

theorem finAbMul_add {N : Nat} (G : FinAbGroup N) (m : Nat) (x y : Fin N) :
    finAbMul G m (G.add x y) = G.add (finAbMul G m x) (finAbMul G m y) := by
  induction m with
  | zero => exact (G.add_zero G.zero).symm
  | succ m ih =>
    simp only [finAbMul, ih]
    calc G.add (G.add x y) (G.add (finAbMul G m x) (finAbMul G m y))
        = G.add x (G.add y (G.add (finAbMul G m x) (finAbMul G m y))) := G.add_assoc _ _ _
      _ = G.add x (G.add (G.add y (finAbMul G m x)) (finAbMul G m y)) := by rw [← G.add_assoc y]
      _ = G.add x (G.add (G.add (finAbMul G m x) y) (finAbMul G m y)) := by rw [G.add_comm y (finAbMul G m x)]
      _ = G.add x (G.add (finAbMul G m x) (G.add y (finAbMul G m y))) := by rw [G.add_assoc (finAbMul G m x)]
      _ = G.add (G.add x (finAbMul G m x)) (G.add y (finAbMul G m y)) := (G.add_assoc _ _ _).symm

theorem finAbMul_add_coeff {N : Nat} (G : FinAbGroup N) (a b : Nat) (x : Fin N) :
    finAbMul G (a + b) x = G.add (finAbMul G a x) (finAbMul G b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (G.zero_add _).symm
  | succ a ih =>
    rw [Nat.succ_add]; simp only [finAbMul, ih, G.add_assoc]

/-- Invertibility of scalar multiplication by `m : Nat` on `FinAbGroup N`. -/
def HasInvMul {N : Nat} (G : FinAbGroup N) (m : Nat) : Prop :=
  ∃ inv : Fin N → Fin N, (∀ x, inv (finAbMul G m x) = x) ∧ (∀ y, finAbMul G m (inv y) = y)

/-- Weighted linear-form progression sum `∑_{x, d ∈ G} ∏_{j} f_j(x + c_j · d)`. -/
def linFormSum {N : Nat} (G : FinAbGroup N) (fs : List (Nat × (Fin N → Int))) : Int :=
  sumFinInt N (fun x => sumFinInt N (fun d =>
    fs.foldr (fun p acc => p.2 (G.add x (finAbMul G p.1 d)) * acc) 1))

private theorem foldr_shift_x {N : Nat} (G : FinAbGroup N) (c0 : Nat) (d : Fin N) :
    ∀ (rest : List (Nat × (Fin N → Int))) (x : Fin N),
      (∀ p ∈ rest, c0 ≤ p.1) →
      rest.foldr (fun p acc => p.2 (G.add x (finAbMul G p.1 d)) * acc) 1 =
      (rest.map (fun p => (p.1 - c0, p.2))).foldr
        (fun p acc => p.2 (G.add (G.add x (finAbMul G c0 d)) (finAbMul G p.1 d)) * acc) 1
  | [], _, _ => rfl
  | (c, f) :: rest, x, hle => by
    simp only [List.map_cons, List.foldr_cons]
    have hc : c0 ≤ c := hle (c, f) (List.mem_cons_self ..)
    have hsplit : c0 + (c - c0) = c := by omega
    have harg : G.add x (finAbMul G c d) = G.add (G.add x (finAbMul G c0 d)) (finAbMul G (c - c0) d) := by
      rw [G.add_assoc, ← finAbMul_add_coeff, hsplit]
    rw [harg, foldr_shift_x G c0 d rest x (fun p hp => hle p (List.mem_cons_of_mem _ hp))]

private theorem foldr_mul_deriv {N : Nat} (G : FinAbGroup N) (y d h : Fin N) :
    ∀ (rest : List (Nat × (Fin N → Int))),
      rest.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1 *
      rest.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 (G.add d h))) * acc) 1 =
      (rest.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h)))).foldr
        (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1
  | [] => rfl
  | (c, f) :: rest => by
    simp only [List.map_cons, List.foldr_cons, multDerivFinAb]
    rw [← foldr_mul_deriv G y d h rest]
    have harg : G.add y (finAbMul G c (G.add d h)) = G.add (G.add y (finAbMul G c d)) (finAbMul G c h) := by
      rw [finAbMul_add, G.add_assoc]
    rw [harg]; grind

private theorem bound_one_multDeriv {N : Nat} (G : FinAbGroup N) (f : Fin N → Int)
    (hf : ∀ x, -(1 : Int) ≤ f x ∧ f x ≤ 1) (h : Fin N) :
    ∀ x, -(1 : Int) ≤ multDerivFinAb G f h x ∧ multDerivFinAb G f h x ≤ 1 := by
  intro x; unfold multDerivFinAb
  have h1 := hf x; have h2 := hf (G.add x h)
  have ha : f x = -1 ∨ f x = 0 ∨ f x = 1 := by omega
  have hb : f (G.add x h) = -1 ∨ f (G.add x h) = 0 ∨ f (G.add x h) = 1 := by omega
  rcases ha with h1' | h1' | h1' <;> rcases hb with h2' | h2' | h2' <;> rw [h1', h2'] <;> decide

/-- General strictly-increasing linear-form Generalized von Neumann inequality on any `FinAbGroup N`:
    for `k = prefixFs.length + 1 ≥ 2`, if every `p ∈ prefixFs` has `|p.2| ≤ 1`,
    every slope in `prefixFs` is `< cLast`, slopes in `prefixFs` are strictly increasing,
    and every pairwise difference `c_j - c_i` (including `cLast - c_i`) is invertible on `G`:
      `(linFormSum G (prefixFs ++ [(cLast, fLast)])) ^ (2 ^ prefixFs.length) ≤
       N ^ (2 ^ (prefixFs.length + 1) - (prefixFs.length + 1)) *
       gowersUsEnergy G prefixFs.length fLast`. -/
theorem gvn_linform_finab {N : Nat} (G : FinAbGroup N) :
    ∀ (m : Nat) (prefixFs : List (Nat × (Fin N → Int))) (cLast : Nat) (fLast : Fin N → Int),
      prefixFs.length = m + 1 →
      (∀ p ∈ prefixFs, ∀ x, -(1 : Int) ≤ p.2 x ∧ p.2 x ≤ 1) →
      (∀ p ∈ prefixFs, p.1 < cLast ∧ HasInvMul G (cLast - p.1)) →
      (∀ i j : Nat, (hi : i < prefixFs.length) → (hj : j < prefixFs.length) → i < j →
        (prefixFs[i]'hi).1 < (prefixFs[j]'hj).1 ∧
        HasInvMul G ((prefixFs[j]'hj).1 - (prefixFs[i]'hi).1)) →
      (linFormSum G (prefixFs ++ [(cLast, fLast)])) ^ (2 ^ (m + 1)) ≤
      ((N ^ (2 ^ (m + 2) - (m + 2)) : Nat) : Int) * gowersUsEnergy G (m + 1) fLast
  | 0, prefixFs, cLast, fLast, hlen, hbd, hlast, _ => by
    match prefixFs with
    | [(c0, f0)] =>
      have hdiff_inv : HasInvMul G (cLast - c0) := (hlast (c0, f0) (List.mem_cons_self ..)).2
      have hlt : c0 < cLast := (hlast (c0, f0) (List.mem_cons_self ..)).1
      have hsum : linFormSum G [(c0, f0), (cLast, fLast)] = sumFinInt N f0 * sumFinInt N fLast := by
        unfold linFormSum
        have hrew : ∀ x d : Fin N,
            ([(c0, f0), (cLast, fLast)]).foldr (fun p acc => p.2 (G.add x (finAbMul G p.1 d)) * acc) 1 =
            f0 (G.add x (finAbMul G c0 d)) * fLast (G.add (G.add x (finAbMul G c0 d)) (finAbMul G (cLast - c0) d)) := by
          intro x d
          simp only [List.foldr_cons, List.foldr_nil, Int.mul_one]
          congr 2; rw [G.add_assoc, ← finAbMul_add_coeff]
          have hadd : c0 + (cLast - c0) = cLast := by omega
          rw [hadd]
        unfold sumFinInt
        rw [sumInt_congr _ (fun x _ => sumInt_congr _ (fun d _ => hrew x d)), sumInt_swap]
        have hper_d : ∀ d : Fin N,
            sumInt (List.finRange N) (fun x => f0 (G.add x (finAbMul G c0 d)) *
              fLast (G.add (G.add x (finAbMul G c0 d)) (finAbMul G (cLast - c0) d))) =
            sumInt (List.finRange N) (fun y => f0 y * fLast (G.add y (finAbMul G (cLast - c0) d))) := by
          intro d
          exact sumFinInt_eq_of_bijection (fun x => G.add x (finAbMul G c0 d)) (fun y => G.sub y (finAbMul G c0 d))
            (fun x => by unfold FinAbGroup.sub; rw [G.add_assoc, G.add_neg, G.add_zero])
            (fun y => by unfold FinAbGroup.sub; rw [G.add_assoc, G.neg_add, G.add_zero])
            (fun y => f0 y * fLast (G.add y (finAbMul G (cLast - c0) d)))
        rw [sumInt_congr _ (fun d _ => hper_d d), sumInt_swap]
        obtain ⟨inv, hinvL, hinvR⟩ := hdiff_inv
        have hper_y : ∀ y : Fin N,
            sumInt (List.finRange N) (fun d => f0 y * fLast (G.add y (finAbMul G (cLast - c0) d))) =
            f0 y * sumInt (List.finRange N) fLast := by
          intro y
          rw [sumInt_mul_left]; congr 1
          exact sumFinInt_eq_of_bijection (fun d => G.add y (finAbMul G (cLast - c0) d))
            (fun z => inv (G.sub z y))
            (fun d => by unfold FinAbGroup.sub; rw [G.add_comm y, G.add_assoc, G.add_neg, G.add_zero, hinvL])
            (fun z => by unfold FinAbGroup.sub; rw [hinvR, G.add_comm y, G.add_assoc, G.neg_add, G.add_zero])
            fLast
        rw [sumInt_congr _ (fun y _ => hper_y y), sumInt_mul_right]
      have hU1 : gowersUsEnergy G 1 fLast = (sumFinInt N fLast) ^ 2 := by
        rw [gowersUsEnergy_succ_eq_sum_sq]
        change (sumFinInt N fLast) ^ 2 + 0 = (sumFinInt N fLast) ^ 2; omega
      have hf0_sq : (sumFinInt N f0) ^ 2 ≤ ((N ^ 2 : Nat) : Int) := by
        have hcs := cauchy_schwarz_const_int (List.finRange N) f0
        rw [List.length_finRange] at hcs
        have hle1 : sumInt (List.finRange N) (fun x => f0 x ^ 2) ≤ (N : Int) := by
          have hpt : ∀ x ∈ List.finRange N, f0 x ^ 2 ≤ 1 := by
            intro x _
            have h1 := hbd (c0, f0) (List.mem_cons_self ..) x
            dsimp only at h1
            have hv : f0 x = -1 ∨ f0 x = 0 ∨ f0 x = 1 := by omega
            rcases hv with h | h | h <;> rw [h] <;> decide
          have hs := sumInt_le (List.finRange N) hpt
          rw [sumInt_const, List.length_finRange, Int.mul_one] at hs; exact hs
        have hm := Int.mul_le_mul_of_nonneg_left hle1 (Int.natCast_nonneg N)
        have e2 : (N : Int) * (N : Int) = ((N ^ 2 : Nat) : Int) := by
          rw [Nat.pow_two, Int.natCast_mul]
        rw [e2] at hm; exact Int.le_trans hcs hm
      change (linFormSum G [(c0, f0), (cLast, fLast)]) ^ 2 ≤ ((N ^ 2 : Nat) : Int) * gowersUsEnergy G 1 fLast
      rw [hsum, hU1, Int.mul_pow]
      exact Int.mul_le_mul_of_nonneg_right hf0_sq (int_sq_nonneg _)
  | m + 1, prefixFs, cLast, fLast, hlen, hbd, hlast, hinc => by
    match prefixFs with
    | [] => simp at hlen
    | (c0, f0) :: rest =>
      simp only [List.length_cons] at hlen
      have hrest_len : rest.length = m + 1 := by omega
      have hrest_ge : ∀ p ∈ rest ++ [(cLast, fLast)], c0 ≤ p.1 := by
        intro p hp
        rcases List.mem_append.mp hp with hr | hs
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
          have hlt := (hinc 0 (j + 1) (by simp) (by simp; omega) (by omega)).1
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt; omega
        · simp only [List.mem_singleton] at hs; rw [hs]
          have hlt := (hlast (c0, f0) (List.mem_cons_self ..)).1; omega
      -- Step 1: Shift y = x + c0*d, apply Cauchy–Schwarz on y, then substitute d2 = d1 + h!
      let restShifted : List (Nat × (Fin N → Int)) := (rest ++ [(cLast, fLast)]).map (fun p => (p.1 - c0, p.2))
      have hstep1 : (linFormSum G (((c0, f0) :: rest) ++ [(cLast, fLast)])) ^ 2 ≤
          (N : Int) * sumFinInt N (fun h =>
            linFormSum G (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h))))) := by
        have hlin_eq : linFormSum G (((c0, f0) :: rest) ++ [(cLast, fLast)]) =
            sumFinInt N (fun y => f0 y * sumFinInt N (fun d =>
              restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) := by
          unfold linFormSum sumFinInt
          rw [sumInt_swap]
          have hper_d : ∀ d : Fin N,
              sumInt (List.finRange N) (fun x =>
                (((c0, f0) :: rest) ++ [(cLast, fLast)]).foldr (fun p acc => p.2 (G.add x (finAbMul G p.1 d)) * acc) 1) =
              sumInt (List.finRange N) (fun y =>
                f0 y * restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1) := by
            intro d
            have hpt : ∀ x ∈ List.finRange N,
                (((c0, f0) :: rest) ++ [(cLast, fLast)]).foldr (fun p acc => p.2 (G.add x (finAbMul G p.1 d)) * acc) 1 =
                f0 (G.add x (finAbMul G c0 d)) *
                restShifted.foldr (fun p acc => p.2 (G.add (G.add x (finAbMul G c0 d)) (finAbMul G p.1 d)) * acc) 1 := by
              intro x _
              simp only [List.cons_append, List.foldr_cons]
              congr 1; exact foldr_shift_x G c0 d (rest ++ [(cLast, fLast)]) x hrest_ge
            rw [sumInt_congr _ hpt]
            exact sumFinInt_eq_of_bijection (fun x => G.add x (finAbMul G c0 d)) (fun y => G.sub y (finAbMul G c0 d))
              (fun x => by unfold FinAbGroup.sub; rw [G.add_assoc, G.add_neg, G.add_zero])
              (fun y => by unfold FinAbGroup.sub; rw [G.add_assoc, G.neg_add, G.add_zero])
              (fun y => f0 y * restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)
          rw [sumInt_congr _ (fun d _ => hper_d d), sumInt_swap]
          exact sumInt_congr _ (fun y _ => sumInt_mul_left _ _ _)
        rw [hlin_eq]
        have hcs := cauchy_schwarz_const_int (List.finRange N) (fun y =>
          f0 y * sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1))
        rw [List.length_finRange] at hcs
        have hdrop_f0 :
            sumInt (List.finRange N) (fun y =>
              (f0 y * sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) ^ 2) ≤
            sumInt (List.finRange N) (fun y =>
              (sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) ^ 2) := by
          refine sumInt_le _ (fun y _ => ?_)
          rw [Int.mul_pow]
          have h1 := hbd (c0, f0) (List.mem_cons_self ..) y
          dsimp only at h1
          have hf0sq : f0 y ^ 2 ≤ 1 := by
            have hv : f0 y = -1 ∨ f0 y = 0 ∨ f0 y = 1 := by omega
            rcases hv with h | h | h <;> rw [h] <;> decide
          have hle_m := Int.mul_le_mul_of_nonneg_right hf0sq
            (int_sq_nonneg (sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)))
          rw [Int.one_mul] at hle_m; exact hle_m
        have hexp_sq :
            sumInt (List.finRange N) (fun y =>
              (sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) ^ 2) =
            sumFinInt N (fun h =>
              linFormSum G (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h))))) := by
          have hper_y : ∀ y : Fin N,
              (sumFinInt N (fun d => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) ^ 2 =
              sumFinInt N (fun h => sumFinInt N (fun d =>
                (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h)))).foldr
                  (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1)) := by
            intro y
            have hsq : ∀ s : Int, s ^ 2 = s * s := fun s => by grind
            rw [hsq]; unfold sumFinInt
            rw [← sumInt_mul_right]
            have h1 : ∀ d : Fin N,
                restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1 *
                  sumInt (List.finRange N) (fun d2 => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d2)) * acc) 1) =
                sumInt (List.finRange N) (fun h =>
                  (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h)))).foldr
                    (fun p acc => p.2 (G.add y (finAbMul G p.1 d)) * acc) 1) := by
              intro d
              have hbij := sumFinInt_eq_of_bijection (fun h => G.add d h) (fun d2 => G.sub d2 d)
                (fun h => by unfold FinAbGroup.sub; rw [G.add_comm d h, G.add_assoc, G.add_neg, G.add_zero])
                (fun d2 => by unfold FinAbGroup.sub; rw [G.add_comm d, G.add_assoc, G.neg_add, G.add_zero])
                (fun d2 => restShifted.foldr (fun p acc => p.2 (G.add y (finAbMul G p.1 d2)) * acc) 1)
              unfold sumFinInt at hbij
              rw [← hbij, ← sumInt_mul_left]
              exact sumInt_congr _ (fun h _ => foldr_mul_deriv G y d h restShifted)
            rw [sumInt_congr _ (fun d _ => h1 d), sumInt_swap]
          rw [sumInt_congr _ (fun y _ => hper_y y)]
          unfold linFormSum sumFinInt
          rw [sumInt_swap]
        exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left (hexp_sq ▸ hdrop_f0) (Int.natCast_nonneg N))
      -- Step 2: Notice every term in hstep1 is ≥ 0 if we first note LHS^2 ≥ 0, wait:
      -- actually linFormSum on h could be negative individually? NO! Look at sum over h:
      -- sum_h linFormSum(...) = sum_y (sum_d ...)^2 ≥ 0, wait — individual h terms CAN be negative!
      -- So apply int_sum_pow2_le to `fun h => |T(h)|` or directly use `((∑_h T(h))^2)^{2^m}`!
      -- Even cleaner: for ANY `g : Fin N → Int` and ANY `k : Nat`,
      -- `(∑_h g h)^{2^k} ≤ N^{2^k - 1} * ∑_h (g h)^{2^k}` holds WITHOUT `0 ≤ g h` for all `k ≥ 1`!!
      -- Proof: for `k = 1`, `cauchy_schwarz_const_int` gives `(∑ g)^2 ≤ N * ∑ g^2` with NO sign restriction!
      -- Then for `k = r + 1`, `g h ^ 2 ≥ 0`, so apply `int_sum_pow2_le` to `fun h => (g h)^2` at `r`!!
      have hpow_any : ∀ (g : Fin N → Int) (r : Nat),
          (sumFinInt N g) ^ (2 ^ (r + 1)) ≤
          ((N ^ (2 ^ (r + 1) - 1) : Nat) : Int) * sumFinInt N (fun h => (g h) ^ (2 ^ (r + 1))) := by
        intro g r
        have hcs1 := cauchy_schwarz_const_int (List.finRange N) g
        rw [List.length_finRange] at hcs1
        have hpow_r := int_sum_pow2_le (List.finRange N) (fun h => g h ^ 2) (fun _ _ => int_sq_nonneg _) r
        rw [List.length_finRange] at hpow_r
        have h1 := int_pow_le_pow_of_nonneg (int_sq_nonneg _) hcs1 (2 ^ r)
        rw [Int.mul_pow] at h1
        have h2 := Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left hpow_r (Int.pow_nonneg (Int.natCast_nonneg N)))
        have hpow_eq : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ']
        have hL : ((sumFinInt N g) ^ 2) ^ (2 ^ r) = (sumFinInt N g) ^ (2 ^ (r + 1)) := by
          rw [← Int.pow_mul, hpow_eq]
        have hR_inner : sumInt (List.finRange N) (fun h => (g h ^ 2) ^ (2 ^ r)) =
            sumFinInt N (fun h => g h ^ (2 ^ (r + 1))) :=
          sumInt_congr _ (fun h _ => by rw [← Int.pow_mul, hpow_eq])
        have hR_N : (N : Int) ^ (2 ^ r) * (N : Int) ^ (2 ^ r - 1) = ((N ^ (2 ^ (r + 1) - 1) : Nat) : Int) := by
          have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
          have hexp : 2 ^ r + (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by rw [← hpow_eq]; omega
          rw [← Int.pow_add, hexp, Int.natCast_pow]
        change ((sumFinInt N g) ^ 2) ^ (2 ^ r) ≤
          (N : Int) ^ (2 ^ r) * ((N : Int) ^ (2 ^ r - 1) * sumInt (List.finRange N) (fun h => (g h ^ 2) ^ (2 ^ r))) at h2
        rw [hL, hR_inner, ← Int.mul_assoc, hR_N] at h2; exact h2
      -- Step 3: Raise hstep1 to power 2^(m+1) and apply IH to each h!
      have hpow_step1 := int_pow_le_pow_of_nonneg (int_sq_nonneg _) hstep1 (2 ^ (m + 1))
      rw [Int.mul_pow] at hpow_step1
      have hT_pow := hpow_any (fun h =>
        linFormSum G (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h))))) m
      have hcomb1 := Int.le_trans hpow_step1
        (Int.mul_le_mul_of_nonneg_left hT_pow (Int.pow_nonneg (Int.natCast_nonneg N)))
      -- Apply IH for each h!
      have hih_h : ∀ h ∈ List.finRange N,
          (linFormSum G (restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h))))) ^ (2 ^ (m + 1)) ≤
          ((N ^ (2 ^ (m + 2) - (m + 2)) : Nat) : Int) *
            gowersUsEnergy G (m + 1) (multDerivFinAb G fLast (finAbMul G (cLast - c0) h)) := by
        intro h _
        let prefH : List (Nat × (Fin N → Int)) :=
          rest.map (fun p => (p.1 - c0, multDerivFinAb G p.2 (finAbMul G (p.1 - c0) h)))
        have hlist_eq : restShifted.map (fun p => (p.1, multDerivFinAb G p.2 (finAbMul G p.1 h))) =
            prefH ++ [(cLast - c0, multDerivFinAb G fLast (finAbMul G (cLast - c0) h))] := by
          dsimp only [restShifted, prefH]
          rw [List.map_append, List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_cons, List.map_nil]
          rfl
        rw [hlist_eq]
        refine gvn_linform_finab G m prefH (cLast - c0) (multDerivFinAb G fLast (finAbMul G (cLast - c0) h)) ?_ ?_ ?_ ?_
        · dsimp only [prefH]; rw [List.length_map]; exact hrest_len
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact bound_one_multDeriv G q.2 (hbd q (List.mem_cons_of_mem _ hq)) _
        · intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          have hq_last := hlast q (List.mem_cons_of_mem _ hq)
          have hq_ge : c0 ≤ q.1 := hrest_ge q (List.mem_append_left _ hq)
          have heq_sub : cLast - c0 - (q.1 - c0) = cLast - q.1 := by omega
          rw [heq_sub]; exact ⟨by omega, hq_last.2⟩
        · intro i j hi hj hij
          dsimp only [prefH] at hi hj ⊢
          rw [List.length_map] at hi hj
          rw [List.getElem_map, List.getElem_map]
          have hi' : i + 1 < ((c0, f0) :: rest).length := by simp; omega
          have hj' : j + 1 < ((c0, f0) :: rest).length := by simp; omega
          have hpair := hinc (i + 1) (j + 1) hi' hj' (by omega)
          simp only [List.getElem_cons_succ] at hpair
          have h0i := (hinc 0 (i + 1) (by simp) hi' (by omega)).1
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0i
          have heq_sub : (rest[j]'hj).1 - c0 - ((rest[i]'hi).1 - c0) = (rest[j]'hj).1 - (rest[i]'hi).1 := by omega
          rw [heq_sub]; exact ⟨by omega, hpair.2⟩
      have hsum_ih := sumInt_le (List.finRange N) hih_h
      rw [sumInt_mul_left] at hsum_ih
      -- Bijection h ↦ (cLast - c0) • h converts ∑_h U^{m+1}(Δ_{(cLast-c0)h} fLast) = U^{m+2}(fLast)!
      obtain ⟨inv, hinvL, hinvR⟩ := (hlast (c0, f0) (List.mem_cons_self ..)).2
      have hbij_u : sumFinInt N (fun h => gowersUsEnergy G (m + 1) (multDerivFinAb G fLast (finAbMul G (cLast - c0) h))) =
          gowersUsEnergy G (m + 2) fLast := by
        rw [gowersUsEnergy_succ_eq_sum_deriv]
        exact sumFinInt_eq_of_bijection (finAbMul G (cLast - c0)) inv hinvL hinvR
          (fun h' => gowersUsEnergy G (m + 1) (multDerivFinAb G fLast h'))
      unfold sumFinInt at hbij_u
      rw [hbij_u] at hsum_ih
      rw [← Int.mul_assoc] at hcomb1
      have hcomb2 := Int.le_trans hcomb1
        (Int.mul_le_mul_of_nonneg_left hsum_ih
          (Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg N)) (Int.natCast_nonneg _)))
      -- Match exponents on LHS and RHS!
      have hL_pow : ((linFormSum G (((c0, f0) :: rest) ++ [(cLast, fLast)])) ^ 2) ^ (2 ^ (m + 1)) =
          (linFormSum G (((c0, f0) :: rest) ++ [(cLast, fLast)])) ^ (2 ^ (m + 2)) := by
        have e : 2 * 2 ^ (m + 1) = 2 ^ (m + 2) := (Nat.pow_succ' (m := 2) (n := m + 1)).symm
        rw [← Int.pow_mul, e]
      have hN_pow :
          (N : Int) ^ (2 ^ (m + 1)) * ((N ^ (2 ^ (m + 1) - 1) : Nat) : Int) *
            ((N ^ (2 ^ (m + 2) - (m + 2)) : Nat) : Int) =
          ((N ^ (2 ^ (m + 3) - (m + 3)) : Nat) : Int) := by
        rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; congr 1
        have hp1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
        have hp2 : m + 2 ≤ 2 ^ (m + 2) := by
          have : ∀ k, k ≤ 2 ^ k := by
            intro k; induction k with
            | zero => decide
            | succ k ihk =>
              have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
              rw [Nat.pow_succ]; omega
          exact this (m + 2)
        have e2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := Nat.pow_succ' (m := 2) (n := m + 1)
        have e3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := Nat.pow_succ' (m := 2) (n := m + 2)
        omega
      rw [hL_pow, ← Int.mul_assoc, hN_pow] at hcomb2
      exact hcomb2

/-- Exact `k`-AP weighted sum `∑_{x, d ∈ G} ∏_{j=0}^{k-1} f_j(x + j·d)`. -/
def apLinFormList {N : Nat} (k : Nat) (fs : Fin k → Fin N → Int) : List (Nat × (Fin N → Int)) :=
  (List.finRange k).map (fun j => (j.val, fs j))

/-- **Theorem 3C — All-`k` Arbitrary-`FinAbGroup` Generalized von Neumann Inequality (`gvn_ap_all_k_finab`)**:
    For EVERY finite abelian group `(G : FinAbGroup N)`, EVERY `k ≥ 2` such that every step
    `1 ≤ m < k` acts invertibly on `G`, and ANY `fs : Fin k → Fin N → Int` with `|fs j x| ≤ 1`
    for all `j.val + 1 < k`:
      `(linFormSum G (apLinFormList k fs)) ^ (2 ^ (k - 1)) ≤
       N ^ (2 ^ k - k) * gowersUsEnergy G (k - 1) (fs ⟨k - 1, _⟩)`! -/
theorem gvn_ap_all_k_finab {N : Nat} (G : FinAbGroup N) (k : Nat) (hk : 2 ≤ k)
    (hinv : ∀ m : Nat, 1 ≤ m → m < k → HasInvMul G m)
    (fs : Fin k → Fin N → Int)
    (hbd : ∀ (j : Fin k), j.val + 1 < k → ∀ x, -(1 : Int) ≤ fs j x ∧ fs j x ≤ 1) :
    (linFormSum G (apLinFormList k fs)) ^ (2 ^ (k - 1)) ≤
    ((N ^ (2 ^ k - k) : Nat) : Int) * gowersUsEnergy G (k - 1) (fs ⟨k - 1, by omega⟩) := by
  let m := k - 2
  have hk_eq : k = m + 2 := by omega
  let pref : List (Nat × (Fin N → Int)) :=
    (List.finRange (k - 1)).map (fun j => (j.val, fs ⟨j.val, by omega⟩))
  have hsplit : apLinFormList k fs = pref ++ [(k - 1, fs ⟨k - 1, by omega⟩)] := by
    unfold apLinFormList; dsimp only [pref]
    have hfr : List.finRange k =
        (List.finRange (k - 1)).map (fun j => (⟨j.val, by omega⟩ : Fin k)) ++ [⟨k - 1, by omega⟩] := by
      have haux : ∀ n : Nat, List.finRange (n + 1) =
          (List.finRange n).map (fun j => (⟨j.val, by omega⟩ : Fin (n + 1))) ++ [⟨n, by omega⟩] := by
        intro n
        apply List.ext_getElem
        · simp [List.length_finRange]
        · intro i h1 h2
          rw [List.getElem_finRange]
          by_cases hi : i < n
          · have hlt : i < ((List.finRange n).map (fun j => (⟨j.val, by omega⟩ : Fin (n + 1)))).length := by
              simp [List.length_finRange]; omega
            rw [List.getElem_append_left hlt, List.getElem_map, List.getElem_finRange]
            rfl
          · have heq : i = n := by simp [List.length_finRange] at h1; omega
            have hge : ((List.finRange n).map (fun j => (⟨j.val, by omega⟩ : Fin (n + 1)))).length ≤ i := by
              simp [List.length_finRange]; omega
            rw [List.getElem_append_right hge]
            have h0 : i - ((List.finRange n).map (fun j => (⟨j.val, by omega⟩ : Fin (n + 1)))).length = 0 := by
              simp [List.length_finRange]; omega
            simp only [h0, List.getElem_cons_zero]; apply Fin.ext; exact heq
      have h1 := haux (k - 1)
      cases k with
      | zero => omega
      | succ k' => exact h1
    rw [hfr, List.map_append, List.map_map, List.map_cons, List.map_nil]; rfl
  rw [hsplit]
  have hthm := gvn_linform_finab G m pref (k - 1) (fs ⟨k - 1, by omega⟩)
    (by dsimp only [pref]; rw [List.length_map, List.length_finRange]; omega)
    (by
      intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact hbd ⟨j.val, by omega⟩ (by dsimp only; omega))
    (by
      intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨j.isLt, hinv (k - 1 - j.val) (by omega) (by omega)⟩)
    (by
      intro i j hi hj hij
      dsimp only [pref] at hi hj ⊢
      rw [List.length_map, List.length_finRange] at hi hj
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      exact ⟨hij, hinv (j - i) (by omega) (by omega)⟩)
  have hm1 : m + 1 = k - 1 := by omega
  have hm2 : m + 2 = k := by omega
  rw [hm1, hm2] at hthm; exact hthm

/-! ## Section 4: All-Odd-Prime Heisenberg Graph `A_H = {(x, y, x y)} ⊂ 𝔽_p^3` -/

/-- Exact modular inverse on `𝔽_p` for any prime `p` and `1 ≤ a < p`, via Fermat/exhaustive witness. -/
theorem prime_exists_mod_inv (p : Nat) (hp : IsPrime p) (a : Nat) (ha1 : 1 ≤ a) (ha2 : a < p) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  -- Consider the p values `(a * b) % p` for `b ∈ Fin p`: they are pairwise distinct since `p` is prime!
  have hinj : ∀ b1 b2 : Fin p, (a * b1.val) % p = (a * b2.val) % p → b1 = b2 := by
    intro b1 b2 h
    by_cases hle : b1.val ≤ b2.val
    · have hdvd : p ∣ a * (b2.val - b1.val) := by
        have hsub : a * b2.val - a * b1.val = a * (b2.val - b1.val) := (Nat.mul_sub_left_distrib a b2.val b1.val).symm
        have hmod : (a * b2.val - a * b1.val) % p = 0 := by
          have hmul_le : a * b1.val ≤ a * b2.val := Nat.mul_le_mul_left a hle
          have h1 : a * b2.val = (a * b2.val - a * b1.val) + a * b1.val := by omega
          have h2 : ((a * b2.val - a * b1.val) % p + a * b1.val) % p = (0 + a * b1.val) % p := by
            rw [Nat.mod_add_mod, ← h1, Nat.zero_add]; exact h.symm
          exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) hp_pos h2
        rw [hsub] at hmod; exact Nat.dvd_of_mod_eq_zero hmod
      rcases prime_dvd_mul hp hdvd with hpa | hpb
      · exfalso; have := Nat.le_of_dvd (by omega) hpa; omega
      · by_cases heq : b2.val = b1.val
        · exact Fin.ext heq.symm
        · exfalso; have := Nat.le_of_dvd (by omega) hpb; omega
    · have hle' : b2.val ≤ b1.val := by omega
      have hdvd : p ∣ a * (b1.val - b2.val) := by
        have hsub : a * b1.val - a * b2.val = a * (b1.val - b2.val) := (Nat.mul_sub_left_distrib a b1.val b2.val).symm
        have hmod : (a * b1.val - a * b2.val) % p = 0 := by
          have hmul_le : a * b2.val ≤ a * b1.val := Nat.mul_le_mul_left a hle'
          have h1 : a * b1.val = (a * b1.val - a * b2.val) + a * b2.val := by omega
          have h2 : ((a * b1.val - a * b2.val) % p + a * b2.val) % p = (0 + a * b2.val) % p := by
            rw [Nat.mod_add_mod, ← h1, Nat.zero_add]; exact h
          exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) hp_pos h2
        rw [hsub] at hmod; exact Nat.dvd_of_mod_eq_zero hmod
      rcases prime_dvd_mul hp hdvd with hpa | hpb
      · exfalso; have := Nat.le_of_dvd (by omega) hpa; omega
      · exfalso; have := Nat.le_of_dvd (by omega) hpb; omega
  -- An injective map `Fin p → Fin p` is surjective, so `1 % p = 1` is in its image!
  let f : Fin p → Fin p := fun b => ⟨(a * b.val) % p, Nat.mod_lt _ hp_pos⟩
  have hf_inj : ∀ b1 b2 : Fin p, f b1 = f b2 → b1 = b2 := fun b1 b2 h => hinj b1 b2 (congrArg Fin.val h)
  have hnd : ((List.finRange p).map f).Nodup := by
    have haux : ∀ l : List (Fin p), l.Nodup → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x t ih =>
        intro h; have ⟨hx, ht⟩ := List.nodup_cons.mp h
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        exact hx (hf_inj y x hyx ▸ hy)
    exact haux _ (List.nodup_finRange p)
  have hsub : ∀ x : Fin p, x ∈ (List.finRange p).map f := by
    -- A nodup sublist of Fin p of length p contains every element of Fin p!
    intro target
    by_cases hm : target ∈ (List.finRange p).map f
    · exact hm
    · exfalso
      have hlen_gt : p < (target :: (List.finRange p).map f).length := by
        simp only [List.length_cons, List.length_map, List.length_finRange]; omega
      have hnd' : (target :: (List.finRange p).map f).Nodup := List.nodup_cons.mpr ⟨hm, hnd⟩
      -- Any Nodup list of elements of Fin p has length ≤ p (by counting membership in List.finRange p)!
      have hcard_le : ∀ (l1 l2 : List (Fin p)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons x t ih =>
          intro l2 hnd1 hsub1
          have ⟨hx_not, ht_nd⟩ := List.nodup_cons.mp hnd1
          have hx_in : x ∈ l2 := hsub1 x (List.mem_cons_self ..)
          -- Remove first occurrence of x from l2
          have hrem : ∀ (l : List (Fin p)), x ∈ l → ∃ l' : List (Fin p), l'.length + 1 = l.length ∧
              ∀ y, y ∈ l → y ≠ x → y ∈ l' := by
            intro l; induction l with
            | nil => intro h; cases h
            | cons a s ihs =>
              intro h; cases h with
              | head => exact ⟨s, rfl, fun y hy hne => by
                  cases hy with | head => exact absurd rfl hne | tail _ hy' => exact hy'⟩
              | tail _ hs =>
                obtain ⟨s', hsl, hsp⟩ := ihs hs
                refine ⟨a :: s', by simp [hsl], fun y hy hne => ?_⟩
                cases hy with
                | head => exact List.mem_cons_self ..
                | tail _ hy' => exact List.mem_cons_of_mem a (hsp y hy' hne)
          obtain ⟨l2', hl2', hmem'⟩ := hrem l2 hx_in
          have ht_le := ih l2' ht_nd (fun y hy => hmem' y (hsub1 y (List.mem_cons_of_mem x hy))
            (fun heq => hx_not (heq ▸ hy)))
          simp only [List.length_cons]; omega
      have hle := hcard_le (target :: (List.finRange p).map f) (List.finRange p) hnd' (fun x _ => List.mem_finRange x)
      rw [List.length_finRange] at hle; omega
  have h1_lt : 1 < p := hp.1
  obtain ⟨b, _, hb⟩ := List.mem_map.mp (hsub ⟨1, h1_lt⟩)
  exact ⟨b.val, b.isLt, congrArg Fin.val hb⟩

/-- Explicit encoding `(x, y, z) ∈ (Fin p)^3 ↔ Fin (p^3)` with `p ≥ 1`. -/
def fp3Encode (p : Nat) (x y z : Fin p) : Fin (p ^ 3) :=
  ⟨(x.val * p + y.val) * p + z.val, by
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have h1 : x.val * p + y.val < p * p := by
      have : x.val + 1 ≤ p := hx
      have : (x.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p this
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h2 : (x.val * p + y.val + 1) * p ≤ p * p * p := Nat.mul_le_mul_right p h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    have hp3 : p ^ 3 = p * p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega⟩

def fp3X (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) : Fin p :=
  ⟨v.val / (p * p), by
    have _ := hp
    have hp3 : p ^ 3 = (p * p) * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hv : v.val < (p * p) * p := Nat.lt_of_lt_of_eq v.isLt hp3
    exact Nat.div_lt_of_lt_mul hv⟩

def fp3Y (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) : Fin p :=
  ⟨(v.val / p) % p, Nat.mod_lt _ hp⟩

def fp3Z (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) : Fin p :=
  ⟨v.val % p, Nat.mod_lt _ hp⟩

theorem fp3_decode_encode (p : Nat) (hp : 0 < p) (x y z : Fin p) :
    fp3X p hp (fp3Encode p x y z) = x ∧
    fp3Y p hp (fp3Encode p x y z) = y ∧
    fp3Z p hp (fp3Encode p x y z) = z := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  have hval : (fp3Encode p x y z).val = x.val * (p * p) + (y.val * p + z.val) := by
    dsimp only [fp3Encode]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hrem_lt : y.val * p + z.val < p * p := by
    have : (y.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p hy
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext; dsimp only [fp3X]
    rw [hval, Nat.mul_comm x.val (p * p), Nat.mul_add_div hp2, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · apply Fin.ext; dsimp only [fp3Y]; dsimp only [fp3Encode]
    rw [Nat.mul_comm (x.val * p + y.val) p, Nat.mul_add_div hp, Nat.div_eq_of_lt hz, Nat.add_zero,
        Nat.mul_comm x.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  · apply Fin.ext; dsimp only [fp3Z]; dsimp only [fp3Encode]
    rw [Nat.mul_comm (x.val * p + y.val) p, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]

theorem fp3_encode_decode (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) :
    fp3Encode p (fp3X p hp v) (fp3Y p hp v) (fp3Z p hp v) = v := by
  have _ := hp
  apply Fin.ext; dsimp only [fp3Encode, fp3X, fp3Y, fp3Z]
  have h1 : (v.val / (p * p)) * p + (v.val / p) % p = v.val / p := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.div_add_mod]
  rw [h1, Nat.mul_comm, Nat.div_add_mod]

/-- Exact finite abelian group `𝔽_p^3` (`N = p^3`) for any `p ≥ 1`. -/
def fp3Group (p : Nat) (hp : 0 < p) : FinAbGroup (p ^ 3) where
  add a b := fp3Encode p
    ⟨((fp3X p hp a).val + (fp3X p hp b).val) % p, Nat.mod_lt _ hp⟩
    ⟨((fp3Y p hp a).val + (fp3Y p hp b).val) % p, Nat.mod_lt _ hp⟩
    ⟨((fp3Z p hp a).val + (fp3Z p hp b).val) % p, Nat.mod_lt _ hp⟩
  zero := fp3Encode p ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩
  neg a := fp3Encode p
    ⟨(p - (fp3X p hp a).val) % p, Nat.mod_lt _ hp⟩
    ⟨(p - (fp3Y p hp a).val) % p, Nat.mod_lt _ hp⟩
    ⟨(p - (fp3Z p hp a).val) % p, Nat.mod_lt _ hp⟩
  add_assoc a b c := by
    have ⟨hx1, hy1, hz1⟩ := fp3_decode_encode p hp
      ⟨((fp3X p hp a).val + (fp3X p hp b).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Y p hp a).val + (fp3Y p hp b).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Z p hp a).val + (fp3Z p hp b).val) % p, Nat.mod_lt _ hp⟩
    have ⟨hx2, hy2, hz2⟩ := fp3_decode_encode p hp
      ⟨((fp3X p hp b).val + (fp3X p hp c).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Y p hp b).val + (fp3Y p hp c).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Z p hp b).val + (fp3Z p hp c).val) % p, Nat.mod_lt _ hp⟩
    rw [hx1, hy1, hz1, hx2, hy2, hz2]
    congr 1 <;> apply Fin.ext <;> dsimp only <;>
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    congr 1 <;> apply Fin.ext <;> dsimp only <;> rw [Nat.add_comm]
  zero_add a := by
    have ⟨hx, hy, hz⟩ := fp3_decode_encode p hp ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩
    rw [hx, hy, hz]
    have h1 : (⟨(0 + (fp3X p hp a).val) % p, Nat.mod_lt _ hp⟩ : Fin p) = fp3X p hp a :=
      Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (fp3X p hp a).isLt])
    have h2 : (⟨(0 + (fp3Y p hp a).val) % p, Nat.mod_lt _ hp⟩ : Fin p) = fp3Y p hp a :=
      Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (fp3Y p hp a).isLt])
    have h3 : (⟨(0 + (fp3Z p hp a).val) % p, Nat.mod_lt _ hp⟩ : Fin p) = fp3Z p hp a :=
      Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (fp3Z p hp a).isLt])
    rw [h1, h2, h3]; exact fp3_encode_decode p hp a
  add_neg a := by
    have ⟨hx, hy, hz⟩ := fp3_decode_encode p hp
      ⟨(p - (fp3X p hp a).val) % p, Nat.mod_lt _ hp⟩
      ⟨(p - (fp3Y p hp a).val) % p, Nat.mod_lt _ hp⟩
      ⟨(p - (fp3Z p hp a).val) % p, Nat.mod_lt _ hp⟩
    rw [hx, hy, hz]
    have hcancel : ∀ u : Fin p, (u.val + (p - u.val) % p) % p = 0 := by
      intro u; rw [Nat.add_mod_mod]
      have hu := u.isLt; have : u.val + (p - u.val) = p := by omega
      rw [this, Nat.mod_self]
    congr 1 <;> apply Fin.ext <;> exact hcancel _

private theorem fp3_sumFin_split (p : Nat) (hp : 0 < p) (F : Fin (p ^ 3) → Nat) :
    sumFin (p ^ 3) F =
    sumFin p (fun x => sumFin p (fun y => sumFin p (fun z => F (fp3Encode p x y z)))) := by
  let allTriples : List (Fin (p ^ 3)) :=
    (List.finRange p).flatMap (fun x =>
      (List.finRange p).flatMap (fun y =>
        (List.finRange p).map (fun z => fp3Encode p x y z)))
  have hsum_tr : sumNat allTriples F =
      sumFin p (fun x => sumFin p (fun y => sumFin p (fun z => F (fp3Encode p x y z)))) := by
    dsimp only [allTriples]; unfold sumFin
    rw [sumNat_flatMap]; refine sumNat_congr _ (fun x _ => ?_)
    rw [sumNat_flatMap]; refine sumNat_congr _ (fun y _ => ?_)
    exact sumNat_map _ _ _
  rw [← hsum_tr]
  have hinj : ∀ x1 y1 z1 x2 y2 z2 : Fin p,
      fp3Encode p x1 y1 z1 = fp3Encode p x2 y2 z2 → x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
    intro x1 y1 z1 x2 y2 z2 h
    have d1 := fp3_decode_encode p hp x1 y1 z1
    have d2 := fp3_decode_encode p hp x2 y2 z2
    exact ⟨by rw [← d1.1, h, d2.1], by rw [← d1.2.1, h, d2.2.1], by rw [← d1.2.2, h, d2.2.2]⟩
  have hmem : ∀ v : Fin (p ^ 3), v ∈ allTriples := by
    intro v; dsimp only [allTriples]
    refine List.mem_flatMap.mpr ⟨fp3X p hp v, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨fp3Y p hp v, List.mem_finRange _,
        List.mem_map.mpr ⟨fp3Z p hp v, List.mem_finRange _, fp3_encode_decode p hp v⟩⟩⟩
  have hnd : allTriples.Nodup := by
    have hflat_nd : ∀ {α β : Type} (l : List α) (g : α → List β),
        l.Nodup → (∀ a ∈ l, (g a).Nodup) →
        (∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ g a1 → b ∉ g a2) →
        (l.flatMap g).Nodup := by
      intro _ _ l g hndL hndG hdisj; induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        have ⟨ha, ht⟩ := List.nodup_cons.mp hndL
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨hndG a (List.mem_cons_self ..),
          ih ht (fun x hx => hndG x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy), ?_⟩
        intro b hb1 b' hb2 hbb
        rw [← hbb] at hb2
        obtain ⟨a2, ha2, hb2'⟩ := List.mem_flatMap.mp hb2
        exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) (fun h => ha (h ▸ ha2)) b hb1 hb2'
    dsimp only [allTriples]
    refine hflat_nd (List.finRange p) _ (List.nodup_finRange p) ?_ ?_
    · intro x _
      refine hflat_nd (List.finRange p) _ (List.nodup_finRange p) ?_ ?_
      · intro y _
        have hmap_nd : ∀ l : List (Fin p), l.Nodup → (l.map (fun z => fp3Encode p x y z)).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a t ih =>
            intro h; have ⟨ha, ht⟩ := List.nodup_cons.mp h
            refine List.nodup_cons.mpr ⟨?_, ih ht⟩
            intro hm; obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
            exact ha ((hinj x y b x y a hba).2.2 ▸ hb)
        exact hmap_nd _ (List.nodup_finRange p)
      · intro y1 _ y2 _ hne v hv1 hv2
        obtain ⟨z1, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨z2, _, heq⟩ := List.mem_map.mp hv2
        exact hne (hinj x y2 z2 x y1 z1 heq).2.1.symm
    · intro x1 _ x2 _ hne v hv1 hv2
      obtain ⟨y1, _, hy1⟩ := List.mem_flatMap.mp hv1
      obtain ⟨z1, _, rfl⟩ := List.mem_map.mp hy1
      obtain ⟨y2, _, hy2⟩ := List.mem_flatMap.mp hv2
      obtain ⟨z2, _, heq⟩ := List.mem_map.mp hy2
      exact hne (hinj x2 y2 z2 x1 y1 z1 heq).1.symm
  have hperm : (List.finRange (p ^ 3)).Perm allTriples :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd).mpr (fun v =>
      ⟨fun _ => hmem v, fun _ => List.mem_finRange v⟩)
  have hperm_sum : ∀ {l1 l2 : List (Fin (p ^ 3))}, l1.Perm l2 → sumNat l1 F = sumNat l2 F := by
    intro l1 l2 hp'; induction hp' with
    | nil => rfl
    | cons _ _ ih => simp only [sumNat, ih]
    | swap x y l => simp only [sumNat]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hperm_sum hperm

/-- Exact Heisenberg graph indicator `A_H = {(x, y, x y mod p)} ⊂ 𝔽_p^3`. -/
def heisGraphInd (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) : Nat :=
  if (fp3Z p hp v).val = ((fp3X p hp v).val * (fp3Y p hp v).val) % p then 1 else 0

/-- Exact centered Heisenberg function `f_H = p · 1_{A_H} - 1 : 𝔽_p^3 → ℤ` (zero mean!). -/
def heisCenteredFn (p : Nat) (hp : 0 < p) (v : Fin (p ^ 3)) : Int :=
  (p : Int) * (heisGraphInd p hp v : Int) - 1

/-- Additive energy `E(A) = |{(a1,a2,a3,a4) ∈ A^4 : a1 + a2 = a3 + a4}|` in any `FinAbGroup N`. -/
def addEnergyFinAb {N : Nat} (G : FinAbGroup N) (A : Fin N → Nat) : Nat :=
  sumFin N (fun a1 => sumFin N (fun a2 => sumFin N (fun a3 =>
    A a1 * A a2 * A a3 * A (G.sub (G.add a1 a2) a3))))

/-- Exact `k`-AP count `AP_k(A)` in an arbitrary `FinAbGroup N`. -/
def apCountFinAb {N : Nat} (G : FinAbGroup N) (k : Nat) (A : Fin N → Nat) : Nat :=
  sumFin N (fun x => sumFin N (fun d =>
    (List.finRange k).foldr (fun j acc => A (G.add x (finAbMul G j.val d)) * acc) 1))

private theorem heisGraphInd_encode (p : Nat) (hp : 0 < p) (x y z : Fin p) :
    heisGraphInd p hp (fp3Encode p x y z) = if z.val = (x.val * y.val) % p then 1 else 0 := by
  unfold heisGraphInd
  have ⟨hx, hy, hz⟩ := fp3_decode_encode p hp x y z
  rw [hx, hy, hz]

private theorem sumFin_singleton_mod (p : Nat) (hp : 0 < p) (t : Nat) :
    sumFin p (fun z => if z.val = t % p then 1 else 0) = 1 := by
  let tgt : Fin p := ⟨t % p, Nat.mod_lt t hp⟩
  have hpt : ∀ z ∈ List.finRange p, (if z.val = t % p then 1 else 0) = if z = tgt then 1 else 0 := by
    intro z _; by_cases h : z = tgt
    · have hv : z.val = t % p := congrArg Fin.val h
      simp only [hv, ↓reduceIte]; simp only [h, ↓reduceIte]
    · have hv : z.val ≠ t % p := fun heq => h (Fin.ext heq)
      simp only [hv, ↓reduceIte]; simp only [h, ↓reduceIte]
  unfold sumFin; rw [sumNat_congr _ hpt]
  have hsingle : ∀ (l : List (Fin p)) (a : Fin p), l.Nodup → a ∈ l →
      sumNat l (fun z => if z = a then 1 else 0) = 1 := by
    intro l a hnd ha; induction l with
    | nil => cases ha
    | cons b s ih =>
      have ⟨hb, hs⟩ := List.nodup_cons.mp hnd
      simp only [sumNat]
      cases ha with
      | head =>
        simp only [↓reduceIte]
        have hs0 : sumNat s (fun z => if z = a then 1 else 0) = 0 := by
          have : sumNat s (fun z => if z = a then 1 else 0) = sumNat s (fun _ => 0) :=
            sumNat_congr s (fun y hy => by
              have hne : y ≠ a := fun heq => hb (heq ▸ hy)
              simp only [hne, ↓reduceIte])
          rw [this, sumNat_const, Nat.mul_zero]
        omega
      | tail _ ha' =>
        have hne : b ≠ a := fun heq => hb (heq ▸ ha')
        simp only [hne, ↓reduceIte, Nat.zero_add]; exact ih hs ha'
  exact hsingle _ _ (List.nodup_finRange p) (List.mem_finRange tgt)

private theorem fp3_sumFinInt_split (p : Nat) (hp : 0 < p) (F : Fin (p ^ 3) → Int) :
    sumFinInt (p ^ 3) F =
    sumFinInt p (fun x => sumFinInt p (fun y => sumFinInt p (fun z => F (fp3Encode p x y z)))) := by
  let allTriples : List (Fin (p ^ 3)) :=
    (List.finRange p).flatMap (fun x =>
      (List.finRange p).flatMap (fun y =>
        (List.finRange p).map (fun z => fp3Encode p x y z)))
  have hsum_tr : sumInt allTriples F =
      sumFinInt p (fun x => sumFinInt p (fun y => sumFinInt p (fun z => F (fp3Encode p x y z)))) := by
    dsimp only [allTriples]; unfold sumFinInt
    rw [sumInt_flatMap]; refine sumInt_congr _ (fun x _ => ?_)
    rw [sumInt_flatMap]; refine sumInt_congr _ (fun y _ => ?_)
    exact sumInt_map _ _ _
  rw [← hsum_tr]
  have hinj : ∀ x1 y1 z1 x2 y2 z2 : Fin p,
      fp3Encode p x1 y1 z1 = fp3Encode p x2 y2 z2 → x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
    intro x1 y1 z1 x2 y2 z2 h
    have d1 := fp3_decode_encode p hp x1 y1 z1
    have d2 := fp3_decode_encode p hp x2 y2 z2
    exact ⟨by rw [← d1.1, h, d2.1], by rw [← d1.2.1, h, d2.2.1], by rw [← d1.2.2, h, d2.2.2]⟩
  have hmem : ∀ v : Fin (p ^ 3), v ∈ allTriples := by
    intro v; dsimp only [allTriples]
    refine List.mem_flatMap.mpr ⟨fp3X p hp v, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨fp3Y p hp v, List.mem_finRange _,
        List.mem_map.mpr ⟨fp3Z p hp v, List.mem_finRange _, fp3_encode_decode p hp v⟩⟩⟩
  have hnd : allTriples.Nodup := by
    have hflat_nd : ∀ {α β : Type} (l : List α) (g : α → List β),
        l.Nodup → (∀ a ∈ l, (g a).Nodup) →
        (∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ g a1 → b ∉ g a2) →
        (l.flatMap g).Nodup := by
      intro _ _ l g hndL hndG hdisj; induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        have ⟨ha, ht⟩ := List.nodup_cons.mp hndL
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨hndG a (List.mem_cons_self ..),
          ih ht (fun x hx => hndG x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy), ?_⟩
        intro b hb1 b' hb2 hbb
        rw [← hbb] at hb2
        obtain ⟨a2, ha2, hb2'⟩ := List.mem_flatMap.mp hb2
        exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) (fun h => ha (h ▸ ha2)) b hb1 hb2'
    dsimp only [allTriples]
    refine hflat_nd (List.finRange p) _ (List.nodup_finRange p) ?_ ?_
    · intro x _
      refine hflat_nd (List.finRange p) _ (List.nodup_finRange p) ?_ ?_
      · intro y _
        have hmap_nd : ∀ l : List (Fin p), l.Nodup → (l.map (fun z => fp3Encode p x y z)).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a t ih =>
            intro h; have ⟨ha, ht⟩ := List.nodup_cons.mp h
            refine List.nodup_cons.mpr ⟨?_, ih ht⟩
            intro hm; obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
            exact ha ((hinj x y b x y a hba).2.2 ▸ hb)
        exact hmap_nd _ (List.nodup_finRange p)
      · intro y1 _ y2 _ hne v hv1 hv2
        obtain ⟨z1, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨z2, _, heq⟩ := List.mem_map.mp hv2
        exact hne (hinj x y2 z2 x y1 z1 heq).2.1.symm
    · intro x1 _ x2 _ hne v hv1 hv2
      obtain ⟨y1, _, hy1⟩ := List.mem_flatMap.mp hv1
      obtain ⟨z1, _, rfl⟩ := List.mem_map.mp hy1
      obtain ⟨y2, _, hy2⟩ := List.mem_flatMap.mp hv2
      obtain ⟨z2, _, heq⟩ := List.mem_map.mp hy2
      exact hne (hinj x2 y2 z2 x1 y1 z1 heq).1.symm
  have hperm : (List.finRange (p ^ 3)).Perm allTriples :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd).mpr (fun v =>
      ⟨fun _ => hmem v, fun _ => List.mem_finRange v⟩)
  have hperm_sum : ∀ {l1 l2 : List (Fin (p ^ 3))}, l1.Perm l2 → sumInt l1 F = sumInt l2 F := by
    intro l1 l2 hp'; induction hp' with
    | nil => rfl
    | cons _ _ ih => simp only [sumInt, ih]
    | swap x y l => simp only [sumInt]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hperm_sum hperm

/-- Exact cardinality of `A_H ⊂ 𝔽_p^3`: `|A_H| = p^2` for EVERY `p ≥ 1`. -/
theorem heisGraph_card (p : Nat) (hp : 0 < p) :
    sumFin (p ^ 3) (heisGraphInd p hp) = p ^ 2 := by
  rw [fp3_sumFin_split p hp]
  have hz : ∀ x y : Fin p, sumFin p (fun z => heisGraphInd p hp (fp3Encode p x y z)) = 1 := fun x y => by
    have hpt : ∀ z ∈ List.finRange p,
        heisGraphInd p hp (fp3Encode p x y z) = if z.val = (x.val * y.val) % p then 1 else 0 :=
      fun z _ => heisGraphInd_encode p hp x y z
    unfold sumFin; rw [sumNat_congr _ hpt]; exact sumFin_singleton_mod p hp (x.val * y.val)
  have hz' : ∀ x y : Fin p, sumNat (List.finRange p) (fun z => heisGraphInd p hp (fp3Encode p x y z)) = 1 := hz
  unfold sumFin
  rw [sumNat_congr _ (fun x _ => by
    rw [sumNat_congr _ (fun y _ => hz' x y), sumNat_const, List.length_finRange, Nat.mul_one])]
  rw [sumNat_const, List.length_finRange, Nat.pow_two]

private theorem fp3_finAbMul_coords (p : Nat) (hp : 0 < p) (m : Nat) (a : Fin (p ^ 3)) :
    (fp3X p hp (finAbMul (fp3Group p hp) m a)).val = (m * (fp3X p hp a).val) % p ∧
    (fp3Y p hp (finAbMul (fp3Group p hp) m a)).val = (m * (fp3Y p hp a).val) % p ∧
    (fp3Z p hp (finAbMul (fp3Group p hp) m a)).val = (m * (fp3Z p hp a).val) % p := by
  induction m with
  | zero =>
    have ⟨hx, hy, hz⟩ := fp3_decode_encode p hp ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩
    change (fp3X p hp (fp3Encode p ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩)).val = (0 * _) % p ∧
           (fp3Y p hp (fp3Encode p ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩)).val = (0 * _) % p ∧
           (fp3Z p hp (fp3Encode p ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hp⟩)).val = (0 * _) % p
    rw [hx, hy, hz]; exact ⟨by simp, by simp, by simp⟩
  | succ m ih =>
    rcases ih with ⟨ihx, ihy, ihz⟩
    have hstep_eq : finAbMul (fp3Group p hp) (m + 1) a =
        fp3Encode p
          ⟨((fp3X p hp a).val + (fp3X p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩
          ⟨((fp3Y p hp a).val + (fp3Y p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩
          ⟨((fp3Z p hp a).val + (fp3Z p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩ := rfl
    have ⟨hx, hy, hz⟩ := fp3_decode_encode p hp
      ⟨((fp3X p hp a).val + (fp3X p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Y p hp a).val + (fp3Y p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩
      ⟨((fp3Z p hp a).val + (fp3Z p hp (finAbMul (fp3Group p hp) m a)).val) % p, Nat.mod_lt _ hp⟩
    rw [hstep_eq, hx, hy, hz]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [ihx, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
    · dsimp only; rw [ihy, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
    · dsimp only; rw [ihz, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

theorem fp3_hasInvMul_of_prime (p : Nat) (hp : IsPrime p) (m : Nat) (hm1 : 1 ≤ m) (hm2 : m < p) :
    HasInvMul (fp3Group p (by have := hp.1; omega)) m := by
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨b, hb_lt, hmb⟩ := prime_exists_mod_inv p hp m hm1 hm2
  refine ⟨fun y => finAbMul (fp3Group p hp0) b y, ?_, ?_⟩
  · intro x
    have c1 := fp3_finAbMul_coords p hp0 m x
    have c2 := fp3_finAbMul_coords p hp0 b (finAbMul (fp3Group p hp0) m x)
    have hstep : ∀ u : Fin p, (b * (m * u.val % p)) % p = u.val := by
      intro u
      have h1 : (b * (m * u.val % p)) % p = (b * (m * u.val)) % p := by
        rw [Nat.mul_mod b, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm b m, Nat.mul_mod (m * b), hmb, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
    calc finAbMul (fp3Group p hp0) b (finAbMul (fp3Group p hp0) m x)
        = fp3Encode p
            (fp3X p hp0 (finAbMul (fp3Group p hp0) b (finAbMul (fp3Group p hp0) m x)))
            (fp3Y p hp0 (finAbMul (fp3Group p hp0) b (finAbMul (fp3Group p hp0) m x)))
            (fp3Z p hp0 (finAbMul (fp3Group p hp0) b (finAbMul (fp3Group p hp0) m x))) := (fp3_encode_decode p hp0 _).symm
      _ = fp3Encode p (fp3X p hp0 x) (fp3Y p hp0 x) (fp3Z p hp0 x) := by
          congr 1 <;> apply Fin.ext
          · rw [c2.1, c1.1]; exact hstep _
          · rw [c2.2.1, c1.2.1]; exact hstep _
          · rw [c2.2.2, c1.2.2]; exact hstep _
      _ = x := fp3_encode_decode p hp0 x
  · intro y
    have c1 := fp3_finAbMul_coords p hp0 b y
    have c2 := fp3_finAbMul_coords p hp0 m (finAbMul (fp3Group p hp0) b y)
    have hstep : ∀ u : Fin p, (m * (b * u.val % p)) % p = u.val := by
      intro u
      have h1 : (m * (b * u.val % p)) % p = (m * (b * u.val)) % p := by
        rw [Nat.mul_mod m, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, ← Nat.mul_assoc, Nat.mul_mod (m * b), hmb, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt u.isLt]
    calc finAbMul (fp3Group p hp0) m (finAbMul (fp3Group p hp0) b y)
        = fp3Encode p
            (fp3X p hp0 (finAbMul (fp3Group p hp0) m (finAbMul (fp3Group p hp0) b y)))
            (fp3Y p hp0 (finAbMul (fp3Group p hp0) m (finAbMul (fp3Group p hp0) b y)))
            (fp3Z p hp0 (finAbMul (fp3Group p hp0) m (finAbMul (fp3Group p hp0) b y))) := (fp3_encode_decode p hp0 _).symm
      _ = fp3Encode p (fp3X p hp0 y) (fp3Y p hp0 y) (fp3Z p hp0 y) := by
          congr 1 <;> apply Fin.ext
          · rw [c2.1, c1.1]; exact hstep _
          · rw [c2.2.1, c1.2.1]; exact hstep _
          · rw [c2.2.2, c1.2.2]; exact hstep _
      _ = y := fp3_encode_decode p hp0 y

private theorem mod_eq_zero_prime_prod (p : Nat) (hp : IsPrime p) (a b : Fin p) :
    (a.val * b.val) % p = 0 ↔ a.val = 0 ∨ b.val = 0 := by
  constructor
  · intro h
    have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero h
    rcases prime_dvd_mul hp hdvd with ha | hb
    · left; by_cases h0 : a.val = 0
      · exact h0
      · exfalso; have := Nat.le_of_dvd (by omega) ha; have := a.isLt; omega
    · right; by_cases h0 : b.val = 0
      · exact h0
      · exfalso; have := Nat.le_of_dvd (by omega) hb; have := b.isLt; omega
  · rintro (ha | hb)
    · rw [ha, Nat.zero_mul]; exact Nat.zero_mod p
    · rw [hb, Nat.mul_zero]; exact Nat.zero_mod p

/-- Exact count of pairs `(u, v) ∈ 𝔽_p^2` with `u * v ≡ 0 (mod p)`: `2p - 1` for every prime `p`. -/
private theorem count_prod_zero_fp (p : Nat) (hp : IsPrime p) :
    sumFin p (fun u => sumFin p (fun v => if (u.val * v.val) % p = 0 then 1 else 0)) = 2 * p - 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hper_u : ∀ u : Fin p,
      sumFin p (fun v => if (u.val * v.val) % p = 0 then 1 else 0) = if u.val = 0 then p else 1 := by
    intro u
    by_cases hu : u.val = 0
    · simp only [hu, ↓reduceIte]
      unfold sumFin
      have h1 : sumNat (List.finRange p) (fun v => if (0 * v.val) % p = 0 then 1 else 0) =
          sumNat (List.finRange p) (fun _ => 1) :=
        sumNat_congr _ (fun v _ => by simp)
      rw [h1, sumNat_const, List.length_finRange, Nat.mul_one]
    · simp only [hu, ↓reduceIte]
      have hpt : ∀ v ∈ List.finRange p,
          (if (u.val * v.val) % p = 0 then 1 else 0) = if v.val = 0 % p then 1 else 0 := by
        intro v _
        rw [Nat.zero_mod]
        by_cases hv : v.val = 0
        · have hm := (mod_eq_zero_prime_prod p hp u v).mpr (Or.inr hv)
          simp only [hm, ↓reduceIte]; simp only [hv, ↓reduceIte]
        · have hm : (u.val * v.val) % p ≠ 0 := fun h => by
            rcases (mod_eq_zero_prime_prod p hp u v).mp h with h1 | h2
            · exact hu h1
            · exact hv h2
          simp only [hm, ↓reduceIte]; simp only [hv, ↓reduceIte]
      unfold sumFin; rw [sumNat_congr _ hpt]; exact sumFin_singleton_mod p hp0 0
  have hper_u' : ∀ u : Fin p,
      sumNat (List.finRange p) (fun v => if (u.val * v.val) % p = 0 then 1 else 0) = if u.val = 0 then p else 1 := hper_u
  unfold sumFin
  rw [sumNat_congr _ (fun u _ => hper_u' u)]
  have hsplit : sumNat (List.finRange p) (fun u => if u.val = 0 then p else 1) =
      sumNat (List.finRange p) (fun u => 1 + if u.val = 0 then p - 1 else 0) :=
    sumNat_congr _ (fun u _ => by by_cases h : u.val = 0 <;> simp only [h, ↓reduceIte] <;> omega)
  rw [hsplit, sumNat_add, sumNat_const, List.length_finRange, Nat.mul_one]
  have hmul : sumNat (List.finRange p) (fun u => if u.val = 0 then p - 1 else 0) =
      (p - 1) * sumFin p (fun u => if u.val = 0 % p then 1 else 0) := by
    unfold sumFin; rw [← sumNat_mul_left]
    refine sumNat_congr _ (fun u _ => ?_)
    rw [Nat.zero_mod]; by_cases h : u.val = 0 <;> simp only [h, ↓reduceIte, Nat.mul_one, Nat.mul_zero]
  rw [hmul, sumFin_singleton_mod p hp0 0, Nat.mul_one]; omega

/-- Exact count of solutions `(s, t, u, v) ∈ 𝔽_p^4` to `s * v + u * t ≡ 0 (mod p)`: `p^3 + p^2 - p`! -/
private theorem count_det_zero_fp (p : Nat) (hp : IsPrime p) :
    sumFin p (fun s => sumFin p (fun t => sumFin p (fun u => sumFin p (fun v =>
      if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0)))) = p ^ 3 + p ^ 2 - p := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hper_s : ∀ s : Fin p,
      sumFin p (fun t => sumFin p (fun u => sumFin p (fun v =>
        if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0))) =
      if s.val = 0 then p * (2 * p - 1) else p * p := by
    intro s
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceIte]
      have hinner : ∀ t u : Fin p,
          sumFin p (fun v => if (0 * v.val + u.val * t.val) % p = 0 then 1 else 0) =
          p * (if (u.val * t.val) % p = 0 then 1 else 0) := by
        intro t u; unfold sumFin
        have h1 : sumNat (List.finRange p) (fun v => if (0 * v.val + u.val * t.val) % p = 0 then 1 else 0) =
            sumNat (List.finRange p) (fun _ => if (u.val * t.val) % p = 0 then 1 else 0) :=
          sumNat_congr _ (fun v _ => by rw [Nat.zero_mul, Nat.zero_add])
        rw [h1, sumNat_const, List.length_finRange]
      have hinner' : ∀ t u : Fin p,
          sumNat (List.finRange p) (fun v => if (0 * v.val + u.val * t.val) % p = 0 then 1 else 0) =
          p * (if (u.val * t.val) % p = 0 then 1 else 0) := hinner
      unfold sumFin
      rw [sumNat_congr _ (fun t _ => sumNat_congr _ (fun u _ => hinner' t u))]
      rw [sumNat_congr _ (fun t _ => sumNat_mul_left _ _ _), sumNat_mul_left]
      congr 1; rw [sumNat_swap]; exact count_prod_zero_fp p hp
    · simp only [hs, ↓reduceIte]
      obtain ⟨sinv, hsinv_lt, hsinv⟩ := prime_exists_mod_inv p hp s.val (by omega) s.isLt
      have hinner : ∀ t u : Fin p,
          sumFin p (fun v => if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0) = 1 := by
        intro t u
        let target : Nat := (sinv * (p - (u.val * t.val) % p)) % p
        have hiff : ∀ v : Fin p, (s.val * v.val + u.val * t.val) % p = 0 ↔ v.val = target % p := by
          intro v; constructor
          · intro h0
            have h1 : (sinv * (s.val * v.val + u.val * t.val)) % p = 0 := by
              rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
            have h2 : (sinv * (s.val * v.val) + sinv * (u.val * t.val)) % p = 0 := by
              rw [← Nat.mul_add]; exact h1
            have h3 : (v.val + sinv * ((u.val * t.val) % p)) % p = 0 := by
              have hms : (sinv * (s.val * v.val)) % p = v.val := by
                rw [← Nat.mul_assoc, Nat.mul_comm sinv s.val, Nat.mul_mod, hsinv, Nat.one_mul,
                    Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
              have hmu : (sinv * (u.val * t.val)) % p = (sinv * ((u.val * t.val) % p)) % p := by
                rw [Nat.mul_mod sinv (u.val * t.val), Nat.mul_mod sinv ((u.val * t.val) % p), Nat.mod_mod]
              rw [Nat.add_mod, hms, hmu] at h2
              rw [Nat.add_mod, Nat.mod_eq_of_lt v.isLt]; exact h2
            have hsum_t : (target + sinv * ((u.val * t.val) % p)) % p = 0 := by
              dsimp only [target]
              rw [Nat.mod_add_mod, ← Nat.mul_add]
              have hlt : (u.val * t.val) % p < p := Nat.mod_lt _ hp0
              have : p - (u.val * t.val) % p + (u.val * t.val) % p = p := by omega
              rw [this, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
            have ht_lt : target < p := Nat.mod_lt _ hp0
            rw [Nat.mod_eq_of_lt ht_lt]
            exact mod_add_cancel_right hp0 v.isLt ht_lt (h3.trans hsum_t.symm)
          · intro hv
            have ht_lt : target < p := Nat.mod_lt _ hp0
            rw [Nat.mod_eq_of_lt ht_lt] at hv; rw [hv]
            dsimp only [target]
            rw [Nat.add_mod, Nat.mul_mod s.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_mod (s.val * sinv), hsinv, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
            have hlt : (u.val * t.val) % p < p := Nat.mod_lt _ hp0
            have hmod : (p - (u.val * t.val) % p + (u.val * t.val) % p) % p = 0 := by
              have : p - (u.val * t.val) % p + (u.val * t.val) % p = p := by omega
              rw [this, Nat.mod_self]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hmod
            exact hmod
        have hpt : ∀ v ∈ List.finRange p,
            (if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0) = if v.val = target % p then 1 else 0 := by
          intro v _
          by_cases h : v.val = target % p
          · have hL := (hiff v).mpr h; simp only [hL, ↓reduceIte]; simp only [h, ↓reduceIte]
          · have hL := mt (hiff v).mp h; simp only [hL, ↓reduceIte]; simp only [h, ↓reduceIte]
        unfold sumFin; rw [sumNat_congr _ hpt]; exact sumFin_singleton_mod p hp0 target
      have hinner' : ∀ t u : Fin p,
          sumNat (List.finRange p) (fun v => if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0) = 1 := hinner
      unfold sumFin
      rw [sumNat_congr _ (fun t _ => by
        rw [sumNat_congr _ (fun u _ => hinner' t u), sumNat_const, List.length_finRange, Nat.mul_one])]
      rw [sumNat_const, List.length_finRange]
  have hper_s' : ∀ s : Fin p,
      sumNat (List.finRange p) (fun t => sumNat (List.finRange p) (fun u => sumNat (List.finRange p) (fun v =>
        if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0))) =
      if s.val = 0 then p * (2 * p - 1) else p * p := hper_s
  unfold sumFin
  rw [sumNat_congr _ (fun s _ => hper_s' s)]
  have hsplit : sumNat (List.finRange p) (fun s => if s.val = 0 then p * (2 * p - 1) else p * p) =
      sumNat (List.finRange p) (fun s => p * p + if s.val = 0 then p * p - p else 0) :=
    sumNat_congr _ (fun s _ => by
      by_cases h : s.val = 0
      · simp only [h, ↓reduceIte]
        have : p * (2 * p - 1) = p * p + (p * p - p) := by
          have hp2 : p ≤ p * p := by
            calc p = p * 1 := (Nat.mul_one p).symm
              _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
          omega
        exact this
      · simp only [h, ↓reduceIte, Nat.add_zero])
  rw [hsplit, sumNat_add, sumNat_const, List.length_finRange]
  have hmul : sumNat (List.finRange p) (fun s => if s.val = 0 then p * p - p else 0) =
      (p * p - p) * sumFin p (fun s => if s.val = 0 % p then 1 else 0) := by
    unfold sumFin; rw [← sumNat_mul_left]
    refine sumNat_congr _ (fun s _ => ?_)
    rw [Nat.zero_mod]; by_cases h : s.val = 0 <;> simp only [h, ↓reduceIte, Nat.mul_one, Nat.mul_zero]
  rw [hmul, sumFin_singleton_mod p hp0 0, Nat.mul_one]
  have hp3 : p ^ 3 = p * (p * p) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hp2 : p ^ 2 = p * p := Nat.pow_two p
  have hle : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
  rw [hp3, hp2]; omega

/-- Exact additive energy of `A_H = {(x, y, xy)} ⊂ 𝔽_p^3`: `E(A_H) = p^5 + p^4 - p^3` for EVERY prime `p`! -/
theorem heisGraph_energy (p : Nat) (hp : IsPrime p) :
    addEnergyFinAb (fp3Group p (by have := hp.1; omega)) (heisGraphInd p (by have := hp.1; omega)) =
    p ^ 5 + p ^ 4 - p ^ 3 := by
  have hp0 : 0 < p := by have := hp.1; omega
  let G := fp3Group p hp0
  change addEnergyFinAb G (heisGraphInd p hp0) = p ^ 5 + p ^ 4 - p ^ 3
  unfold addEnergyFinAb
  -- Split a1, a2, a3 into coordinates!
  rw [fp3_sumFin_split p hp0]
  have h1 : ∀ x1 y1 : Fin p,
      sumFin p (fun z1 =>
        sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
          heisGraphInd p hp0 (fp3Encode p x1 y1 z1) * heisGraphInd p hp0 a2 *
          heisGraphInd p hp0 a3 * heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1) a2) a3)))) =
      sumFin p (fun x2 => sumFin p (fun y2 => sumFin p (fun x3 => sumFin p (fun y3 =>
        if (x1.val * y1.val + x2.val * y2.val + (p - (x3.val * y3.val) % p)) % p =
           (((x1.val + x2.val + (p - x3.val)) % p) * ((y1.val + y2.val + (p - y3.val)) % p)) % p
        then 1 else 0)))) := by
    intro x1 y1
    -- For fixed x1, y1, only z1 = (x1*y1)%p contributes!
    let z1_0 : Fin p := ⟨(x1.val * y1.val) % p, Nat.mod_lt _ hp0⟩
    have hsingle_z : ∀ (F : Fin p → Nat) (a : Fin p),
        sumFin p (fun z => (if z.val = a.val then 1 else 0) * F z) = F a := by
      intro F a
      have haux : ∀ (l : List (Fin p)), l.Nodup → a ∈ l →
          sumNat l (fun z => (if z.val = a.val then 1 else 0) * F z) = F a := by
        intro l hnd ha; induction l with
        | nil => cases ha
        | cons b s ih =>
          have ⟨hb, hs⟩ := List.nodup_cons.mp hnd
          simp only [sumNat]
          cases ha with
          | head =>
            simp only [↓reduceIte, Nat.one_mul]
            have hs0 : sumNat s (fun z => (if z.val = a.val then 1 else 0) * F z) = 0 := by
              have : sumNat s (fun z => (if z.val = a.val then 1 else 0) * F z) = sumNat s (fun _ => 0) :=
                sumNat_congr s (fun y hy => by
                  have hne : y.val ≠ a.val := fun heq => hb (Fin.ext heq ▸ hy)
                  simp only [hne, ↓reduceIte, Nat.zero_mul])
              rw [this, sumNat_const, Nat.mul_zero]
            omega
          | tail _ ha' =>
            have hne : b.val ≠ a.val := fun heq => hb (Fin.ext heq ▸ ha')
            simp only [hne, ↓reduceIte, Nat.zero_mul, Nat.zero_add]; exact ih hs ha'
      exact haux _ (List.nodup_finRange p) (List.mem_finRange a)
    have hstep1 : sumFin p (fun z1 =>
          sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
            heisGraphInd p hp0 (fp3Encode p x1 y1 z1) * heisGraphInd p hp0 a2 *
            heisGraphInd p hp0 a3 * heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1) a2) a3)))) =
        sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
          heisGraphInd p hp0 a2 * heisGraphInd p hp0 a3 *
          heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) a2) a3))) := by
      have hpull : ∀ z1 : Fin p,
          sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
            heisGraphInd p hp0 (fp3Encode p x1 y1 z1) * heisGraphInd p hp0 a2 *
            heisGraphInd p hp0 a3 * heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1) a2) a3))) =
          (if z1.val = z1_0.val then 1 else 0) *
            sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
              heisGraphInd p hp0 a2 * heisGraphInd p hp0 a3 *
              heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1) a2) a3))) := by
        intro z1; unfold sumFin
        rw [← sumNat_mul_left]
        refine sumNat_congr _ (fun a2 _ => ?_)
        rw [← sumNat_mul_left]
        refine sumNat_congr _ (fun a3 _ => ?_)
        rw [heisGraphInd_encode]; dsimp only [z1_0]; grind
      change sumNat (List.finRange p) _ = _
      rw [sumNat_congr _ (fun z1 _ => hpull z1)]
      exact hsingle_z _ z1_0
    rw [hstep1, fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun x2 _ => sumNat_congr _ (fun y2 _ => ?_))
    let z2_0 : Fin p := ⟨(x2.val * y2.val) % p, Nat.mod_lt _ hp0⟩
    have hstep2 : sumFin p (fun z2 =>
          sumFin (p ^ 3) (fun a3 =>
            heisGraphInd p hp0 (fp3Encode p x2 y2 z2) * heisGraphInd p hp0 a3 *
            heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2)) a3))) =
        sumFin (p ^ 3) (fun a3 =>
          heisGraphInd p hp0 a3 *
          heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) a3)) := by
      have hpull : ∀ z2 : Fin p,
          sumFin (p ^ 3) (fun a3 =>
            heisGraphInd p hp0 (fp3Encode p x2 y2 z2) * heisGraphInd p hp0 a3 *
            heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2)) a3)) =
          (if z2.val = z2_0.val then 1 else 0) *
            sumFin (p ^ 3) (fun a3 =>
              heisGraphInd p hp0 a3 *
              heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2)) a3)) := by
        intro z2; unfold sumFin; rw [← sumNat_mul_left]
        refine sumNat_congr _ (fun a3 _ => ?_)
        rw [heisGraphInd_encode]; dsimp only [z2_0]; rw [Nat.mul_assoc]
      change sumNat (List.finRange p) _ = _
      rw [sumNat_congr _ (fun z2 _ => hpull z2)]
      exact hsingle_z _ z2_0
    rw [hstep2, fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun x3 _ => sumNat_congr _ (fun y3 _ => ?_))
    let z3_0 : Fin p := ⟨(x3.val * y3.val) % p, Nat.mod_lt _ hp0⟩
    have hstep3 : sumFin p (fun z3 =>
          heisGraphInd p hp0 (fp3Encode p x3 y3 z3) *
          heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) (fp3Encode p x3 y3 z3))) =
        heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) (fp3Encode p x3 y3 z3_0)) := by
      have hpt : ∀ z3 ∈ List.finRange p,
          heisGraphInd p hp0 (fp3Encode p x3 y3 z3) *
            heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) (fp3Encode p x3 y3 z3)) =
          (if z3.val = z3_0.val then 1 else 0) *
            heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) (fp3Encode p x3 y3 z3)) :=
        fun z3 _ => by rw [heisGraphInd_encode]
      unfold sumFin; rw [sumNat_congr _ hpt]; exact hsingle_z _ z3_0
    rw [hstep3]
    -- Evaluate coordinates of G.sub (G.add a1 a2) a3!
    have d1 := fp3_decode_encode p hp0 x1 y1 z1_0
    have d2 := fp3_decode_encode p hp0 x2 y2 z2_0
    have d3 := fp3_decode_encode p hp0 x3 y3 z3_0
    have hsub_eq : G.sub (G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0)) (fp3Encode p x3 y3 z3_0) =
        fp3Encode p
          ⟨(x1.val + x2.val + (p - x3.val)) % p, Nat.mod_lt _ hp0⟩
          ⟨(y1.val + y2.val + (p - y3.val)) % p, Nat.mod_lt _ hp0⟩
          ⟨(x1.val * y1.val + x2.val * y2.val + (p - (x3.val * y3.val) % p)) % p, Nat.mod_lt _ hp0⟩ := by
      have hadd12 : G.add (fp3Encode p x1 y1 z1_0) (fp3Encode p x2 y2 z2_0) =
          fp3Encode p
            ⟨(x1.val + x2.val) % p, Nat.mod_lt _ hp0⟩
            ⟨(y1.val + y2.val) % p, Nat.mod_lt _ hp0⟩
            ⟨(z1_0.val + z2_0.val) % p, Nat.mod_lt _ hp0⟩ := by
        dsimp only [G, fp3Group]; congr 1 <;> apply Fin.ext <;> dsimp only
        · rw [d1.1, d2.1]
        · rw [d1.2.1, d2.2.1]
        · rw [d1.2.2, d2.2.2]
      have hneg3 : G.neg (fp3Encode p x3 y3 z3_0) =
          fp3Encode p
            ⟨(p - x3.val) % p, Nat.mod_lt _ hp0⟩
            ⟨(p - y3.val) % p, Nat.mod_lt _ hp0⟩
            ⟨(p - z3_0.val) % p, Nat.mod_lt _ hp0⟩ := by
        dsimp only [G, fp3Group]; congr 1 <;> apply Fin.ext <;> dsimp only
        · rw [d3.1]
        · rw [d3.2.1]
        · rw [d3.2.2]
      unfold FinAbGroup.sub; rw [hadd12, hneg3]
      have d12 := fp3_decode_encode p hp0
        ⟨(x1.val + x2.val) % p, Nat.mod_lt _ hp0⟩
        ⟨(y1.val + y2.val) % p, Nat.mod_lt _ hp0⟩
        ⟨(z1_0.val + z2_0.val) % p, Nat.mod_lt _ hp0⟩
      have dn3 := fp3_decode_encode p hp0
        ⟨(p - x3.val) % p, Nat.mod_lt _ hp0⟩
        ⟨(p - y3.val) % p, Nat.mod_lt _ hp0⟩
        ⟨(p - z3_0.val) % p, Nat.mod_lt _ hp0⟩
      dsimp only [G, fp3Group]
      congr 1 <;> apply Fin.ext <;> dsimp only
      · rw [d12.1, dn3.1]; dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod]
      · rw [d12.2.1, dn3.2.1]; dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod]
      · rw [d12.2.2, dn3.2.2]; dsimp only [z1_0, z2_0, z3_0]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        calc ((x1.val * y1.val) % p + (x2.val * y2.val) % p + (p - (x3.val * y3.val) % p)) % p
            = (((x1.val * y1.val) % p + (x2.val * y2.val) % p) % p + (p - (x3.val * y3.val) % p) % p) % p := Nat.add_mod _ _ _
          _ = ((x1.val * y1.val + x2.val * y2.val) % p + (p - (x3.val * y3.val) % p) % p) % p := by
                rw [← Nat.add_mod (x1.val * y1.val) (x2.val * y2.val) p]
          _ = (x1.val * y1.val + x2.val * y2.val + (p - (x3.val * y3.val) % p)) % p := (Nat.add_mod _ _ _).symm
    rw [hsub_eq, heisGraphInd_encode]
  change sumNat (List.finRange p) (fun x1 => sumNat (List.finRange p) (fun y1 =>
      sumFin p (fun z1 => sumFin (p ^ 3) (fun a2 => sumFin (p ^ 3) (fun a3 =>
        heisGraphInd p hp0 (fp3Encode p x1 y1 z1) * heisGraphInd p hp0 a2 *
        heisGraphInd p hp0 a3 * heisGraphInd p hp0 (G.sub (G.add (fp3Encode p x1 y1 z1) a2) a3)))))) = _
  rw [sumNat_congr _ (fun x1 _ => sumNat_congr _ (fun y1 _ => h1 x1 y1))]
  -- Now re-index (x1, y1, x2, y2) relative to (x3, y3):
  -- x1 = x3 + s, y1 = y3 + t, x2 = x3 + u, y2 = y3 + v (mod p)!
  -- Move x3, y3 to the outside and apply bijections!
  unfold sumFin
  -- Swap x3, y3 outside by re-indexing: first move (x3, y3) outward
  have hreidx :
      sumNat (List.finRange p) (fun x1 => sumNat (List.finRange p) (fun y1 =>
        sumNat (List.finRange p) (fun x2 => sumNat (List.finRange p) (fun y2 =>
          sumNat (List.finRange p) (fun x3 => sumNat (List.finRange p) (fun y3 =>
            if (x1.val * y1.val + x2.val * y2.val + (p - (x3.val * y3.val) % p)) % p =
               (((x1.val + x2.val + (p - x3.val)) % p) * ((y1.val + y2.val + (p - y3.val)) % p)) % p
            then 1 else 0)))))) =
      sumNat (List.finRange p) (fun x3 => sumNat (List.finRange p) (fun y3 =>
        sumNat (List.finRange p) (fun s => sumNat (List.finRange p) (fun t =>
          sumNat (List.finRange p) (fun u => sumNat (List.finRange p) (fun v =>
            if (s.val * v.val + u.val * t.val) % p = 0 then 1 else 0)))))) := by
    -- Move x3 out 4 layers, y3 out 4 layers!
    have hsw : ∀ (F : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Nat),
        sumNat (List.finRange p) (fun x1 => sumNat (List.finRange p) (fun y1 =>
          sumNat (List.finRange p) (fun x2 => sumNat (List.finRange p) (fun y2 =>
            sumNat (List.finRange p) (fun x3 => sumNat (List.finRange p) (fun y3 => F x1 y1 x2 y2 x3 y3)))))) =
        sumNat (List.finRange p) (fun x3 => sumNat (List.finRange p) (fun y3 =>
          sumNat (List.finRange p) (fun x1 => sumNat (List.finRange p) (fun y1 =>
            sumNat (List.finRange p) (fun x2 => sumNat (List.finRange p) (fun y2 => F x1 y1 x2 y2 x3 y3)))))) := by
      intro F
      rw [sumNat_congr _ (fun x1 _ => sumNat_congr _ (fun y1 _ => sumNat_congr _ (fun x2 _ => sumNat_swap _ _ _)))]
      rw [sumNat_congr _ (fun x1 _ => sumNat_congr _ (fun y1 _ => sumNat_swap _ _ _))]
      rw [sumNat_congr _ (fun x1 _ => sumNat_swap _ _ _)]
      rw [sumNat_swap _ _ _]
      refine sumNat_congr _ (fun x3 _ => ?_)
      rw [sumNat_congr _ (fun x1 _ => sumNat_congr _ (fun y1 _ => sumNat_congr _ (fun x2 _ => sumNat_swap _ _ _)))]
      rw [sumNat_congr _ (fun x1 _ => sumNat_congr _ (fun y1 _ => sumNat_swap _ _ _))]
      rw [sumNat_congr _ (fun x1 _ => sumNat_swap _ _ _)]
      rw [sumNat_swap _ _ _]
    rw [hsw]
    refine sumNat_congr _ (fun x3 _ => sumNat_congr _ (fun y3 _ => ?_))
    let shiftX : Fin p → Fin p := fun s => ⟨(x3.val + s.val) % p, Nat.mod_lt _ hp0⟩
    let unshiftX : Fin p → Fin p := fun x => ⟨(x.val + (p - x3.val)) % p, Nat.mod_lt _ hp0⟩
    let shiftY : Fin p → Fin p := fun t => ⟨(y3.val + t.val) % p, Nat.mod_lt _ hp0⟩
    let unshiftY : Fin p → Fin p := fun y => ⟨(y.val + (p - y3.val)) % p, Nat.mod_lt _ hp0⟩
    have hshX1 : ∀ s : Fin p, unshiftX (shiftX s) = s := fun s => by
      apply Fin.ext; dsimp only [unshiftX, shiftX]
      rw [Nat.mod_add_mod, Nat.add_comm x3.val s.val, Nat.add_assoc]
      have hx := x3.isLt; have : x3.val + (p - x3.val) = p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    have hshX2 : ∀ x : Fin p, shiftX (unshiftX x) = x := fun x => by
      apply Fin.ext; dsimp only [unshiftX, shiftX]
      rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x3.val x.val, Nat.add_assoc]
      have hx := x3.isLt; have : x3.val + (p - x3.val) = p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hshY1 : ∀ t : Fin p, unshiftY (shiftY t) = t := fun t => by
      apply Fin.ext; dsimp only [unshiftY, shiftY]
      rw [Nat.mod_add_mod, Nat.add_comm y3.val t.val, Nat.add_assoc]
      have hy := y3.isLt; have : y3.val + (p - y3.val) = p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
    have hshY2 : ∀ y : Fin p, shiftY (unshiftY y) = y := fun y => by
      apply Fin.ext; dsimp only [unshiftY, shiftY]
      rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm y3.val y.val, Nat.add_assoc]
      have hy := y3.isLt; have : y3.val + (p - y3.val) = p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    have hbX : ∀ F : Fin p → Nat, sumNat (List.finRange p) (fun s => F (shiftX s)) = sumNat (List.finRange p) F :=
      fun F => sumFin_eq_of_bijection shiftX unshiftX hshX1 hshX2 F
    have hbY : ∀ F : Fin p → Nat, sumNat (List.finRange p) (fun t => F (shiftY t)) = sumNat (List.finRange p) F :=
      fun F => sumFin_eq_of_bijection shiftY unshiftY hshY1 hshY2 F
    rw [← hbX]
    refine sumNat_congr _ (fun s _ => ?_)
    rw [← hbY]
    refine sumNat_congr _ (fun t _ => ?_)
    rw [← hbX]
    refine sumNat_congr _ (fun u _ => ?_)
    rw [← hbY]
    refine sumNat_congr _ (fun v _ => ?_)
    -- Check the exact algebraic identity mod p:
    -- (x3+s)(y3+t) + (x3+u)(y3+v) - x3*y3 ≡ (x3+s+u)(y3+t+v) (mod p) ↔ s*v + u*t ≡ 0 (mod p)!
    have hiff :
        ((shiftX s).val * (shiftY t).val + (shiftX u).val * (shiftY v).val + (p - (x3.val * y3.val) % p)) % p =
          ((((shiftX s).val + (shiftX u).val + (p - x3.val)) % p) *
           (((shiftY t).val + (shiftY v).val + (p - y3.val)) % p)) % p ↔
        (s.val * v.val + u.val * t.val) % p = 0 := by
      dsimp only [shiftX, shiftY]
      let K : Nat := x3.val * y3.val + x3.val * t.val + s.val * y3.val + s.val * t.val +
        x3.val * v.val + u.val * y3.val + u.val * v.val
      have hL_eq :
          ((x3.val + s.val) % p * ((y3.val + t.val) % p) + (x3.val + u.val) % p * ((y3.val + v.val) % p) +
            (p - (x3.val * y3.val) % p)) % p = K % p := by
        have h1 : ((x3.val + s.val) % p * ((y3.val + t.val) % p) + (x3.val + u.val) % p * ((y3.val + v.val) % p) +
            (p - (x3.val * y3.val) % p)) % p =
            ((x3.val + s.val) * (y3.val + t.val) + (x3.val + u.val) * (y3.val + v.val) +
            (p - (x3.val * y3.val) % p)) % p := by
          have hm1 : ((x3.val + s.val) % p * ((y3.val + t.val) % p)) % p = ((x3.val + s.val) * (y3.val + t.val)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hm2 : ((x3.val + u.val) % p * ((y3.val + v.val) % p)) % p = ((x3.val + u.val) * (y3.val + v.val)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          calc ((x3.val + s.val) % p * ((y3.val + t.val) % p) + (x3.val + u.val) % p * ((y3.val + v.val) % p) +
                (p - (x3.val * y3.val) % p)) % p
              = (((x3.val + s.val) % p * ((y3.val + t.val) % p) + (x3.val + u.val) % p * ((y3.val + v.val) % p)) % p +
                (p - (x3.val * y3.val) % p) % p) % p := Nat.add_mod _ _ _
            _ = ((((x3.val + s.val) % p * ((y3.val + t.val) % p)) % p + ((x3.val + u.val) % p * ((y3.val + v.val) % p)) % p) % p +
                (p - (x3.val * y3.val) % p) % p) % p := by rw [Nat.add_mod (_ * _)]
            _ = (((x3.val + s.val) * (y3.val + t.val) + (x3.val + u.val) * (y3.val + v.val)) % p +
                (p - (x3.val * y3.val) % p) % p) % p := by
                  rw [hm1, hm2, ← Nat.add_mod ((x3.val + s.val) * (y3.val + t.val)) ((x3.val + u.val) * (y3.val + v.val)) p]
            _ = ((x3.val + s.val) * (y3.val + t.val) + (x3.val + u.val) * (y3.val + v.val) +
                (p - (x3.val * y3.val) % p)) % p := (Nat.add_mod _ _ _).symm
        have halg : (x3.val + s.val) * (y3.val + t.val) + (x3.val + u.val) * (y3.val + v.val) =
            K + x3.val * y3.val := by dsimp only [K]; grind
        rw [h1, halg, Nat.add_assoc]
        have hcancel : (x3.val * y3.val + (p - (x3.val * y3.val) % p)) % p = 0 := by
          have hlt : (x3.val * y3.val) % p < p := Nat.mod_lt _ hp0
          have hsub : (x3.val * y3.val) % p + (p - (x3.val * y3.val) % p) = p := by omega
          rw [Nat.add_mod, Nat.add_mod_mod, hsub, Nat.mod_self]
        rw [Nat.add_mod, hcancel, Nat.add_zero, Nat.mod_mod]
      have hR_eq :
          ((((x3.val + s.val) % p + (x3.val + u.val) % p + (p - x3.val)) % p) *
           (((y3.val + t.val) % p + (y3.val + v.val) % p + (p - y3.val)) % p)) % p =
          (K + (s.val * v.val + u.val * t.val)) % p := by
        have hx_red : ((x3.val + s.val) % p + (x3.val + u.val) % p + (p - x3.val)) % p =
            (x3.val + s.val + u.val) % p := by
          have hstep : ((x3.val + s.val) % p + (x3.val + u.val) % p + (p - x3.val)) % p =
              ((x3.val + s.val) + (x3.val + u.val) + (p - x3.val)) % p := by
            calc ((x3.val + s.val) % p + (x3.val + u.val) % p + (p - x3.val)) % p
                = (((x3.val + s.val) % p + (x3.val + u.val) % p) % p + (p - x3.val) % p) % p := Nat.add_mod _ _ _
              _ = (((x3.val + s.val) + (x3.val + u.val)) % p + (p - x3.val) % p) % p := by
                    rw [← Nat.add_mod (x3.val + s.val) (x3.val + u.val) p]
              _ = ((x3.val + s.val) + (x3.val + u.val) + (p - x3.val)) % p := (Nat.add_mod _ _ _).symm
          rw [hstep]
          have hx := x3.isLt
          have heq : x3.val + s.val + (x3.val + u.val) + (p - x3.val) = (x3.val + s.val + u.val) + p := by omega
          rw [heq, Nat.add_mod_right]
        have hy_red : ((y3.val + t.val) % p + (y3.val + v.val) % p + (p - y3.val)) % p =
            (y3.val + t.val + v.val) % p := by
          have hstep : ((y3.val + t.val) % p + (y3.val + v.val) % p + (p - y3.val)) % p =
              ((y3.val + t.val) + (y3.val + v.val) + (p - y3.val)) % p := by
            calc ((y3.val + t.val) % p + (y3.val + v.val) % p + (p - y3.val)) % p
                = (((y3.val + t.val) % p + (y3.val + v.val) % p) % p + (p - y3.val) % p) % p := Nat.add_mod _ _ _
              _ = (((y3.val + t.val) + (y3.val + v.val)) % p + (p - y3.val) % p) % p := by
                    rw [← Nat.add_mod (y3.val + t.val) (y3.val + v.val) p]
              _ = ((y3.val + t.val) + (y3.val + v.val) + (p - y3.val)) % p := (Nat.add_mod _ _ _).symm
          rw [hstep]
          have hy := y3.isLt
          have heq : y3.val + t.val + (y3.val + v.val) + (p - y3.val) = (y3.val + t.val + v.val) + p := by omega
          rw [heq, Nat.add_mod_right]
        rw [hx_red, hy_red, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        have halg : (x3.val + s.val + u.val) * (y3.val + t.val + v.val) = K + (s.val * v.val + u.val * t.val) := by
          dsimp only [K]; grind
        rw [halg]
      rw [hL_eq, hR_eq]
      constructor
      · intro h
        have h1 : (0 + K) % p = ((s.val * v.val + u.val * t.val) % p + K) % p := by
          rw [Nat.zero_add, Nat.mod_add_mod, Nat.add_comm]; exact h
        exact (mod_add_cancel_right hp0 hp0 (Nat.mod_lt _ hp0) h1).symm
      · intro h
        rw [Nat.add_mod K, h, Nat.add_zero, Nat.mod_mod]
    by_cases h : (s.val * v.val + u.val * t.val) % p = 0
    · have hL := hiff.mpr h; simp only [hL, h, ↓reduceIte]
    · have hL := mt hiff.mp h; simp only [hL, h, ↓reduceIte]
  rw [hreidx]
  have hconst : sumNat (List.finRange p) (fun _ => sumNat (List.finRange p) (fun _ => p ^ 3 + p ^ 2 - p)) =
      p ^ 5 + p ^ 4 - p ^ 3 := by
    rw [sumNat_congr _ (fun _ _ => by rw [sumNat_const, List.length_finRange]), sumNat_const, List.length_finRange]
    have e3 : p * (p * p) = p ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have e4 : p * (p * p ^ 2) = p ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have e5 : p * (p * p ^ 3) = p ^ 5 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_add, e3, e4, e5]
  have hdet := count_det_zero_fp p hp
  unfold sumFin at hdet
  rw [sumNat_congr _ (fun x3 _ => sumNat_congr _ (fun y3 _ => hdet))]
  exact hconst

/-- Exact `U²` energy of the centered Heisenberg function `f_H = p · 1_{A_H} - 1` on `𝔽_p^3`:
    `gowersUsEnergy (fp3Group p) 2 f_H = p^7 * (p - 1)` for EVERY prime `p`! -/
theorem heisGraph_centered_u2 (p : Nat) (hp : IsPrime p) :
    let hp0 : 0 < p := by have := hp.1; omega
    gowersUsEnergy (fp3Group p hp0) 2 (heisCenteredFn p hp0) =
    ((p ^ 7 * (p - 1) : Nat) : Int) := by
  have hp0 : 0 < p := by have := hp.1; omega
  let G := fp3Group p hp0
  let N := p ^ 3
  let A := heisGraphInd p hp0
  let f := heisCenteredFn p hp0
  -- First express gowersUsEnergy G 2 f as ∑_{a1, a2, a3} f(a1) f(a2) f(a3) f(a1 + a2 - a3)!
  have hu2_eq : gowersUsEnergy G 2 f =
      sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * f a3 * f (G.sub (G.add a1 a2) a3)))) := by
    rw [gowersUsEnergy_succ_eq_sum_sq]
    -- gowersUsEnergy G 2 f = ∑_{h1} (∑_x f(x) * f(x + h1))^2
    have hmap : ∀ (l : List (Fin N)) (g : List (Fin N) → Int),
        sumInt (l.flatMap (fun h => ([[]]).map (fun hs => h :: hs))) g = sumInt l (fun h => g [h]) := by
      intro l g; induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, sumInt_append, ih]
        change g [a] + 0 + sumInt t (fun h => g [h]) = g [a] + sumInt t (fun h => g [h]); omega
    change sumInt ((List.finRange N).flatMap (fun h => ([[]]).map (fun hs => h :: hs))) _ = _
    rw [hmap]
    -- ∑_h (∑_x f(x) f(x+h))^2 = ∑_h ∑_{a1, a3} f(a1) f(a1+h) f(a3) f(a3+h)
    -- Re-index h = a2 - a3 so a3 + h = a2 and a1 + h = a1 + a2 - a3!
    have hexp_h : ∀ h : Fin N,
        (sumFinInt N (fun x => cubeProdFinAb G f x [h])) ^ 2 =
        sumFinInt N (fun a1 => sumFinInt N (fun a3 =>
          f a1 * f (G.add a3 h) * f a3 * f (G.add a1 h))) := by
      intro h
      have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by grind
      rw [hsq]; unfold sumFinInt
      rw [← sumInt_mul_right]
      refine sumInt_congr _ (fun a1 _ => ?_)
      rw [← sumInt_mul_left]
      refine sumInt_congr _ (fun a3 _ => ?_)
      simp only [cubeProdFinAb]; grind
    rw [sumInt_congr _ (fun h _ => hexp_h h)]
    unfold sumFinInt
    rw [sumInt_swap]
    refine sumInt_congr _ (fun a1 _ => ?_)
    rw [sumInt_swap]
    have hper_a3 : ∀ a3 : Fin N,
        sumInt (List.finRange N) (fun h => f a1 * f (G.add a3 h) * f a3 * f (G.add a1 h)) =
        sumInt (List.finRange N) (fun a2 => f a1 * f a2 * f a3 * f (G.sub (G.add a1 a2) a3)) := by
      intro a3
      have hrew : ∀ h ∈ List.finRange N,
          f a1 * f (G.add a3 h) * f a3 * f (G.add a1 h) =
          f a1 * f (G.add a3 h) * f a3 * f (G.sub (G.add a1 (G.add a3 h)) a3) := by
        intro h _
        have hga : G.sub (G.add a1 (G.add a3 h)) a3 = G.add a1 h := by
          unfold FinAbGroup.sub
          rw [G.add_comm a3 h, ← G.add_assoc a1 h a3, G.add_neg_cancel_right]
        rw [hga]
      rw [sumInt_congr _ hrew]
      exact sumFinInt_eq_of_bijection (fun h => G.add a3 h) (fun a2 => G.sub a2 a3)
        (fun h => by unfold FinAbGroup.sub; rw [G.add_comm a3 h, G.add_neg_cancel_right])
        (fun a2 => by unfold FinAbGroup.sub; rw [G.add_comm a3, G.neg_add_cancel_right])
        (fun a2 => f a1 * f a2 * f a3 * f (G.sub (G.add a1 a2) a3))
    rw [sumInt_congr _ (fun a3 _ => hper_a3 a3), sumInt_swap]
  -- Now evaluate ∑ f = 0!
  have hmean0 : sumFinInt N f = 0 := by
    change sumInt (List.finRange N) (fun v => (p : Int) * (heisGraphInd p hp0 v : Int) - 1) = 0
    rw [sumInt_sub, sumInt_mul_left, ← sumInt_ofNat, sumInt_const, List.length_finRange, Int.mul_one]
    change (p : Int) * (sumFin (p ^ 3) (heisGraphInd p hp0) : Int) - ((p ^ 3 : Nat) : Int) = 0
    rw [heisGraph_card p hp0]
    have hp3 : p * p ^ 2 = p ^ 3 := by rw [Nat.pow_succ p 2, Nat.mul_comm]
    have hcast := congrArg (fun k : Nat => (k : Int)) hp3
    rw [Int.natCast_mul] at hcast; omega
  -- Rewrite f(a1) f(a2) f(a3) f(a4) = (p A(a1) - 1) ... by telescoping:
  -- Notice ∑_{a3} f(a3) * 1 = 0, so replacing f(a4) = p A(a4) - 1 drops the "-1" term!
  -- Actually even simpler: directly substitute f(a4) = p A(a4) - 1, then f(a3), f(a2), f(a1)!
  -- Because ∑_{a1, a2, a3} f(a1) f(a2) f(a3) = (∑ f)^3 = 0,
  -- ∑_{a1, a2, a3} f(a1) f(a2) A(a4) = ∑_{a1, a2} f(a1) f(a2) * |A| = (∑ f)^2 |A| = 0,
  -- ∑_{a1, a2, a3} f(a1) A(a3) A(a4) = ∑_{a1} f(a1) * (∑_{a3} A(a3) * |A|) = (∑ f) * |A|^2 = 0,
  -- ∑_{a1, a2, a3} A(a2) A(a3) A(a4) = |A|^3!
  have hsum_A : sumFinInt N (fun x => (A x : Int)) = ((p ^ 2 : Nat) : Int) := by
    unfold sumFinInt; rw [← sumInt_ofNat]; exact congrArg (fun k : Nat => (k : Int)) (heisGraph_card p hp0)
  have hstep1 :
      sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * f a3 * f (G.sub (G.add a1 a2) a3)))) =
      (p : Int) * sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * f a3 * (A (G.sub (G.add a1 a2) a3) : Int)))) := by
    have hpt : ∀ a1 a2 a3 : Fin N,
        f a1 * f a2 * f a3 * f (G.sub (G.add a1 a2) a3) =
        (p : Int) * (f a1 * f a2 * f a3 * (A (G.sub (G.add a1 a2) a3) : Int)) - f a1 * f a2 * f a3 := by
      intro a1 a2 a3; dsimp only [f, heisCenteredFn, A]; grind
    unfold sumFinInt
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => sumInt_congr _ (fun a3 _ => hpt a1 a2 a3)))]
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => by rw [sumInt_sub, sumInt_mul_left, sumInt_mul_left]))]
    rw [sumInt_congr _ (fun a1 _ => by rw [sumInt_sub, sumInt_mul_left])]
    rw [sumInt_sub, sumInt_mul_left]
    have hzero : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 =>
        f a1 * f a2 * sumInt (List.finRange N) f)) = 0 := by
      have : sumInt (List.finRange N) f = 0 := hmean0
      rw [this]
      have h0 : ∀ a1 : Fin N, sumInt (List.finRange N) (fun a2 => f a1 * f a2 * 0) = 0 := fun a1 => by
        have : sumInt (List.finRange N) (fun a2 => f a1 * f a2 * 0) = sumInt (List.finRange N) (fun _ => 0) :=
          sumInt_congr _ (fun _ _ => Int.mul_zero _)
        rw [this, sumInt_const, Int.mul_zero]
      have : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 => f a1 * f a2 * 0)) =
          sumInt (List.finRange N) (fun _ => 0) := sumInt_congr _ (fun a1 _ => h0 a1)
      rw [this, sumInt_const, Int.mul_zero]
    rw [hzero, Int.sub_zero]
  have hstep2 :
      sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * f a3 * (A (G.sub (G.add a1 a2) a3) : Int)))) =
      (p : Int) * sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) := by
    have hpt : ∀ a1 a2 a3 : Fin N,
        f a1 * f a2 * f a3 * (A (G.sub (G.add a1 a2) a3) : Int) =
        (p : Int) * (f a1 * f a2 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)) -
        f a1 * f a2 * (A (G.sub (G.add a1 a2) a3) : Int) := by
      intro a1 a2 a3; dsimp only [f, heisCenteredFn, A]; grind
    unfold sumFinInt
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => sumInt_congr _ (fun a3 _ => hpt a1 a2 a3)))]
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => by rw [sumInt_sub, sumInt_mul_left, sumInt_mul_left]))]
    rw [sumInt_congr _ (fun a1 _ => by rw [sumInt_sub, sumInt_mul_left])]
    rw [sumInt_sub, sumInt_mul_left]
    have hbij : ∀ a1 a2 : Fin N,
        sumInt (List.finRange N) (fun a3 => (A (G.sub (G.add a1 a2) a3) : Int)) = ((p ^ 2 : Nat) : Int) := fun a1 a2 => by
      have hb := G.sumFinInt_sub_left (G.add a1 a2) (fun y => (A y : Int))
      exact hb.trans hsum_A
    have hzero : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 =>
        f a1 * f a2 * sumInt (List.finRange N) (fun a3 => (A (G.sub (G.add a1 a2) a3) : Int)))) = 0 := by
      rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => by rw [hbij a1 a2]))]
      have h1 : ∀ a1 : Fin N, sumInt (List.finRange N) (fun a2 => f a1 * f a2 * ((p ^ 2 : Nat) : Int)) = 0 := fun a1 => by
        have hrew : ∀ a2 ∈ List.finRange N, f a1 * f a2 * ((p ^ 2 : Nat) : Int) = (f a1 * ((p ^ 2 : Nat) : Int)) * f a2 :=
          fun a2 _ => by grind
        rw [sumInt_congr _ hrew, sumInt_mul_left]
        change (f a1 * ((p ^ 2 : Nat) : Int)) * sumFinInt N f = 0
        rw [hmean0, Int.mul_zero]
      have : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 => f a1 * f a2 * ((p ^ 2 : Nat) : Int))) =
          sumInt (List.finRange N) (fun _ => 0) := sumInt_congr _ (fun a1 _ => h1 a1)
      rw [this, sumInt_const, Int.mul_zero]
    rw [hzero, Int.sub_zero]
  have hstep3 :
      sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * f a2 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) =
      (p : Int) * sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) := by
    have hpt : ∀ a1 a2 a3 : Fin N,
        f a1 * f a2 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int) =
        (p : Int) * (f a1 * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)) -
        f a1 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int) := by
      intro a1 a2 a3; dsimp only [f, heisCenteredFn, A]; grind
    unfold sumFinInt
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => sumInt_congr _ (fun a3 _ => hpt a1 a2 a3)))]
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => by rw [sumInt_sub, sumInt_mul_left]))]
    rw [sumInt_congr _ (fun a1 _ => by rw [sumInt_sub, sumInt_mul_left])]
    rw [sumInt_sub, sumInt_mul_left]
    have hzero : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 =>
        sumInt (List.finRange N) (fun a3 => f a1 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) = 0 := by
      have hper1 : ∀ a1 : Fin N,
          sumInt (List.finRange N) (fun a2 => sumInt (List.finRange N) (fun a3 => f a1 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int))) =
          f a1 * (((p ^ 2 : Nat) : Int) * ((p ^ 2 : Nat) : Int)) := by
        intro a1; rw [sumInt_swap]
        have hper3 : ∀ a3 : Fin N,
            sumInt (List.finRange N) (fun a2 => f a1 * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)) =
            f a1 * (A a3 : Int) * ((p ^ 2 : Nat) : Int) := by
          intro a3; rw [sumInt_mul_left]; congr 1
          have hb := sumFinInt_eq_of_bijection (fun a2 => G.sub (G.add a1 a2) a3) (fun y => G.sub (G.add y a3) a1)
            (fun a2 => by unfold FinAbGroup.sub; rw [G.neg_add_cancel_right, G.add_comm a1 a2, G.add_neg_cancel_right])
            (fun y => by unfold FinAbGroup.sub; rw [G.add_comm a1, G.neg_add_cancel_right, G.add_neg_cancel_right])
            (fun y => (A y : Int))
          exact hb.trans hsum_A
        rw [sumInt_congr _ (fun a3 _ => hper3 a3)]
        have hrew : ∀ a3 ∈ List.finRange N, f a1 * (A a3 : Int) * ((p ^ 2 : Nat) : Int) =
            (f a1 * ((p ^ 2 : Nat) : Int)) * (A a3 : Int) := fun a3 _ => by grind
        rw [sumInt_congr _ hrew, sumInt_mul_left]
        change (f a1 * ((p ^ 2 : Nat) : Int)) * sumFinInt N (fun x => (A x : Int)) = _
        rw [hsum_A]; grind
      rw [sumInt_congr _ (fun a1 _ => hper1 a1), sumInt_mul_right]
      change sumFinInt N f * _ = 0
      rw [hmean0, Int.zero_mul]
    rw [hzero, Int.sub_zero]
  have hstep4 :
      sumFinInt N (fun a1 => sumFinInt N (fun a2 => sumFinInt N (fun a3 =>
        f a1 * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) =
      (p : Int) * (addEnergyFinAb G A : Int) - ((p ^ 6 : Nat) : Int) := by
    have hpt : ∀ a1 a2 a3 : Fin N,
        f a1 * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int) =
        (p : Int) * ((A a1 : Int) * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)) -
        (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int) := by
      intro a1 a2 a3; dsimp only [f, heisCenteredFn, A]; grind
    unfold sumFinInt
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => sumInt_congr _ (fun a3 _ => hpt a1 a2 a3)))]
    rw [sumInt_congr _ (fun a1 _ => sumInt_congr _ (fun a2 _ => by rw [sumInt_sub, sumInt_mul_left]))]
    rw [sumInt_congr _ (fun a1 _ => by rw [sumInt_sub, sumInt_mul_left])]
    rw [sumInt_sub, sumInt_mul_left]
    have hE : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 => sumInt (List.finRange N) (fun a3 =>
        (A a1 : Int) * (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) =
        (addEnergyFinAb G A : Int) := by
      unfold addEnergyFinAb sumFin
      rw [sumInt_ofNat]; refine sumInt_congr _ (fun a1 _ => ?_)
      rw [sumInt_ofNat]; refine sumInt_congr _ (fun a2 _ => ?_)
      rw [sumInt_ofNat]; refine sumInt_congr _ (fun a3 _ => ?_)
      simp only [Int.natCast_mul]
    have hCube : sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a2 => sumInt (List.finRange N) (fun a3 =>
        (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)))) = ((p ^ 6 : Nat) : Int) := by
      rw [sumInt_swap]
      have hper2 : ∀ a2 : Fin N,
          sumInt (List.finRange N) (fun a1 => sumInt (List.finRange N) (fun a3 =>
            (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int))) =
          (A a2 : Int) * (((p ^ 2 : Nat) : Int) * ((p ^ 2 : Nat) : Int)) := by
        intro a2; rw [sumInt_swap]
        have hper3 : ∀ a3 : Fin N,
            sumInt (List.finRange N) (fun a1 => (A a2 : Int) * (A a3 : Int) * (A (G.sub (G.add a1 a2) a3) : Int)) =
            (A a2 : Int) * (A a3 : Int) * ((p ^ 2 : Nat) : Int) := by
          intro a3; rw [sumInt_mul_left]; congr 1
          have hb := sumFinInt_eq_of_bijection (fun a1 => G.sub (G.add a1 a2) a3) (fun y => G.sub (G.add y a3) a2)
            (fun a1 => by unfold FinAbGroup.sub; rw [G.neg_add_cancel_right, G.add_neg_cancel_right])
            (fun y => by unfold FinAbGroup.sub; rw [G.neg_add_cancel_right, G.add_neg_cancel_right])
            (fun y => (A y : Int))
          exact hb.trans hsum_A
        rw [sumInt_congr _ (fun a3 _ => hper3 a3)]
        have hrew : ∀ a3 ∈ List.finRange N, (A a2 : Int) * (A a3 : Int) * ((p ^ 2 : Nat) : Int) =
            ((A a2 : Int) * ((p ^ 2 : Nat) : Int)) * (A a3 : Int) := fun a3 _ => by grind
        rw [sumInt_congr _ hrew, sumInt_mul_left]
        change ((A a2 : Int) * ((p ^ 2 : Nat) : Int)) * sumFinInt N (fun x => (A x : Int)) = _
        rw [hsum_A]; grind
      rw [sumInt_congr _ (fun a2 _ => hper2 a2), sumInt_mul_right]
      change sumFinInt N (fun x => (A x : Int)) * _ = _
      rw [hsum_A]
      have e6 : p ^ 2 * (p ^ 2 * p ^ 2) = p ^ 6 := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      have hc := congrArg (fun k : Nat => (k : Int)) e6
      simp only [Int.natCast_mul] at hc; exact hc
    rw [hE, hCube]
  dsimp only
  rw [hu2_eq, hstep1, hstep2, hstep3, hstep4, heisGraph_energy p hp]
  have hp_ge : 1 ≤ p := hp0
  have hle : p ^ 3 ≤ p ^ 5 + p ^ 4 := by
    have : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp_ge (by decide)
    omega
  have hcast_E : ((p ^ 5 + p ^ 4 - p ^ 3 : Nat) : Int) = ((p ^ 5 : Nat) : Int) + ((p ^ 4 : Nat) : Int) - ((p ^ 3 : Nat) : Int) := by
    rw [Int.ofNat_sub hle, Int.natCast_add]
  have hcast_m1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := Int.ofNat_sub hp_ge
  have hcast_mul : ((p ^ 7 * (p - 1) : Nat) : Int) = ((p ^ 7 : Nat) : Int) * ((p : Int) - 1) := by
    rw [Int.natCast_mul, hcast_m1]
  have hp_pow : ∀ a b : Nat, ((p ^ a : Nat) : Int) * ((p ^ b : Nat) : Int) = ((p ^ (a + b) : Nat) : Int) := by
    intro a b; rw [← Int.natCast_mul, Nat.pow_add]
  have hp1 : ((p : Nat) : Int) = ((p ^ 1 : Nat) : Int) := by rw [Nat.pow_one]
  rw [hcast_E, hcast_mul]
  have h3 : (p : Int) * ((p : Int) * ((p : Int) * ((p : Int) * (((p ^ 5 : Nat) : Int) + ((p ^ 4 : Nat) : Int) - ((p ^ 3 : Nat) : Int)) -
      ((p ^ 6 : Nat) : Int)))) =
      ((p ^ 8 : Nat) : Int) - ((p ^ 7 : Nat) : Int) := by
    have e4 : (p : Int) * ((p : Int) * ((p : Int) * (p : Int))) = ((p ^ 4 : Nat) : Int) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul]; grind
    have e3 : (p : Int) * ((p : Int) * (p : Int)) = ((p ^ 3 : Nat) : Int) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul]; grind
    have hlin : (p : Int) * ((p : Int) * ((p : Int) * ((p : Int) * (((p ^ 5 : Nat) : Int) + ((p ^ 4 : Nat) : Int) - ((p ^ 3 : Nat) : Int)) -
        ((p ^ 6 : Nat) : Int)))) =
        ((p ^ 4 : Nat) : Int) * ((p ^ 5 : Nat) : Int) + ((p ^ 4 : Nat) : Int) * ((p ^ 4 : Nat) : Int) -
        ((p ^ 4 : Nat) : Int) * ((p ^ 3 : Nat) : Int) - ((p ^ 3 : Nat) : Int) * ((p ^ 6 : Nat) : Int) := by
      rw [← e4, ← e3]; grind
    rw [hlin, hp_pow 4 5, hp_pow 4 4, hp_pow 4 3, hp_pow 3 6]
    change ((p ^ 9 : Nat) : Int) + ((p ^ 8 : Nat) : Int) - ((p ^ 7 : Nat) : Int) - ((p ^ 9 : Nat) : Int) =
      ((p ^ 8 : Nat) : Int) - ((p ^ 7 : Nat) : Int)
    omega
  rw [h3]
  have h8 : ((p ^ 7 : Nat) : Int) * ((p : Int) - 1) = ((p ^ 8 : Nat) : Int) - ((p ^ 7 : Nat) : Int) := by
    rw [Int.mul_sub, Int.mul_one, hp1, hp_pow 7 1]
  rw [h8]

/-- Exact 3-AP and 4-AP counts in the Heisenberg graph `A_H ⊂ 𝔽_p^3` for EVERY odd prime `p ≥ 3`:
    `AP_3(A_H) = p^2 * (2p - 1)` and `AP_4(A_H) = p^2 * (2p - 1)` (an unbounded `(2p - 1)×`
    4-AP enhancement over the random expectation `p^2`)! -/
theorem heisGraph_ap3_and_ap4 (p : Nat) (hp : IsPrime p) (hodd : 3 ≤ p) :
    let hp0 : 0 < p := by omega
    apCountFinAb (fp3Group p hp0) 3 (heisGraphInd p hp0) = p ^ 2 * (2 * p - 1) ∧
    apCountFinAb (fp3Group p hp0) 4 (heisGraphInd p hp0) = p ^ 2 * (2 * p - 1) := by
  have hp0 : 0 < p := by omega
  let G := fp3Group p hp0
  let A := heisGraphInd p hp0
  -- Helper: coordinates of x + j*d in 𝔽_p^3!
  have hcoord_jd : ∀ (x y z u v w : Fin p) (j : Nat),
      A (G.add (fp3Encode p x y z) (finAbMul G j (fp3Encode p u v w))) =
      if (z.val + j * w.val) % p = ((x.val + j * u.val) * (y.val + j * v.val)) % p then 1 else 0 := by
    intro x y z u v w j
    have ⟨hx0, hy0, hz0⟩ := fp3_decode_encode p hp0 x y z
    have ⟨hu0, hv0, hw0⟩ := fp3_decode_encode p hp0 u v w
    have ⟨hmx, hmy, hmz⟩ := fp3_finAbMul_coords p hp0 j (fp3Encode p u v w)
    have hmx' : (fp3X p hp0 (finAbMul G j (fp3Encode p u v w))).val = (j * u.val) % p := by
      rw [hmx, hu0]
    have hmy' : (fp3Y p hp0 (finAbMul G j (fp3Encode p u v w))).val = (j * v.val) % p := by
      rw [hmy, hv0]
    have hmz' : (fp3Z p hp0 (finAbMul G j (fp3Encode p u v w))).val = (j * w.val) % p := by
      rw [hmz, hw0]
    have hadd_eq : G.add (fp3Encode p x y z) (finAbMul G j (fp3Encode p u v w)) =
        fp3Encode p
          ⟨(x.val + j * u.val) % p, Nat.mod_lt _ hp0⟩
          ⟨(y.val + j * v.val) % p, Nat.mod_lt _ hp0⟩
          ⟨(z.val + j * w.val) % p, Nat.mod_lt _ hp0⟩ := by
      change fp3Encode p
          ⟨((fp3X p hp0 (fp3Encode p x y z)).val + (fp3X p hp0 (finAbMul G j (fp3Encode p u v w))).val) % p, Nat.mod_lt _ hp0⟩
          ⟨((fp3Y p hp0 (fp3Encode p x y z)).val + (fp3Y p hp0 (finAbMul G j (fp3Encode p u v w))).val) % p, Nat.mod_lt _ hp0⟩
          ⟨((fp3Z p hp0 (fp3Encode p x y z)).val + (fp3Z p hp0 (finAbMul G j (fp3Encode p u v w))).val) % p, Nat.mod_lt _ hp0⟩ = _
      congr 1 <;> apply Fin.ext <;> dsimp only
      · rw [hx0, hmx', Nat.add_mod_mod]
      · rw [hy0, hmy', Nat.add_mod_mod]
      · rw [hz0, hmz', Nat.add_mod_mod]
    change heisGraphInd p hp0 (G.add (fp3Encode p x y z) (finAbMul G j (fp3Encode p u v w))) = _
    rw [hadd_eq, heisGraphInd_encode]
    dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  -- Core equivalence for odd prime p ≥ 3:
  -- The 3-AP condition holds iff z = xy mod p, w = (xv + uy) mod p, and (u * v) % p = 0!
  -- And under those exact conditions, the 4th term j = 3 ALSO holds automatically!
  have h3_iff : ∀ x y z u v w : Fin p,
      ((z.val = (x.val * y.val) % p) ∧
       ((z.val + w.val) % p = ((x.val + u.val) * (y.val + v.val)) % p) ∧
       ((z.val + 2 * w.val) % p = ((x.val + 2 * u.val) * (y.val + 2 * v.val)) % p)) ↔
      (z.val = (x.val * y.val) % p ∧
       w.val = (x.val * v.val + u.val * y.val) % p ∧
       (u.val * v.val) % p = 0) := by
    intro x y z u v w; constructor
    · rintro ⟨hz, h1, h2⟩
      -- Expand 2*h1 - h2: 2*(z+w) ≡ z + (z+2w) (mod p)
      -- So 2*(x+u)(y+v) ≡ xy + (x+2u)(y+2v) (mod p), whose difference is 2*u*v!
      have h2uv : (2 * (u.val * v.val)) % p = 0 := by
        have hL : (z.val + (z.val + 2 * w.val)) % p = (2 * (z.val + w.val)) % p := by
          have : z.val + (z.val + 2 * w.val) = 2 * (z.val + w.val) := by omega
          rw [this]
        have hR : (x.val * y.val + (x.val + 2 * u.val) * (y.val + 2 * v.val)) % p =
            (2 * ((x.val + u.val) * (y.val + v.val)) + 2 * (u.val * v.val)) % p := by
          have : x.val * y.val + (x.val + 2 * u.val) * (y.val + 2 * v.val) =
              2 * ((x.val + u.val) * (y.val + v.val)) + 2 * (u.val * v.val) := by grind
          rw [this]
        have hLHS_mod : (z.val + (z.val + 2 * w.val)) % p =
            (x.val * y.val + (x.val + 2 * u.val) * (y.val + 2 * v.val)) % p := by
          rw [Nat.add_mod z.val, h2, hz, Nat.mod_mod, ← Nat.add_mod]
        have hRHS_mod : (2 * (z.val + w.val)) % p = (2 * ((x.val + u.val) * (y.val + v.val))) % p := by
          rw [Nat.mul_mod 2 (z.val + w.val), h1, ← Nat.mul_mod]
        rw [hL, hRHS_mod] at hLHS_mod
        rw [hR] at hLHS_mod
        have hdm : ((2 * (u.val * v.val)) % p + 2 * ((x.val + u.val) * (y.val + v.val))) % p =
            (0 + 2 * ((x.val + u.val) * (y.val + v.val))) % p := by
          rw [Nat.mod_add_mod, Nat.add_comm, Nat.zero_add]; exact hLHS_mod.symm
        exact mod_add_cancel_right hp0 (Nat.mod_lt _ hp0) hp0 hdm
      have huv0 : (u.val * v.val) % p = 0 := by
        have hdvd : p ∣ 2 * (u.val * v.val) := Nat.dvd_of_mod_eq_zero h2uv
        rcases prime_dvd_mul hp hdvd with h2p | huvp
        · exfalso; have := Nat.le_of_dvd (by decide) h2p; omega
        · exact Nat.mod_eq_zero_of_dvd huvp
      have hw : w.val = (x.val * v.val + u.val * y.val) % p := by
        have hexp : ((x.val + u.val) * (y.val + v.val)) % p = (x.val * y.val + (x.val * v.val + u.val * y.val)) % p := by
          have : (x.val + u.val) * (y.val + v.val) = (x.val * y.val + (x.val * v.val + u.val * y.val)) + u.val * v.val := by grind
          rw [this, Nat.add_mod, huv0, Nat.add_zero, Nat.mod_mod]
        rw [hexp] at h1
        have hcmp : (w.val + x.val * y.val) % p = ((x.val * v.val + u.val * y.val) % p + x.val * y.val) % p := by
          calc (w.val + x.val * y.val) % p
              = (x.val * y.val % p + w.val % p) % p := by rw [Nat.add_comm, Nat.add_mod]
            _ = (z.val + w.val) % p := by
                rw [← hz, Nat.add_mod z.val w.val, Nat.mod_eq_of_lt z.isLt]
            _ = (x.val * y.val + (x.val * v.val + u.val * y.val)) % p := h1
            _ = ((x.val * v.val + u.val * y.val) % p + x.val * y.val) % p := by
                rw [Nat.add_comm, Nat.mod_add_mod]
        exact mod_add_cancel_right hp0 w.isLt (Nat.mod_lt _ hp0) hcmp
      exact ⟨hz, hw, huv0⟩
    · rintro ⟨hz, hw, huv0⟩
      refine ⟨hz, ?_, ?_⟩
      · have hexp : (x.val + u.val) * (y.val + v.val) = x.val * y.val + (x.val * v.val + u.val * y.val) + u.val * v.val := by grind
        rw [hexp, Nat.add_mod (_ + _), huv0, Nat.add_zero, Nat.mod_mod,
            Nat.add_mod z.val, hz, hw, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      · have hexp : (x.val + 2 * u.val) * (y.val + 2 * v.val) =
            x.val * y.val + 2 * (x.val * v.val + u.val * y.val) + 4 * (u.val * v.val) := by grind
        rw [hexp, Nat.add_mod (_ + _), Nat.mul_mod 4, huv0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod,
            Nat.add_mod z.val, hz, Nat.mod_mod, hw, Nat.mul_mod 2 ((x.val * v.val + u.val * y.val) % p), Nat.mod_mod,
            ← Nat.mul_mod, ← Nat.add_mod]
  have h4_auto : ∀ x y z u v w : Fin p,
      z.val = (x.val * y.val) % p →
      w.val = (x.val * v.val + u.val * y.val) % p →
      (u.val * v.val) % p = 0 →
      (z.val + 3 * w.val) % p = ((x.val + 3 * u.val) * (y.val + 3 * v.val)) % p := by
    intro x y z u v w hz hw huv0
    have hexp : (x.val + 3 * u.val) * (y.val + 3 * v.val) =
        x.val * y.val + 3 * (x.val * v.val + u.val * y.val) + 9 * (u.val * v.val) := by grind
    rw [hexp, Nat.add_mod (_ + _), Nat.mul_mod 9, huv0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod,
        Nat.add_mod z.val, hz, Nat.mod_mod, hw, Nat.mul_mod 3 ((x.val * v.val + u.val * y.val) % p), Nat.mod_mod,
        ← Nat.mul_mod, ← Nat.add_mod]
  -- Evaluate the exact triple count!
  have hcount :
      sumFin p (fun x => sumFin p (fun y => sumFin p (fun z =>
        sumFin p (fun u => sumFin p (fun v => sumFin p (fun w =>
          if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
          then 1 else 0)))))) = p ^ 2 * (2 * p - 1) := by
    have hper_xy : ∀ x y : Fin p,
        sumFin p (fun z => sumFin p (fun u => sumFin p (fun v => sumFin p (fun w =>
          if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
          then 1 else 0)))) = 2 * p - 1 := by
      intro x y
      have hper_z : ∀ z : Fin p,
          sumFin p (fun u => sumFin p (fun v => sumFin p (fun w =>
            if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
            then 1 else 0))) =
          (if z.val = (x.val * y.val) % p then 1 else 0) * (2 * p - 1) := by
        intro z
        by_cases hz : z.val = (x.val * y.val) % p
        · simp only [hz, true_and, ↓reduceIte, Nat.one_mul]
          have hper_uv : ∀ u v : Fin p,
              sumFin p (fun w => if w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0 then 1 else 0) =
              if (u.val * v.val) % p = 0 then 1 else 0 := by
            intro u v
            by_cases huv : (u.val * v.val) % p = 0
            · simp only [huv, and_true, ↓reduceIte]; exact sumFin_singleton_mod p hp0 _
            · simp only [huv, and_false, ↓reduceIte]
              unfold sumFin; rw [sumNat_const, Nat.mul_zero]
          have hper_uv' : ∀ u v : Fin p,
              sumNat (List.finRange p) (fun w => if w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0 then 1 else 0) =
              if (u.val * v.val) % p = 0 then 1 else 0 := hper_uv
          unfold sumFin
          rw [sumNat_congr _ (fun u _ => sumNat_congr _ (fun v _ => hper_uv' u v))]
          exact count_prod_zero_fp p hp
        · simp only [hz, false_and, ↓reduceIte, Nat.zero_mul]
          unfold sumFin
          rw [sumNat_congr _ (fun _ _ => by rw [sumNat_congr _ (fun _ _ => by rw [sumNat_const, Nat.mul_zero]), sumNat_const, Nat.mul_zero]),
              sumNat_const, Nat.mul_zero]
      have hper_z' : ∀ z : Fin p,
          sumNat (List.finRange p) (fun u => sumNat (List.finRange p) (fun v => sumNat (List.finRange p) (fun w =>
            if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
            then 1 else 0))) =
          (if z.val = (x.val * y.val) % p then 1 else 0) * (2 * p - 1) := hper_z
      unfold sumFin
      rw [sumNat_congr _ (fun z _ => hper_z' z)]
      have hcomm : ∀ z ∈ List.finRange p,
          (if z.val = (x.val * y.val) % p then 1 else 0) * (2 * p - 1) =
          (2 * p - 1) * (if z.val = (x.val * y.val) % p then 1 else 0) := fun z _ => Nat.mul_comm _ _
      rw [sumNat_congr _ hcomm, sumNat_mul_left]
      have hs := sumFin_singleton_mod p hp0 (x.val * y.val)
      unfold sumFin at hs; rw [hs, Nat.mul_one]
    have hper_xy' : ∀ x y : Fin p,
        sumNat (List.finRange p) (fun z => sumNat (List.finRange p) (fun u => sumNat (List.finRange p) (fun v => sumNat (List.finRange p) (fun w =>
          if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
          then 1 else 0)))) = 2 * p - 1 := hper_xy
    unfold sumFin
    rw [sumNat_congr _ (fun x _ => by
      rw [sumNat_congr _ (fun y _ => hper_xy' x y), sumNat_const, List.length_finRange]),
      sumNat_const, List.length_finRange, ← Nat.mul_assoc, Nat.pow_two]
  -- Match both AP_3 and AP_4 to hcount!
  have hap3_eq : apCountFinAb G 3 A =
      sumFin p (fun x => sumFin p (fun y => sumFin p (fun z =>
        sumFin p (fun u => sumFin p (fun v => sumFin p (fun w =>
          if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
          then 1 else 0)))))) := by
    unfold apCountFinAb
    rw [fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun x _ => sumNat_congr _ (fun y _ => sumNat_congr _ (fun z _ => ?_)))
    rw [fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun u _ => sumNat_congr _ (fun v _ => sumNat_congr _ (fun w _ => ?_)))
    have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    rw [hfr3]; simp only [List.foldr_cons, List.foldr_nil, Nat.mul_one]
    rw [hcoord_jd x y z u v w 0, hcoord_jd x y z u v w 1, hcoord_jd x y z u v w 2]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.mod_eq_of_lt z.isLt]
    by_cases hcond : z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
    · obtain ⟨c0, c1, c2⟩ := (h3_iff x y z u v w).mpr hcond
      simp only [c2, ↓reduceIte]; simp only [c1, ↓reduceIte]; simp only [c0, ↓reduceIte]; simp only [hcond, and_self, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      by_cases c0 : z.val = (x.val * y.val) % p
      · by_cases c1 : (z.val + w.val) % p = ((x.val + u.val) * (y.val + v.val)) % p
        · have c2 : (z.val + 2 * w.val) % p ≠ ((x.val + 2 * u.val) * (y.val + 2 * v.val)) % p :=
            fun hc2 => hcond ((h3_iff x y z u v w).mp ⟨c0, c1, hc2⟩)
          simp only [c2, ↓reduceIte, Nat.mul_zero]
        · simp only [c1, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]
      · simp only [c0, ↓reduceIte, Nat.zero_mul]
  have hap4_eq : apCountFinAb G 4 A =
      sumFin p (fun x => sumFin p (fun y => sumFin p (fun z =>
        sumFin p (fun u => sumFin p (fun v => sumFin p (fun w =>
          if z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
          then 1 else 0)))))) := by
    unfold apCountFinAb
    rw [fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun x _ => sumNat_congr _ (fun y _ => sumNat_congr _ (fun z _ => ?_)))
    rw [fp3_sumFin_split p hp0]
    refine sumNat_congr _ (fun u _ => sumNat_congr _ (fun v _ => sumNat_congr _ (fun w _ => ?_)))
    have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    rw [hfr4]; simp only [List.foldr_cons, List.foldr_nil, Nat.mul_one]
    rw [hcoord_jd x y z u v w 0, hcoord_jd x y z u v w 1, hcoord_jd x y z u v w 2, hcoord_jd x y z u v w 3]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.mod_eq_of_lt z.isLt]
    by_cases hcond : z.val = (x.val * y.val) % p ∧ w.val = (x.val * v.val + u.val * y.val) % p ∧ (u.val * v.val) % p = 0
    · obtain ⟨c0, c1, c2⟩ := (h3_iff x y z u v w).mpr hcond
      have c3 := h4_auto x y z u v w hcond.1 hcond.2.1 hcond.2.2
      simp only [c3, ↓reduceIte]; simp only [c2, ↓reduceIte]; simp only [c1, ↓reduceIte]; simp only [c0, ↓reduceIte]; simp only [hcond, and_self, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      by_cases c0 : z.val = (x.val * y.val) % p
      · by_cases c1 : (z.val + w.val) % p = ((x.val + u.val) * (y.val + v.val)) % p
        · have c2 : (z.val + 2 * w.val) % p ≠ ((x.val + 2 * u.val) * (y.val + 2 * v.val)) % p :=
            fun hc2 => hcond ((h3_iff x y z u v w).mp ⟨c0, c1, hc2⟩)
          simp only [c2, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]
        · simp only [c1, ↓reduceIte, Nat.zero_mul, Nat.mul_zero]
      · simp only [c0, ↓reduceIte, Nat.zero_mul]
  exact ⟨hap3_eq.trans hcount, hap4_eq.trans hcount⟩

/-- **Theorem 3D — All-Odd-Prime Heisenberg Graph `A_H = {(x, y, x y)} ⊂ 𝔽_p^3` Master Theorem
    (`heisenberg_graph_all_odd_prime`)**:
    For EVERY odd prime `p ≥ 3`:
    1. Exact cardinality `|A_H| = p^2`,
    2. Exact additive energy `E(A_H) = p^5 + p^4 - p^3`,
    3. Exact centered `U²` energy `gowersUsEnergy (fp3Group p) 2 (p·1_{A_H} - 1) = p^7 * (p - 1)`
       (relative `‖1_{A_H} - 1/p‖_{U²}^4 / α^4 = (p - 1) / p^2 → 0`),
    4. Exact 3-AP & 4-AP counts `AP_3(A_H) = AP_4(A_H) = p^2 * (2p - 1)` (`(2p - 1)×` random!),
    5. Unconditional `U³` explosion `p^9 * (p - 1)^4 ≤ gowersUsEnergy (fp3Group p) 3 (p·1_{A_H} - 1)`
       (relative `‖1_{A_H} - 1/p‖_{U³}^8 / α^8 ≥ (p - 1)^4 / p^3 → ∞`),
    6. And for every prime `p ≥ 5`, direct `k = 4` Generalized von Neumann lower bound
       `((p - 1) * (2p - 1))^8 ≤ p^20 * gowersUsEnergy (fp3Group p) 3 (p·1_{A_H} - 1)`! -/
theorem heisenberg_graph_all_odd_prime (p : Nat) (hp : IsPrime p) (hodd : 3 ≤ p) :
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
    (5 ≤ p → (((p - 1) * (2 * p - 1)) ^ 8 : Nat) ≤ (p ^ 20 : Int) * gowersUsEnergy G 3 f) := by
  have hp0 : 0 < p := by omega
  let G := fp3Group p hp0
  let A := heisGraphInd p hp0
  let f := heisCenteredFn p hp0
  have hcard := heisGraph_card p hp0
  have hener := heisGraph_energy p hp
  have hu2 := heisGraph_centered_u2 p hp
  have ⟨hap3, hap4⟩ := heisGraph_ap3_and_ap4 p hp hodd
  -- Part 5: U³ explosion from h = G.zero slice via weyl_differencing_all_d at s = 2!
  have hu3_slice : ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) ≤ gowersUsEnergy G 3 f := by
    rw [gowersUsEnergy_succ_eq_sum_deriv]
    have hmem : gowersUsEnergy G 2 (multDerivFinAb G f G.zero) ≤
        sumFinInt (p ^ 3) (fun h => gowersUsEnergy G 2 (multDerivFinAb G f h)) :=
      sumInt_mem_le (List.mem_finRange G.zero) (fun h _ => gowersUsEnergy_nonneg G 1 _)
    have hweyl := weyl_differencing_all_d G (multDerivFinAb G f G.zero) 2 (by decide)
    -- Compute ∑_x (Δ_0 f)(x) = ∑_x f(x)^2 = p^3 * (p - 1)!
    have hsum_sq : sumFinInt (p ^ 3) (multDerivFinAb G f G.zero) = ((p ^ 3 * (p - 1) : Nat) : Int) := by
      have hpt : ∀ x ∈ List.finRange (p ^ 3),
          multDerivFinAb G f G.zero x = ((p : Int) ^ 2 - 2 * (p : Int)) * (A x : Int) + 1 := by
        intro x _; unfold multDerivFinAb; rw [G.add_zero]
        dsimp only [f, heisCenteredFn, A, heisGraphInd]
        by_cases h : (fp3Z p hp0 x).val = ((fp3X p hp0 x).val * (fp3Y p hp0 x).val) % p
        · simp only [h, ↓reduceIte, Int.ofNat_one]; grind
        · simp only [h, ↓reduceIte, Int.ofNat_zero]; grind
      unfold sumFinInt
      rw [sumInt_congr _ hpt, sumInt_add, sumInt_mul_left, ← sumInt_ofNat, sumInt_const, List.length_finRange, Int.mul_one]
      change ((p : Int) ^ 2 - 2 * (p : Int)) * (sumFin (p ^ 3) A : Int) + ((p ^ 3 : Nat) : Int) = _
      rw [hcard, Int.natCast_mul, Int.ofNat_sub (by omega : 1 ≤ p)]
      have hp2 : ((p ^ 2 : Nat) : Int) = (p : Int) * (p : Int) := by rw [Nat.pow_two, Int.natCast_mul]
      have hp3 : ((p ^ 3 : Nat) : Int) = (p : Int) * (p : Int) * (p : Int) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natCast_mul]
      rw [hp2, hp3]; grind
    rw [hsum_sq] at hweyl
    have hpow4 : (((p ^ 3 * (p - 1) : Nat) : Int)) ^ 4 = ((p ^ 3 : Nat) : Int) * ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) := by
      have hnat : (p ^ 3 * (p - 1)) ^ 4 = p ^ 3 * (p ^ 9 * (p - 1) ^ 4) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      have hc := congrArg (fun k : Nat => (k : Int)) hnat
      simp only [Int.natCast_mul, Int.natCast_pow] at hc ⊢; exact hc
    have hexp : 2 ^ 2 - 2 - 1 = 1 := rfl
    change (((p ^ 3 * (p - 1) : Nat) : Int)) ^ 4 ≤ (((p ^ 3) ^ 1 : Nat) : Int) * gowersUsEnergy G 2 (multDerivFinAb G f G.zero) at hweyl
    rw [Nat.pow_one, hpow4] at hweyl
    have hp3_pos : (0 : Int) < ((p ^ 3 : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos hp0)
    have hcancel : ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) ≤ gowersUsEnergy G 2 (multDerivFinAb G f G.zero) := by
      by_cases hle : ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) ≤ gowersUsEnergy G 2 (multDerivFinAb G f G.zero)
      · exact hle
      · exfalso
        have hlt : gowersUsEnergy G 2 (multDerivFinAb G f G.zero) < ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) := by omega
        have hpos_d := Int.mul_pos hp3_pos (by omega : 0 < ((p ^ 9 * (p - 1) ^ 4 : Nat) : Int) - gowersUsEnergy G 2 (multDerivFinAb G f G.zero))
        rw [Int.mul_sub] at hpos_d; omega
    exact Int.le_trans hcancel hmem
  -- Part 6: For every prime p ≥ 5, invoke gvn_ap_all_k_finab at k = 4 on (A, A, A, f)!
  have hu3_gvn : 5 ≤ p → (((p - 1) * (2 * p - 1)) ^ 8 : Nat) ≤ (p ^ 20 : Int) * gowersUsEnergy G 3 f := by
    intro hp5
    let fs : Fin 4 → Fin (p ^ 3) → Int := fun j x =>
      if j.val < 3 then (A x : Int) else f x
    have hbd : ∀ (j : Fin 4), j.val + 1 < 4 → ∀ x, -(1 : Int) ≤ fs j x ∧ fs j x ≤ 1 := by
      intro j hj x; dsimp only [fs]
      have hlt : j.val < 3 := by omega
      simp only [hlt, ↓reduceIte]
      dsimp only [A, heisGraphInd]
      by_cases h : (fp3Z p hp0 x).val = ((fp3X p hp0 x).val * (fp3Y p hp0 x).val) % p <;>
        simp only [h, ↓reduceIte] <;> decide
    have hgvn := gvn_ap_all_k_finab G 4 (by decide)
      (fun m hm1 hm2 => fp3_hasInvMul_of_prime p hp m hm1 (by omega)) fs hbd
    -- Evaluate linFormSum G (apLinFormList 4 fs) = p * AP_4(A) - AP_3(A) = p^2 * (p - 1) * (2p - 1)!
    have hT4 : linFormSum G (apLinFormList 4 fs) = ((p ^ 2 * ((p - 1) * (2 * p - 1)) : Nat) : Int) := by
      have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
      have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
      have hpt : ∀ x d : Fin (p ^ 3),
          (apLinFormList 4 fs).foldr (fun q acc => q.2 (G.add x (finAbMul G q.1 d)) * acc) 1 =
          (p : Int) * (((List.finRange 4).foldr (fun j acc => A (G.add x (finAbMul G j.val d)) * acc) 1 : Nat) : Int) -
          (((List.finRange 3).foldr (fun j acc => A (G.add x (finAbMul G j.val d)) * acc) 1 : Nat) : Int) := by
        intro x d; unfold apLinFormList
        rw [hfr4, hfr3]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.mul_one, Nat.mul_one]
        dsimp only [fs, f, heisCenteredFn, A]
        have h0 : (0 : Nat) < 3 := by decide
        have h1 : (1 : Nat) < 3 := by decide
        have h2 : (2 : Nat) < 3 := by decide
        have h3 : ¬((3 : Nat) < 3) := by decide
        simp only [h0, h1, h2, h3, ↓reduceIte, Int.natCast_mul]; grind
      unfold linFormSum sumFinInt
      rw [sumInt_congr _ (fun x _ => sumInt_congr _ (fun d _ => hpt x d))]
      rw [sumInt_congr _ (fun x _ => by rw [sumInt_sub, sumInt_mul_left])]
      rw [sumInt_sub, sumInt_mul_left]
      have h4_cast : sumInt (List.finRange (p ^ 3)) (fun x => sumInt (List.finRange (p ^ 3)) (fun d =>
          (((List.finRange 4).foldr (fun j acc => A (G.add x (finAbMul G j.val d)) * acc) 1 : Nat) : Int))) =
          (apCountFinAb G 4 A : Int) := by
        unfold apCountFinAb sumFin
        rw [sumInt_ofNat]; exact sumInt_congr _ (fun x _ => (sumInt_ofNat _ _).symm)
      have h3_cast : sumInt (List.finRange (p ^ 3)) (fun x => sumInt (List.finRange (p ^ 3)) (fun d =>
          (((List.finRange 3).foldr (fun j acc => A (G.add x (finAbMul G j.val d)) * acc) 1 : Nat) : Int))) =
          (apCountFinAb G 3 A : Int) := by
        unfold apCountFinAb sumFin
        rw [sumInt_ofNat]; exact sumInt_congr _ (fun x _ => (sumInt_ofNat _ _).symm)
      rw [h4_cast, h3_cast, hap4, hap3]
      have hnat : p * (p ^ 2 * (2 * p - 1)) - p ^ 2 * (2 * p - 1) = p ^ 2 * ((p - 1) * (2 * p - 1)) := by
        have h1 : p * (p ^ 2 * (2 * p - 1)) = p ^ 2 * (p * (2 * p - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ 2), Nat.mul_assoc]
        rw [h1, ← Nat.mul_sub_left_distrib]
        congr 1; rw [Nat.sub_mul, Nat.one_mul]
      have hle : p ^ 2 * (2 * p - 1) ≤ p * (p ^ 2 * (2 * p - 1)) := by
        calc p ^ 2 * (2 * p - 1) = 1 * (p ^ 2 * (2 * p - 1)) := (Nat.one_mul _).symm
          _ ≤ p * (p ^ 2 * (2 * p - 1)) := Nat.mul_le_mul_right _ (by omega)
      rw [← Int.natCast_mul, ← Int.ofNat_sub hle, hnat]
    have hfs3 : fs ⟨3, by decide⟩ = f := by funext x; dsimp only [fs]; rfl
    change (linFormSum G (apLinFormList 4 fs)) ^ 8 ≤ (((p ^ 3) ^ 12 : Nat) : Int) * gowersUsEnergy G 3 (fs ⟨3, by decide⟩) at hgvn
    rw [hT4, hfs3] at hgvn
    have hL_pow : (((p ^ 2 * ((p - 1) * (2 * p - 1)) : Nat) : Int)) ^ 8 =
        ((p ^ 16 : Nat) : Int) * ((((p - 1) * (2 * p - 1)) ^ 8 : Nat) : Int) := by
      have hnat : (p ^ 2 * ((p - 1) * (2 * p - 1))) ^ 8 = p ^ 16 * ((p - 1) * (2 * p - 1)) ^ 8 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hc := congrArg (fun k : Nat => (k : Int)) hnat
      simp only [Int.natCast_mul, Int.natCast_pow] at hc ⊢; exact hc
    have hR_pow : (((p ^ 3) ^ 12 : Nat) : Int) = ((p ^ 16 : Nat) : Int) * ((p ^ 20 : Nat) : Int) := by
      have hnat : (p ^ 3) ^ 12 = p ^ 16 * p ^ 20 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      have hc := congrArg (fun k : Nat => (k : Int)) hnat
      rw [Int.natCast_mul] at hc; exact hc
    rw [hL_pow, hR_pow, Int.mul_assoc] at hgvn
    have hp16_pos : (0 : Int) < ((p ^ 16 : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos hp0)
    have hcast20 : (p : Int) ^ 20 = ((p ^ 20 : Nat) : Int) := (Int.natCast_pow p 20).symm
    rw [hcast20]
    by_cases hle : ((((p - 1) * (2 * p - 1)) ^ 8 : Nat) : Int) ≤ ((p ^ 20 : Nat) : Int) * gowersUsEnergy G 3 f
    · exact hle
    · exfalso
      have hpos_d := Int.mul_pos hp16_pos (by omega : 0 < ((((p - 1) * (2 * p - 1)) ^ 8 : Nat) : Int) - ((p ^ 20 : Nat) : Int) * gowersUsEnergy G 3 f)
      rw [Int.mul_sub] at hpos_d; omega
  exact ⟨hcard, hener, hu2, hap3, hap4, hu3_slice, hu3_gvn⟩

/-! ## Section 5: All-Odd-Prime Cubic Hessian Law & Exact `Z7` (`ℤ[ζ₇]`) `k = 5` `U³`-vs-`U⁴` Separation -/

/-- All-integer cubic 3rd-difference Hessian law:
    `Δ_{h1, h2, h3}(x^3) = x^3 - (x+h1)^3 - (x+h2)^3 - (x+h3)^3 + (x+h1+h2)^3 + (x+h1+h3)^3 + (x+h2+h3)^3 - (x+h1+h2+h3)^3 = -6 h1 h2 h3`! -/
theorem cubic_third_diff_int (x h1 h2 h3 : Int) :
    x ^ 3 - (x + h1) ^ 3 - (x + h2) ^ 3 - (x + h3) ^ 3 +
      (x + h1 + h2) ^ 3 + (x + h1 + h3) ^ 3 + (x + h2 + h3) ^ 3 - (x + h1 + h2 + h3) ^ 3 =
    -(6 * h1 * h2 * h3) := by
  grind

/-- All-integer cubic 4th-difference vanishing and 5-AP 4th-difference identity:
    `x^3 - 4(x+d)^3 + 6(x+2d)^3 - 4(x+3d)^3 + (x+4d)^3 = 0`! -/
theorem cubic_fourth_diff_and_ap5_int (x d h1 h2 h3 h4 : Int) :
    ((x ^ 3 - (x + h1) ^ 3 - (x + h2) ^ 3 - (x + h3) ^ 3 +
      (x + h1 + h2) ^ 3 + (x + h1 + h3) ^ 3 + (x + h2 + h3) ^ 3 - (x + h1 + h2 + h3) ^ 3) -
     ((x + h4) ^ 3 - (x + h4 + h1) ^ 3 - (x + h4 + h2) ^ 3 - (x + h4 + h3) ^ 3 +
      (x + h4 + h1 + h2) ^ 3 + (x + h4 + h1 + h3) ^ 3 + (x + h4 + h2 + h3) ^ 3 - (x + h4 + h1 + h2 + h3) ^ 3) = 0) ∧
    (x ^ 3 - 4 * (x + d) ^ 3 + 6 * (x + 2 * d) ^ 3 - 4 * (x + 3 * d) ^ 3 + (x + 4 * d) ^ 3 = 0) := by
  constructor <;> grind

/-- Exact cyclotomic integer ring `ℤ[ζ₇] = ℤ[X] / (1 + X + X^2 + X^3 + X^4 + X^5 + X^6)`
    represented canonically by 6 integer coordinates `c0 + c1 ζ₇ + c2 ζ₇^2 + c3 ζ₇^3 + c4 ζ₇^4 + c5 ζ₇^5`
    (with `ζ₇^6 = -1 - ζ₇ - ζ₇^2 - ζ₇^3 - ζ₇^4 - ζ₇^5`). Zero floats, zero axioms! -/
structure Z7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  deriving DecidableEq

namespace Z7

def zero : Z7 := ⟨0, 0, 0, 0, 0, 0⟩
def one : Z7 := ⟨1, 0, 0, 0, 0, 0⟩
def ofInt (n : Int) : Z7 := ⟨n, 0, 0, 0, 0, 0⟩

def add (x y : Z7) : Z7 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5⟩

def ofSeven (r0 r1 r2 r3 r4 r5 r6 : Int) : Z7 :=
  ⟨r0 - r6, r1 - r6, r2 - r6, r3 - r6, r4 - r6, r5 - r6⟩

def mul (x y : Z7) : Z7 :=
  let r0 := x.c0 * y.c0 + x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2
  let r1 := x.c0 * y.c1 + x.c1 * y.c0 + x.c3 * y.c5 + x.c4 * y.c4 + x.c5 * y.c3
  let r2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c4 * y.c5 + x.c5 * y.c4
  let r3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + x.c5 * y.c5
  let r4 := x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0
  let r5 := x.c0 * y.c5 + x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 + x.c5 * y.c0
  let r6 := x.c1 * y.c5 + x.c2 * y.c4 + x.c3 * y.c3 + x.c4 * y.c2 + x.c5 * y.c1
  ofSeven r0 r1 r2 r3 r4 r5 r6

def conj (x : Z7) : Z7 :=
  ofSeven x.c0 0 x.c5 x.c4 x.c3 x.c2 x.c1

def zeta (k : Nat) : Z7 :=
  match k % 7 with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1⟩

def sumList {α : Type} : List α → (α → Z7) → Z7
  | [], _ => zero
  | a :: t, f => add (f a) (sumList t f)

theorem add_assoc (x y z : Z7) : add (add x y) z = add x (add y z) := by
  rcases x with ⟨_, _, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _, _⟩; rcases z with ⟨_, _, _, _, _, _⟩
  unfold add; dsimp only; congr 1 <;> omega

theorem add_zero (x : Z7) : add x zero = x := by
  rcases x with ⟨_, _, _, _, _, _⟩; unfold add zero; dsimp only; congr 1 <;> omega

theorem sumList_const {α : Type} (l : List α) :
    sumList l (fun _ => one) = ofInt (l.length : Int) := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_add, Int.ofNat_one]
    unfold add one ofInt; dsimp only; congr 1 <;> omega

theorem sumList_congr {α : Type} (l : List α) {f g : α → Z7} (h : ∀ x ∈ l, f x = g x) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem zeta_add (a b : Nat) : mul (zeta a) (zeta b) = zeta (a + b) := by
  have hmod : ∀ k : Nat, zeta k = zeta (k % 7) := fun k => by unfold zeta; rw [Nat.mod_mod]
  rw [hmod a, hmod b, hmod (a + b), Nat.add_mod]
  have ha : a % 7 < 7 := Nat.mod_lt a (by decide)
  have hb : b % 7 < 7 := Nat.mod_lt b (by decide)
  match a % 7, ha, b % 7, hb with
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl | 0, _, 3, _ => rfl | 0, _, 4, _ => rfl | 0, _, 5, _ => rfl | 0, _, 6, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl | 1, _, 3, _ => rfl | 1, _, 4, _ => rfl | 1, _, 5, _ => rfl | 1, _, 6, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl | 2, _, 3, _ => rfl | 2, _, 4, _ => rfl | 2, _, 5, _ => rfl | 2, _, 6, _ => rfl
  | 3, _, 0, _ => rfl | 3, _, 1, _ => rfl | 3, _, 2, _ => rfl | 3, _, 3, _ => rfl | 3, _, 4, _ => rfl | 3, _, 5, _ => rfl | 3, _, 6, _ => rfl
  | 4, _, 0, _ => rfl | 4, _, 1, _ => rfl | 4, _, 2, _ => rfl | 4, _, 3, _ => rfl | 4, _, 4, _ => rfl | 4, _, 5, _ => rfl | 4, _, 6, _ => rfl
  | 5, _, 0, _ => rfl | 5, _, 1, _ => rfl | 5, _, 2, _ => rfl | 5, _, 3, _ => rfl | 5, _, 4, _ => rfl | 5, _, 5, _ => rfl | 5, _, 6, _ => rfl
  | 6, _, 0, _ => rfl | 6, _, 1, _ => rfl | 6, _, 2, _ => rfl | 6, _, 3, _ => rfl | 6, _, 4, _ => rfl | 6, _, 5, _ => rfl | 6, _, 6, _ => rfl

theorem conj_zeta (k : Nat) : conj (zeta k) = zeta (6 * k) := by
  have hmod : ∀ m : Nat, zeta m = zeta (m % 7) := fun m => by unfold zeta; rw [Nat.mod_mod]
  rw [hmod k, hmod (6 * k), Nat.mul_mod]
  have hk : k % 7 < 7 := Nat.mod_lt k (by decide)
  match k % 7, hk with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl

end Z7

/-- Exact `𝔽₇` cubic phase `φ_7(x) = ζ₇^{x^3}`. -/
def cubicPhaseF7 (x : Fin 7) : Z7 := Z7.zeta (x.val ^ 3)

/-- Exact `Z7` Gowers `U^s` cube product on `𝔽₇`. -/
def cubeProdF7 (φ : Fin 7 → Z7) : Fin 7 → List (Fin 7) → Z7
  | x, [] => φ x
  | x, h :: hs => Z7.mul (cubeProdF7 φ x hs) (Z7.conj (cubeProdF7 φ ⟨(x.val + h.val) % 7, Nat.mod_lt _ (by decide)⟩ hs))

/-- Exact `Z7` unnormalized Gowers `U^s` cube sum on `𝔽₇`. -/
def gowersUsF7 (s : Nat) (φ : Fin 7 → Z7) : Z7 :=
  Z7.sumList (allFinTuples 7 s) (fun hs => Z7.sumList (List.finRange 7) (fun x => cubeProdF7 φ x hs))

/-- Exact 5-AP 4th-difference correlation `∑_{x, d ∈ 𝔽₇} φ(x) conj(φ(x+d))^4 φ(x+2d)^6 conj(φ(x+3d))^4 φ(x+4d)`. -/
def ap5QuarticCorrF7 (φ : Fin 7 → Z7) : Z7 :=
  Z7.sumList (List.finRange 7) (fun x =>
    Z7.sumList (List.finRange 7) (fun d =>
      let p0 := φ x
      let p1 := Z7.conj (φ ⟨(x.val + d.val) % 7, Nat.mod_lt _ (by decide)⟩)
      let p2 := φ ⟨(x.val + 2 * d.val) % 7, Nat.mod_lt _ (by decide)⟩
      let p3 := Z7.conj (φ ⟨(x.val + 3 * d.val) % 7, Nat.mod_lt _ (by decide)⟩)
      let p4 := φ ⟨(x.val + 4 * d.val) % 7, Nat.mod_lt _ (by decide)⟩
      let pow4 := fun z => Z7.mul (Z7.mul z z) (Z7.mul z z)
      let pow6 := fun z => Z7.mul (pow4 z) (Z7.mul z z)
      Z7.mul p0 (Z7.mul (pow4 p1) (Z7.mul (pow6 p2) (Z7.mul (pow4 p3) p4)))))

/-- **Theorem 3E — Pure-Kernel Exact `Z7` (`ℤ[ζ₇]`) Cubic-Phase `U³`-Blindness vs `U⁴`-Control
    (`cubic_phase_f7_u3_vs_u4_separation`)**:
    For the cubic phase `φ_7(x) = ζ₇^{x^3}` on `𝔽₇`, certified 100% in the Lean kernel (`0 native_decide`):
    1. `U²(φ_7) = 91` (`91 / 343 = 13 / 49 < 1`),
    2. `U³(φ_7) = 637` (`637 / 2401 = 13 / 49 < 1`, strictly `U³`-blind!),
    3. `U⁴(φ_7) = 16807 = 7^5` (`16807 / 16807 = 1`, exact `U⁴` detection!),
    4. Exact 5-AP 4th-difference correlation `= 49 = 7^2` (`100%` 5-AP alignment)! -/
theorem cubic_phase_f7_u3_vs_u4_separation :
    gowersUsF7 2 cubicPhaseF7 = Z7.ofInt 91 ∧
    gowersUsF7 3 cubicPhaseF7 = Z7.ofInt 637 ∧
    gowersUsF7 4 cubicPhaseF7 = Z7.ofInt 16807 ∧
    ap5QuarticCorrF7 cubicPhaseF7 = Z7.ofInt 49 := by
  -- Express cubeProdF7 cubicPhaseF7 x hs as Z7.zeta of the iterated mod-7 difference for instant algebraic U³ & U⁴!
  let iterDiff7 : Fin 7 → List (Fin 7) → Nat := fun x hs =>
    hs.foldr (fun h g => fun y => (g y + 6 * g ⟨(y.val + h.val) % 7, Nat.mod_lt _ (by decide)⟩) % 7)
      (fun y => y.val ^ 3 % 7) x
  have hcube_eq : ∀ (hs : List (Fin 7)) (x : Fin 7),
      cubeProdF7 cubicPhaseF7 x hs = Z7.zeta (iterDiff7 x hs) := by
    intro hs; induction hs with
    | nil =>
      intro x; unfold cubeProdF7 cubicPhaseF7
      dsimp only [iterDiff7, List.foldr_nil]
      unfold Z7.zeta; rw [Nat.mod_mod]
    | cons h t ih =>
      intro x; unfold cubeProdF7
      rw [ih x, ih ⟨(x.val + h.val) % 7, Nat.mod_lt _ (by decide)⟩, Z7.conj_zeta, Z7.zeta_add]
      dsimp only [iterDiff7, List.foldr_cons]
      unfold Z7.zeta; rw [Nat.mod_mod]
  -- Exact U² = 91 (7^3 = 343 terms, instant pure kernel!)
  have hU2 : gowersUsF7 2 cubicPhaseF7 = Z7.ofInt 91 := by decide +kernel
  -- Exact U³ = 637: first show iterDiff7 x [h1, h2, h3] = (h1 * h2 * h3) % 7 (since -6 ≡ 1 mod 7), independent of x!
  have h3_indep : ∀ x h1 h2 h3 : Fin 7,
      cubeProdF7 cubicPhaseF7 x [h1, h2, h3] = Z7.zeta (h1.val * h2.val * h3.val) := by
    intro x h1 h2 h3
    rw [hcube_eq]
    have hcheck : ∀ a b c d : Fin 7,
        Z7.zeta (iterDiff7 a [b, c, d]) = Z7.zeta (b.val * c.val * d.val) := by decide +kernel
    exact hcheck x h1 h2 h3
  have hU3 : gowersUsF7 3 cubicPhaseF7 = Z7.ofInt 637 := by
    unfold gowersUsF7
    have hinner : ∀ hs ∈ allFinTuples 7 3,
        Z7.sumList (List.finRange 7) (fun x => cubeProdF7 cubicPhaseF7 x hs) =
        match hs with
        | [h1, h2, h3] => Z7.mul (Z7.ofInt 7) (Z7.zeta (h1.val * h2.val * h3.val))
        | _ => Z7.zero := by
      intro hs hhs
      have hlen : hs.length = 3 := by
        have haux : ∀ (k : Nat) (l : List (Fin 7)), l ∈ allFinTuples 7 k → l.length = k := by
          intro k; induction k with
          | zero => intro l hl; simp only [allFinTuples, List.mem_singleton] at hl; rw [hl]; rfl
          | succ k ihk =>
            intro l hl; unfold allFinTuples at hl
            obtain ⟨h, _, hm⟩ := List.mem_flatMap.mp hl
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
            simp only [List.length_cons, ihk t ht]
        exact haux 3 hs hhs
      match hs, hlen with
      | [h1, h2, h3], _ =>
        have hpt : ∀ x ∈ List.finRange 7, cubeProdF7 cubicPhaseF7 x [h1, h2, h3] = Z7.zeta (h1.val * h2.val * h3.val) :=
          fun x _ => h3_indep x h1 h2 h3
        rw [Z7.sumList_congr _ hpt]
        have h7 : ∀ z : Z7, Z7.sumList (List.finRange 7) (fun _ => z) = Z7.mul (Z7.ofInt 7) z := by
          intro z; rcases z with ⟨c0, c1, c2, c3, c4, c5⟩
          have hfr7 : List.finRange 7 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
              ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide
          rw [hfr7]
          simp only [Z7.sumList, Z7.add, Z7.zero, Z7.mul, Z7.ofSeven, Z7.ofInt]
          congr 1 <;> omega
        exact h7 _
    rw [Z7.sumList_congr _ hinner]
    decide +kernel
  -- Exact U⁴ = 16807: cubeProdF7 x [h1, h2, h3, h4] = Z7.one for ALL x, h1, h2, h3, h4 (instant via h3_indep)!
  have hU4 : gowersUsF7 4 cubicPhaseF7 = Z7.ofInt 16807 := by
    have h4_one : ∀ x h1 h2 h3 h4 : Fin 7, cubeProdF7 cubicPhaseF7 x [h1, h2, h3, h4] = Z7.one := by
      intro x h1 h2 h3 h4
      change Z7.mul (cubeProdF7 cubicPhaseF7 x [h2, h3, h4])
        (Z7.conj (cubeProdF7 cubicPhaseF7 ⟨(x.val + h1.val) % 7, Nat.mod_lt _ (by decide)⟩ [h2, h3, h4])) = Z7.one
      rw [h3_indep x h2 h3 h4, h3_indep _ h2 h3 h4, Z7.conj_zeta, Z7.zeta_add]
      have h7 : (h2.val * h3.val * h4.val + 6 * (h2.val * h3.val * h4.val)) % 7 = 0 := by omega
      unfold Z7.zeta; rw [h7]; rfl
    have hlen4 : ∀ hs ∈ allFinTuples 7 4, hs.length = 4 := by
      have haux : ∀ (k : Nat) (l : List (Fin 7)), l ∈ allFinTuples 7 k → l.length = k := by
        intro k; induction k with
        | zero => intro l hl; simp only [allFinTuples, List.mem_singleton] at hl; rw [hl]; rfl
        | succ k ihk =>
          intro l hl; unfold allFinTuples at hl
          obtain ⟨h, _, hm⟩ := List.mem_flatMap.mp hl
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
          simp only [List.length_cons, ihk t ht]
      exact haux 4
    unfold gowersUsF7
    have hinner : ∀ hs ∈ allFinTuples 7 4,
        Z7.sumList (List.finRange 7) (fun x => cubeProdF7 cubicPhaseF7 x hs) = Z7.ofInt 7 := by
      intro hs hhs
      have hlen := hlen4 hs hhs
      match hs, hlen with
      | [h1, h2, h3, h4], _ =>
        rw [Z7.sumList_congr _ (fun x _ => h4_one x h1 h2 h3 h4), Z7.sumList_const, List.length_finRange]; rfl
    rw [Z7.sumList_congr _ hinner]
    have hconst7 : ∀ l : List (List (Fin 7)),
        Z7.sumList l (fun _ => Z7.ofInt 7) = Z7.ofInt (7 * (l.length : Int)) := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih =>
        simp only [Z7.sumList, ih, List.length_cons, Int.natCast_add, Int.ofNat_one]
        unfold Z7.add Z7.ofInt; dsimp only; congr 1 <;> omega
    rw [hconst7, allFinTuples_length]; rfl
  -- Exact 5-AP 4th-difference correlation = 49 (49 terms, instant pure kernel!)
  have hAP5 : ap5QuarticCorrF7 cubicPhaseF7 = Z7.ofInt 49 := by decide +kernel
  exact ⟨hU2, hU3, hU4, hAP5⟩

end Wave8Apex

