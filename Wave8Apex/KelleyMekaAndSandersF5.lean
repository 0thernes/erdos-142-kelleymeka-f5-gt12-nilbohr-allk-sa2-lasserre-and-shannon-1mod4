import Wave8Apex.Core

/-!
# Wave8Apex.KelleyMekaAndSandersF5 — Pillar 1: Zero-Fourier Kelley–Meka Sifting,
  Sharp Rademacher Khintchine, All-Group Croot–Sisask `L^{2m}`, Exact `Z[ζ₅]` Fourier
  Analysis on `𝔽₅ⁿ`, Chang's Spectral Theorem, and Sanders (2012) Quasipolynomial
  Bogolyubov–Ruzsa over `𝔽₅ⁿ`

Zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`).
-/

namespace Wave8Apex

/-! ## Section 1: Exact Physical-Space Convolution, Correlation, and Spectral Positivity -/

def convInt {N : Nat} (G : FinAbGroup N) (f g : Fin N → Int) (z : Fin N) : Int :=
  sumFinInt N (fun x => f x * g (G.sub z x))

def corrInt {N : Nat} (G : FinAbGroup N) (f g : Fin N → Int) (d : Fin N) : Int :=
  sumFinInt N (fun x => f x * g (G.add x d))

def corrNat {N : Nat} (G : FinAbGroup N) (f g : Fin N → Nat) (d : Fin N) : Nat :=
  sumFin N (fun x => f x * g (G.add x d))

def convNat {N : Nat} (G : FinAbGroup N) (f g : Fin N → Nat) (z : Fin N) : Nat :=
  sumFin N (fun x => f x * g (G.sub z x))

theorem corrInt_ofNat {N : Nat} (G : FinAbGroup N) (f g : Fin N → Nat) (d : Fin N) :
    (corrNat G f g d : Int) = corrInt G (fun x => (f x : Int)) (fun x => (g x : Int)) d := by
  unfold corrNat corrInt sumFin sumFinInt
  rw [sumInt_ofNat]
  refine sumInt_congr _ (fun x _ => ?_)
  exact Int.natCast_mul (f x) (g (G.add x d))

/-- All `k`-tuples of elements of `Fin N`. -/
def tupleList (N : Nat) : Nat → List (List (Fin N))
  | 0 => [[]]
  | k + 1 => (List.finRange N).flatMap (fun a => (tupleList N k).map (fun u => a :: u))

/-- Product `∏_{u_i ∈ u} f(b + u_i)` over a tuple `u`. -/
def shiftProd {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (b : Fin N) : List (Fin N) → Int
  | [] => 1
  | a :: u => f (G.add b a) * shiftProd G f b u

/-- Negated-shift product `∏_{u_i ∈ u} f(b - u_i)`. -/
def negShiftProd {N : Nat} (G : FinAbGroup N) (f : Fin N → Int) (b : Fin N) : List (Fin N) → Int
  | [] => 1
  | a :: u => f (G.sub b a) * negShiftProd G f b u

def fiberCorr {N : Nat} (G : FinAbGroup N) (w f : Fin N → Int) (u : List (Fin N)) : Int :=
  sumFinInt N (fun b => w b * shiftProd G f b u)

def fiberConv {N : Nat} (G : FinAbGroup N) (w f : Fin N → Int) (u : List (Fin N)) : Int :=
  sumFinInt N (fun b => w b * negShiftProd G f b u)

private theorem shiftProd_neg_eq_negShiftProd {N : Nat} (G : FinAbGroup N)
    (f : Fin N → Int) (b : Fin N) (u : List (Fin N)) :
    shiftProd G f b (u.map G.neg) = negShiftProd G f b u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, shiftProd, negShiftProd, ih, FinAbGroup.sub]

private theorem fiberCorr_neg_eq_fiberConv {N : Nat} (G : FinAbGroup N)
    (w f : Fin N → Int) (u : List (Fin N)) :
    fiberCorr G w f (u.map G.neg) = fiberConv G w f u := by
  unfold fiberCorr fiberConv sumFinInt
  exact sumInt_congr _ (fun b _ => by rw [shiftProd_neg_eq_negShiftProd])

private theorem sum_tupleList_neg {N : Nat} (G : FinAbGroup N) :
    ∀ (k : Nat) (F : List (Fin N) → Int),
      sumInt (tupleList N k) (fun u => F (u.map G.neg)) = sumInt (tupleList N k) F
  | 0, F => by simp [tupleList, sumInt]
  | k + 1, F => by
    simp only [tupleList, sumInt_flatMap, sumInt_map]
    have hinner : ∀ a : Fin N,
        sumInt (tupleList N k) (fun u => F (G.neg a :: u.map G.neg)) =
        sumInt (tupleList N k) (fun u => F (G.neg a :: u)) := fun a =>
      sum_tupleList_neg G k (fun u => F (G.neg a :: u))
    have h1 : sumInt (List.finRange N) (fun a => sumInt (tupleList N k) (fun u => F ((a :: u).map G.neg))) =
        sumInt (List.finRange N) (fun a => sumInt (tupleList N k) (fun u => F (G.neg a :: u))) :=
      sumInt_congr _ (fun a _ => hinner a)
    rw [h1]
    exact G.sumFinInt_neg_reindex (fun a => sumInt (tupleList N k) (fun u => F (a :: u)))

private theorem sum_tupleList_shiftProd_pair {N : Nat} (G : FinAbGroup N)
    (f : Fin N → Int) (b₁ b₂ : Fin N) :
    ∀ k : Nat,
      sumInt (tupleList N k) (fun u => shiftProd G f b₁ u * shiftProd G f b₂ u) =
      (corrInt G f f (G.sub b₂ b₁)) ^ k
  | 0 => by simp [tupleList, sumInt, shiftProd]
  | k + 1 => by
    simp only [tupleList, sumInt_flatMap, sumInt_map, shiftProd]
    have hstep : ∀ a : Fin N,
        sumInt (tupleList N k) (fun u =>
          (f (G.add b₁ a) * shiftProd G f b₁ u) * (f (G.add b₂ a) * shiftProd G f b₂ u)) =
        (f (G.add b₁ a) * f (G.add b₂ a)) *
          sumInt (tupleList N k) (fun u => shiftProd G f b₁ u * shiftProd G f b₂ u) := by
      intro a
      rw [← sumInt_mul_left]
      exact sumInt_congr _ (fun u _ => by grind)
    rw [sumInt_congr _ (fun a _ => hstep a), sum_tupleList_shiftProd_pair G f b₁ b₂ k,
        sumInt_mul_right]
    have hshift :
        sumFinInt N (fun a => f (G.add b₁ a) * f (G.add b₂ a)) =
        corrInt G f f (G.sub b₂ b₁) := by
      unfold corrInt
      have hre : sumFinInt N (fun a => f (G.add b₁ a) * f (G.add b₂ a)) =
          sumFinInt N (fun a => f (G.add a b₁) * f (G.add (G.add a b₁) (G.sub b₂ b₁))) := by
        unfold sumFinInt
        refine sumInt_congr _ (fun a _ => ?_)
        have h1 : G.add b₁ a = G.add a b₁ := G.add_comm b₁ a
        have h2 : G.add (G.add a b₁) (G.sub b₂ b₁) = G.add b₂ a := by
          unfold FinAbGroup.sub
          rw [G.add_assoc, G.add_comm b₁ (G.add b₂ (G.neg b₁)), G.add_assoc b₂, G.neg_add,
              G.add_zero, G.add_comm]
        rw [h1, h2]
      rw [hre]
      exact G.sumFinInt_translate b₁ (fun x => f x * f (G.add x (G.sub b₂ b₁)))
    change sumFinInt N (fun a => f (G.add b₁ a) * f (G.add b₂ a)) * _ = _
    rw [hshift, Int.pow_succ, Int.mul_comm]

private theorem sum_tupleList_conv_pair {N : Nat} (G : FinAbGroup N)
    (f : Fin N → Int) (b₁ b₂ : Fin N) :
    ∀ k : Nat,
      sumInt (tupleList N k) (fun u => shiftProd G f b₁ u * negShiftProd G f b₂ u) =
      (convInt G f f (G.add b₁ b₂)) ^ k
  | 0 => by simp [tupleList, sumInt, shiftProd, negShiftProd]
  | k + 1 => by
    simp only [tupleList, sumInt_flatMap, sumInt_map, shiftProd, negShiftProd]
    have hstep : ∀ a : Fin N,
        sumInt (tupleList N k) (fun u =>
          (f (G.add b₁ a) * shiftProd G f b₁ u) * (f (G.sub b₂ a) * negShiftProd G f b₂ u)) =
        (f (G.add b₁ a) * f (G.sub b₂ a)) *
          sumInt (tupleList N k) (fun u => shiftProd G f b₁ u * negShiftProd G f b₂ u) := by
      intro a
      rw [← sumInt_mul_left]
      exact sumInt_congr _ (fun u _ => by grind)
    rw [sumInt_congr _ (fun a _ => hstep a), sum_tupleList_conv_pair G f b₁ b₂ k,
        sumInt_mul_right]
    have hshift :
        sumFinInt N (fun a => f (G.add b₁ a) * f (G.sub b₂ a)) =
        convInt G f f (G.add b₁ b₂) := by
      unfold convInt
      have hre : sumFinInt N (fun a => f (G.add b₁ a) * f (G.sub b₂ a)) =
          sumFinInt N (fun a => f (G.add a b₁) * f (G.sub (G.add b₁ b₂) (G.add a b₁))) := by
        unfold sumFinInt
        refine sumInt_congr _ (fun a _ => ?_)
        have h1 : G.add b₁ a = G.add a b₁ := G.add_comm b₁ a
        have h2 : G.sub (G.add b₁ b₂) (G.add a b₁) = G.sub b₂ a := by
          unfold FinAbGroup.sub
          rw [G.neg_add_distrib, G.add_comm (G.neg a) (G.neg b₁), ← G.add_assoc,
              G.add_comm b₁ b₂, G.add_assoc b₂ b₁ (G.neg b₁), G.add_neg, G.add_zero]
        rw [h1, h2]
      rw [hre]
      exact G.sumFinInt_translate b₁ (fun x => f x * f (G.sub (G.add b₁ b₂) x))
    change sumFinInt N (fun a => f (G.add b₁ a) * f (G.sub b₂ a)) * _ = _
    rw [hshift, Int.pow_succ, Int.mul_comm]

/-- **Exact Localized Kelley–Meka Fiber-Square Identity** (for ALL `G, w, f, k`):
    `∑_d (w ∘ w)(d) * (f ∘ f)(d)^k = ∑_{u ∈ G^k} (∑_b w(b) ∏ f(b + u_j))^2`. -/
theorem km_weighted_corr_sum_eq_sq {N : Nat} (G : FinAbGroup N)
    (w f : Fin N → Int) (k : Nat) :
    sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k) =
    sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2) := by
  have hR : sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2) =
      sumFinInt N (fun b₁ => sumFinInt N (fun b₂ =>
        w b₁ * w b₂ * (corrInt G f f (G.sub b₂ b₁)) ^ k)) := by
    have hexp : ∀ u : List (Fin N),
        (fiberCorr G w f u) ^ 2 =
        sumFinInt N (fun b₁ => sumFinInt N (fun b₂ =>
          (w b₁ * w b₂) * (shiftProd G f b₁ u * shiftProd G f b₂ u))) := by
      intro u
      unfold fiberCorr sumFinInt
      have hsq : (sumInt (List.finRange N) (fun b => w b * shiftProd G f b u)) ^ 2 =
          sumInt (List.finRange N) (fun b₁ =>
            (w b₁ * shiftProd G f b₁ u) *
              sumInt (List.finRange N) (fun b₂ => w b₂ * shiftProd G f b₂ u)) := by
        rw [sumInt_mul_right]; grind
      rw [hsq]
      refine sumInt_congr _ (fun b₁ _ => ?_)
      rw [← sumInt_mul_left]
      exact sumInt_congr _ (fun b₂ _ => by grind)
    rw [sumInt_congr _ (fun u _ => hexp u)]
    unfold sumFinInt
    rw [sumInt_swap]
    refine sumInt_congr _ (fun b₁ _ => ?_)
    rw [sumInt_swap]
    refine sumInt_congr _ (fun b₂ _ => ?_)
    rw [sumInt_mul_left, sum_tupleList_shiftProd_pair]
  rw [hR]
  have hL : sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k) =
      sumFinInt N (fun b₁ => sumFinInt N (fun d =>
        w b₁ * w (G.add b₁ d) * (corrInt G f f d) ^ k)) := by
    have h1 : sumInt (List.finRange N) (fun d =>
        sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.add b₁ d)) * (corrInt G f f d) ^ k) =
        sumInt (List.finRange N) (fun d =>
          sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.add b₁ d) * (corrInt G f f d) ^ k)) :=
      sumInt_congr _ (fun d _ => (sumInt_mul_right _ _ _).symm)
    change sumInt (List.finRange N) (fun d =>
        sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.add b₁ d)) * (corrInt G f f d) ^ k) =
        sumInt (List.finRange N) (fun b₁ =>
          sumInt (List.finRange N) (fun d => w b₁ * w (G.add b₁ d) * (corrInt G f f d) ^ k))
    rw [h1, sumInt_swap]
  rw [hL]
  unfold sumFinInt
  refine sumInt_congr _ (fun b₁ _ => ?_)
  change sumFinInt N (fun d => w b₁ * w (G.add b₁ d) * (corrInt G f f d) ^ k) =
      sumFinInt N (fun b₂ => w b₁ * w b₂ * (corrInt G f f (G.sub b₂ b₁)) ^ k)
  have hre : sumFinInt N (fun b₂ => w b₁ * w b₂ * (corrInt G f f (G.sub b₂ b₁)) ^ k) =
      sumFinInt N (fun d => w b₁ * w (G.add d b₁) * (corrInt G f f (G.sub (G.add d b₁) b₁)) ^ k) :=
    (G.sumFinInt_translate b₁ (fun b₂ => w b₁ * w b₂ * (corrInt G f f (G.sub b₂ b₁)) ^ k)).symm
  rw [hre]
  unfold sumFinInt
  refine sumInt_congr _ (fun d _ => ?_)
  have h1 : G.add d b₁ = G.add b₁ d := G.add_comm d b₁
  have h2 : G.sub (G.add d b₁) b₁ = d := G.add_neg_cancel_right d b₁
  rw [h2, h1]

/-- **Localized Weighted Spectral Positivity (ALL `k`, EVEN AND ODD!)**:
    `0 ≤ ∑_d (w ∘ w)(d) * (f ∘ f)(d)^k` for every finite abelian group `G`, weight `w`,
    function `f : G → ℤ`, and exponent `k ≥ 0`. -/
theorem km_weighted_spectral_positivity_all_k {N : Nat} (G : FinAbGroup N)
    (w f : Fin N → Int) (k : Nat) :
    0 ≤ sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k) := by
  rw [km_weighted_corr_sum_eq_sq]
  exact sumInt_nonneg _ (fun _ _ => int_sq_nonneg _)

/-- **Localized Kelley–Meka Convolution-to-Correlation Bound (ALL `G, w, f, k`)**:
    `(∑_z (w * w)(z) (f * f)(z)^k)^2 ≤ (∑_d (w ∘ w)(d) (f ∘ f)(d)^k)^2`. -/
theorem km_weighted_conv_sq_le_corr_sq {N : Nat} (G : FinAbGroup N)
    (w f : Fin N → Int) (k : Nat) :
    (sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k)) ^ 2 ≤
    (sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k)) ^ 2 := by
  have hconv :
      sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k) =
      sumInt (tupleList N k) (fun u => fiberCorr G w f u * fiberConv G w f u) := by
    have hR : sumInt (tupleList N k) (fun u => fiberCorr G w f u * fiberConv G w f u) =
        sumFinInt N (fun b₁ => sumFinInt N (fun b₂ =>
          w b₁ * w b₂ * (convInt G f f (G.add b₁ b₂)) ^ k)) := by
      have hexp : ∀ u : List (Fin N),
          fiberCorr G w f u * fiberConv G w f u =
          sumFinInt N (fun b₁ => sumFinInt N (fun b₂ =>
            (w b₁ * w b₂) * (shiftProd G f b₁ u * negShiftProd G f b₂ u))) := by
        intro u
        unfold fiberCorr fiberConv sumFinInt
        rw [← sumInt_mul_right]
        refine sumInt_congr _ (fun b₁ _ => ?_)
        rw [← sumInt_mul_left]
        exact sumInt_congr _ (fun b₂ _ => by grind)
      rw [sumInt_congr _ (fun u _ => hexp u)]
      unfold sumFinInt
      rw [sumInt_swap]
      refine sumInt_congr _ (fun b₁ _ => ?_)
      rw [sumInt_swap]
      refine sumInt_congr _ (fun b₂ _ => ?_)
      rw [sumInt_mul_left, sum_tupleList_conv_pair]
    rw [hR]
    have hL : sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k) =
        sumFinInt N (fun b₁ => sumFinInt N (fun z =>
          w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k)) := by
      have h1 : sumInt (List.finRange N) (fun z =>
          sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.sub z b₁)) * (convInt G f f z) ^ k) =
          sumInt (List.finRange N) (fun z =>
            sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k)) :=
        sumInt_congr _ (fun z _ => (sumInt_mul_right _ _ _).symm)
      change sumInt (List.finRange N) (fun z =>
          sumInt (List.finRange N) (fun b₁ => w b₁ * w (G.sub z b₁)) * (convInt G f f z) ^ k) =
          sumInt (List.finRange N) (fun b₁ =>
            sumInt (List.finRange N) (fun z => w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k))
      rw [h1, sumInt_swap]
    rw [hL]
    unfold sumFinInt
    refine sumInt_congr _ (fun b₁ _ => ?_)
    change sumFinInt N (fun z => w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k) =
        sumFinInt N (fun b₂ => w b₁ * w b₂ * (convInt G f f (G.add b₁ b₂)) ^ k)
    have hre : sumFinInt N (fun z => w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k) =
        sumFinInt N (fun b₂ => w b₁ * w (G.sub (G.add b₂ b₁) b₁) * (convInt G f f (G.add b₂ b₁)) ^ k) :=
      (G.sumFinInt_translate b₁ (fun z => w b₁ * w (G.sub z b₁) * (convInt G f f z) ^ k)).symm
    rw [hre]
    unfold sumFinInt
    refine sumInt_congr _ (fun b₂ _ => ?_)
    have h1 : G.sub (G.add b₂ b₁) b₁ = b₂ := G.add_neg_cancel_right b₂ b₁
    have h2 : G.add b₂ b₁ = G.add b₁ b₂ := G.add_comm b₂ b₁
    rw [h1, h2]
  rw [hconv, km_weighted_corr_sum_eq_sq]
  have hcs := cauchy_schwarz_int (tupleList N k) (fiberCorr G w f) (fiberConv G w f)
  have hsym : sumInt (tupleList N k) (fun u => (fiberConv G w f u) ^ 2) =
      sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2) := by
    have h1 : sumInt (tupleList N k) (fun u => (fiberConv G w f u) ^ 2) =
        sumInt (tupleList N k) (fun u => (fiberCorr G w f (u.map G.neg)) ^ 2) :=
      sumInt_congr _ (fun u _ => by rw [fiberCorr_neg_eq_fiberConv])
    rw [h1]
    exact sum_tupleList_neg G k (fun u => (fiberCorr G w f u) ^ 2)
  rw [hsym] at hcs
  have hsq : sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2) *
      sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2) =
      (sumInt (tupleList N k) (fun u => (fiberCorr G w f u) ^ 2)) ^ 2 := by grind
  rw [hsq] at hcs
  exact hcs

/-- Signed localized Kelley–Meka convolution-to-correlation inequality (ALL `G, w, f, k`). -/
theorem km_weighted_conv_le_corr {N : Nat} (G : FinAbGroup N)
    (w f : Fin N → Int) (k : Nat) :
    -(sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k)) ≤
      sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k) ∧
    sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k) ≤
      sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k) := by
  have hsq := km_weighted_conv_sq_le_corr_sq G w f k
  have hnn := km_weighted_spectral_positivity_all_k G w f k
  let X := sumFinInt N (fun z => convInt G w w z * (convInt G f f z) ^ k)
  let Y := sumFinInt N (fun d => corrInt G w w d * (corrInt G f f d) ^ k)
  change -Y ≤ X ∧ X ≤ Y
  change X ^ 2 ≤ Y ^ 2 at hsq
  change 0 ≤ Y at hnn
  constructor
  · by_cases h : -Y ≤ X
    · exact h
    · exfalso
      have hpos : 0 < (-X - Y) * (-X + Y) := Int.mul_pos (by omega) (by omega)
      grind
  · by_cases h : X ≤ Y
    · exact h
    · exfalso
      have hpos : 0 < (X - Y) * (X + Y) := Int.mul_pos (by omega) (by omega)
      grind

private theorem convInt_one {N : Nat} (G : FinAbGroup N) (z : Fin N) :
    convInt G (fun _ => 1) (fun _ => 1) z = (N : Int) := by
  unfold convInt sumFinInt
  have h1 : sumInt (List.finRange N) (fun _ => (1 : Int) * 1) =
      sumInt (List.finRange N) (fun _ => 1) := sumInt_congr _ (fun _ _ => by decide)
  rw [h1, sumInt_const, List.length_finRange, Int.mul_one]

private theorem corrInt_one {N : Nat} (G : FinAbGroup N) (d : Fin N) :
    corrInt G (fun _ => 1) (fun _ => 1) d = (N : Int) := by
  unfold corrInt sumFinInt
  have h1 : sumInt (List.finRange N) (fun _ => (1 : Int) * 1) =
      sumInt (List.finRange N) (fun _ => 1) := sumInt_congr _ (fun _ _ => by decide)
  rw [h1, sumInt_const, List.length_finRange, Int.mul_one]

/-- **Global Spectral Positivity (ALL `G, f, k`, EVEN AND ODD!)**: `0 ≤ ∑_d (f ∘ f)(d)^k`. -/
theorem km_global_spectral_positivity_all_k {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (f : Fin N → Int) (k : Nat) :
    0 ≤ sumFinInt N (fun d => (corrInt G f f d) ^ k) := by
  have h := km_weighted_spectral_positivity_all_k G (fun _ => 1) f k
  have hmul : sumFinInt N (fun d => corrInt G (fun _ => 1) (fun _ => 1) d * (corrInt G f f d) ^ k) =
      (N : Int) * sumFinInt N (fun d => (corrInt G f f d) ^ k) := by
    unfold sumFinInt
    rw [← sumInt_mul_left]
    exact sumInt_congr _ (fun d _ => by rw [corrInt_one])
  rw [hmul] at h
  by_cases h0 : 0 ≤ sumFinInt N (fun d => (corrInt G f f d) ^ k)
  · exact h0
  · exfalso
    have hneg : 0 < (N : Int) * (-(sumFinInt N (fun d => (corrInt G f f d) ^ k))) :=
      Int.mul_pos (by omega) (by omega)
    grind

/-- **Global Kelley–Meka Convolution-to-Correlation Bound (ALL `G, f, k`)**:
    `|∑_z (f * f)(z)^k| ≤ ∑_d (f ∘ f)(d)^k`. -/
theorem km_global_conv_le_corr {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (f : Fin N → Int) (k : Nat) :
    -(sumFinInt N (fun d => (corrInt G f f d) ^ k)) ≤
      sumFinInt N (fun z => (convInt G f f z) ^ k) ∧
    sumFinInt N (fun z => (convInt G f f z) ^ k) ≤
      sumFinInt N (fun d => (corrInt G f f d) ^ k) := by
  have h := km_weighted_conv_le_corr G (fun _ => 1) f k
  have hL : sumFinInt N (fun z => convInt G (fun _ => 1) (fun _ => 1) z * (convInt G f f z) ^ k) =
      (N : Int) * sumFinInt N (fun z => (convInt G f f z) ^ k) := by
    unfold sumFinInt; rw [← sumInt_mul_left]
    exact sumInt_congr _ (fun z _ => by rw [convInt_one])
  have hR : sumFinInt N (fun d => corrInt G (fun _ => 1) (fun _ => 1) d * (corrInt G f f d) ^ k) =
      (N : Int) * sumFinInt N (fun d => (corrInt G f f d) ^ k) := by
    unfold sumFinInt; rw [← sumInt_mul_left]
    exact sumInt_congr _ (fun d _ => by rw [corrInt_one])
  rw [hL, hR] at h
  have hNpos : (0 : Int) < (N : Int) := by omega
  constructor
  · by_cases hok : -(sumFinInt N (fun d => (corrInt G f f d) ^ k)) ≤
        sumFinInt N (fun z => (convInt G f f z) ^ k)
    · exact hok
    · exfalso
      have : 0 < (N : Int) * (-(sumFinInt N (fun d => (corrInt G f f d) ^ k)) -
          sumFinInt N (fun z => (convInt G f f z) ^ k)) := Int.mul_pos hNpos (by omega)
      grind
  · by_cases hok : sumFinInt N (fun z => (convInt G f f z) ^ k) ≤
        sumFinInt N (fun d => (corrInt G f f d) ^ k)
    · exact hok
    · exfalso
      have : 0 < (N : Int) * (sumFinInt N (fun z => (convInt G f f z) ^ k) -
          sumFinInt N (fun d => (corrInt G f f d) ^ k)) := Int.mul_pos hNpos (by omega)
      grind

/-! ## Section 2: Exact Binomial Theorem and Kelley–Meka Exponential Unbalancing -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0 := by
  intro n; induction n with
  | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    intro k hk; cases k with
    | zero => omega
    | succ k' => simp only [choose, ih (k := k') (by omega), ih (k := k' + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (by omega : n < n + 1)]

theorem fact_choose : ∀ n k : Nat, k ≤ n →
    choose n k * (fact k * fact (n - k)) = fact n := by
  intro n; induction n with
  | zero =>
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [choose, fact]
    | succ k' =>
      by_cases hle : k' + 1 ≤ n
      · have ih1 := ih k' (by omega)
        have ih2 := ih (k' + 1) hle
        have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k' + 1) = n - k' := by omega
        rw [hsub2, choose]
        have hf1 : fact (k' + 1) = (k' + 1) * fact k' := rfl
        have hf2 : fact (n - k') = (n - k') * fact (n - (k' + 1)) := by
          conv => lhs; rw [hsub]
          simp only [fact]; rw [← hsub]
        have hfn : fact (n + 1) = (n + 1) * fact n := rfl
        rw [hfn]
        calc (choose n k' + choose n (k' + 1)) * (fact (k' + 1) * fact (n - k'))
            = choose n k' * (fact (k' + 1) * fact (n - k')) +
              choose n (k' + 1) * (fact (k' + 1) * fact (n - k')) := Nat.add_mul _ _ _
          _ = (k' + 1) * (choose n k' * (fact k' * fact (n - k'))) +
              (n - k') * (choose n (k' + 1) * (fact (k' + 1) * fact (n - (k' + 1)))) := by
              rw [hf1]; conv => lhs; arg 2; rw [hf2]
              grind
          _ = (k' + 1) * fact n + (n - k') * fact n := by rw [ih1, ih2]
          _ = ((k' + 1) + (n - k')) * fact n := (Nat.add_mul _ _ _).symm
          _ = (n + 1) * fact n := by congr 1; omega
      · have heq : k' = n := by omega
        subst heq
        simp only [choose_self, Nat.sub_self, fact, Nat.one_mul, Nat.mul_one]

/-- Exact binomial expansion over `Int`. -/
theorem int_binomial_expansion (a b : Int) :
    ∀ n : Nat,
      (a + b) ^ n =
        sumInt (List.finRange (n + 1)) (fun j => (choose n j.val : Int) * a ^ (n - j.val) * b ^ j.val) := by
  intro n
  induction n with
  | zero =>
    have hfr1 : List.finRange 1 = [(⟨0, by decide⟩ : Fin 1)] := rfl
    rw [hfr1]
    simp [sumInt, choose]
  | succ n ih =>
    have hrange : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        sumInt (List.finRange (m + 1)) g =
          g ⟨0, Nat.zero_lt_succ m⟩ +
          sumInt (List.finRange m) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro m g
      have hfr : List.finRange (m + 1) = ⟨0, Nat.zero_lt_succ m⟩ ::
          (List.finRange m).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
        List.finRange_succ
      rw [hfr, sumInt, sumInt_map]
    have hlast : ∀ (m : Nat) (g : Fin (m + 1) → Int),
        sumInt (List.finRange (m + 1)) g =
        sumInt (List.finRange m) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        g ⟨m, Nat.lt_succ_self m⟩ := by
      intro m g
      rw [List.finRange_succ_last, sumInt_append, sumInt_map]
      simp [sumInt]; rfl
    rw [Int.pow_succ, ih, Int.mul_add]
    have ha :
        sumInt (List.finRange (n + 1)) (fun j => (choose n j.val : Int) * a ^ (n - j.val) * b ^ j.val) * a =
        a ^ (n + 1) + sumInt (List.finRange n) (fun i =>
          (choose n (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) := by
      rw [hrange n, Int.add_mul]
      have h0 : ((choose n 0 : Int) * a ^ (n - 0) * b ^ 0) * a = a ^ (n + 1) := by
        simp [choose, Int.pow_succ]
      rw [h0, ← sumInt_mul_right]
      congr 1
      refine sumInt_congr _ (fun i _ => ?_)
      have hsub : (n - (i.val + 1)).succ = n - i.val := by omega
      calc (choose n (i.val + 1) : Int) * a ^ (n - (i.val + 1)) * b ^ (i.val + 1) * a
          = (choose n (i.val + 1) : Int) * (a ^ (n - (i.val + 1)) * a) * b ^ (i.val + 1) := by grind
        _ = (choose n (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1) := by
            rw [← Int.pow_succ, hsub]
    have hb :
        sumInt (List.finRange (n + 1)) (fun j => (choose n j.val : Int) * a ^ (n - j.val) * b ^ j.val) * b =
        sumInt (List.finRange n) (fun i =>
          (choose n i.val : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) + b ^ (n + 1) := by
      rw [hlast n, Int.add_mul, ← sumInt_mul_right]
      have h1 : ((choose n n : Int) * a ^ (n - n) * b ^ n) * b = b ^ (n + 1) := by
        rw [choose_self, Nat.sub_self, Int.pow_zero, Int.pow_succ]; grind
      rw [h1]
      congr 1
      refine sumInt_congr _ (fun i _ => ?_)
      rw [Int.pow_succ]; grind
    rw [ha, hb]
    have hR :
        sumInt (List.finRange (n + 2)) (fun j =>
          (choose (n + 1) j.val : Int) * a ^ (n + 1 - j.val) * b ^ j.val) =
        a ^ (n + 1) +
        sumInt (List.finRange n) (fun i =>
          (choose (n + 1) (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) +
        b ^ (n + 1) := by
      rw [hrange (n + 1), hlast n]
      have h0 : (choose (n + 1) 0 : Int) * a ^ (n + 1 - 0) * b ^ 0 = a ^ (n + 1) := by
        simp [choose]
      have hl : (choose (n + 1) (n + 1) : Int) * a ^ (n + 1 - (n + 1)) * b ^ (n + 1) = b ^ (n + 1) := by
        rw [choose_self, Nat.sub_self, Int.pow_zero]; grind
      rw [h0, hl]
      have hmid :
          sumInt (List.finRange n) (fun i =>
            (choose (n + 1) (i.val + 1) : Int) * a ^ (n + 1 - (i.val + 1)) * b ^ (i.val + 1)) =
          sumInt (List.finRange n) (fun i =>
            (choose (n + 1) (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) :=
        sumInt_congr _ (fun i _ => by rw [Nat.succ_sub_succ])
      rw [hmid]; omega
    rw [hR]
    have hmerge :
        sumInt (List.finRange n) (fun i =>
          (choose n (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) +
        sumInt (List.finRange n) (fun i =>
          (choose n i.val : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) =
        sumInt (List.finRange n) (fun i =>
          (choose (n + 1) (i.val + 1) : Int) * a ^ (n - i.val) * b ^ (i.val + 1)) := by
      rw [← sumInt_add]
      refine sumInt_congr _ (fun i _ => ?_)
      simp only [choose]
      have hcast : ((choose n i.val + choose n (i.val + 1) : Nat) : Int) =
          (choose n i.val : Int) + (choose n (i.val + 1) : Int) := by omega
      rw [hcast]; grind
    omega

/-- **Exact Pure-`Nat` Binomial Lower Bound for Kelley–Meka Unbalancing (`∀ m ≥ 1`)**:
    `choose (8m) (2m) * 8^(7m) ≥ 9^(8m)` (i.e., `C(8m, 2m) * 8^{-m} ≥ (9/8)^{8m}`). -/
theorem choose_8m_2m_ge : ∀ m : Nat, 1 ≤ m →
    9 ^ (8 * m) ≤ choose (8 * m) (2 * m) * 8 ^ (7 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      let k := m' + 1
      change 9 ^ (8 * (k + 1)) ≤ choose (8 * (k + 1)) (2 * (k + 1)) * 8 ^ (7 * (k + 1))
      have hk : 1 ≤ k := by omega
      have ih' : 9 ^ (8 * k) ≤ choose (8 * k) (2 * k) * 8 ^ (7 * k) := ih hk
      have hstep_ratio :
          choose (8 * (k + 1)) (2 * (k + 1)) *
            ((2 * k + 2) * (2 * k + 1) * (6 * k + 6) * (6 * k + 5) *
             (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) =
          choose (8 * k) (2 * k) *
            ((8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
             (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1)) := by
        have h1 := fact_choose (8 * (k + 1)) (2 * (k + 1)) (by omega)
        have h2 := fact_choose (8 * k) (2 * k) (by omega)
        have hsub1 : 8 * (k + 1) - 2 * (k + 1) = 6 * k + 6 := by omega
        have hsub2 : 8 * k - 2 * k = 6 * k := by omega
        rw [hsub1] at h1; rw [hsub2] at h2
        have hf8 : fact (8 * (k + 1)) =
            (8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
            (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1) * fact (8 * k) := by
          have : 8 * (k + 1) = 8 * k + 8 := by omega
          rw [this]; simp only [fact]; grind
        have hf2 : fact (2 * (k + 1)) =
            (2 * k + 2) * (2 * k + 1) * fact (2 * k) := by
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [this]; simp only [fact]; grind
        have hf6 : fact (6 * k + 6) =
            (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) *
            (6 * k + 2) * (6 * k + 1) * fact (6 * k) := by
          simp only [fact]; grind
        rw [hf8, hf2, hf6] at h1
        have hpos : 0 < fact (2 * k) * fact (6 * k) :=
          Nat.mul_pos (fact_pos _) (fact_pos _)
        have hmul :
            (choose (8 * (k + 1)) (2 * (k + 1)) *
              ((2 * k + 2) * (2 * k + 1) * (6 * k + 6) * (6 * k + 5) *
               (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1))) *
            (fact (2 * k) * fact (6 * k)) =
            (choose (8 * k) (2 * k) *
              ((8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
               (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1))) *
            (fact (2 * k) * fact (6 * k)) := by
          calc _ = choose (8 * (k + 1)) (2 * (k + 1)) *
                  (((2 * k + 2) * (2 * k + 1) * fact (2 * k)) *
                   ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) *
                    (6 * k + 2) * (6 * k + 1) * fact (6 * k))) := by grind
            _ = (8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
                (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1) * fact (8 * k) := h1
            _ = (8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
                (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1) *
                (choose (8 * k) (2 * k) * (fact (2 * k) * fact (6 * k))) := by rw [← h2]
            _ = _ := by grind
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hfac :
          1882384 * ((2 * k + 2) * (2 * k + 1) * (6 * k + 6) * (6 * k + 5) *
            (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) ≤
          46656 * ((8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
            (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1)) := by
        have f8 : 4 * (2 * k + 2) ≤ 8 * k + 8 := by omega
        have f7 : 4 * (2 * k + 1) ≤ 8 * k + 7 := by omega
        have f6 : 7 * (6 * k + 6) ≤ 6 * (8 * k + 6) := by omega
        have f5 : 7 * (6 * k + 5) ≤ 6 * (8 * k + 5) := by omega
        have f4 : 7 * (6 * k + 4) ≤ 6 * (8 * k + 4) := by omega
        have f3 : 7 * (6 * k + 3) ≤ 6 * (8 * k + 3) := by omega
        have f2 : 7 * (6 * k + 2) ≤ 6 * (8 * k + 2) := by omega
        have f1 : 7 * (6 * k + 1) ≤ 6 * (8 * k + 1) := by omega
        have p12 := Nat.mul_le_mul f8 f7
        have p34 := Nat.mul_le_mul f6 f5
        have p56 := Nat.mul_le_mul f4 f3
        have p78 := Nat.mul_le_mul f2 f1
        have p14 := Nat.mul_le_mul p12 p34
        have p58 := Nat.mul_le_mul p56 p78
        have pall := Nat.mul_le_mul p14 p58
        have hL : 1882384 * ((2 * k + 2) * (2 * k + 1) * (6 * k + 6) * (6 * k + 5) *
            (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) =
            (4 * (2 * k + 2) * (4 * (2 * k + 1)) * (7 * (6 * k + 6) * (7 * (6 * k + 5)))) *
            (7 * (6 * k + 4) * (7 * (6 * k + 3)) * (7 * (6 * k + 2) * (7 * (6 * k + 1)))) := by grind
        have hR : 46656 * ((8 * k + 8) * (8 * k + 7) * (8 * k + 6) * (8 * k + 5) *
            (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1)) =
            ((8 * k + 8) * (8 * k + 7) * (6 * (8 * k + 6) * (6 * (8 * k + 5)))) *
            (6 * (8 * k + 4) * (6 * (8 * k + 3)) * (6 * (8 * k + 2) * (6 * (8 * k + 1)))) := by grind
        rw [hL, hR]; exact pall
      let D := (2 * k + 2) * (2 * k + 1) * (6 * k + 6) * (6 * k + 5) *
          (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)
      have hDpos : 0 < D := by
        dsimp only [D]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega)
      have hch_step : 1882384 * choose (8 * k) (2 * k) ≤ 46656 * choose (8 * (k + 1)) (2 * (k + 1)) := by
        have hmul := Nat.mul_le_mul_left (choose (8 * k) (2 * k)) hfac
        have h1 : (46656 * choose (8 * (k + 1)) (2 * (k + 1))) * D =
            choose (8 * k) (2 * k) * (46656 * ((8 * k + 8) * (8 * k + 7) * (8 * k + 6) *
            (8 * k + 5) * (8 * k + 4) * (8 * k + 3) * (8 * k + 2) * (8 * k + 1))) := by
          have := congrArg (fun x => 46656 * x) hstep_ratio
          dsimp only [D]; grind
        have h2 : (1882384 * choose (8 * k) (2 * k)) * D =
            choose (8 * k) (2 * k) * (1882384 * D) := by grind
        have hleD : (1882384 * choose (8 * k) (2 * k)) * D ≤ (46656 * choose (8 * (k + 1)) (2 * (k + 1))) * D := by
          rw [h2, h1]; exact hmul
        exact Nat.le_of_mul_le_mul_right hleD hDpos
      have hconst : 46656 * 9 ^ 8 ≤ 1882384 * 8 ^ 7 := by
        have h92 : 9 ^ 2 = 81 := by decide
        have h94 : 9 ^ 4 = 81 * 81 := by rw [show (4 : Nat) = 2 + 2 by rfl, Nat.pow_add, h92]
        have h98 : 9 ^ 8 = (81 * 81) * (81 * 81) := by rw [show (8 : Nat) = 4 + 4 by rfl, Nat.pow_add, h94]
        have h83 : 8 ^ 3 = 512 := by decide
        have h86 : 8 ^ 6 = 512 * 512 := by rw [show (6 : Nat) = 3 + 3 by rfl, Nat.pow_add, h83]
        have h87 : 8 ^ 7 = (512 * 512) * 8 := by rw [Nat.pow_succ, h86]
        rw [h98, h87]; omega
      have hpow9 : 9 ^ (8 * (k + 1)) = 9 ^ 8 * 9 ^ (8 * k) := by
        have : 8 * (k + 1) = 8 + 8 * k := by omega
        rw [this, Nat.pow_add]
      have hpow8 : 8 ^ (7 * (k + 1)) = 8 ^ 7 * 8 ^ (7 * k) := by
        have : 7 * (k + 1) = 7 + 7 * k := by omega
        rw [this, Nat.pow_add]
      rw [hpow9, hpow8]
      have hfinal : 46656 * (9 ^ 8 * 9 ^ (8 * k)) ≤
          46656 * (choose (8 * (k + 1)) (2 * (k + 1)) * (8 ^ 7 * 8 ^ (7 * k))) := by
        calc 46656 * (9 ^ 8 * 9 ^ (8 * k))
            = (46656 * 9 ^ 8) * 9 ^ (8 * k) := by grind
          _ ≤ (1882384 * 8 ^ 7) * (choose (8 * k) (2 * k) * 8 ^ (7 * k)) :=
              Nat.mul_le_mul hconst ih'
          _ = (1882384 * choose (8 * k) (2 * k)) * (8 ^ 7 * 8 ^ (7 * k)) := by grind
          _ ≤ (46656 * choose (8 * (k + 1)) (2 * (k + 1))) * (8 ^ 7 * 8 ^ (7 * k)) :=
              Nat.mul_le_mul_right _ hch_step
          _ = 46656 * (choose (8 * (k + 1)) (2 * (k + 1)) * (8 ^ 7 * 8 ^ (7 * k))) := by grind
      exact Nat.le_of_mul_le_mul_left hfinal (by decide : 0 < 46656)

/-- A subset `A : Fin N → Nat` (`0/1` indicator) is 3-AP-free in `G` if `x + y = 2z` forces `x = y = z`. -/
def Is3APFreeGroup {N : Nat} (G : FinAbGroup N) (A : Fin N → Nat) : Prop :=
  (∀ x, A x = 0 ∨ A x = 1) ∧
  ∀ x y z : Fin N, A x = 1 → A y = 1 → A z = 1 →
    G.add x y = G.add z z → x = y ∧ y = z

/-- Multiplication by 2 is a bijection on any finite abelian group `G` of odd order (or whenever
    an explicit halving map exists). -/
def HasHalving {N : Nat} (G : FinAbGroup N) : Prop :=
  ∃ half : Fin N → Fin N,
    (∀ x, G.add (half x) (half x) = x) ∧ (∀ x, half (G.add x x) = x)

theorem hasHalving_of_odd_cyclic {N : Nat} (hN : 0 < N) (hodd : N % 2 = 1) :
    HasHalving (cyclicGroup N hN) := by
  refine ⟨fun x => ⟨(x.val * ((N + 1) / 2)) % N, Nat.mod_lt _ hN⟩, ?_, ?_⟩
  · intro x; apply Fin.ext
    change ((x.val * ((N + 1) / 2)) % N + (x.val * ((N + 1) / 2)) % N) % N = x.val
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
    have heq : x.val * ((N + 1) / 2) + x.val * ((N + 1) / 2) = x.val * N + x.val := by
      have : x.val * ((N + 1) / 2) + x.val * ((N + 1) / 2) = x.val * (2 * ((N + 1) / 2)) := by grind
      rw [this, h2, Nat.mul_add, Nat.mul_one]
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]
  · intro x; apply Fin.ext
    change (((x.val + x.val) % N) * ((N + 1) / 2)) % N = x.val
    rw [Nat.mod_mul_mod]
    have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
    have heq : (x.val + x.val) * ((N + 1) / 2) = x.val * N + x.val := by
      have : (x.val + x.val) * ((N + 1) / 2) = x.val * (2 * ((N + 1) / 2)) := by grind
      rw [this, h2, Nat.mul_add, Nat.mul_one]
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]

/-- **Unconditional Zero-Fourier Kelley–Meka Exponential Correlation Excess (ALL Groups with Halving)**:
    For ANY finite abelian group `G` of size `N > 0` with halving (in particular all odd-order
    groups `ℤ/Nℤ` and `𝔽₅ⁿ`), ANY 3-AP-free indicator `A` with `|A|² ≥ 2N`, and ANY `m ≥ 1`
    with `2^m |A| ≥ N`:
      `8^(8m) * ∑_{d ∈ G} (N * (1_A ∘ 1_A)(d))^(8m) ≥ 9^(8m) * N * |A|^(16m)`. -/
theorem km_binomial_unbalancing_all_m {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (hHalf : HasHalving G) (A : Fin N → Nat) (h3ap : Is3APFreeGroup G A)
    (m : Nat) (hm : 1 ≤ m)
    (hDense : 2 * N ≤ (sumFin N A) ^ 2)
    (hScale : N ≤ 2 ^ m * sumFin N A) :
    9 ^ (8 * m) * N * (sumFin N A) ^ (16 * m) ≤
    8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) := by
  obtain ⟨half, h2half, hhalf2⟩ := hHalf
  let cardA := sumFin N A
  change 9 ^ (8 * m) * N * cardA ^ (16 * m) ≤ _
  change 2 * N ≤ cardA ^ 2 at hDense
  change N ≤ 2 ^ m * cardA at hScale
  have hA01 : ∀ x, A x = 0 ∨ A x = 1 := h3ap.1
  have hcardA_pos : 0 < cardA := by
    by_cases h0 : cardA = 0
    · rw [h0] at hDense; simp at hDense; omega
    · omega
  -- Define balanced function f(x) = N * A(x) - |A|
  let f : Fin N → Int := fun x => (N : Int) * (A x : Int) - (cardA : Int)
  have hf_sum : sumFinInt N f = 0 := by
    unfold sumFinInt; dsimp only [f]
    rw [sumInt_sub, sumInt_mul_left, sumInt_const, List.length_finRange, ← sumInt_ofNat]
    change (N : Int) * (cardA : Int) - (N : Int) * (cardA : Int) = 0
    omega
  -- Key identity 1: corrInt G f f d = N^2 * corrNat G A A d - N * |A|^2
  have hcorr_id : ∀ d : Fin N,
      (N : Int) * ((N : Int) * (corrNat G A A d : Int)) =
      (N : Int) * (cardA : Int) ^ 2 + corrInt G f f d := by
    intro d
    unfold corrInt sumFinInt; dsimp only [f]
    have hexp : ∀ x : Fin N,
        ((N : Int) * (A x : Int) - (cardA : Int)) *
        ((N : Int) * (A (G.add x d) : Int) - (cardA : Int)) =
        (N : Int) * (N : Int) * ((A x : Int) * (A (G.add x d) : Int)) -
        ((N : Int) * (cardA : Int)) * (A x : Int) -
        ((N : Int) * (cardA : Int)) * (A (G.add x d) : Int) +
        (cardA : Int) ^ 2 := by intro x; grind
    rw [sumInt_congr _ (fun x _ => hexp x), sumInt_add, sumInt_sub, sumInt_sub,
        sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_const, List.length_finRange]
    have h1 : sumInt (List.finRange N) (fun x => (A x : Int)) = (cardA : Int) := by
      rw [← sumInt_ofNat]; rfl
    have h2 : sumInt (List.finRange N) (fun x => (A (G.add x d) : Int)) = (cardA : Int) := by
      change sumFinInt N (fun x => (A (G.add x d) : Int)) = (cardA : Int)
      rw [G.sumFinInt_translate d (fun x => (A x : Int))]
      exact h1
    have h3 : sumInt (List.finRange N) (fun x => (A x : Int) * (A (G.add x d) : Int)) =
        (corrNat G A A d : Int) := by
      rw [corrInt_ofNat]; rfl
    rw [h1, h2, h3]; grind
  -- Key identity 2: convInt G f f z = N^2 * convNat G A A z - N * |A|^2
  have hconv_id : ∀ z : Fin N,
      convInt G f f z = (N : Int) * (N : Int) * (convNat G A A z : Int) - (N : Int) * (cardA : Int) ^ 2 := by
    intro z
    unfold convInt sumFinInt; dsimp only [f]
    have hexp : ∀ x : Fin N,
        ((N : Int) * (A x : Int) - (cardA : Int)) *
        ((N : Int) * (A (G.sub z x) : Int) - (cardA : Int)) =
        (N : Int) * (N : Int) * ((A x : Int) * (A (G.sub z x) : Int)) -
        ((N : Int) * (cardA : Int)) * (A x : Int) -
        ((N : Int) * (cardA : Int)) * (A (G.sub z x) : Int) +
        (cardA : Int) ^ 2 := by intro x; grind
    rw [sumInt_congr _ (fun x _ => hexp x), sumInt_add, sumInt_sub, sumInt_sub,
        sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, sumInt_const, List.length_finRange]
    have h1 : sumInt (List.finRange N) (fun x => (A x : Int)) = (cardA : Int) := by
      rw [← sumInt_ofNat]; rfl
    have h2 : sumInt (List.finRange N) (fun x => (A (G.sub z x) : Int)) = (cardA : Int) := by
      change sumFinInt N (fun x => (A (G.sub z x) : Int)) = (cardA : Int)
      rw [G.sumFinInt_sub_left z (fun x => (A x : Int))]
      exact h1
    have h3 : sumInt (List.finRange N) (fun x => (A x : Int) * (A (G.sub z x) : Int)) =
        (convNat G A A z : Int) := by
      unfold convNat sumFin
      rw [sumInt_ofNat]
      exact sumInt_congr _ (fun x _ => Int.natCast_mul _ _)
    rw [h1, h2, h3]; grind
  -- Key identity 3: for z = 2a with A(a) = 1, convNat G A A (2a) = 1 by 3-AP-freeness!
  have hconv_2a : ∀ a : Fin N, A a = 1 → convNat G A A (G.add a a) = 1 := by
    intro a ha
    unfold convNat sumFin
    have hterm : ∀ x : Fin N,
        A x * A (G.sub (G.add a a) x) = if x = a then 1 else 0 := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        have hsub : G.sub (G.add x x) x = x := G.add_neg_cancel_right x x
        rw [hsub, ha]; simp
      · simp only [hxa, ↓reduceIte]
        rcases hA01 x with hx0 | hx1
        · rw [hx0, Nat.zero_mul]
        · rcases hA01 (G.sub (G.add a a) x) with hy0 | hy1
          · rw [hy0, Nat.mul_zero]
          · exfalso
            have hadd : G.add x (G.sub (G.add a a) x) = G.add a a := by
              unfold FinAbGroup.sub
              rw [G.add_comm x, G.add_assoc, G.neg_add, G.add_zero]
            have heq := h3ap.2 x (G.sub (G.add a a) x) a hx1 hy1 ha hadd
            exact hxa (heq.1.trans heq.2)
    rw [sumNat_congr _ (fun x _ => hterm x)]
    have hdelta : ∀ (l : List (Fin N)), l.Nodup → a ∈ l →
        sumNat l (fun x => if x = a then 1 else 0) = 1 := by
      intro l; induction l with
      | nil => intro _ hm'; cases hm'
      | cons hd tl ih =>
        intro hnd hm'
        rw [List.nodup_cons] at hnd
        simp only [sumNat]
        by_cases hha : hd = a
        · subst hha; simp only [↓reduceIte]
          have hzero : sumNat tl (fun x => if x = hd then 1 else 0) = 0 := by
            have : sumNat tl (fun x => if x = hd then 1 else 0) = sumNat tl (fun _ => 0) :=
              sumNat_congr tl (fun y hy => by
                have hne : y ≠ hd := fun heq => hnd.1 (heq ▸ hy)
                simp only [hne, ↓reduceIte])
            rw [this, sumNat_const]; simp
          omega
        · simp only [hha, ↓reduceIte, Nat.zero_add]
          cases hm' with
          | head => exact absurd rfl hha
          | tail _ hmem => exact ih hnd.2 hmem
    exact hdelta (List.finRange N) (List.nodup_finRange N) (List.mem_finRange a)
  -- Step 1: Lower bound ∑_z (convInt G f f z)^(2m) using z ∈ 2·A
  have hconv_2m :
      (cardA : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (2 * m) ≤
      (2 ^ (2 * m) : Int) * sumFinInt N (fun z => (convInt G f f z) ^ (2 * m)) := by
    let B : Fin N → Nat := fun z => A (half z)
    have hcardB : sumFin N B = cardA := by
      change sumFin N (fun z => A (half z)) = sumFin N A
      exact sumFin_eq_of_bijection half (fun a => G.add a a) h2half hhalf2 A
    let gNat : Fin N → Nat := fun z => Int.natAbs (convInt G f f z)
    have hgnat_pow : ∀ z : Fin N, ((gNat z ^ (2 * m) : Nat) : Int) = (convInt G f f z) ^ (2 * m) := by
      intro z
      have hsq : ((Int.natAbs (convInt G f f z) : Int) ^ 2) = (convInt G f f z) ^ 2 := by
        have h1 : ∀ u : Int, ((Int.natAbs u : Int) ^ 2) = u ^ 2 := by
          intro u; cases u with
          | ofNat k => simp
          | negSucc k =>
            have hneg : (Int.natAbs (Int.negSucc k) : Int) = -(Int.negSucc k) := by omega
            rw [hneg]; grind
        exact h1 _
      have hpow2 : ∀ (x y : Int), x ^ 2 = y ^ 2 → x ^ (2 * m) = y ^ (2 * m) := by
        intro x y hxy
        have h1 : x ^ (2 * m) = (x ^ 2) ^ m := by rw [← Int.pow_mul]
        have h2 : y ^ (2 * m) = (y ^ 2) ^ m := by rw [← Int.pow_mul]
        rw [h1, h2, hxy]
      rw [Int.natCast_pow]
      exact hpow2 _ _ hsq
    have hBg : ∀ z : Fin N, 2 * (B z * gNat z) ≥ B z * (N * cardA ^ 2) := by
      intro z
      dsimp only [B, gNat]
      rcases hA01 (half z) with h0 | h1
      · rw [h0]; simp
      · rw [h1, Nat.one_mul, Nat.one_mul]
        have hz : z = G.add (half z) (half z) := (h2half z).symm
        have hc1 : convNat G A A z = 1 := by rw [hz]; exact hconv_2a (half z) h1
        have hcz : convInt G f f z = (N : Int) * (N : Int) - (N : Int) * (cardA : Int) ^ 2 := by
          rw [hconv_id z, hc1]; grind
        have hneg : convInt G f f z ≤ 0 := by
          rw [hcz]
          have : (N : Int) ≤ (cardA : Int) ^ 2 := by
            have : N ≤ cardA ^ 2 := by omega
            have hcast : ((cardA ^ 2 : Nat) : Int) = (cardA : Int) ^ 2 := Int.natCast_pow cardA 2
            omega
          have := Int.mul_nonneg (by omega : (0 : Int) ≤ (N : Int)) (by omega : (0 : Int) ≤ (cardA : Int) ^ 2 - (N : Int))
          grind
        have habs : (Int.natAbs (convInt G f f z) : Int) =
            (N : Int) * (cardA : Int) ^ 2 - (N : Int) * (N : Int) := by
          have hneg_abs : ∀ u : Int, u ≤ 0 → (Int.natAbs u : Int) = -u := by
            intro u hu; cases u with
            | ofNat k =>
              have hk0 : k = 0 := by
                cases k with
                | zero => rfl
                | succ n =>
                  exfalso
                  have hpos : (0 : Int) < Int.ofNat (n + 1) := by
                    change (0 : Int) < ((n + 1 : Nat) : Int); omega
                  omega
              subst hk0; rfl
            | negSucc k => omega
          rw [hneg_abs _ hneg, hcz]; omega
        have h2N : 2 * (N * N) ≤ N * cardA ^ 2 := by
          have := Nat.mul_le_mul_left N hDense; grind
        have hnat : Int.natAbs (convInt G f f z) = N * cardA ^ 2 - N * N := by
          have hle : N * N ≤ N * cardA ^ 2 := by omega
          have hcast1 : ((N * cardA ^ 2 : Nat) : Int) = (N : Int) * (cardA : Int) ^ 2 := by
            rw [Int.natCast_mul, Int.natCast_pow]
          have hcast2 : ((N * N : Nat) : Int) = (N : Int) * (N : Int) := Int.natCast_mul N N
          omega
        omega
    have hsum_Bg : cardA * (N * cardA ^ 2) ≤ 2 * sumFin N (fun z => B z * gNat z) := by
      have h1 : sumFin N (fun z => B z * (N * cardA ^ 2)) ≤
          sumFin N (fun z => 2 * (B z * gNat z)) := sumNat_le _ (fun z _ => hBg z)
      unfold sumFin at h1
      rw [sumNat_mul_left] at h1
      have hright : ∀ (l : List (Fin N)) (a : Fin N → Nat) (c : Nat),
          sumNat l (fun x => a x * c) = sumNat l a * c := by
        intro l a c; induction l with | nil => simp [sumNat] | cons _ _ ih => simp [sumNat, ih, Nat.add_mul]
      rw [hright] at h1
      change sumFin N B * (N * cardA ^ 2) ≤ 2 * sumFin N (fun z => B z * gNat z) at h1
      rw [hcardB] at h1
      exact h1
    have hholder := nat_weighted_holder (List.finRange N) B gNat (2 * m) (by omega)
    change (sumFin N (fun z => B z * gNat z)) ^ (2 * m) ≤
        (sumFin N B) ^ (2 * m - 1) * sumFin N (fun z => B z * gNat z ^ (2 * m)) at hholder
    rw [hcardB] at hholder
    have hdropB : sumFin N (fun z => B z * gNat z ^ (2 * m)) ≤ sumFin N (fun z => gNat z ^ (2 * m)) := by
      refine sumNat_le _ (fun z _ => ?_)
      dsimp only [B]
      rcases hA01 (half z) with h0 | h1
      · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · rw [h1, Nat.one_mul]; exact Nat.le_refl _
    have hpow_nat : cardA * (N * cardA ^ 2) ^ (2 * m) ≤
        2 ^ (2 * m) * sumFin N (fun z => gNat z ^ (2 * m)) := by
      have hpow1 := Nat.pow_le_pow_left hsum_Bg (2 * m)
      have hpow1' : cardA ^ (2 * m) * (N * cardA ^ 2) ^ (2 * m) ≤
          2 ^ (2 * m) * (sumFin N (fun z => B z * gNat z)) ^ (2 * m) := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]; exact hpow1
      have hchain : cardA ^ (2 * m) * (N * cardA ^ 2) ^ (2 * m) ≤
          cardA ^ (2 * m - 1) * (2 ^ (2 * m) * sumFin N (fun z => gNat z ^ (2 * m))) := by
        calc cardA ^ (2 * m) * (N * cardA ^ 2) ^ (2 * m)
            ≤ 2 ^ (2 * m) * (sumFin N (fun z => B z * gNat z)) ^ (2 * m) := hpow1'
          _ ≤ 2 ^ (2 * m) * (cardA ^ (2 * m - 1) * sumFin N (fun z => B z * gNat z ^ (2 * m))) :=
              Nat.mul_le_mul_left _ hholder
          _ ≤ 2 ^ (2 * m) * (cardA ^ (2 * m - 1) * sumFin N (fun z => gNat z ^ (2 * m))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdropB)
          _ = cardA ^ (2 * m - 1) * (2 ^ (2 * m) * sumFin N (fun z => gNat z ^ (2 * m))) := by grind
      have hsplit : cardA ^ (2 * m) = cardA ^ (2 * m - 1) * cardA := by
        have : 2 * m = (2 * m - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ]
      rw [hsplit, Nat.mul_assoc] at hchain
      exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos hcardA_pos)
    have hcast : ((sumFin N (fun z => gNat z ^ (2 * m)) : Nat) : Int) =
        sumFinInt N (fun z => (convInt G f f z) ^ (2 * m)) := by
      unfold sumFin sumFinInt
      rw [sumInt_ofNat]
      exact sumInt_congr _ (fun z _ => hgnat_pow z)
    have hcast_le : ((cardA * (N * cardA ^ 2) ^ (2 * m) : Nat) : Int) ≤
        ((2 ^ (2 * m) * sumFin N (fun z => gNat z ^ (2 * m)) : Nat) : Int) :=
      Int.ofNat_le.mpr hpow_nat
    simp only [Int.natCast_mul, Int.natCast_pow] at hcast_le
    rw [hcast] at hcast_le
    exact hcast_le
  -- Step 2: Convolution-to-correlation bound at k = 2m
  have hcorr_2m :
      (cardA : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (2 * m) ≤
      (2 ^ (2 * m) : Int) * sumFinInt N (fun d => (corrInt G f f d) ^ (2 * m)) := by
    have hc := (km_global_conv_le_corr hN G f (2 * m)).2
    have hmul : (2 ^ (2 * m) : Int) * sumFinInt N (fun z => (convInt G f f z) ^ (2 * m)) ≤
        (2 ^ (2 * m) : Int) * sumFinInt N (fun d => (corrInt G f f d) ^ (2 * m)) :=
      Int.mul_le_mul_of_nonneg_left hc (by
        have : 0 ≤ ((2 ^ (2 * m) : Nat) : Int) := Int.natCast_nonneg _
        simpa [Int.natCast_pow] using this)
    exact Int.le_trans hconv_2m hmul
  -- Step 3: Binomial expansion of ∑_d (N * (N * (1_A ∘ 1_A)(d)))^(8m) = ∑_d (N|A|^2 + (f ∘ f)(d))^(8m)
  have hbinom_ge :
      (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) *
        sumFinInt N (fun d => (corrInt G f f d) ^ (2 * m)) ≤
      sumFinInt N (fun d => ((N : Int) * ((N : Int) * (corrNat G A A d : Int))) ^ (8 * m)) := by
    have hexp :
        sumFinInt N (fun d => ((N : Int) * ((N : Int) * (corrNat G A A d : Int))) ^ (8 * m)) =
        sumInt (List.finRange (8 * m + 1)) (fun j =>
          (choose (8 * m) j.val : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m - j.val) *
            sumFinInt N (fun d => (corrInt G f f d) ^ j.val)) := by
      have h1 : sumFinInt N (fun d => ((N : Int) * ((N : Int) * (corrNat G A A d : Int))) ^ (8 * m)) =
          sumFinInt N (fun d => sumInt (List.finRange (8 * m + 1)) (fun j =>
            (choose (8 * m) j.val : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m - j.val) *
              (corrInt G f f d) ^ j.val)) := by
        unfold sumFinInt
        refine sumInt_congr _ (fun d _ => ?_)
        rw [hcorr_id d]
        simpa using int_binomial_expansion ((N : Int) * (cardA : Int) ^ 2) (corrInt G f f d) (8 * m)
      rw [h1]
      unfold sumFinInt
      rw [sumInt_swap]
      refine sumInt_congr _ (fun j _ => ?_)
      rw [sumInt_mul_left]
    rw [hexp]
    have hnn : ∀ j ∈ List.finRange (8 * m + 1),
        0 ≤ (choose (8 * m) j.val : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m - j.val) *
          sumFinInt N (fun d => (corrInt G f f d) ^ j.val) := by
      intro j _
      have hsp := km_global_spectral_positivity_all_k hN G f j.val
      have h1 : (0 : Int) ≤ (choose (8 * m) j.val : Int) := Int.natCast_nonneg _
      have h2 : (0 : Int) ≤ ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m - j.val) := by
        have : (((N * cardA ^ 2) ^ (8 * m - j.val) : Nat) : Int) =
            ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m - j.val) := by
          simp only [Int.natCast_pow, Int.natCast_mul]
        rw [← this]; exact Int.natCast_nonneg _
      exact Int.mul_nonneg (Int.mul_nonneg h1 h2) hsp
    have hpick := sumInt_mem_le (a := (⟨2 * m, by omega⟩ : Fin (8 * m + 1))) (List.mem_finRange _) hnn
    have hsub : 8 * m - 2 * m = 6 * m := by omega
    simpa only [hsub] using hpick
  -- Step 4: Chain hbinom_ge, hcorr_2m, hScale, and choose_8m_2m_ge!
  have hRHS_cast :
      sumFinInt N (fun d => ((N : Int) * ((N : Int) * (corrNat G A A d : Int))) ^ (8 * m)) =
      ((N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) : Nat) : Int) := by
    unfold sumFin sumFinInt
    rw [Int.natCast_mul, Int.natCast_pow, sumInt_ofNat, ← sumInt_mul_left]
    refine sumInt_congr _ (fun d _ => ?_)
    simp only [Int.natCast_pow, Int.natCast_mul]
    rw [← Int.mul_pow]
  rw [hRHS_cast] at hbinom_ge
  -- Multiply hbinom_ge by 2^(2m) = 4^m and substitute hcorr_2m!
  have h4m_nonneg : (0 : Int) ≤ (2 ^ (2 * m) : Int) := by
    have : ((2 ^ (2 * m) : Nat) : Int) = (2 ^ (2 * m) : Int) := Int.natCast_pow 2 (2 * m)
    rw [← this]; exact Int.natCast_nonneg _
  have hch_nonneg : (0 : Int) ≤ (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) := by
    have : ((choose (8 * m) (2 * m) * (N * cardA ^ 2) ^ (6 * m) : Nat) : Int) =
        (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
    rw [← this]; exact Int.natCast_nonneg _
  have hstep1 :
      (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) *
        ((cardA : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (2 * m)) ≤
      (2 ^ (2 * m) : Int) *
        ((N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) : Nat) : Int) := by
    calc _ ≤ (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) *
            ((2 ^ (2 * m) : Int) * sumFinInt N (fun d => (corrInt G f f d) ^ (2 * m))) :=
          Int.mul_le_mul_of_nonneg_left hcorr_2m hch_nonneg
      _ = (2 ^ (2 * m) : Int) * ((choose (8 * m) (2 * m) : Int) *
            ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) *
            sumFinInt N (fun d => (corrInt G f f d) ^ (2 * m))) := by grind
      _ ≤ (2 ^ (2 * m) : Int) *
            ((N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left hbinom_ge h4m_nonneg
  -- Convert hstep1 cleanly back to Nat
  have hstep1_nat :
      choose (8 * m) (2 * m) * cardA * (N * cardA ^ 2) ^ (8 * m) ≤
      2 ^ (2 * m) * (N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) := by
    have hL : ((choose (8 * m) (2 * m) * cardA * (N * cardA ^ 2) ^ (8 * m) : Nat) : Int) =
        (choose (8 * m) (2 * m) : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) *
          ((cardA : Int) * ((N : Int) * (cardA : Int) ^ 2) ^ (2 * m)) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      have hpow : ((N : Int) * (cardA : Int) ^ 2) ^ (8 * m) =
          ((N : Int) * (cardA : Int) ^ 2) ^ (6 * m) * ((N : Int) * (cardA : Int) ^ 2) ^ (2 * m) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow]; grind
    have hR : ((2 ^ (2 * m) * (N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) : Nat) : Int) =
        (2 ^ (2 * m) : Int) *
          ((N ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow]; rfl
    rw [← hL, ← hR] at hstep1
    exact Int.ofNat_le.mp hstep1
  -- Cancel N^(8m) from both sides!
  have hcancel :
      choose (8 * m) (2 * m) * cardA * cardA ^ (16 * m) ≤
      2 ^ (2 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) := by
    have hpow : (N * cardA ^ 2) ^ (8 * m) = N ^ (8 * m) * cardA ^ (16 * m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; congr 2; omega
    rw [hpow] at hstep1_nat
    have hre : N ^ (8 * m) * (choose (8 * m) (2 * m) * cardA * cardA ^ (16 * m)) ≤
        N ^ (8 * m) * (2 ^ (2 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) := by
      grind
    exact Nat.le_of_mul_le_mul_left hre (Nat.pow_pos hN)
  -- Now combine with hScale (N ≤ 2^m * cardA) and choose_8m_2m_ge (9^(8m) ≤ choose(8m,2m) * 8^(7m))!
  have h8 : 8 ^ (8 * m) = 8 ^ (7 * m) * (2 ^ m * 2 ^ (2 * m)) := by
    have h1 : 8 ^ (8 * m) = 8 ^ (7 * m) * 8 ^ m := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 8 ^ m = 2 ^ m * 2 ^ (2 * m) := by
      have : 2 ^ m * 2 ^ (2 * m) = 2 ^ (3 * m) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this, Nat.pow_mul]
    rw [h1, h2]
  calc 9 ^ (8 * m) * N * cardA ^ (16 * m)
      ≤ (choose (8 * m) (2 * m) * 8 ^ (7 * m)) * (2 ^ m * cardA) * cardA ^ (16 * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (choose_8m_2m_ge m hm) hScale)
    _ = 8 ^ (7 * m) * 2 ^ m * (choose (8 * m) (2 * m) * cardA * cardA ^ (16 * m)) := by grind
    _ ≤ 8 ^ (7 * m) * 2 ^ m * (2 ^ (2 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) :=
        Nat.mul_le_mul_left _ hcancel
    _ = 8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) := by rw [h8]; grind

/-- Immediate corollary of `km_binomial_unbalancing_all_m`:
    existence of a shift `d` with strict `9/8` correlation excess `8 * N * (1_A ∘ 1_A)(d) ≥ 9 * |A|^2`
    AND exponential size lower bound on the heavy-correlation set `S = {d : 16 N (1_A ∘ 1_A)(d) ≥ 17 |A|^2}`! -/
theorem km_heavy_correlation_set_size {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (hHalf : HasHalving G) (A : Fin N → Nat) (h3ap : Is3APFreeGroup G A)
    (m : Nat) (hm : 2 ≤ m)
    (hDense : 2 * N ≤ (sumFin N A) ^ 2)
    (hScale : N ≤ 2 ^ m * sumFin N A) :
    let S : Fin N → Nat := fun d => if 17 * (sumFin N A) ^ 2 ≤ 16 * N * corrNat G A A d then 1 else 0
    18 ^ (8 * m) * N * (sumFin N A) ^ (16 * m) ≤
    2 * sumFin N S * (16 * N * sumFin N A) ^ (8 * m) := by
  intro S
  let cardA := sumFin N A
  have hkm : 9 ^ (8 * m) * N * cardA ^ (16 * m) ≤
      8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m)) :=
    km_binomial_unbalancing_all_m hN G hHalf A h3ap m (by omega) hDense hScale
  change 18 ^ (8 * m) * N * cardA ^ (16 * m) ≤ 2 * sumFin N S * (16 * N * cardA) ^ (8 * m)
  have hcorr_le : ∀ d : Fin N, corrNat G A A d ≤ cardA := by
    intro d; unfold corrNat sumFin
    refine sumNat_le _ (fun x _ => ?_)
    rcases h3ap.1 (G.add x d) with h0 | h1
    · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · rw [h1, Nat.mul_one]; exact Nat.le_refl _
  -- Split sum over d into S(d) = 1 and S(d) = 0
  have hsplit :
      sumFin N (fun d => (16 * N * corrNat G A A d) ^ (8 * m)) ≤
      sumFin N S * (16 * N * cardA) ^ (8 * m) + N * (17 * cardA ^ 2) ^ (8 * m) := by
    have hpt : ∀ d : Fin N,
        (16 * N * corrNat G A A d) ^ (8 * m) ≤
        S d * (16 * N * cardA) ^ (8 * m) + (17 * cardA ^ 2) ^ (8 * m) := by
      intro d; dsimp only [S]
      by_cases hbig : 17 * cardA ^ 2 ≤ 16 * N * corrNat G A A d
      · have hbig' : 17 * (sumFin N A) ^ 2 ≤ 16 * N * corrNat G A A d := hbig
        simp only [hbig', ↓reduceIte, Nat.one_mul]
        have hle : 16 * N * corrNat G A A d ≤ 16 * N * cardA := Nat.mul_le_mul_left _ (hcorr_le d)
        exact Nat.le_trans (Nat.pow_le_pow_left hle (8 * m)) (Nat.le_add_right _ _)
      · have hbig' : ¬ 17 * (sumFin N A) ^ 2 ≤ 16 * N * corrNat G A A d := hbig
        simp only [hbig', ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        exact Nat.pow_le_pow_left (by omega) (8 * m)
    have hsum := sumNat_le (List.finRange N) (fun d _ => hpt d)
    rw [sumNat_add, sumNat_const, List.length_finRange] at hsum
    have hright : ∀ (l : List (Fin N)) (a : Fin N → Nat) (c : Nat),
        sumNat l (fun x => a x * c) = sumNat l a * c := by
      intro l a c; induction l with | nil => simp [sumNat] | cons _ _ ih => simp [sumNat, ih, Nat.add_mul]
    rw [hright] at hsum
    exact hsum
  have h16_eq : sumFin N (fun d => (16 * N * corrNat G A A d) ^ (8 * m)) =
      2 ^ (8 * m) * (8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) := by
    unfold sumFin
    rw [← sumNat_mul_left, ← sumNat_mul_left]
    refine sumNat_congr _ (fun d _ => ?_)
    have : 16 * N * corrNat G A A d = 2 * (8 * (N * corrNat G A A d)) := by grind
    rw [this, Nat.mul_pow, Nat.mul_pow]
  have h18_eq : 18 ^ (8 * m) = 2 ^ (8 * m) * 9 ^ (8 * m) := by
    rw [← Nat.mul_pow]
  have h17_vs_18 : 2 * 17 ^ (8 * m) ≤ 18 ^ (8 * m) := by
    have hbase : 2 * 17 ^ 16 ≤ 18 ^ 16 := by decide
    have hpow : 17 ^ (8 * m) = 17 ^ 16 * 17 ^ (8 * m - 16) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow18 : 18 ^ (8 * m) = 18 ^ 16 * 18 ^ (8 * m - 16) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, hpow18]
    have hmon : 17 ^ (8 * m - 16) ≤ 18 ^ (8 * m - 16) := Nat.pow_le_pow_left (by decide) _
    calc 2 * (17 ^ 16 * 17 ^ (8 * m - 16))
        = (2 * 17 ^ 16) * 17 ^ (8 * m - 16) := by grind
      _ ≤ 18 ^ 16 * 18 ^ (8 * m - 16) := Nat.mul_le_mul hbase hmon
  have hpowA : (17 * cardA ^ 2) ^ (8 * m) = 17 ^ (8 * m) * cardA ^ (16 * m) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]; congr 2; omega
  have hlow : 18 ^ (8 * m) * N * cardA ^ (16 * m) ≤
      sumFin N S * (16 * N * cardA) ^ (8 * m) + N * (17 * cardA ^ 2) ^ (8 * m) := by
    calc 18 ^ (8 * m) * N * cardA ^ (16 * m)
        = 2 ^ (8 * m) * (9 ^ (8 * m) * N * cardA ^ (16 * m)) := by rw [h18_eq]; grind
      _ ≤ 2 ^ (8 * m) * (8 ^ (8 * m) * sumFin N (fun d => (N * corrNat G A A d) ^ (8 * m))) :=
          Nat.mul_le_mul_left _ hkm
      _ = sumFin N (fun d => (16 * N * corrNat G A A d) ^ (8 * m)) := h16_eq.symm
      _ ≤ sumFin N S * (16 * N * cardA) ^ (8 * m) + N * (17 * cardA ^ 2) ^ (8 * m) := hsplit
  rw [hpowA] at hlow
  have hsub_step : 2 * (N * (17 ^ (8 * m) * cardA ^ (16 * m))) ≤ 18 ^ (8 * m) * N * cardA ^ (16 * m) := by
    have := Nat.mul_le_mul_right (N * cardA ^ (16 * m)) h17_vs_18; grind
  have h2low : 2 * (18 ^ (8 * m) * N * cardA ^ (16 * m)) ≤
      2 * (sumFin N S * (16 * N * cardA) ^ (8 * m)) + 2 * (N * (17 ^ (8 * m) * cardA ^ (16 * m))) := by
    omega
  have hfin : 18 ^ (8 * m) * N * cardA ^ (16 * m) ≤ 2 * (sumFin N S * (16 * N * cardA) ^ (8 * m)) := by
    omega
  grind

/-! ## Section 3: Sharp Optimal-Constant Rademacher Khintchine & Marcinkiewicz–Zygmund `L^{2m}` -/

/-- Double factorial `(2m - 1)!!`: `doubleFact 0 = 1`, `doubleFact (m + 1) = (2m + 1) * doubleFact m`. -/
def doubleFact : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * m + 1) * doubleFact m

theorem doubleFact_pos : ∀ m : Nat, 0 < doubleFact m
  | 0 => by decide
  | m + 1 => Nat.mul_pos (by omega) (doubleFact_pos m)

theorem doubleFact_le_pow : ∀ m : Nat, doubleFact m ≤ (2 * m) ^ m
  | 0 => by decide
  | m + 1 => by
    simp only [doubleFact]
    have ih := doubleFact_le_pow m
    have h1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
    have h2 : (2 * m) ^ m ≤ (2 * (m + 1)) ^ m := Nat.pow_le_pow_left (by omega) m
    calc (2 * m + 1) * doubleFact m
        ≤ (2 * (m + 1)) * (2 * (m + 1)) ^ m := Nat.mul_le_mul h1 (Nat.le_trans ih h2)
      _ = (2 * (m + 1)) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem fact_two_mul : ∀ m : Nat, fact (2 * m) = 2 ^ m * fact m * doubleFact m
  | 0 => by decide
  | m + 1 => by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [fact, doubleFact]
    have ih := fact_two_mul m
    rw [ih, Nat.pow_succ]; grind

/-- Exact Gaussian binomial identity: `C(2m, 2j) * (2j - 1)!! * (2(m - j) - 1)!! = (2m - 1)!! * C(m, j)`. -/
theorem choose_double_fact_identity (m j : Nat) (hj : j ≤ m) :
    choose (2 * m) (2 * j) * doubleFact j * doubleFact (m - j) = doubleFact m * choose m j := by
  have h1 := fact_choose (2 * m) (2 * j) (by omega)
  have h2 := fact_choose m j hj
  have hsub : 2 * m - 2 * j = 2 * (m - j) := by omega
  rw [hsub, fact_two_mul m, fact_two_mul j, fact_two_mul (m - j)] at h1
  have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← h2] at h1
  have hpos : 0 < 2 ^ j * 2 ^ (m - j) * (fact j * fact (m - j)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.mul_pos (fact_pos _) (fact_pos _))
  have hmul :
      (choose (2 * m) (2 * j) * doubleFact j * doubleFact (m - j)) *
        (2 ^ j * 2 ^ (m - j) * (fact j * fact (m - j))) =
      (doubleFact m * choose m j) *
        (2 ^ j * 2 ^ (m - j) * (fact j * fact (m - j))) := by
    calc _ = choose (2 * m) (2 * j) *
            ((2 ^ j * fact j * doubleFact j) *
             (2 ^ (m - j) * fact (m - j) * doubleFact (m - j))) := by grind
      _ = 2 ^ j * 2 ^ (m - j) * (choose m j * (fact j * fact (m - j))) *
            doubleFact m := h1
      _ = _ := by grind
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

theorem choose_double_fact_le (m j : Nat) (hj : j ≤ m) :
    choose (2 * m) (2 * j) * doubleFact j ≤ doubleFact m * choose m j := by
  have hid := choose_double_fact_identity m j hj
  have hpos : 1 ≤ doubleFact (m - j) := doubleFact_pos (m - j)
  have hle : choose (2 * m) (2 * j) * doubleFact j ≤
      choose (2 * m) (2 * j) * doubleFact j * doubleFact (m - j) :=
    Nat.le_mul_of_pos_right _ hpos
  omega

/-- All sign vectors `ε ∈ {-1, +1}^k`. -/
def signLists : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 =>
    (signLists k).map (fun s => (1 : Int) :: s) ++
    (signLists k).map (fun s => (-1 : Int) :: s)

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => a * b + dotInt xs ys

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x ^ 2 + sumSqList xs

private theorem sumSqList_nonneg : ∀ xs : List Int, 0 ≤ sumSqList xs
  | [] => Int.le_refl 0
  | x :: xs => by
    simp only [sumSqList]
    have h1 := int_sq_nonneg x
    have h2 := sumSqList_nonneg xs
    omega

private theorem even_binomial_sym_sum (a b : Int) (m : Nat) :
    (a + b) ^ (2 * m) + (a - b) ^ (2 * m) =
    2 * sumInt (List.finRange (m + 1)) (fun j =>
      (choose (2 * m) (2 * j.val) : Int) * a ^ (2 * (m - j.val)) * b ^ (2 * j.val)) := by
  have h1 := int_binomial_expansion a b (2 * m)
  have h2 := int_binomial_expansion a (-b) (2 * m)
  have hsub : a - b = a + (-b) := by omega
  rw [hsub, h1, h2, ← sumInt_add]
  -- Pair terms: odd j cancel, even j = 2k double!
  have hsplit : ∀ (r : Nat) (g : Nat → Int),
      (∀ i, i % 2 = 1 → g i = 0) →
      sumInt (List.finRange (2 * r + 1)) (fun j => g j.val) =
      sumInt (List.finRange (r + 1)) (fun k => g (2 * k.val)) := by
    intro r; induction r with
    | zero =>
      intro g _
      have : List.finRange 1 = [(⟨0, by decide⟩ : Fin 1)] := rfl
      rw [this]; simp [sumInt]
    | succ r ih =>
      intro g hodd
      have hlast1 : ∀ n (f : Fin (n + 1) → Int),
          sumInt (List.finRange (n + 1)) f =
          sumInt (List.finRange n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n, Nat.lt_succ_self n⟩ := by
        intro n f; rw [List.finRange_succ_last, sumInt_append, sumInt_map]; simp [sumInt]; rfl
      have h2r : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by omega
      rw [h2r, hlast1 (2 * r + 1 + 1), hlast1 (2 * r + 1), hlast1 (r + 1)]
      dsimp only
      have hodd0 : g (2 * r + 1) = 0 := hodd (2 * r + 1) (by omega)
      rw [hodd0, Int.add_zero, ih g hodd]
      have : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [this]
  have hsum_term :
      sumInt (List.finRange (2 * m + 1)) (fun j =>
        (choose (2 * m) j.val : Int) * a ^ (2 * m - j.val) * b ^ j.val +
        (choose (2 * m) j.val : Int) * a ^ (2 * m - j.val) * (-b) ^ j.val) =
      sumInt (List.finRange (m + 1)) (fun k =>
        2 * ((choose (2 * m) (2 * k.val) : Int) * a ^ (2 * m - 2 * k.val) * b ^ (2 * k.val))) := by
    let g : Nat → Int := fun j =>
      (choose (2 * m) j : Int) * a ^ (2 * m - j) * b ^ j +
      (choose (2 * m) j : Int) * a ^ (2 * m - j) * (-b) ^ j
    have hodd : ∀ i, i % 2 = 1 → g i = 0 := by
      intro i hi
      dsimp only [g]
      have hneg : (-b) ^ i = -(b ^ i) := by
        obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
        have hev : (-b) ^ (2 * q) = b ^ (2 * q) := by
          rw [Int.pow_mul, Int.pow_mul]; congr 1; grind
        rw [Int.pow_succ, Int.pow_succ, hev]; grind
      rw [hneg]; grind
    have hsp := hsplit m g hodd
    change sumInt (List.finRange (2 * m + 1)) (fun j => g j.val) = _
    rw [hsp]
    refine sumInt_congr _ (fun k _ => ?_)
    dsimp only [g]
    have hev : (-b) ^ (2 * k.val) = b ^ (2 * k.val) := by
      rw [Int.pow_mul, Int.pow_mul]; congr 1; grind
    rw [hev]; grind
  rw [hsum_term, sumInt_mul_left]
  congr 1
  refine sumInt_congr _ (fun k _ => ?_)
  have hsub2 : 2 * m - 2 * k.val = 2 * (m - k.val) := by omega
  rw [hsub2]

/-- **Sharp Optimal-Constant Rademacher Khintchine Inequality (`∀ xs, ∀ m`)**:
    `∑_{ε ∈ {-1, +1}^k} (∑ ε_i x_i)^{2m} ≤ 2^k * (2m - 1)!! * (∑ x_i²)^m`! -/
theorem khintchine_rademacher_int : ∀ (xs : List Int) (m : Nat),
    sumInt (signLists xs.length) (fun ε => (dotInt ε xs) ^ (2 * m)) ≤
    (2 ^ xs.length : Int) * (doubleFact m : Int) * (sumSqList xs) ^ m
  | [], m => by
    simp only [List.length_nil, signLists, sumInt, dotInt, sumSqList, Int.add_zero]
    cases m with
    | zero => decide
    | succ m =>
      simp only [Int.zero_pow (by omega : 2 * (m + 1) ≠ 0), Int.zero_pow (by omega : m + 1 ≠ 0),
          Int.mul_zero, Int.le_refl]
  | x :: xs, m => by
    simp only [List.length_cons, signLists, sumInt_append, sumInt_map, dotInt, sumSqList]
    rw [← sumInt_add]
    have hpair : ∀ ε : List Int,
        (1 * x + dotInt ε xs) ^ (2 * m) + (-1 * x + dotInt ε xs) ^ (2 * m) =
        2 * sumInt (List.finRange (m + 1)) (fun j =>
          (choose (2 * m) (2 * j.val) : Int) * (dotInt ε xs) ^ (2 * (m - j.val)) *
            x ^ (2 * j.val)) := by
      intro ε
      have h1 : 1 * x + dotInt ε xs = dotInt ε xs + x := by omega
      have h2 : -1 * x + dotInt ε xs = dotInt ε xs - x := by omega
      rw [h1, h2]
      exact even_binomial_sym_sum (dotInt ε xs) x m
    rw [sumInt_congr _ (fun ε _ => hpair ε), sumInt_mul_left, sumInt_swap]
    have hstep :
        sumInt (List.finRange (m + 1)) (fun j =>
          sumInt (signLists xs.length) (fun ε =>
            (choose (2 * m) (2 * j.val) : Int) * (dotInt ε xs) ^ (2 * (m - j.val)) *
              x ^ (2 * j.val))) ≤
        sumInt (List.finRange (m + 1)) (fun j =>
          (2 ^ xs.length : Int) * (doubleFact m : Int) *
            ((choose m j.val : Int) * (sumSqList xs) ^ (m - j.val) * (x ^ 2) ^ j.val)) := by
      refine sumInt_le _ (fun j _ => ?_)
      have hpull :
          sumInt (signLists xs.length) (fun ε =>
            (choose (2 * m) (2 * j.val) : Int) * (dotInt ε xs) ^ (2 * (m - j.val)) *
              x ^ (2 * j.val)) =
          ((choose (2 * m) (2 * j.val) : Int) * x ^ (2 * j.val)) *
            sumInt (signLists xs.length) (fun ε => (dotInt ε xs) ^ (2 * (m - j.val))) := by
        rw [← sumInt_mul_left]
        exact sumInt_congr _ (fun ε _ => by grind)
      rw [hpull]
      have hcoeff_nn : 0 ≤ (choose (2 * m) (2 * j.val) : Int) * x ^ (2 * j.val) := by
        have h1 : (0 : Int) ≤ (choose (2 * m) (2 * j.val) : Int) := Int.natCast_nonneg _
        have h2 : 0 ≤ x ^ (2 * j.val) := by
          rw [Int.pow_mul]; exact Int.pow_nonneg (int_sq_nonneg x)
        exact Int.mul_nonneg h1 h2
      have hih := khintchine_rademacher_int xs (m - j.val)
      have h1 := Int.mul_le_mul_of_nonneg_left hih hcoeff_nn
      have hcomb_le :
          (choose (2 * m) (2 * j.val) : Int) * (doubleFact (m - j.val) : Int) ≤
          (doubleFact m : Int) * (choose m j.val : Int) := by
        have hsym : choose (2 * m) (2 * j.val) = choose (2 * m) (2 * (m - j.val)) := by
          have hA := fact_choose (2 * m) (2 * j.val) (by omega)
          have hB := fact_choose (2 * m) (2 * (m - j.val)) (by omega)
          have hsub1 : 2 * m - 2 * j.val = 2 * (m - j.val) := by omega
          have hsub2 : 2 * m - 2 * (m - j.val) = 2 * j.val := by omega
          rw [hsub1] at hA; rw [hsub2] at hB
          have hpos : 0 < fact (2 * j.val) * fact (2 * (m - j.val)) :=
            Nat.mul_pos (fact_pos _) (fact_pos _)
          exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hA, Nat.mul_comm (fact (2 * j.val)), hB])
        have hsym2 : choose m j.val = choose m (m - j.val) := by
          have hA := fact_choose m j.val (by omega)
          have hB := fact_choose m (m - j.val) (by omega)
          have hsub2 : m - (m - j.val) = j.val := by omega
          rw [hsub2] at hB
          have hpos : 0 < fact j.val * fact (m - j.val) :=
            Nat.mul_pos (fact_pos _) (fact_pos _)
          exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hA, Nat.mul_comm (fact j.val), hB])
        have hnat := choose_double_fact_le m (m - j.val) (by omega)
        rw [← hsym, ← hsym2] at hnat
        have hcast := Int.ofNat_le.mpr hnat
        simpa only [Int.natCast_mul] using hcast
      have hfac_nn : 0 ≤ (2 ^ xs.length : Int) * ((sumSqList xs) ^ (m - j.val) * (x ^ 2) ^ j.val) :=
        Int.mul_nonneg (Int.pow_nonneg (by decide))
          (Int.mul_nonneg (Int.pow_nonneg (sumSqList_nonneg xs)) (Int.pow_nonneg (int_sq_nonneg x)))
      have h2 := Int.mul_le_mul_of_nonneg_right hcomb_le hfac_nn
      have hxpow : x ^ (2 * j.val) = (x ^ 2) ^ j.val := by rw [Int.pow_mul]
      rw [hxpow] at h1
      calc (choose (2 * m) (2 * j.val) : Int) * x ^ (2 * j.val) *
              sumInt (signLists xs.length) (fun ε => (dotInt ε xs) ^ (2 * (m - j.val)))
          = (choose (2 * m) (2 * j.val) : Int) * (x ^ 2) ^ j.val *
              sumInt (signLists xs.length) (fun ε => (dotInt ε xs) ^ (2 * (m - j.val))) := by rw [hxpow]
        _ ≤ (choose (2 * m) (2 * j.val) : Int) * (x ^ 2) ^ j.val *
              ((2 ^ xs.length : Int) * (doubleFact (m - j.val) : Int) * (sumSqList xs) ^ (m - j.val)) := h1
        _ = ((choose (2 * m) (2 * j.val) : Int) * (doubleFact (m - j.val) : Int)) *
              ((2 ^ xs.length : Int) * ((sumSqList xs) ^ (m - j.val) * (x ^ 2) ^ j.val)) := by grind
        _ ≤ ((doubleFact m : Int) * (choose m j.val : Int)) *
              ((2 ^ xs.length : Int) * ((sumSqList xs) ^ (m - j.val) * (x ^ 2) ^ j.val)) := h2
        _ = (2 ^ xs.length : Int) * (doubleFact m : Int) *
              ((choose m j.val : Int) * (sumSqList xs) ^ (m - j.val) * (x ^ 2) ^ j.val) := by grind
    have hmul2 := Int.mul_le_mul_of_nonneg_left hstep (by decide : (0 : Int) ≤ 2)
    rw [sumInt_mul_left] at hmul2
    have hbin := int_binomial_expansion (sumSqList xs) (x ^ 2) m
    rw [← hbin] at hmul2
    have hpow2 : (2 : Int) * (2 ^ xs.length : Int) = (2 ^ (xs.length + 1) : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hcomm : sumSqList xs + x ^ 2 = x ^ 2 + sumSqList xs := by omega
    rw [hcomm] at hmul2
    calc _ ≤ 2 * ((2 ^ xs.length : Int) * (doubleFact m : Int) * (x ^ 2 + sumSqList xs) ^ m) := hmul2
      _ = (2 ^ (xs.length + 1) : Int) * (doubleFact m : Int) * (x ^ 2 + sumSqList xs) ^ m := by
          rw [← hpow2]; grind

/-- **Exact Pure-`Int` Symmetrized Marcinkiewicz–Zygmund `2m`-th Moment Inequality**:
    For ANY finite sample lists `S_1, ..., S_k` (represented uniformly by a list of sample functions
    `gs : List (Fin M → Int)` with `∑_{s : Fin M} g s = 0` and `∀ s, |g s| ≤ B`):
    `∑_{s ∈ (Fin M)^k} (∑_{i=1}^k g_i(s_i))^{2m} ≤ M^k * (2m - 1)!! * (4 * k * B^2)^m`! -/
def sumListTuple {M : Nat} : List (Fin M → Int) → List (Fin M) → Int
  | [], _ => 0
  | _, [] => 0
  | g :: gs, s :: ss => g s + sumListTuple gs ss

private theorem mz_indep_sym_step {M : Nat} (hM : 0 < M) (B : Int) (_hB : 0 ≤ B) :
    ∀ (gs : List (Fin M → Int)),
      (∀ g ∈ gs, sumFinInt M g = 0 ∧ ∀ s : Fin M, -B ≤ g s ∧ g s ≤ B) →
      ∀ (m : Nat),
        (M : Int) ^ (2 * m) *
          sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
        (M : Int) ^ (2 * m) *
          ((M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m) := by
  intro gs hgs m
  -- Prove directly by ghost-copy symmetrization:
  -- For any fixed ss, M * sumListTuple gs ss = ∑_{tt ∈ M^k} (sumListTuple gs ss - sumListTuple gs tt) / M^{k-1}!
  -- Even cleaner: prove M^k * (sumListTuple gs ss) = ∑_{tt ∈ M^k} (sumListTuple gs ss - sumListTuple gs tt)!
  have hghost_sum : ∀ (hs : List (Fin M → Int)),
      (∀ g ∈ hs, sumFinInt M g = 0) →
      sumInt (tupleList M hs.length) (fun tt => sumListTuple hs tt) = 0 := by
    intro hs; induction hs with
    | nil => intro _; simp [tupleList, sumInt, sumListTuple]
    | cons g rest ih =>
      intro h0
      simp only [List.length_cons, tupleList, sumInt_flatMap, sumInt_map, sumListTuple]
      have hrest := ih (fun h hh => h0 h (List.mem_cons_of_mem g hh))
      have hinner : ∀ a : Fin M,
          sumInt (tupleList M rest.length) (fun tt => g a + sumListTuple rest tt) =
          ((tupleList M rest.length).length : Int) * g a := by
        intro a
        rw [sumInt_add, sumInt_const, hrest, Int.add_zero]
      rw [sumInt_congr _ (fun a _ => hinner a), sumInt_mul_left]
      have hg0 : sumFinInt M g = 0 := h0 g (List.mem_cons_self ..)
      change ((tupleList M rest.length).length : Int) * sumFinInt M g = 0
      rw [hg0, Int.mul_zero]
  have hlen_tuple : ∀ k : Nat, (tupleList M k).length = M ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [tupleList, List.length_flatMap]
      have hconst : ∀ l : List (Fin M), (l.map (fun _ => (tupleList M k).length)).sum =
          l.length * (tupleList M k).length := by
        intro l; induction l with
        | nil => simp
        | cons _ t iht => simp [List.map_cons, List.sum_cons, iht, Nat.add_mul, Nat.one_mul]; omega
      have hmap : (List.finRange M).map (fun a => ((tupleList M k).map (fun u => a :: u)).length) =
          (List.finRange M).map (fun _ => (tupleList M k).length) := by
        congr 1; funext a; exact List.length_map _
      rw [hmap, hconst, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]
  cases m with
  | zero =>
    simp only [Nat.mul_zero, Int.pow_zero, Int.one_mul, doubleFact, Int.mul_one]
    have h1 : sumInt (tupleList M gs.length) (fun _ => (1 : Int)) = (M : Int) ^ gs.length := by
      rw [sumInt_const, Int.mul_one, hlen_tuple, Int.natCast_pow]
    rw [h1]; omega
  | succ m' =>
    let m := m' + 1
    change (M : Int) ^ (2 * m) * sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
        (M : Int) ^ (2 * m) * ((M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)
    have hjensen : ∀ ss : List (Fin M),
        ((M : Int) ^ gs.length) * (sumListTuple gs ss) ^ (2 * m) ≤
        sumInt (tupleList M gs.length) (fun tt =>
          (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m)) := by
      intro ss
      have hdiff_sum :
          sumInt (tupleList M gs.length) (fun tt => sumListTuple gs ss - sumListTuple gs tt) =
          (M : Int) ^ gs.length * sumListTuple gs ss := by
        rw [sumInt_sub, sumInt_const, hlen_tuple, Int.natCast_pow,
            hghost_sum gs (fun g hg => (hgs g hg).1), Int.sub_zero]
      have hnat_hold := nat_weighted_holder (tupleList M gs.length) (fun _ => 1)
        (fun tt => Int.natAbs (sumListTuple gs ss - sumListTuple gs tt)) (2 * m) (by omega)
      have h1 : sumNat (tupleList M gs.length) (fun _ => 1) = M ^ gs.length := by
        rw [sumNat_const, hlen_tuple, Nat.mul_one]
      rw [h1] at hnat_hold
      have habs_le :
          Int.natAbs ((M : Int) ^ gs.length * sumListTuple gs ss) ≤
          sumNat (tupleList M gs.length) (fun tt =>
            1 * Int.natAbs (sumListTuple gs ss - sumListTuple gs tt)) := by
        rw [← hdiff_sum]
        have htri : ∀ (l : List (List (Fin M))) (f : List (Fin M) → Int),
            Int.natAbs (sumInt l f) ≤ sumNat l (fun x => 1 * Int.natAbs (f x)) := by
          intro l f; induction l with
          | nil => simp [sumInt, sumNat]
          | cons a t ih =>
            simp only [sumInt, sumNat]
            have h1 := Int.natAbs_add_le (f a) (sumInt t f)
            have h2 := Nat.add_le_add_left ih (Int.natAbs (f a))
            omega
        exact htri _ _
      have hpow_le := Nat.le_trans (Nat.pow_le_pow_left habs_le (2 * m)) hnat_hold
      have habs_pow : ∀ u : Int, ((Int.natAbs u ^ (2 * m) : Nat) : Int) = u ^ (2 * m) := by
        intro u
        rw [Int.natCast_pow, Int.pow_mul, Int.pow_mul]; congr 1
        cases u with
        | ofNat k => simp
        | negSucc k =>
          have : (Int.natAbs (Int.negSucc k) : Int) = -(Int.negSucc k) := by omega
          rw [this]; grind
      have hcast := Int.ofNat_le.mpr hpow_le
      rw [habs_pow, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, sumInt_ofNat] at hcast
      have hR : sumInt (tupleList M gs.length) (fun tt =>
            ((1 * Int.natAbs (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m) : Nat) : Int)) =
          sumInt (tupleList M gs.length) (fun tt =>
            (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m)) :=
        sumInt_congr _ (fun tt _ => by rw [Nat.one_mul]; exact habs_pow _)
      rw [hR] at hcast
      have hL : ((M : Int) ^ gs.length * sumListTuple gs ss) ^ (2 * m) =
          ((M : Int) ^ gs.length) ^ (2 * m - 1) *
            ((M : Int) ^ gs.length * (sumListTuple gs ss) ^ (2 * m)) := by
        rw [Int.mul_pow]
        have : 2 * m = (2 * m - 1) + 1 := by omega
        have hpow_s : ((M : Int) ^ gs.length) ^ (2 * m) =
            ((M : Int) ^ gs.length) ^ (2 * m - 1) * (M : Int) ^ gs.length := by
          conv => lhs; rw [this]
          rw [Int.pow_succ]
        rw [hpow_s]; grind
      rw [hL] at hcast
      have hpos : (0 : Int) < ((M : Int) ^ gs.length) ^ (2 * m - 1) :=
        Int.pow_pos (Int.pow_pos (by omega))
      by_cases hok : (M : Int) ^ gs.length * (sumListTuple gs ss) ^ (2 * m) ≤
          sumInt (tupleList M gs.length) (fun tt => (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))
      · exact hok
      · exfalso
        have := Int.mul_pos hpos (by omega : 0 < (M : Int) ^ gs.length * (sumListTuple gs ss) ^ (2 * m) -
            sumInt (tupleList M gs.length) (fun tt => (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m)))
        grind
    -- Now symmetrize over ALL sign vectors ε ∈ {-1, +1}^k!
    have hsym_avg : ∀ (hs : List (Fin M → Int)) (ε : List Int),
        ε.length = hs.length → (∀ e ∈ ε, e = 1 ∨ e = -1) →
        sumInt (tupleList M hs.length) (fun ss =>
          sumInt (tupleList M hs.length) (fun tt =>
            (sumListTuple hs ss - sumListTuple hs tt) ^ (2 * m))) =
        sumInt (tupleList M hs.length) (fun ss =>
          sumInt (tupleList M hs.length) (fun tt =>
            (dotInt ε (List.zipWith (fun g p => g p.1 - g p.2) hs (List.zip ss tt))) ^ (2 * m))) := by
      -- Prove the general sign-flip invariance for arbitrary additive offset `c : Int`!
      have hgen : ∀ (hs : List (Fin M → Int)) (ε : List Int),
          ε.length = hs.length → (∀ e ∈ ε, e = 1 ∨ e = -1) → ∀ c : Int,
          sumInt (tupleList M hs.length) (fun ss =>
            sumInt (tupleList M hs.length) (fun tt =>
              (c + (sumListTuple hs ss - sumListTuple hs tt)) ^ (2 * m))) =
          sumInt (tupleList M hs.length) (fun ss =>
            sumInt (tupleList M hs.length) (fun tt =>
              (c + dotInt ε (List.zipWith (fun g p => g p.1 - g p.2) hs (List.zip ss tt))) ^ (2 * m))) := by
        intro hs; induction hs with
        | nil =>
          intro ε hlen _ c
          cases ε with
          | nil => simp [tupleList, sumInt, sumListTuple, dotInt]
          | cons _ _ => simp at hlen
        | cons g rest ih =>
          intro ε hlen hpm c
          cases ε with
          | nil => simp at hlen
          | cons e erest =>
            have hlen' : erest.length = rest.length := by simp at hlen; omega
            have hpm' : ∀ x ∈ erest, x = 1 ∨ x = -1 := fun x hx => hpm x (List.mem_cons_of_mem e hx)
            simp only [List.length_cons, tupleList, sumInt_flatMap, sumInt_map,
                sumListTuple, List.zip_cons_cons, List.zipWith_cons_cons, dotInt]
            -- First swap the middle two sums so (a, b) are outer, (ss, tt) are inner!
            have hsw1 : ∀ a : Fin M,
                sumInt (tupleList M rest.length) (fun ss =>
                  sumInt (List.finRange M) (fun b =>
                    sumInt (tupleList M rest.length) (fun tt =>
                      (c + (g a + sumListTuple rest ss - (g b + sumListTuple rest tt))) ^ (2 * m)))) =
                sumInt (List.finRange M) (fun b =>
                  sumInt (tupleList M rest.length) (fun ss =>
                    sumInt (tupleList M rest.length) (fun tt =>
                      ((c + (g a - g b)) + (sumListTuple rest ss - sumListTuple rest tt)) ^ (2 * m)))) := by
              intro a; rw [sumInt_swap]
              exact sumInt_congr _ (fun b _ => sumInt_congr _ (fun ss _ =>
                sumInt_congr _ (fun tt _ => by congr 1; omega)))
            have hsw2 : ∀ a : Fin M,
                sumInt (tupleList M rest.length) (fun ss =>
                  sumInt (List.finRange M) (fun b =>
                    sumInt (tupleList M rest.length) (fun tt =>
                      (c + (e * (g a - g b) +
                        dotInt erest (List.zipWith (fun g p => g p.1 - g p.2) rest (List.zip ss tt)))) ^ (2 * m)))) =
                sumInt (List.finRange M) (fun b =>
                  sumInt (tupleList M rest.length) (fun ss =>
                    sumInt (tupleList M rest.length) (fun tt =>
                      ((c + e * (g a - g b)) +
                        dotInt erest (List.zipWith (fun g p => g p.1 - g p.2) rest (List.zip ss tt))) ^ (2 * m)))) := by
              intro a; rw [sumInt_swap]
              exact sumInt_congr _ (fun b _ => sumInt_congr _ (fun ss _ =>
                sumInt_congr _ (fun tt _ => by congr 1; omega)))
            rw [sumInt_congr _ (fun a _ => hsw1 a), sumInt_congr _ (fun a _ => hsw2 a)]
            rcases hpm e (List.mem_cons_self ..) with he1 | hem1
            · subst he1
              refine sumInt_congr _ (fun a _ => sumInt_congr _ (fun b _ => ?_))
              have h1 : (1 : Int) * (g a - g b) = g a - g b := Int.one_mul _
              rw [h1]
              exact ih erest hlen' hpm' (c + (g a - g b))
            · subst hem1
              rw [sumInt_swap]
              refine sumInt_congr _ (fun b _ => sumInt_congr _ (fun a _ => ?_))
              have h1 : (-1 : Int) * (g b - g a) = g a - g b := by omega
              rw [h1]
              exact ih erest hlen' hpm' (c + (g a - g b))
      intro hs ε hlen hpm
      simpa only [Int.zero_add] using hgen hs ε hlen hpm 0
    -- Average over all ε ∈ signLists gs.length and apply khintchine_rademacher_int!
    have hsign_props : ∀ k : Nat, (signLists k).length = 2 ^ k ∧
        ∀ ε ∈ signLists k, ε.length = k ∧ ∀ e ∈ ε, e = 1 ∨ e = -1 := by
      intro k; induction k with
      | zero => simp [signLists]
      | succ k ih =>
        constructor
        · simp only [signLists, List.length_append, List.length_map, ih.1, Nat.pow_succ]; omega
        · intro ε hε
          simp only [signLists, List.mem_append, List.mem_map] at hε
          rcases hε with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · refine ⟨by simp [(ih.2 s hs).1], fun e he => ?_⟩
            cases he with
            | head => exact Or.inl rfl
            | tail _ h => exact (ih.2 s hs).2 e h
          · refine ⟨by simp [(ih.2 s hs).1], fun e he => ?_⟩
            cases he with
            | head => exact Or.inr rfl
            | tail _ h => exact (ih.2 s hs).2 e h
    have hdouble_bound :
        sumInt (tupleList M gs.length) (fun ss =>
          sumInt (tupleList M gs.length) (fun tt =>
            (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) ≤
        (M : Int) ^ gs.length * (M : Int) ^ gs.length *
          (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m := by
      have hmul_2k :
          (2 ^ gs.length : Int) *
            sumInt (tupleList M gs.length) (fun ss =>
              sumInt (tupleList M gs.length) (fun tt =>
                (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) =
          sumInt (tupleList M gs.length) (fun ss =>
            sumInt (tupleList M gs.length) (fun tt =>
              sumInt (signLists gs.length) (fun ε =>
                (dotInt ε (List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt))) ^ (2 * m)))) := by
        have hconst :
            (2 ^ gs.length : Int) *
              sumInt (tupleList M gs.length) (fun ss =>
                sumInt (tupleList M gs.length) (fun tt =>
                  (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) =
            sumInt (signLists gs.length) (fun _ =>
              sumInt (tupleList M gs.length) (fun ss =>
                sumInt (tupleList M gs.length) (fun tt =>
                  (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m)))) := by
          rw [sumInt_const, (hsign_props gs.length).1, Int.natCast_pow]; rfl
        rw [hconst]
        have hrep :
            sumInt (signLists gs.length) (fun _ =>
              sumInt (tupleList M gs.length) (fun ss =>
                sumInt (tupleList M gs.length) (fun tt =>
                  (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m)))) =
            sumInt (signLists gs.length) (fun ε =>
              sumInt (tupleList M gs.length) (fun ss =>
                sumInt (tupleList M gs.length) (fun tt =>
                  (dotInt ε (List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt))) ^ (2 * m)))) :=
          sumInt_congr _ (fun ε hε =>
            hsym_avg gs ε ((hsign_props gs.length).2 ε hε).1 ((hsign_props gs.length).2 ε hε).2)
        rw [hrep, sumInt_swap]
        refine sumInt_congr _ (fun ss _ => ?_)
        rw [sumInt_swap]
      have htuple_len_mem : ∀ (k : Nat) (u : List (Fin M)), u ∈ tupleList M k → u.length = k := by
        intro k; induction k with
        | zero => intro u hu; simp [tupleList] at hu; subst hu; rfl
        | succ k ih =>
          intro u hu
          simp only [tupleList, List.mem_flatMap, List.mem_map] at hu
          obtain ⟨a, _, v, hv, rfl⟩ := hu
          simp [ih v hv]
      have hsumsq_le : ∀ ss ∈ tupleList M gs.length, ∀ tt ∈ tupleList M gs.length,
          let xs := List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt)
          xs.length = gs.length ∧ sumSqList xs ≤ 4 * (gs.length : Int) * B ^ 2 := by
        intro ss hss tt htt
        have hls := htuple_len_mem gs.length ss hss
        have hlt := htuple_len_mem gs.length tt htt
        have haux : ∀ (hs : List (Fin M → Int)) (u v : List (Fin M)),
            u.length = hs.length → v.length = hs.length →
            (∀ g ∈ hs, ∀ s : Fin M, -B ≤ g s ∧ g s ≤ B) →
            (List.zipWith (fun g p => g p.1 - g p.2) hs (List.zip u v)).length = hs.length ∧
            sumSqList (List.zipWith (fun g p => g p.1 - g p.2) hs (List.zip u v)) ≤
              4 * (hs.length : Int) * B ^ 2 := by
          intro hs; induction hs with
          | nil => intro u v hu hv _; cases u <;> cases v <;> simp [sumSqList] at hu hv ⊢
          | cons g rest ihr =>
            intro u v hu hv hbd
            cases u with | nil => simp at hu | cons a u' =>
            cases v with | nil => simp at hv | cons b v' =>
            have hrec := ihr u' v' (by simp at hu; omega) (by simp at hv; omega)
              (fun h hh => hbd h (List.mem_cons_of_mem g hh))
            simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.length_cons, sumSqList]
            refine ⟨by omega, ?_⟩
            have hga := hbd g (List.mem_cons_self ..) a
            have hgb := hbd g (List.mem_cons_self ..) b
            have hdiff : (g a - g b) ^ 2 ≤ 4 * B ^ 2 := by
              have h1 : 0 ≤ (2 * B - (g a - g b)) * (2 * B + (g a - g b)) :=
                Int.mul_nonneg (by omega) (by omega)
              grind
            have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
            rw [hcast]; grind
        exact haux gs ss tt hls hlt (fun g hg => (hgs g hg).2)
      have hbound_2k :
          (2 ^ gs.length : Int) *
            sumInt (tupleList M gs.length) (fun ss =>
              sumInt (tupleList M gs.length) (fun tt =>
                (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) ≤
          (2 ^ gs.length : Int) *
            ((M : Int) ^ gs.length * (M : Int) ^ gs.length *
              (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m) := by
        rw [hmul_2k]
        have hinner :
            sumInt (tupleList M gs.length) (fun ss =>
              sumInt (tupleList M gs.length) (fun tt =>
                sumInt (signLists gs.length) (fun ε =>
                  (dotInt ε (List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt))) ^ (2 * m)))) ≤
            sumInt (tupleList M gs.length) (fun _ =>
              sumInt (tupleList M gs.length) (fun _ =>
                (2 ^ gs.length : Int) * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)) := by
          refine sumInt_le _ (fun ss hss => sumInt_le _ (fun tt htt => ?_))
          obtain ⟨hlen_xs, hsq_xs⟩ := hsumsq_le ss hss tt htt
          have hkh := khintchine_rademacher_int
            (List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt)) m
          rw [hlen_xs] at hkh
          have hpow_le :
              (sumSqList (List.zipWith (fun g p => g p.1 - g p.2) gs (List.zip ss tt))) ^ m ≤
              (4 * (gs.length : Int) * B ^ 2) ^ m := by
            have hpow_mono : ∀ (a b : Int), 0 ≤ a → a ≤ b → ∀ k : Nat, a ^ k ≤ b ^ k := by
              intro a b ha hab k; induction k with
              | zero => simp
              | succ k ihk =>
                rw [Int.pow_succ, Int.pow_succ]
                exact Int.mul_le_mul ihk hab ha (Int.pow_nonneg (by omega))
            exact hpow_mono _ _ (sumSqList_nonneg _) hsq_xs m
          exact Int.le_trans hkh (Int.mul_le_mul_of_nonneg_left hpow_le
            (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _)))
        have hconst_R :
            sumInt (tupleList M gs.length) (fun _ =>
              sumInt (tupleList M gs.length) (fun _ =>
                (2 ^ gs.length : Int) * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)) =
            (2 ^ gs.length : Int) *
              ((M : Int) ^ gs.length * (M : Int) ^ gs.length *
                (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m) := by
          simp only [sumInt_const, hlen_tuple, Int.natCast_pow]; grind
        rw [hconst_R] at hinner
        exact hinner
      have hpos2 : (0 : Int) < (2 ^ gs.length : Int) := Int.pow_pos (by decide)
      by_cases hok :
          sumInt (tupleList M gs.length) (fun ss =>
            sumInt (tupleList M gs.length) (fun tt =>
              (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) ≤
          (M : Int) ^ gs.length * (M : Int) ^ gs.length *
            (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m
      · exact hok
      · exfalso
        have := Int.mul_pos hpos2 (by omega : 0 <
            sumInt (tupleList M gs.length) (fun ss =>
              sumInt (tupleList M gs.length) (fun tt =>
                (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) -
            (M : Int) ^ gs.length * (M : Int) ^ gs.length *
              (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)
        grind
    -- Combine hjensen summed over ss with hdouble_bound and cancel (M^k)!
    have hsum_j :
        (M : Int) ^ gs.length *
          sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
        (M : Int) ^ gs.length *
          ((M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m) := by
      calc _ = sumInt (tupleList M gs.length) (fun ss =>
              (M : Int) ^ gs.length * (sumListTuple gs ss) ^ (2 * m)) := (sumInt_mul_left _ _ _).symm
        _ ≤ sumInt (tupleList M gs.length) (fun ss =>
              sumInt (tupleList M gs.length) (fun tt =>
                (sumListTuple gs ss - sumListTuple gs tt) ^ (2 * m))) :=
            sumInt_le _ (fun ss _ => hjensen ss)
        _ ≤ (M : Int) ^ gs.length * (M : Int) ^ gs.length *
              (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m := hdouble_bound
        _ = _ := by grind
    have hMk_pos : (0 : Int) < (M : Int) ^ gs.length := Int.pow_pos (by omega)
    have hclean :
        sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
        (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m := by
      by_cases hok :
          sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
          (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m
      · exact hok
      · exfalso
        have := Int.mul_pos hMk_pos (by omega : 0 <
            sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) -
            (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)
        grind
    exact Int.mul_le_mul_of_nonneg_left hclean (Int.pow_nonneg (by omega))

/-- **Clean Marcinkiewicz–Zygmund `L^{2m}` Bound for Independent Mean-Zero Bounded Functions**: -/
theorem mz_symmetrized_moment_int {M : Nat} (hM : 0 < M) (B : Int) (hB : 0 ≤ B)
    (gs : List (Fin M → Int))
    (hgs : ∀ g ∈ gs, sumFinInt M g = 0 ∧ ∀ s : Fin M, -B ≤ g s ∧ g s ≤ B)
    (m : Nat) :
    sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
    (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m := by
  have h := mz_indep_sym_step hM B hB gs hgs m
  have hpos : (0 : Int) < (M : Int) ^ (2 * m) := Int.pow_pos (by omega)
  by_cases hok :
      sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) ≤
      (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m
  · exact hok
  · exfalso
    have := Int.mul_pos hpos (by omega : 0 <
        sumInt (tupleList M gs.length) (fun ss => (sumListTuple gs ss) ^ (2 * m)) -
        (M : Int) ^ gs.length * (doubleFact m : Int) * (4 * (gs.length : Int) * B ^ 2) ^ m)
    grind

/-! ## Section 4: All-Group Croot–Sisask (2010) `L^{2m}` Almost-Periodicity -/

/-- Exact `L^{2m}` almost-periodicity error of `f = 1_U ∘ μ_S` (scaled by `|S|`) under shift `h`:
    `∑_{x ∈ G} (corrInt G U S (x + h) - corrInt G U S x)^(2m)`. -/
def csShiftError {N : Nat} (G : FinAbGroup N) (U S : Fin N → Nat) (m : Nat) (h : Fin N) : Int :=
  sumFinInt N (fun x =>
    ((corrNat G U S (G.add x h) : Int) - (corrNat G U S x : Int)) ^ (2 * m))

/-- Helper: `L^{2m}` triangle inequality `(a + b)^(2m) ≤ 2^(2m - 1) * (a^(2m) + b^(2m))` (`m ≥ 1`). -/
theorem int_pow_2m_add_le (a b : Int) (m : Nat) (hm : 1 ≤ m) :
    (a + b) ^ (2 * m) ≤ (2 ^ (2 * m - 1) : Int) * (a ^ (2 * m) + b ^ (2 * m)) := by
  have hnat := nat_weighted_holder [0, 1] (fun _ => 1)
    (fun i => if i = 0 then Int.natAbs a else Int.natAbs b) (2 * m) (by omega)
  simp only [sumNat, Nat.one_mul, Nat.add_zero, ↓reduceIte] at hnat
  have h1ne0 : ¬ (1 : Nat) = 0 := by decide
  simp only [h1ne0, ↓reduceIte] at hnat
  have h1 : Int.natAbs (a + b) ≤ Int.natAbs a + Int.natAbs b := Int.natAbs_add_le a b
  have h2 := Nat.le_trans (Nat.pow_le_pow_left h1 (2 * m)) hnat
  have habs_pow : ∀ u : Int, ((Int.natAbs u ^ (2 * m) : Nat) : Int) = u ^ (2 * m) := by
    intro u; rw [Int.natCast_pow, Int.pow_mul, Int.pow_mul]; congr 1
    cases u with
    | ofNat k => simp
    | negSucc k =>
      have : (Int.natAbs (Int.negSucc k) : Int) = -(Int.negSucc k) := by omega
      rw [this]; grind
  have hcast := Int.ofNat_le.mpr h2
  have h11 : (1 + 1 : Nat) = 2 := rfl
  rw [h11] at hcast
  rw [habs_pow, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, habs_pow, habs_pow] at hcast
  exact hcast

/-- Iterated `p`-fold `L^{2m}` triangle inequality for `csShiftError`:
    if each `h_j` has `csShiftError ≤ E`, then `h_1 + ... + h_p` has `csShiftError ≤ p^(2m) * E`! -/
def sumFinList {N : Nat} (G : FinAbGroup N) : List (Fin N) → Fin N
  | [] => G.zero
  | h :: hs => G.add h (sumFinList G hs)

theorem csShiftError_sum_le {N : Nat} (G : FinAbGroup N) (U S : Fin N → Nat)
    (m : Nat) (hm : 1 ≤ m) (E : Int) (_hE : 0 ≤ E) :
    ∀ (hs : List (Fin N)),
      (∀ h ∈ hs, csShiftError G U S m h ≤ E) →
      csShiftError G U S m (sumFinList G hs) ≤ (hs.length : Int) ^ (2 * m) * E := by
  intro hs hbd
  cases hs with
  | nil =>
    unfold csShiftError sumFinList sumFinInt
    have h0 : sumInt (List.finRange N) (fun x =>
        ((corrNat G U S (G.add x G.zero) : Int) - (corrNat G U S x : Int)) ^ (2 * m)) = 0 := by
      have : sumInt (List.finRange N) (fun x =>
          ((corrNat G U S (G.add x G.zero) : Int) - (corrNat G U S x : Int)) ^ (2 * m)) =
          sumInt (List.finRange N) (fun _ => 0) :=
        sumInt_congr _ (fun x _ => by rw [G.add_zero, Int.sub_self, Int.zero_pow (by omega)])
      rw [this, sumInt_const]; omega
    rw [h0]
    simp only [List.length_nil, Int.natCast_zero, Int.zero_pow (by omega : 2 * m ≠ 0), Int.zero_mul, Int.le_refl]
  | cons h₀ rest =>
    let L := h₀ :: rest
    change csShiftError G U S m (sumFinList G L) ≤ (L.length : Int) ^ (2 * m) * E
    change ∀ h ∈ L, csShiftError G U S m h ≤ E at hbd
    have hlen : 1 ≤ L.length := by simp [L]
    -- Partial sums `pref i` of `L`
    let pref : Nat → Fin N := fun i => sumFinList G (L.take i)
    have hpref0 : pref 0 = G.zero := rfl
    have hprefL : pref L.length = sumFinList G L := by
      dsimp only [pref]; rw [List.take_length]
    -- Each step `pref (i+1) = pref i + L[i]`
    have hstep_pref : ∀ i : Fin L.length,
        pref (i.val + 1) = G.add (pref i.val) L[i.val] := by
      intro i
      have htake : L.take (i.val + 1) = L.take i.val ++ [L[i.val]] := List.take_succ_eq_append_getElem i.isLt
      have happ : ∀ a b : List (Fin N), sumFinList G (a ++ b) = G.add (sumFinList G a) (sumFinList G b) := by
        intro a b; induction a with
        | nil => simp [sumFinList, G.zero_add]
        | cons x t ih => simp only [List.cons_append, sumFinList, ih, G.add_assoc]
      dsimp only [pref]
      rw [htake, happ]; simp only [sumFinList, G.add_zero]
    -- Telescoping difference at each x:
    have htele : ∀ x : Fin N,
        (corrNat G U S (G.add x (sumFinList G L)) : Int) - (corrNat G U S x : Int) =
        sumInt (List.finRange L.length) (fun i =>
          (corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
          (corrNat G U S (G.add x (pref i.val)) : Int)) := by
      intro x
      have haux : ∀ k : Nat, k ≤ L.length →
          sumInt (List.finRange k) (fun i =>
            (corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
            (corrNat G U S (G.add x (pref i.val)) : Int)) =
          (corrNat G U S (G.add x (pref k)) : Int) - (corrNat G U S x : Int) := by
        intro k; induction k with
        | zero => intro _; simp [List.finRange, sumInt, hpref0, G.add_zero]
        | succ k ih =>
          intro hk
          rw [List.finRange_succ_last, sumInt_append, sumInt_map]
          simp only [sumInt, Int.add_zero, Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]; omega
      rw [haux L.length (Nat.le_refl _), hprefL]
    -- Apply nat_weighted_holder at each x, then sum over x and swap!
    have hpt : ∀ x : Fin N,
        ((corrNat G U S (G.add x (sumFinList G L)) : Int) - (corrNat G U S x : Int)) ^ (2 * m) ≤
        (L.length : Int) ^ (2 * m - 1) *
          sumInt (List.finRange L.length) (fun i =>
            ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
             (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m)) := by
      intro x
      rw [htele x]
      have hnat := nat_weighted_holder (List.finRange L.length) (fun _ => 1)
        (fun i => Int.natAbs ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
          (corrNat G U S (G.add x (pref i.val)) : Int))) (2 * m) (by omega)
      have htri : ∀ (l : List (Fin L.length)) (f : Fin L.length → Int),
          Int.natAbs (sumInt l f) ≤ sumNat l (fun i => 1 * Int.natAbs (f i)) := by
        intro l f; induction l with
        | nil => simp [sumInt, sumNat]
        | cons a t ih =>
          simp only [sumInt, sumNat]
          have h1 := Int.natAbs_add_le (f a) (sumInt t f)
          have h2 := Nat.add_le_add_left ih (Int.natAbs (f a))
          omega
      have h1 := Nat.le_trans (Nat.pow_le_pow_left (htri _ _) (2 * m)) hnat
      rw [sumNat_const, List.length_finRange, Nat.mul_one] at h1
      have habs_pow : ∀ u : Int, ((Int.natAbs u ^ (2 * m) : Nat) : Int) = u ^ (2 * m) := by
        intro u; rw [Int.natCast_pow, Int.pow_mul, Int.pow_mul]; congr 1
        cases u with
        | ofNat k => simp
        | negSucc k =>
          have : (Int.natAbs (Int.negSucc k) : Int) = -(Int.negSucc k) := by omega
          rw [this]; grind
      have hcast := Int.ofNat_le.mpr h1
      rw [habs_pow, Int.natCast_mul, Int.natCast_pow, sumInt_ofNat] at hcast
      have hR : sumInt (List.finRange L.length) (fun i =>
            ((1 * Int.natAbs ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
              (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m) : Nat) : Int)) =
          sumInt (List.finRange L.length) (fun i =>
            ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
             (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m)) :=
        sumInt_congr _ (fun i _ => by rw [Nat.one_mul]; exact habs_pow _)
      rw [hR] at hcast
      exact hcast
    unfold csShiftError sumFinInt
    calc sumInt (List.finRange N) (fun x =>
            ((corrNat G U S (G.add x (sumFinList G L)) : Int) - (corrNat G U S x : Int)) ^ (2 * m))
        ≤ sumInt (List.finRange N) (fun x =>
            (L.length : Int) ^ (2 * m - 1) *
              sumInt (List.finRange L.length) (fun i =>
                ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
                 (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m))) :=
          sumInt_le _ (fun x _ => hpt x)
      _ = (L.length : Int) ^ (2 * m - 1) *
            sumInt (List.finRange L.length) (fun i =>
              sumFinInt N (fun x =>
                ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
                 (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m))) := by
          rw [sumInt_mul_left, sumInt_swap]; rfl
      _ ≤ (L.length : Int) ^ (2 * m - 1) *
            sumInt (List.finRange L.length) (fun _ => E) := by
          refine Int.mul_le_mul_of_nonneg_left (sumInt_le _ (fun i _ => ?_)) (Int.pow_nonneg (by omega))
          have hshift :
              sumFinInt N (fun x =>
                ((corrNat G U S (G.add x (pref (i.val + 1))) : Int) -
                 (corrNat G U S (G.add x (pref i.val)) : Int)) ^ (2 * m)) =
              csShiftError G U S m L[i.val] := by
            unfold csShiftError
            have hre := G.sumFinInt_translate (pref i.val) (fun y =>
              ((corrNat G U S (G.add y L[i.val]) : Int) - (corrNat G U S y : Int)) ^ (2 * m))
            rw [← hre]
            unfold sumFinInt
            refine sumInt_congr _ (fun x _ => ?_)
            rw [hstep_pref i, G.add_assoc]
          rw [hshift]
          exact hbd L[i.val] (List.getElem_mem i.isLt)
      _ = (L.length : Int) ^ (2 * m) * E := by
          rw [sumInt_const, List.length_finRange, ← Int.mul_assoc]
          have hpow : (L.length : Int) ^ (2 * m - 1) * (L.length : Int) = (L.length : Int) ^ (2 * m) := by
            have : 2 * m = (2 * m - 1) + 1 := by omega
            conv => rhs; rw [this]
            rw [Int.pow_succ]
          rw [hpow]

/-- **All-Group Deterministic Croot–Sisask (2010) `L^{2m}` Almost-Periodicity Theorem (`∀ G`)**:
    For ANY `FinAbGroup N` (`N > 0`), ANY `0/1` indicators `U, S : Fin N → Nat` with `|S| > 0`,
    ANY `k ≥ 1`, and ANY `m ≥ 1`:
    there exists a subset `T ⊆ S` (`∀ t, T t = 1 → S t = 1`) with
      `2 * |T| * N^(k - 1) ≥ |S|^k`
    such that for EVERY `t₁, t₂ ∈ T`, `h = t₁ - t₂` satisfies the exact `L^{2m}` almost-periodicity bound:
      `(k : Int)^(2m) * csShiftError G U S m (G.sub t₁ t₂) ≤ 2^(2m+1) * N * (2m - 1)!! * (4 * k * |S|^2)^m`! -/
theorem croot_sisask_l2m_finab {N : Nat} (hN : 0 < N) (G : FinAbGroup N)
    (U S : Fin N → Nat)
    (hU01 : ∀ x, U x = 0 ∨ U x = 1) (hS01 : ∀ x, S x = 0 ∨ S x = 1)
    (hSpos : 0 < sumFin N S) (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ T : Fin N → Nat,
      (∀ t, T t = 0 ∨ T t = 1) ∧
      (∀ t, T t = 1 → S t = 1) ∧
      (sumFin N S) ^ k ≤ 2 * sumFin N T * N ^ (k - 1) ∧
      ∀ t₁ t₂ : Fin N, T t₁ = 1 → T t₂ = 1 →
        (k : Int) ^ (2 * m) * csShiftError G U S m (G.sub t₁ t₂) ≤
        (2 ^ (2 * m + 1) : Int) * (N : Int) * (doubleFact m : Int) *
          (4 * (k : Int) * (sumFin N S : Int) ^ 2) ^ m := by
  -- Enumerate S as a list `sList` of length `M = |S| > 0`
  let sList : List (Fin N) := (List.finRange N).filter (fun s => decide (S s = 1))
  have hsList_len : sList.length = sumFin N S := by
    have haux : ∀ l : List (Fin N), (l.filter (fun s => decide (S s = 1))).length = sumNat l S := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons, sumNat]
        rcases hS01 a with h0 | h1
        · simp [h0, ih]
        · simp [h1, ih]; omega
    exact haux (List.finRange N)
  let M := sList.length
  have hMpos : 0 < M := by dsimp only [M]; rw [hsList_len]; exact hSpos
  have hsList_nodup : sList.Nodup := (List.nodup_finRange N).sublist List.filter_sublist
  have hsList_mem : ∀ x : Fin N, x ∈ sList ↔ S x = 1 := by
    intro x; simp [sList, List.mem_finRange]
  -- Map Fin M → Fin N via sList[i]
  let idxToS : Fin M → Fin N := fun i => sList[i.val]
  -- Exact sum over Fin M equals sum over S!
  have hsum_idxToS : ∀ f : Fin N → Int,
      sumFinInt M (fun i => f (idxToS i)) = sumInt sList f := by
    intro f
    unfold sumFinInt
    have haux : ∀ (l : List (Fin N)),
        sumInt (List.finRange l.length) (fun i => f l[i.val]) = sumInt l f := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        have hstep : sumInt (List.finRange (t.length + 1)) (fun i => f (a :: t)[i.val]) =
            f a + sumInt (List.finRange t.length) (fun i => f t[i.val]) := by
          rw [List.finRange_succ, sumInt, sumInt_map]; rfl
        exact hstep.trans (congrArg (fun z => f a + z) ih)
    exact haux sList
  have hcorr_eq_sList : ∀ x : Fin N,
      (corrNat G U S x : Int) = sumFinInt M (fun i => (U (G.sub (idxToS i) x) : Int)) := by
    intro x
    rw [hsum_idxToS (fun s => (U (G.sub s x) : Int))]
    have hre : (corrNat G U S x : Int) = sumFinInt N (fun s => (U (G.sub s x) : Int) * (S s : Int)) := by
      rw [corrInt_ofNat]
      unfold corrInt
      have htr := G.sumFinInt_translate x (fun y => (U (G.sub y x) : Int) * (S y : Int))
      rw [← htr]
      unfold sumFinInt
      refine sumInt_congr _ (fun y _ => ?_)
      have hsub : G.sub (G.add y x) x = y := G.add_neg_cancel_right y x
      rw [hsub]
    rw [hre]
    have hfilt : ∀ (l : List (Fin N)) (f : Fin N → Int),
        sumInt l (fun s => f s * (S s : Int)) =
        sumInt (l.filter (fun s => decide (S s = 1))) f := by
      intro l f; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [sumInt, List.filter_cons]
        rcases hS01 a with h0 | h1
        · simp only [h0, Int.ofNat_zero, Int.mul_zero, Int.zero_add,
            decide_eq_false (by decide : (0 : Nat) ≠ 1), Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [h1, Int.ofNat_one, Int.mul_one, decide_true, ↓reduceIte, sumInt, ih]
    exact hfilt (List.finRange N) (fun s => (U (G.sub s x) : Int))
  -- For each x : Fin N, define mean-zero bounded g_x : Fin M → Int:
  -- g_x(i) = M * U(idxToS i - x) - corrNat G U S x  (so |g_x(i)| ≤ M and ∑_i g_x(i) = 0!)
  let gx : Fin N → (Fin M → Int) := fun x i =>
    (M : Int) * (U (G.sub (idxToS i) x) : Int) - (corrNat G U S x : Int)
  have hgx_props : ∀ x : Fin N,
      sumFinInt M (gx x) = 0 ∧ ∀ i : Fin M, -(M : Int) ≤ gx x i ∧ gx x i ≤ (M : Int) := by
    intro x
    constructor
    · unfold sumFinInt; dsimp only [gx]
      rw [sumInt_sub, sumInt_mul_left, sumInt_const, List.length_finRange]
      have hc := hcorr_eq_sList x
      unfold sumFinInt at hc
      rw [← hc]; omega
    · intro i; dsimp only [gx]
      have hcorr_le : corrNat G U S x ≤ M := by
        have h1 : (corrNat G U S x : Int) ≤ (M : Int) := by
          rw [hcorr_eq_sList x]
          have hle : sumFinInt M (fun j => (U (G.sub (idxToS j) x) : Int)) ≤
              sumFinInt M (fun _ => (1 : Int)) := by
            refine sumInt_le _ (fun j _ => ?_)
            rcases hU01 (G.sub (idxToS j) x) with h0 | h1 <;> omega
          unfold sumFinInt at hle
          rw [sumInt_const, List.length_finRange, Int.mul_one] at hle
          exact hle
        omega
      rcases hU01 (G.sub (idxToS i) x) with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
  -- Apply mz_symmetrized_moment_int to k copies of `gx x`, for each x : Fin N!
  -- Empirical sum for tuple `is : List (Fin M)` at `x`:
  -- `empSum is x = sumListTuple (List.replicate k (gx x)) is = M * (∑_{j ∈ is} U(idxToS j - x)) - k * corrNat G U S x`
  let empErr : List (Fin M) → Int := fun is =>
    sumFinInt N (fun x => (sumListTuple (List.replicate k (gx x)) is) ^ (2 * m))
  have hempErr_nn : ∀ is : List (Fin M), 0 ≤ empErr is := fun is =>
    sumInt_nonneg _ (fun x _ => by rw [Int.pow_mul]; exact Int.pow_nonneg (int_sq_nonneg _))
  -- Total error over all `is ∈ tupleList M k`:
  have htotal_err :
      sumInt (tupleList M k) empErr ≤
      (N : Int) * ((M : Int) ^ k * (doubleFact m : Int) * (4 * (k : Int) * (M : Int) ^ 2) ^ m) := by
    unfold empErr sumFinInt
    rw [sumInt_swap]
    have hpt : ∀ x ∈ List.finRange N,
        sumInt (tupleList M k) (fun is => (sumListTuple (List.replicate k (gx x)) is) ^ (2 * m)) ≤
        (M : Int) ^ k * (doubleFact m : Int) * (4 * (k : Int) * (M : Int) ^ 2) ^ m := by
      intro x _
      have hmz := mz_symmetrized_moment_int hMpos (M : Int) (by omega)
        (List.replicate k (gx x))
        (fun g hg => by
          have := List.eq_of_mem_replicate hg; subst this; exact hgx_props x) m
      simpa only [List.length_replicate] using hmz
    have hle := sumInt_le (List.finRange N) hpt
    rw [sumInt_const, List.length_finRange] at hle
    exact hle
  -- Markov: let Good(is) ↔ empErr is ≤ 2 * N * (2m-1)!! * (4 k M^2)^m!
  -- Then 2 * |Good| ≥ M^k!
  let Bnd : Int := 2 * (N : Int) * (doubleFact m : Int) * (4 * (k : Int) * (M : Int) ^ 2) ^ m
  have hBnd_pos : 0 < Bnd := by
    dsimp only [Bnd]
    have h1 : (0 : Int) < 2 * (N : Int) := by omega
    have h2 : (0 : Int) < (doubleFact m : Int) := by have := doubleFact_pos m; omega
    have h3 : (0 : Int) < (4 * (k : Int) * (M : Int) ^ 2) ^ m := by
      refine Int.pow_pos ?_
      have hM2 : (0 : Int) < (M : Int) ^ 2 := Int.pow_pos (by omega)
      have := Int.mul_pos (by omega : (0 : Int) < 4 * (k : Int)) hM2
      exact this
    exact Int.mul_pos (Int.mul_pos h1 h2) h3
  let isGood : List (Fin M) → Bool := fun is => decide (empErr is ≤ Bnd)
  have hlen_tupleM : ∀ r : Nat, (tupleList M r).length = M ^ r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      simp only [tupleList, List.length_flatMap]
      have hconst : ∀ l : List (Fin M), (l.map (fun _ => (tupleList M r).length)).sum =
          l.length * (tupleList M r).length := by
        intro l; induction l with
        | nil => simp
        | cons _ t iht => simp [List.map_cons, List.sum_cons, iht, Nat.add_mul, Nat.one_mul]; omega
      have hmap : (List.finRange M).map (fun a => ((tupleList M r).map (fun u => a :: u)).length) =
          (List.finRange M).map (fun _ => (tupleList M r).length) := by
        congr 1; funext a; exact List.length_map _
      rw [hmap, hconst, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]
  have hmarkov : M ^ k ≤ 2 * ((tupleList M k).filter isGood).length := by
    let goodCnt := ((tupleList M k).filter isGood).length
    let badCnt := ((tupleList M k).filter (fun is => !isGood is)).length
    change M ^ k ≤ 2 * goodCnt
    have hpart : goodCnt + badCnt = M ^ k := by
      have haux : ∀ (l : List (List (Fin M))),
          (l.filter isGood).length + (l.filter (fun x => !isGood x)).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, List.length_cons]
          cases isGood a <;> simp <;> omega
      rw [← hlen_tupleM k]; exact haux (tupleList M k)
    have hbad_sum : (badCnt : Int) * Bnd ≤ sumInt (tupleList M k) empErr := by
      have haux : ∀ l : List (List (Fin M)),
          ((l.filter (fun is => !isGood is)).length : Int) * Bnd ≤ sumInt l empErr := by
        intro l; induction l with
        | nil => simp [sumInt]
        | cons a t ih =>
          simp only [List.filter_cons, sumInt]
          cases hga : isGood a
          · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
            have hgt : Bnd < empErr a := by
              have : ¬ (empErr a ≤ Bnd) := by
                intro hle; have : isGood a = true := decide_eq_true hle; rw [hga] at this; cases this
              omega
            have hcast : (((t.filter (fun is => !isGood is)).length + 1 : Nat) : Int) =
                ((t.filter (fun is => !isGood is)).length : Int) + 1 := by omega
            rw [hcast, Int.add_mul, Int.one_mul]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hnn := hempErr_nn a; omega
      exact haux (tupleList M k)
    have h2B : 2 * ((N : Int) * (doubleFact m : Int) * (4 * (k : Int) * (M : Int) ^ 2) ^ m) = Bnd := by
      dsimp only [Bnd]; grind
    have hmul2 : 2 * ((badCnt : Int) * Bnd) ≤ (M : Int) ^ k * Bnd := by
      have := Int.mul_le_mul_of_nonneg_left (Int.le_trans hbad_sum htotal_err) (by decide : (0 : Int) ≤ 2)
      calc 2 * ((badCnt : Int) * Bnd)
          ≤ 2 * ((N : Int) * ((M : Int) ^ k * (doubleFact m : Int) *
              (4 * (k : Int) * (M : Int) ^ 2) ^ m)) := this
        _ = (M : Int) ^ k * (2 * ((N : Int) * (doubleFact m : Int) *
              (4 * (k : Int) * (M : Int) ^ 2) ^ m)) := by grind
        _ = (M : Int) ^ k * Bnd := by rw [h2B]
    have h2bad : 2 * (badCnt : Int) ≤ (M : Int) ^ k := by
      by_cases hok : 2 * (badCnt : Int) ≤ (M : Int) ^ k
      · exact hok
      · exfalso
        have := Int.mul_pos (by omega : 0 < 2 * (badCnt : Int) - (M : Int) ^ k) hBnd_pos
        grind
    have h2bad_nat : 2 * badCnt ≤ M ^ k := by
      have hcast : ((2 * badCnt : Nat) : Int) ≤ ((M ^ k : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; exact h2bad
      exact Int.ofNat_le.mp hcast
    omega
  -- Fiber pigeonhole over difference tuples u ∈ tupleList N (k - 1)!
  -- Write k = k' + 1!
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  -- Map `is = i₀ :: rest` (length k' + 1) to difference tuple `diffVec is = rest.map (fun j => G.sub (idxToS j) (idxToS i₀))`!
  let diffVec : List (Fin M) → List (Fin N)
    | [] => []
    | i₀ :: rest => rest.map (fun j => G.sub (idxToS j) (idxToS i₀))
  -- For any `u ∈ tupleList N k'`, count good tuples with `diffVec = u`!
  let goodList := (tupleList M (k' + 1)).filter isGood
  -- Note every element of goodList has diffVec ∈ tupleList N k'!
  have hmem_tupleN : ∀ (r : Nat) (v : List (Fin N)), v.length = r → v ∈ tupleList N r := by
    intro r; induction r with
    | zero => intro v hv; cases v with | nil => simp [tupleList] | cons _ _ => simp at hv
    | succ r ih =>
      intro v hv; cases v with
      | nil => simp at hv
      | cons a t =>
        simp only [tupleList, List.mem_flatMap, List.mem_map]
        exact ⟨a, List.mem_finRange a, t, ih t (by simp at hv; omega), rfl⟩
  have htupleM_len : ∀ (r : Nat) (v : List (Fin M)), v ∈ tupleList M r → v.length = r := by
    intro r; induction r with
    | zero => intro v hv; simp [tupleList] at hv; subst hv; rfl
    | succ r ih =>
      intro v hv; simp only [tupleList, List.mem_flatMap, List.mem_map] at hv
      obtain ⟨_, _, t, ht, rfl⟩ := hv; simp [ih t ht]
  have hnodup_tupleN : ∀ r : Nat, (tupleList N r).Nodup := by
    intro r; induction r with
    | zero => simp [tupleList]
    | succ r ih =>
      simp only [tupleList]
      have hfm : ∀ (l : List (Fin N)), l.Nodup →
          (l.flatMap (fun a => (tupleList N r).map (fun u => a :: u))).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t iht =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, iht hnd.2, ?_⟩
          · -- nodup of map (a :: ·)
            have hinj : ∀ u v : List (Fin N), a :: u = a :: v → u = v := fun _ _ h => List.cons.inj h |>.2
            have haux : ∀ (ls : List (List (Fin N))), ls.Nodup → (ls.map (fun u => a :: u)).Nodup := by
              intro ls; induction ls with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ihx =>
                intro hxnd; rw [List.nodup_cons] at hxnd
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihx hxnd.2⟩
                intro hmem; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
                have := hinj y x heq; subst this; exact hxnd.1 hy
            exact haux (tupleList N r) ih
          · intro x hx y hy heq
            subst heq
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
            simp only [List.mem_flatMap, List.mem_map] at hy
            obtain ⟨b, hb, v, _, heq2⟩ := hy
            have hba : b = a := (List.cons.inj heq2).1
            subst hba; exact hnd.1 hb
      exact hfm (List.finRange N) (List.nodup_finRange N)
  -- Sum of fiber counts over all u ∈ tupleList N k' equals goodList.length!
  let fiberCount (u : List (Fin N)) : Nat :=
    (goodList.filter (fun is => decide (diffVec is = u))).length
  have hsum_fibers : sumNat (tupleList N k') fiberCount = goodList.length := by
    have haux : ∀ (ls : List (List (Fin M))),
        (∀ is ∈ ls, diffVec is ∈ tupleList N k') →
        sumNat (tupleList N k') (fun u => (ls.filter (fun is => decide (diffVec is = u))).length) =
        ls.length := by
      intro ls; induction ls with
      | nil =>
        intro _
        have : sumNat (tupleList N k') (fun _ => 0) = 0 := by rw [sumNat_const]; simp
        exact this
      | cons a t ih =>
        intro hmem
        have hstep : ∀ u ∈ tupleList N k',
            ((a :: t).filter (fun is => decide (diffVec is = u))).length =
            (if diffVec a = u then 1 else 0) + (t.filter (fun is => decide (diffVec is = u))).length := by
          intro u _
          simp only [List.filter_cons]
          by_cases heq : diffVec a = u
          · simp [heq]; omega
          · simp [heq]
        rw [sumNat_congr _ hstep, sumNat_add, ih (fun x hx => hmem x (List.mem_cons_of_mem a hx))]
        have hdelta : ∀ (l : List (List (Fin N))) (v : List (Fin N)),
            l.Nodup → v ∈ l → sumNat l (fun u => if v = u then 1 else 0) = 1 := by
          intro l v; induction l with
          | nil => intro _ hm'; cases hm'
          | cons hd tl iht =>
            intro hnd hm'; rw [List.nodup_cons] at hnd; simp only [sumNat]
            by_cases heq : v = hd
            · subst heq; simp only [↓reduceIte]
              have h0 : sumNat tl (fun u => if v = u then 1 else 0) = 0 := by
                have : sumNat tl (fun u => if v = u then 1 else 0) = sumNat tl (fun _ => 0) :=
                  sumNat_congr tl (fun y hy => by
                    have hne : v ≠ y := fun h => hnd.1 (h ▸ hy)
                    simp only [hne, ↓reduceIte])
                rw [this, sumNat_const]; simp
              omega
            · simp only [heq, ↓reduceIte, Nat.zero_add]
              cases hm' with
              | head => exact absurd rfl heq
              | tail _ h => exact iht hnd.2 h
        rw [hdelta (tupleList N k') (diffVec a) (hnodup_tupleN k') (hmem a (List.mem_cons_self ..))]
        simp [Nat.add_comm]
    refine haux goodList (fun is his => ?_)
    have hmem_all : is ∈ tupleList M (k' + 1) := (List.mem_filter.mp his).1
    have hlen_is := htupleM_len (k' + 1) is hmem_all
    cases is with
    | nil => simp at hlen_is
    | cons i₀ rest =>
      refine hmem_tupleN k' (diffVec (i₀ :: rest)) ?_
      simp [diffVec]; simp at hlen_is; omega
  have htupleN_len : ∀ r : Nat, (tupleList N r).length = N ^ r := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
      simp only [tupleList, List.length_flatMap]
      have hconst : ∀ l : List (Fin N), (l.map (fun _ => (tupleList N r).length)).sum =
          l.length * (tupleList N r).length := by
        intro l; induction l with
        | nil => simp
        | cons _ t iht => simp [List.map_cons, List.sum_cons, iht, Nat.add_mul, Nat.one_mul]; omega
      have hmap : (List.finRange N).map (fun a => ((tupleList N r).map (fun u => a :: u)).length) =
          (List.finRange N).map (fun _ => (tupleList N r).length) := by
        congr 1; funext a; exact List.length_map _
      rw [hmap, hconst, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]
  have htupleN_ne : tupleList N k' ≠ [] := by
    intro heq
    have hlen := htupleN_len k'
    rw [heq, List.length_nil] at hlen
    have : 0 < N ^ k' := Nat.pow_pos hN
    omega
  obtain ⟨u₀, _, hu₀⟩ := exists_ge_avg_nat (tupleList N k') htupleN_ne fiberCount
  rw [hsum_fibers, htupleN_len k'] at hu₀
  -- Define T as the indicator of first coordinates `idxToS i₀` appearing in the fiber `u₀`!
  let fibList := goodList.filter (fun is => decide (diffVec is = u₀))
  let T : Fin N → Nat := fun t =>
    if fibList.any (fun is => match is with | [] => false | i₀ :: _ => decide (idxToS i₀ = t))
    then 1 else 0
  -- Key injectivity on fibList: if `is₁, is₂ ∈ fibList` have the SAME first coordinate `idxToS i₀`,
  -- then `is₁ = is₂` (because `idxToS` is injective on `Fin M` and `diffVec = u₀` determines EVERY coordinate!).
  have hidx_inj : ∀ i j : Fin M, idxToS i = idxToS j → i = j := by
    intro i j hij
    dsimp only [idxToS] at hij
    have haux : ∀ (l : List (Fin N)), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
        l[a] = l[b] → a = b := by
      intro l; induction l with
      | nil => intro _ a _ ha; simp at ha
      | cons x xs ih =>
        intro hnd a b ha hb heq
        rw [List.nodup_cons] at hnd
        cases a with
        | zero =>
          cases b with
          | zero => rfl
          | succ b' =>
            exfalso; simp at heq
            have hmem : xs[b']'(by simp at hb; omega) ∈ xs := List.getElem_mem _
            exact hnd.1 (heq ▸ hmem)
        | succ a' =>
          cases b with
          | zero =>
            exfalso; simp at heq
            have hmem : xs[a']'(by simp at ha; omega) ∈ xs := List.getElem_mem _
            exact hnd.1 (heq ▸ hmem)
          | succ b' =>
            simp at heq
            have := ih hnd.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq
            omega
    exact Fin.ext (haux sList hsList_nodup i.val j.val i.isLt j.isLt hij)
  have hfib_inj : ∀ is₁ is₂ : List (Fin M),
      is₁ ∈ fibList → is₂ ∈ fibList →
      match is₁, is₂ with
      | i₁ :: _, i₂ :: _ => idxToS i₁ = idxToS i₂ → is₁ = is₂
      | _, _ => True := by
    intro is₁ is₂ h1 h2
    cases is₁ with
    | nil => trivial
    | cons i₁ r₁ =>
      cases is₂ with
      | nil => trivial
      | cons i₂ r₂ =>
        intro heq_head
        have hi : i₁ = i₂ := hidx_inj i₁ i₂ heq_head
        subst hi
        have hd1 : diffVec (i₁ :: r₁) = u₀ := of_decide_eq_true (List.mem_filter.mp h1).2
        have hd2 : diffVec (i₁ :: r₂) = u₀ := of_decide_eq_true (List.mem_filter.mp h2).2
        have hmap_eq : r₁.map (fun j => G.sub (idxToS j) (idxToS i₁)) =
            r₂.map (fun j => G.sub (idxToS j) (idxToS i₁)) := hd1.trans hd2.symm
        have hsub_inj : ∀ a b : Fin M, G.sub (idxToS a) (idxToS i₁) = G.sub (idxToS b) (idxToS i₁) → a = b := by
          intro a b hab
          have := congrArg (fun z => G.add z (idxToS i₁)) hab
          simp only [FinAbGroup.sub, G.neg_add_cancel_right] at this
          exact hidx_inj a b this
        have hlist_eq : ∀ (l₁ l₂ : List (Fin M)),
            l₁.map (fun j => G.sub (idxToS j) (idxToS i₁)) =
            l₂.map (fun j => G.sub (idxToS j) (idxToS i₁)) → l₁ = l₂ := by
          intro l₁; induction l₁ with
          | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
          | cons a t₁ ih =>
            intro l₂ h; cases l₂ with
            | nil => simp at h
            | cons b t₂ =>
              simp only [List.map_cons, List.cons.injEq] at h
              rw [hsub_inj a b h.1, ih t₂ h.2]
        rw [hlist_eq r₁ r₂ hmap_eq]
  -- Hence fibList.length ≤ sumFin N T!
  have hfib_nodup : fibList.Nodup := by
    have hnodup_M : ∀ r : Nat, (tupleList M r).Nodup := by
      intro r; induction r with
      | zero => simp [tupleList]
      | succ r ih =>
        simp only [tupleList]
        have hfm : ∀ (l : List (Fin M)), l.Nodup →
            (l.flatMap (fun a => (tupleList M r).map (fun u => a :: u))).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a t iht =>
            intro hnd; rw [List.nodup_cons] at hnd
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, iht hnd.2, ?_⟩
            · have haux : ∀ (ls : List (List (Fin M))), ls.Nodup → (ls.map (fun u => a :: u)).Nodup := by
                intro ls; induction ls with
                | nil => intro _; exact List.nodup_nil
                | cons x xs ihx =>
                  intro hxnd; rw [List.nodup_cons] at hxnd
                  rw [List.map_cons, List.nodup_cons]
                  refine ⟨?_, ihx hxnd.2⟩
                  intro hmem; obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
                  have := (List.cons.inj heq).2; subst this; exact hxnd.1 hy
              exact haux (tupleList M r) ih
            · intro x hx y hy heq; subst heq
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
              simp only [List.mem_flatMap, List.mem_map] at hy
              obtain ⟨b, hb, _, _, heq2⟩ := hy
              have := (List.cons.inj heq2).1; subst this; exact hnd.1 hb
        exact hfm (List.finRange M) (List.nodup_finRange M)
    exact ((hnodup_M (k' + 1)).sublist List.filter_sublist).sublist List.filter_sublist
  have hcardT : fibList.length ≤ sumFin N T := by
    let headOf : List (Fin M) → Fin N
      | [] => G.zero
      | i₀ :: _ => idxToS i₀
    have hheads_nodup : (fibList.map headOf).Nodup := by
      have haux : ∀ (l : List (List (Fin M))), l.Nodup → (∀ x ∈ l, x ∈ fibList) →
          (l.map headOf).Nodup := by
        intro l; induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd hsub
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem a hx))⟩
          intro hmem
          obtain ⟨b, hb, hba⟩ := List.mem_map.mp hmem
          have ha_fib := hsub a (List.mem_cons_self ..)
          have hb_fib := hsub b (List.mem_cons_of_mem a hb)
          have ha_len := htupleM_len (k' + 1) a (List.mem_filter.mp (List.mem_filter.mp ha_fib).1).1
          have hb_len := htupleM_len (k' + 1) b (List.mem_filter.mp (List.mem_filter.mp hb_fib).1).1
          cases a with | nil => simp at ha_len | cons i₁ r₁ =>
          cases b with | nil => simp at hb_len | cons i₂ r₂ =>
          have heq := hfib_inj (i₂ :: r₂) (i₁ :: r₁) hb_fib ha_fib hba
          rw [heq] at hb; exact hnd.1 hb
      exact haux fibList hfib_nodup (fun _ h => h)
    have hheads_sub : ∀ t ∈ fibList.map headOf, t ∈ (List.finRange N).filter (fun x => decide (T x = 1)) := by
      intro t ht
      obtain ⟨is, his, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_filter]
      refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
      have his_len := htupleM_len (k' + 1) is (List.mem_filter.mp (List.mem_filter.mp his).1).1
      cases is with
      | nil => simp at his_len
      | cons i₀ rest =>
        dsimp only [T, headOf]
        have hany : fibList.any (fun js => match js with | [] => false | j₀ :: _ => decide (idxToS j₀ = idxToS i₀)) = true :=
          List.any_eq_true.mpr ⟨i₀ :: rest, his, decide_eq_true rfl⟩
        rw [hany]; rfl
    have hlen_le : (fibList.map headOf).length ≤ ((List.finRange N).filter (fun x => decide (T x = 1))).length := by
      have hsub_len : ∀ (l₁ l₂ : List (Fin N)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
        intro l₁; induction l₁ with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a t ih =>
          intro l₂ hnd hsub
          rw [List.nodup_cons] at hnd
          have ha2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
          -- Remove first occurrence of `a` via `l₂.erase a`
          have hsub_er : ∀ x ∈ t, x ∈ l₂.erase a := by
            intro x hx
            have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
          have hrec := ih (l₂.erase a) hnd.2 hsub_er
          have hlen_er : (l₂.erase a).length + 1 = l₂.length := by
            rw [List.length_erase_of_mem ha2]
            have : 0 < l₂.length := List.length_pos_of_mem ha2
            omega
          simp only [List.length_cons]; omega
      exact hsub_len _ _ hheads_nodup hheads_sub
    have hfilt_T : ((List.finRange N).filter (fun x => decide (T x = 1))).length = sumFin N T := by
      have hT01 : ∀ x, T x = 0 ∨ T x = 1 := fun x => by dsimp only [T]; split <;> simp
      have haux : ∀ l : List (Fin N), (l.filter (fun x => decide (T x = 1))).length = sumNat l T := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, sumNat]
          rcases hT01 a with h0 | h1
          · simp [h0, ih]
          · simp [h1, ih]; omega
      exact haux (List.finRange N)
    rw [List.length_map, hfilt_T] at hlen_le
    exact hlen_le
  -- Now prove all 4 conjuncts for T!
  refine ⟨T, fun t => by dsimp only [T]; split <;> simp, ?_, ?_, ?_⟩
  · -- T t = 1 → S t = 1
    intro t ht
    dsimp only [T] at ht
    by_cases hany : fibList.any (fun is => match is with | [] => false | i₀ :: _ => decide (idxToS i₀ = t)) = true
    · obtain ⟨is, _, hmatch⟩ := List.any_eq_true.mp hany
      cases is with
      | nil => simp at hmatch
      | cons i₀ _ =>
        have heq : idxToS i₀ = t := of_decide_eq_true hmatch
        rw [← heq]
        exact (hsList_mem (idxToS i₀)).mp (List.getElem_mem i₀.isLt)
    · rw [Bool.eq_false_iff.mpr hany] at ht; simp at ht
  · -- |S|^(k'+1) ≤ 2 * |T| * N^k'
    rw [← hsList_len]
    calc M ^ (k' + 1) ≤ 2 * goodList.length := hmarkov
      _ ≤ 2 * (N ^ k' * fibList.length) := Nat.mul_le_mul_left 2 hu₀
      _ ≤ 2 * (N ^ k' * sumFin N T) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcardT)
      _ = 2 * sumFin N T * N ^ k' := by grind
  · -- Exact L^{2m} almost-periodicity bound for every t₁, t₂ ∈ T!
    intro t₁ t₂ ht₁ ht₂
    have hex : ∀ t : Fin N, T t = 1 → ∃ is ∈ fibList, match is with | [] => False | i₀ :: _ => idxToS i₀ = t := by
      intro t ht; dsimp only [T] at ht
      by_cases hany : fibList.any (fun is => match is with | [] => false | i₀ :: _ => decide (idxToS i₀ = t)) = true
      · obtain ⟨is, his, hm'⟩ := List.any_eq_true.mp hany
        refine ⟨is, his, ?_⟩
        cases is with
        | nil => simp at hm'
        | cons i₀ _ => exact of_decide_eq_true hm'
      · rw [Bool.eq_false_iff.mpr hany] at ht; simp at ht
    obtain ⟨is₁, his₁, hhead₁⟩ := hex t₁ ht₁
    obtain ⟨is₂, his₂, hhead₂⟩ := hex t₂ ht₂
    have hlen₁ := htupleM_len (k' + 1) is₁ (List.mem_filter.mp (List.mem_filter.mp his₁).1).1
    have hlen₂ := htupleM_len (k' + 1) is₂ (List.mem_filter.mp (List.mem_filter.mp his₂).1).1
    cases is₁ with | nil => simp at hlen₁ | cons i₁ r₁ =>
    cases is₂ with | nil => simp at hlen₂ | cons i₂ r₂ =>
    dsimp only at hhead₁ hhead₂
    -- Key shift-invariance: for EVERY x, the empirical sums on `is₁` at `x + (t₁ - t₂)` and `is₂` at `x` agree!
    have hdiff_eq : diffVec (i₁ :: r₁) = diffVec (i₂ :: r₂) :=
      (of_decide_eq_true (List.mem_filter.mp his₁).2).trans
        (of_decide_eq_true (List.mem_filter.mp his₂).2).symm
    have hshift_emp : ∀ x : Fin N,
        sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁) +
          ((k' + 1 : Nat) : Int) * (corrNat G U S (G.add x (G.sub t₁ t₂)) : Int) =
        sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂) +
          ((k' + 1 : Nat) : Int) * (corrNat G U S x : Int) := by
      intro x
      -- Express sumListTuple (replicate r (gx y)) ls + r * corrNat(y) = M * ∑_{j ∈ ls} U(idxToS j - y)!
      have hre_emp : ∀ (y : Fin N) (ls : List (Fin M)),
          sumListTuple (List.replicate ls.length (gx y)) ls +
            (ls.length : Int) * (corrNat G U S y : Int) =
          (M : Int) * sumInt ls (fun j => (U (G.sub (idxToS j) y) : Int)) := by
        intro y ls; induction ls with
        | nil => simp [sumListTuple, sumInt]
        | cons j jt ih =>
          simp only [List.length_cons, List.replicate_succ, sumListTuple, sumInt]
          have hcast : ((jt.length + 1 : Nat) : Int) = (jt.length : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul, Int.mul_add]
          have hgx_j : gx y j = (M : Int) * (U (G.sub (idxToS j) y) : Int) - (corrNat G U S y : Int) := rfl
          rw [hgx_j]; omega
      have hLHS_emp := hre_emp (G.add x (G.sub t₁ t₂)) (i₁ :: r₁)
      have hRHS_emp := hre_emp x (i₂ :: r₂)
      rw [hlen₁] at hLHS_emp; rw [hlen₂] at hRHS_emp
      rw [hLHS_emp, hRHS_emp]
      congr 1
      -- Show `U(idxToS j - (x + (t₁ - t₂))) = U(idxToS j' - x)` elementwise!
      simp only [sumInt]
      have hhead_sub : G.sub (idxToS i₁) (G.add x (G.sub t₁ t₂)) = G.sub (idxToS i₂) x := by
        rw [hhead₁, hhead₂]
        unfold FinAbGroup.sub
        rw [G.neg_add_distrib, G.neg_add_distrib, G.neg_neg,
            G.add_comm (G.neg x), ← G.add_assoc, ← G.add_assoc, G.add_neg, G.zero_add]
      rw [hhead_sub]
      congr 1
      have hmap_eq : r₁.map (fun j => G.sub (idxToS j) t₁) = r₂.map (fun j => G.sub (idxToS j) t₂) := by
        simpa [diffVec, hhead₁, hhead₂] using hdiff_eq
      have htail : ∀ (l₁ l₂ : List (Fin M)),
          l₁.map (fun j => G.sub (idxToS j) t₁) = l₂.map (fun j => G.sub (idxToS j) t₂) →
          sumInt l₁ (fun j => (U (G.sub (idxToS j) (G.add x (G.sub t₁ t₂))) : Int)) =
          sumInt l₂ (fun j => (U (G.sub (idxToS j) x) : Int)) := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
        | cons a t₁' ih =>
          intro l₂ h; cases l₂ with
          | nil => simp at h
          | cons b t₂' =>
            simp only [List.map_cons, List.cons.injEq] at h
            simp only [sumInt]
            have hpt : G.sub (idxToS a) (G.add x (G.sub t₁ t₂)) = G.sub (idxToS b) x := by
              have h1 : G.sub (idxToS a) (G.add x (G.sub t₁ t₂)) =
                  G.sub (G.add (G.sub (idxToS a) t₁) t₂) x := by
                unfold FinAbGroup.sub
                rw [G.neg_add_distrib, G.neg_add_distrib, G.neg_neg,
                    G.add_comm (G.neg x), ← G.add_assoc, ← G.add_assoc]
              rw [h1, h.1]
              unfold FinAbGroup.sub
              rw [G.neg_add_cancel_right]
            rw [hpt, ih t₂' h.2]
      exact htail r₁ r₂ hmap_eq
    -- Therefore `(k'+1) * (corrNat(x+h) - corrNat(x)) = emp₂(x) - emp₁(x+h)`!
    have hgood1 : empErr (i₁ :: r₁) ≤ Bnd :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp his₁).1).2
    have hgood2 : empErr (i₂ :: r₂) ≤ Bnd :=
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp his₂).1).2
    have hcs_bound :
        ((k' + 1 : Nat) : Int) ^ (2 * m) * csShiftError G U S m (G.sub t₁ t₂) ≤
        (2 ^ (2 * m - 1) : Int) * (empErr (i₂ :: r₂) + empErr (i₁ :: r₁)) := by
      unfold csShiftError sumFinInt
      rw [← sumInt_mul_left]
      have hpt : ∀ x : Fin N,
          ((k' + 1 : Nat) : Int) ^ (2 * m) *
            ((corrNat G U S (G.add x (G.sub t₁ t₂)) : Int) - (corrNat G U S x : Int)) ^ (2 * m) ≤
          (2 ^ (2 * m - 1) : Int) *
            ((sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂)) ^ (2 * m) +
             (sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁)) ^ (2 * m)) := by
        intro x
        rw [← Int.mul_pow]
        have hdif : ((k' + 1 : Nat) : Int) * ((corrNat G U S (G.add x (G.sub t₁ t₂)) : Int) -
              (corrNat G U S x : Int)) =
            sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂) +
            (-sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁)) := by
          have := hshift_emp x; grind
        rw [hdif]
        have htri := int_pow_2m_add_le
          (sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂))
          (-sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁)) m hm
        have hneg_pow : ∀ u : Int, (-u) ^ (2 * m) = u ^ (2 * m) := by
          intro u; rw [Int.pow_mul, Int.pow_mul]; congr 1; grind
        rw [hneg_pow] at htri
        exact htri
      calc sumInt (List.finRange N) (fun x =>
              ((k' + 1 : Nat) : Int) ^ (2 * m) *
                ((corrNat G U S (G.add x (G.sub t₁ t₂)) : Int) - (corrNat G U S x : Int)) ^ (2 * m))
          ≤ sumInt (List.finRange N) (fun x =>
              (2 ^ (2 * m - 1) : Int) *
                ((sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂)) ^ (2 * m) +
                 (sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁)) ^ (2 * m))) :=
            sumInt_le _ (fun x _ => hpt x)
        _ = (2 ^ (2 * m - 1) : Int) *
              (sumFinInt N (fun x => (sumListTuple (List.replicate (k' + 1) (gx x)) (i₂ :: r₂)) ^ (2 * m)) +
               sumFinInt N (fun x => (sumListTuple (List.replicate (k' + 1) (gx (G.add x (G.sub t₁ t₂)))) (i₁ :: r₁)) ^ (2 * m))) := by
            rw [sumInt_mul_left, sumInt_add]; rfl
        _ = (2 ^ (2 * m - 1) : Int) * (empErr (i₂ :: r₂) + empErr (i₁ :: r₁)) := by
            congr 2
            exact G.sumFinInt_translate (G.sub t₁ t₂)
              (fun y => (sumListTuple (List.replicate (k' + 1) (gx y)) (i₁ :: r₁)) ^ (2 * m))
    have hpow2 : (2 ^ (2 * m - 1) : Int) * (4 : Int) = (2 ^ (2 * m + 1) : Int) := by
      have h1 : 2 * m + 1 = (2 * m - 1) + 2 := by omega
      rw [h1, Int.pow_add]; rfl
    rw [← hsList_len]
    calc ((k' + 1 : Nat) : Int) ^ (2 * m) * csShiftError G U S m (G.sub t₁ t₂)
        ≤ (2 ^ (2 * m - 1) : Int) * (empErr (i₂ :: r₂) + empErr (i₁ :: r₁)) := hcs_bound
      _ ≤ (2 ^ (2 * m - 1) : Int) * (Bnd + Bnd) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.pow_nonneg (by decide))
      _ = ((2 ^ (2 * m - 1) : Int) * 4) * (N : Int) * (doubleFact m : Int) *
            (4 * ((k' + 1 : Nat) : Int) * (M : Int) ^ 2) ^ m := by
          dsimp only [Bnd]; grind
      _ = (2 ^ (2 * m + 1) : Int) * (N : Int) * (doubleFact m : Int) *
            (4 * ((k' + 1 : Nat) : Int) * (M : Int) ^ 2) ^ m := by rw [hpow2]

/-! ## Section 5: Exact `Z5` Real-Subring Homomorphism, `𝔽₅ⁿ` Vector Space & Fourier Analysis -/

/-- Exact doubled real embedding `w ↦ 2 w ∈ ℤ[√5]` on the real subring of `Z5`. -/
def Z5.realPart2 (w : Z5) : ZSqrt5 := ⟨2 * w.a0 - w.a2, -w.a2⟩

/-- Real-subring predicate in `Z5`: `w = a + b(ζ₅² + ζ₅³)` (`w = conj w`). -/
def Z5.IsReal (w : Z5) : Prop := w.a1 = 0 ∧ w.a2 = w.a3

theorem Z5.realPart2_mul_conj (z : Z5) : Z5.realPart2 (z * Z5.conj z) = Z5.normSq2 z := rfl

theorem Z5.isReal_ofInt (n : Int) : Z5.IsReal (Z5.ofInt n) := ⟨rfl, rfl⟩

theorem Z5.isReal_zero : Z5.IsReal Z5.zero := ⟨rfl, rfl⟩

theorem Z5.isReal_one : Z5.IsReal Z5.one := ⟨rfl, rfl⟩

theorem Z5.isReal_mul_conj (z : Z5) : Z5.IsReal (z * Z5.conj z) := Z5.mul_conj_real_shape z

theorem Z5.isReal_add {x y : Z5} (hx : Z5.IsReal x) (hy : Z5.IsReal y) : Z5.IsReal (x + y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  rcases hx with ⟨h1, h2⟩; rcases hy with ⟨h3, h4⟩
  show (Z5.add _ _).a1 = 0 ∧ (Z5.add _ _).a2 = (Z5.add _ _).a3
  unfold Z5.add; dsimp only at *; constructor <;> omega

theorem Z5.isReal_mul {x y : Z5} (hx : Z5.IsReal x) (hy : Z5.IsReal y) : Z5.IsReal (x * y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  rcases hx with ⟨h1, h2⟩; rcases hy with ⟨h3, h4⟩
  show (Z5.mul _ _).a1 = 0 ∧ (Z5.mul _ _).a2 = (Z5.mul _ _).a3
  unfold Z5.mul; dsimp only at *; constructor <;> grind

theorem Z5.isReal_zeta_plus_conj (k : Nat) : Z5.IsReal (Z5.zeta k + Z5.conj (Z5.zeta k)) := by
  have hk : k % 5 < 5 := Nat.mod_lt k (by decide)
  rw [← Z5.zeta_mod k]
  generalize k % 5 = r at hk
  have hfin : ∀ x : Fin 5, Z5.IsReal (Z5.zeta x.val + Z5.conj (Z5.zeta x.val)) := by
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩
    | 4, _ => exact ⟨rfl, rfl⟩
  exact hfin ⟨r, hk⟩

private theorem Z5.add_z5zero (x : Z5) : x + Z5.zero = x := Z5.add_zero x
private theorem Z5.z5zero_add (x : Z5) : Z5.zero + x = x := Z5.zero_add x
private theorem Z5.mul_z5zero (x : Z5) : x * Z5.zero = Z5.zero := Z5.mul_zero x
private theorem Z5.z5zero_mul (x : Z5) : Z5.zero * x = Z5.zero := Z5.zero_mul x
private theorem Z5.mul_z5one (x : Z5) : x * Z5.one = x := Z5.mul_one x
private theorem Z5.z5one_mul (x : Z5) : Z5.one * x = x := Z5.one_mul x

private theorem Z5.mul_swap4 (a b c d : Z5) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Z5.mul_assoc, Z5.mul_assoc, ← Z5.mul_assoc b, Z5.mul_comm b c, Z5.mul_assoc]

private theorem finab_sanders_2a2a {N : Nat} (G : FinAbGroup N) (h a a₁ a₂ : Fin N) :
    h = G.sub (G.add (G.add (G.sub a₁ a₂) (G.add a h)) a₂) (G.add a a₁) := by
  unfold FinAbGroup.sub
  -- Cancel a₂ with -a₂ first!
  have h1 : G.add (G.add (G.add a₁ (G.neg a₂)) (G.add a h)) a₂ = G.add a₁ (G.add a h) := by
    rw [G.add_assoc a₁, G.add_comm (G.neg a₂) (G.add a h), ← G.add_assoc a₁, G.add_assoc (G.add a₁ (G.add a h)),
        G.add_comm (G.neg a₂) a₂, G.add_neg, G.add_comm _ G.zero, G.zero_add]
  rw [h1, G.neg_add_distrib]
  -- Cancel a₁ with -a₁ and a with -a!
  rw [G.add_comm (G.neg a) (G.neg a₁), ← G.add_assoc, G.add_assoc a₁, G.add_comm (G.add a h) (G.neg a₁),
      ← G.add_assoc a₁, G.add_neg, G.zero_add, G.add_comm a h, G.add_assoc, G.add_neg, G.add_comm h G.zero, G.zero_add]

private theorem finab_sanders_3a3a {N : Nat} (G : FinAbGroup N) (d₁ a₁ a₂ b₁ b₂ b₃ : Fin N) :
    G.add d₁ (G.sub (G.add a₁ a₂) (G.add b₁ b₂)) =
    G.sub (G.add (G.add a₁ a₂) (G.add b₃ d₁)) (G.add (G.add b₁ b₂) b₃) := by
  unfold FinAbGroup.sub
  conv =>
    rhs
    rw [G.neg_add_distrib, G.add_comm (G.neg (G.add b₁ b₂)) (G.neg b₃), ← G.add_assoc,
        G.add_assoc (G.add a₁ a₂), G.add_comm b₃ d₁, G.add_assoc d₁ b₃, G.add_neg,
        G.add_comm d₁ G.zero, G.zero_add, G.add_comm (G.add a₁ a₂) d₁, G.add_assoc]

private theorem Z5.conj_eq_self_of_isReal {z : Z5} (h : Z5.IsReal z) : Z5.conj z = z := by
  rcases z with ⟨a0, a1, a2, a3⟩
  rcases h with ⟨h1, h2⟩
  unfold Z5.conj; dsimp only at h1 h2 ⊢; congr 1 <;> omega

private theorem int_natAbs_sq_local (z : Int) : ((z.natAbs : Int)) ^ 2 = z ^ 2 := by
  cases z with
  | ofNat m => rfl
  | negSucc m => simp only [Int.natAbs, Int.negSucc_eq]; grind

private theorem alg_zsqrt5_mul2_cancel {x y : ZSqrt5}
    (h : ZSqrt5.mul (ZSqrt5.ofInt 2) x = ZSqrt5.mul (ZSqrt5.ofInt 2) y) : x = y := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  unfold ZSqrt5.mul ZSqrt5.ofInt at h; dsimp only at h
  injection h with ha hb; congr 1 <;> omega

private theorem ZSqrt5.one_mul (z : ZSqrt5) : ZSqrt5.mul (ZSqrt5.ofInt 1) z = z := by
  rcases z with ⟨a, b⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> omega

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hnd.2⟩
    intro hm; obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b a hab ▸ hb)

theorem Z5.realPart2_ofInt (n : Int) : Z5.realPart2 (Z5.ofInt n) = ZSqrt5.ofInt (2 * n) := by
  unfold Z5.realPart2 Z5.ofInt ZSqrt5.ofInt; dsimp only; congr 1 <;> omega

theorem Z5.realPart2_add (x y : Z5) :
    Z5.realPart2 (x + y) = ZSqrt5.add (Z5.realPart2 x) (Z5.realPart2 y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show Z5.realPart2 (Z5.add _ _) = _
  unfold Z5.realPart2 Z5.add ZSqrt5.add; dsimp only; congr 1 <;> omega

theorem Z5.realPart2_sumList {α : Type} (l : List α) (f : α → Z5) :
    Z5.realPart2 (Z5.sumList l f) = ZSqrt5.sumList l (fun x => Z5.realPart2 (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show Z5.realPart2 (f a + Z5.sumList t f) = ZSqrt5.add (Z5.realPart2 (f a)) _
    rw [Z5.realPart2_add, ih]

theorem Z5.realPart2_mul_of_isReal {x y : Z5} (hx : Z5.IsReal x) (hy : Z5.IsReal y) :
    ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.realPart2 (x * y)) =
    ZSqrt5.mul (Z5.realPart2 x) (Z5.realPart2 y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  rcases hx with ⟨h1, h2⟩; rcases hy with ⟨h3, h4⟩
  show ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.realPart2 (Z5.mul _ _)) = _
  unfold ZSqrt5.mul ZSqrt5.ofInt Z5.realPart2 Z5.mul; dsimp only at *; congr 1 <;> grind

theorem Z5.realPart2_ofInt_mul (c : Int) (x : Z5) :
    Z5.realPart2 (Z5.ofInt c * x) = ZSqrt5.mul (ZSqrt5.ofInt c) (Z5.realPart2 x) := by
  rcases x with ⟨_,_,_,_⟩
  show Z5.realPart2 (Z5.mul (Z5.ofInt c) _) = _
  unfold Z5.realPart2 Z5.mul Z5.ofInt ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind

theorem ZSqrt5.mul_ofInt_nonneg_iff {c : Int} (hc : 0 < c) (x : ZSqrt5) :
    ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt c) x) ↔ ZSqrt5.nonneg x := by
  constructor
  · intro h
    rcases x with ⟨a, b⟩
    unfold ZSqrt5.mul ZSqrt5.ofInt at h
    unfold ZSqrt5.nonneg at h ⊢; dsimp only at h ⊢
    have hmul_pos : ∀ u : Int, 0 ≤ c * u → 0 ≤ u := by
      intro u hu
      by_cases h0 : 0 ≤ u
      · exact h0
      · exfalso; have := Int.mul_pos hc (by omega : 0 < -u); grind
    have hmul_neg_lt : ∀ u : Int, c * u < 0 → u < 0 := by
      intro u hu
      by_cases h0 : u < 0
      · exact h0
      · exfalso; have := Int.mul_nonneg (by omega : 0 ≤ c) (by omega : 0 ≤ u); omega
    have hc2 : 0 < c * c := Int.mul_pos hc hc
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hmul_pos a (by grind), hmul_pos b (by grind)⟩
    · refine Or.inr (Or.inl ⟨hmul_pos a (by grind), hmul_neg_lt b (by grind), ?_⟩)
      have hfac : c * c * (a * a - 5 * b * b) =
          (c * a + 5 * 0 * b) * (c * a + 5 * 0 * b) -
          5 * (c * b + 0 * a) * (c * b + 0 * a) := by grind
      have hd : 0 ≤ c * c * (a * a - 5 * b * b) := by
        have e := Int.sub_nonneg.mpr h3
        rw [← hfac] at e; exact e
      by_cases hok : 5 * b * b ≤ a * a
      · exact hok
      · exfalso; have := Int.mul_pos hc2 (by omega : 0 < -(a * a - 5 * b * b)); grind
    · refine Or.inr (Or.inr ⟨hmul_neg_lt a (by grind), hmul_pos b (by grind), ?_⟩)
      have hfac : c * c * (5 * b * b - a * a) =
          5 * (c * b + 0 * a) * (c * b + 0 * a) -
          (c * a + 5 * 0 * b) * (c * a + 5 * 0 * b) := by grind
      have hd : 0 ≤ c * c * (5 * b * b - a * a) := by
        have e := Int.sub_nonneg.mpr h3
        rw [← hfac] at e; exact e
      by_cases hok : a * a ≤ 5 * b * b
      · exact hok
      · exfalso; have := Int.mul_pos hc2 (by omega : 0 < -(5 * b * b - a * a)); grind
  · intro h
    exact ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (by omega)) h

theorem ZSqrt5.le_of_mul_ofInt_le {c : Int} (hc : 0 < c) {x y : ZSqrt5}
    (h : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt c) x) (ZSqrt5.mul (ZSqrt5.ofInt c) y)) :
    ZSqrt5.le x y := by
  unfold ZSqrt5.le at h ⊢
  have heq : ZSqrt5.sub (ZSqrt5.mul (ZSqrt5.ofInt c) y) (ZSqrt5.mul (ZSqrt5.ofInt c) x) =
      ZSqrt5.mul (ZSqrt5.ofInt c) (ZSqrt5.sub y x) := by
    rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩
    unfold ZSqrt5.sub ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
  rw [heq] at h
  exact (ZSqrt5.mul_ofInt_nonneg_iff hc _).mp h

theorem ZSqrt5.ofInt_le_ofInt_iff {a b : Int} :
    ZSqrt5.le (ZSqrt5.ofInt a) (ZSqrt5.ofInt b) ↔ a ≤ b := by
  unfold ZSqrt5.le ZSqrt5.sub ZSqrt5.ofInt ZSqrt5.nonneg; dsimp only
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, h3⟩)
    · omega
    · omega
    · exfalso
      have hpos : 0 < (b - a) * (b - a) := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      omega
  · intro h; exact Or.inl ⟨by omega, by omega⟩

theorem ZSqrt5.mul_ofInt_assoc (a b : Int) (x : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.ofInt a) (ZSqrt5.mul (ZSqrt5.ofInt b) x) =
    ZSqrt5.mul (ZSqrt5.ofInt (a * b)) x := by
  rcases x with ⟨_, _⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind

theorem ZSqrt5.mul_comm (x y : ZSqrt5) : ZSqrt5.mul x y = ZSqrt5.mul y x := by
  rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; unfold ZSqrt5.mul; dsimp only; congr 1 <;> grind

theorem ZSqrt5.mul_assoc (x y z : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.mul x y) z = ZSqrt5.mul x (ZSqrt5.mul y z) := by
  rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; rcases z with ⟨_, _⟩
  unfold ZSqrt5.mul; dsimp only; congr 1 <;> grind

theorem ZSqrt5.mul_ofInt_ofInt (a b : Int) :
    ZSqrt5.mul (ZSqrt5.ofInt a) (ZSqrt5.ofInt b) = ZSqrt5.ofInt (a * b) := by
  unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind

theorem ZSqrt5.sumList_mul_left {α : Type} (l : List α) (c : ZSqrt5) (f : α → ZSqrt5) :
    ZSqrt5.sumList l (fun x => ZSqrt5.mul c (f x)) = ZSqrt5.mul c (ZSqrt5.sumList l f) := by
  induction l with
  | nil =>
    rcases c with ⟨_, _⟩; unfold ZSqrt5.sumList ZSqrt5.mul ZSqrt5.zero; dsimp only; congr 1 <;> omega
  | cons a t ih =>
    simp only [ZSqrt5.sumList, ih]
    rcases c with ⟨_, _⟩; rcases f a with ⟨_, _⟩; rcases ZSqrt5.sumList t f with ⟨_, _⟩
    unfold ZSqrt5.mul ZSqrt5.add; dsimp only; congr 1 <;> grind

/-- Decidable `ZSqrt5.nonneg` and `ZSqrt5.le` for constructive spectral filtering. -/
def ZSqrt5.decNonneg (x : ZSqrt5) : Bool :=
  (decide (0 ≤ x.a) && decide (0 ≤ x.b)) ||
  (decide (0 ≤ x.a) && decide (x.b < 0) && decide (5 * x.b * x.b ≤ x.a * x.a)) ||
  (decide (x.a < 0) && decide (0 ≤ x.b) && decide (x.a * x.a ≤ 5 * x.b * x.b))

theorem ZSqrt5.decNonneg_iff (x : ZSqrt5) : ZSqrt5.decNonneg x = true ↔ ZSqrt5.nonneg x := by
  unfold ZSqrt5.decNonneg ZSqrt5.nonneg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

def ZSqrt5.decLe (x y : ZSqrt5) : Bool := ZSqrt5.decNonneg (ZSqrt5.sub y x)

theorem ZSqrt5.decLe_iff (x y : ZSqrt5) : ZSqrt5.decLe x y = true ↔ ZSqrt5.le x y :=
  ZSqrt5.decNonneg_iff (ZSqrt5.sub y x)

/-- Exact real-part bounds `|2 Re(ζ₅^k)| ≤ 2` (`-4 ≤ realPart2(ζ₅^k + ζ₅^{-k}) ≤ 4`). -/
theorem Z5.realPart2_zeta_plus_conj_bounds (k : Nat) :
    ZSqrt5.le (ZSqrt5.ofInt (-4)) (Z5.realPart2 (Z5.zeta k + Z5.conj (Z5.zeta k))) ∧
    ZSqrt5.le (Z5.realPart2 (Z5.zeta k + Z5.conj (Z5.zeta k))) (ZSqrt5.ofInt 4) := by
  have hk : k % 5 < 5 := Nat.mod_lt k (by decide)
  rw [← Z5.zeta_mod k]
  generalize k % 5 = r at hk
  have hfin : ∀ r : Fin 5,
      ZSqrt5.decLe (ZSqrt5.ofInt (-4)) (Z5.realPart2 (Z5.zeta r.val + Z5.conj (Z5.zeta r.val))) = true ∧
      ZSqrt5.decLe (Z5.realPart2 (Z5.zeta r.val + Z5.conj (Z5.zeta r.val))) (ZSqrt5.ofInt 4) = true := by
    decide
  have hr := hfin ⟨r, hk⟩
  exact ⟨(ZSqrt5.decLe_iff _ _).mp hr.1, (ZSqrt5.decLe_iff _ _).mp hr.2⟩

/-- Exact `Z5` triangle inequality for 5-term cyclotomic linear combinations:
    `|∑_{t<5} b_t ζ₅^{-t}|² ≤ (∑_{t<5} |b_t|)²` in `ZSqrt5`! -/
theorem Z5.normSq2_five_sum_le (b : Fin 5 → Int) :
    ZSqrt5.le
      (Z5.normSq2 (Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (b t) * Z5.conj (Z5.zeta t.val))))
      (ZSqrt5.ofInt (2 * (sumFinInt 5 (fun t => (b t).natAbs : Fin 5 → Int)) ^ 2)) := by
  let z := Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (b t) * Z5.conj (Z5.zeta t.val))
  let S : Int := sumFinInt 5 (fun t => ((b t).natAbs : Int))
  -- Expand 2 * z * conj z = ∑_{s,t} b_s b_t (ζ₅^{t-s} + conj(ζ₅^{t-s}))
  have hexp : z * Z5.conj z + z * Z5.conj z =
      Z5.sumList (List.finRange 5) (fun s =>
        Z5.sumList (List.finRange 5) (fun t =>
          Z5.ofInt (b s * b t) *
            (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5)))))) := by
    have hmul : z * Z5.conj z =
        Z5.sumList (List.finRange 5) (fun s =>
          Z5.sumList (List.finRange 5) (fun t =>
            Z5.ofInt (b s * b t) * Z5.zeta (t.val + (5 - s.val % 5)))) := by
      dsimp only [z]
      rw [Z5.sumList_conj]
      have h1 : ∀ l : List (Fin 5),
          Z5.sumList l (fun s => Z5.ofInt (b s) * Z5.conj (Z5.zeta s.val)) *
            Z5.sumList (List.finRange 5) (fun t => Z5.conj (Z5.ofInt (b t) * Z5.conj (Z5.zeta t.val))) =
          Z5.sumList l (fun s =>
            Z5.sumList (List.finRange 5) (fun t =>
              Z5.ofInt (b s * b t) * Z5.zeta (t.val + (5 - s.val % 5)))) := by
        intro l; induction l with
        | nil => exact Z5.zero_mul _
        | cons a tl ih =>
          show (Z5.ofInt (b a) * Z5.conj (Z5.zeta a.val) + _) * _ = _
          rw [Z5.add_mul, ih]
          congr 1
          rw [← Z5.sumList_mul_left]
          refine Z5.sumList_congr _ (fun t _ => ?_)
          rw [Z5.conj_mul, Z5.conj_ofInt, Z5.conj_conj, Z5.conj_zeta a.val, ← Z5.ofInt_mul,
              Z5.zeta_add t.val (5 - a.val % 5)]
          rw [Z5.mul_assoc, Z5.mul_comm (Z5.zeta (5 - a.val % 5)), ← Z5.mul_assoc,
              ← Z5.mul_assoc (Z5.ofInt (b a)), Z5.mul_assoc (Z5.ofInt (b a) * Z5.ofInt (b t))]
      exact h1 (List.finRange 5)
    -- Swap s and t in hmul!
    have hmul_swap : z * Z5.conj z =
        Z5.sumList (List.finRange 5) (fun s =>
          Z5.sumList (List.finRange 5) (fun t =>
            Z5.ofInt (b s * b t) * Z5.zeta (s.val + (5 - t.val % 5)))) := by
      rw [hmul, Z5.sumList_swap]
      refine Z5.sumList_congr _ (fun s _ => Z5.sumList_congr _ (fun t _ => ?_))
      rw [Int.mul_comm (b t) (b s)]
    have hmul_swap_c : z * Z5.conj z =
        Z5.sumList (List.finRange 5) (fun s =>
          Z5.sumList (List.finRange 5) (fun t =>
            Z5.ofInt (b s * b t) * Z5.conj (Z5.zeta (s.val + (5 - t.val % 5))))) := by
      have hc : Z5.conj (z * Z5.conj z) = z * Z5.conj z := by
        rw [Z5.conj_mul, Z5.conj_conj, Z5.mul_comm]
      rw [← hc, hmul_swap, Z5.sumList_conj]
      refine Z5.sumList_congr _ (fun s _ => ?_)
      rw [Z5.sumList_conj]
      refine Z5.sumList_congr _ (fun t _ => ?_)
      rw [Z5.conj_mul, Z5.conj_ofInt]
    conv => lhs; arg 1; rw [hmul_swap]
    conv => lhs; arg 2; rw [hmul_swap_c]
    rw [← Z5.sumList_add]
    refine Z5.sumList_congr _ (fun s _ => ?_)
    rw [← Z5.sumList_add]
    refine Z5.sumList_congr _ (fun t _ => ?_)
    rw [← Z5.mul_add]
  -- Apply Z5.realPart2 to both sides of hexp!
  have hrp : ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.normSq2 z) =
      ZSqrt5.sumList (List.finRange 5) (fun s =>
        ZSqrt5.sumList (List.finRange 5) (fun t =>
          ZSqrt5.mul (ZSqrt5.ofInt (b s * b t))
            (Z5.realPart2 (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5))))))) := by
    have h2 : ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.normSq2 z) =
        Z5.realPart2 (z * Z5.conj z + z * Z5.conj z) := by
      rw [Z5.realPart2_add, Z5.realPart2_mul_conj]
      rcases Z5.normSq2 z with ⟨u, v⟩
      unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.add; dsimp only; congr 1 <;> omega
    rw [h2, hexp, Z5.realPart2_sumList]
    refine congrArg (ZSqrt5.sumList (List.finRange 5)) (funext fun s => ?_)
    rw [Z5.realPart2_sumList]
    refine congrArg (ZSqrt5.sumList (List.finRange 5)) (funext fun t => ?_)
    exact Z5.realPart2_ofInt_mul _ _
  -- Bound each summand by 4 * |b s| * |b t|
  have hterm : ∀ s t : Fin 5,
      ZSqrt5.le
        (ZSqrt5.mul (ZSqrt5.ofInt (b s * b t))
          (Z5.realPart2 (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5))))))
        (ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int))) := by
    intro s t
    have hb := Z5.realPart2_zeta_plus_conj_bounds (s.val + (5 - t.val % 5))
    let c := b s * b t
    have habs : ((b s).natAbs : Int) * ((b t).natAbs : Int) = (c.natAbs : Int) := by
      dsimp only [c]; rw [Int.natAbs_mul, Int.natCast_mul]
    rw [Int.mul_assoc, habs]
    by_cases hc : 0 ≤ c
    · have hceq : (c.natAbs : Int) = c := Int.natAbs_of_nonneg hc
      rw [hceq]
      have h1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt hc) hb.2
      rw [ZSqrt5.mul_ofInt_ofInt, Int.mul_comm c 4] at h1
      exact h1
    · have hceq : (c.natAbs : Int) = -c := by omega
      rw [hceq]
      have h1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by omega : 0 ≤ -c)) hb.1
      -- (-c) * (-4) ≤ (-c) * w  ↔  c * w ≤ 4 * (-c)
      unfold ZSqrt5.le at h1 ⊢
      have heq : ZSqrt5.sub (ZSqrt5.ofInt (4 * -c))
            (ZSqrt5.mul (ZSqrt5.ofInt c)
              (Z5.realPart2 (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5)))))) =
          ZSqrt5.sub
            (ZSqrt5.mul (ZSqrt5.ofInt (-c))
              (Z5.realPart2 (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5))))))
            (ZSqrt5.mul (ZSqrt5.ofInt (-c)) (ZSqrt5.ofInt (-4))) := by
        rcases Z5.realPart2 (Z5.zeta (s.val + (5 - t.val % 5)) + Z5.conj (Z5.zeta (s.val + (5 - t.val % 5)))) with ⟨u, v⟩
        unfold ZSqrt5.sub ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
      rw [heq]; exact h1
  have hsum_le : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.normSq2 z))
      (ZSqrt5.sumList (List.finRange 5) (fun s =>
        ZSqrt5.sumList (List.finRange 5) (fun t =>
          ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int))))) := by
    rw [hrp]
    exact ZSqrt5.sumList_le _ (fun s _ => ZSqrt5.sumList_le _ (fun t _ => hterm s t))
  have hrhs_eq :
      ZSqrt5.sumList (List.finRange 5) (fun s =>
        ZSqrt5.sumList (List.finRange 5) (fun t =>
          ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int)))) =
      ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.ofInt (2 * S ^ 2)) := by
    have hof : ∀ {α : Type} (l : List α) (g : α → Int),
        ZSqrt5.sumList l (fun x => ZSqrt5.ofInt (g x)) = ZSqrt5.ofInt (sumInt l g) := by
      intro α l g; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [ZSqrt5.sumList, sumInt, ih]; unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1
    rw [ZSqrt5.mul_ofInt_ofInt]
    have h1 : ∀ s : Fin 5,
        ZSqrt5.sumList (List.finRange 5) (fun t => ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int))) =
        ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * S) := by
      intro s
      rw [hof, sumInt_mul_left]; rfl
    have h2 : ZSqrt5.sumList (List.finRange 5) (fun s =>
          ZSqrt5.sumList (List.finRange 5) (fun t => ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int)))) =
        ZSqrt5.ofInt (sumInt (List.finRange 5) (fun s => 4 * ((b s).natAbs : Int) * S)) := by
      have : (fun s : Fin 5 => ZSqrt5.sumList (List.finRange 5) (fun t =>
            ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * ((b t).natAbs : Int)))) =
          (fun s : Fin 5 => ZSqrt5.ofInt (4 * ((b s).natAbs : Int) * S)) := funext h1
      rw [this, hof]
    rw [h2]; congr 1
    have hpull : sumInt (List.finRange 5) (fun s => 4 * ((b s).natAbs : Int) * S) =
        (4 * S) * sumInt (List.finRange 5) (fun s => ((b s).natAbs : Int)) := by
      rw [← sumInt_mul_left]
      exact sumInt_congr _ (fun s _ => by grind)
    rw [hpull]; dsimp only [S, sumFinInt]; grind
  rw [hrhs_eq] at hsum_le
  exact ZSqrt5.le_of_mul_ofInt_le (by decide) hsum_le

/-! ### Exact `𝔽₅ⁿ` Vector Space & `Z5` Character Orthogonality -/

/-- Base-5 digit extraction `𝔽₅ⁿ → (Fin n → Fin 5)`. -/
def f5Decode (n : Nat) (x : Fin (5 ^ n)) (i : Fin n) : Fin 5 :=
  ⟨(x.val / 5 ^ i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Base-5 encoding `(Fin n → Fin 5) → 𝔽₅ⁿ` (little-endian). -/
def f5Encode : (n : Nat) → (Fin n → Fin 5) → Fin (5 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, v =>
    let tail := f5Encode n (fun i => v i.succ)
    ⟨(v ⟨0, Nat.zero_lt_succ n⟩).val + 5 * tail.val, by
      have h0 := (v ⟨0, Nat.zero_lt_succ n⟩).isLt
      have ht := tail.isLt
      rw [Nat.pow_succ']
      omega⟩

theorem f5Decode_f5Encode : ∀ (n : Nat) (v : Fin n → Fin 5) (i : Fin n),
    f5Decode n (f5Encode n v) i = v i
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, v, ⟨0, _⟩ => by
    apply Fin.ext
    unfold f5Decode f5Encode; dsimp only
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (v ⟨0, Nat.zero_lt_succ n⟩).isLt]
  | n + 1, v, ⟨j + 1, hj⟩ => by
    have hj' : j < n := by omega
    have hstep : f5Decode (n + 1) (f5Encode (n + 1) v) ⟨j + 1, hj⟩ =
        f5Decode n (f5Encode n (fun k => v k.succ)) ⟨j, hj'⟩ := by
      apply Fin.ext
      have hdiv : ((v ⟨0, Nat.zero_lt_succ n⟩).val + 5 * (f5Encode n (fun k => v k.succ)).val) / 5 ^ (j + 1) =
          (f5Encode n (fun k => v k.succ)).val / 5 ^ j := by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have h0 := (v ⟨0, Nat.zero_lt_succ n⟩).isLt
        have h1 : ((v ⟨0, Nat.zero_lt_succ n⟩).val + 5 * (f5Encode n (fun k => v k.succ)).val) / 5 =
            (f5Encode n (fun k => v k.succ)).val := by omega
        rw [h1]
      have hLHS : (f5Decode (n + 1) (f5Encode (n + 1) v) ⟨j + 1, hj⟩).val =
          ((v ⟨0, Nat.zero_lt_succ n⟩).val + 5 * (f5Encode n (fun k => v k.succ)).val) / 5 ^ (j + 1) % 5 := rfl
      have hRHS : (f5Decode n (f5Encode n (fun k => v k.succ)) ⟨j, hj'⟩).val =
          (f5Encode n (fun k => v k.succ)).val / 5 ^ j % 5 := rfl
      rw [hLHS, hRHS, hdiv]
    rw [hstep, f5Decode_f5Encode n (fun k => v k.succ) ⟨j, hj'⟩]
    rfl

theorem f5Encode_f5Decode : ∀ (n : Nat) (x : Fin (5 ^ n)),
    f5Encode n (f5Decode n x) = x
  | 0, x => by
    apply Fin.ext; dsimp only [f5Encode]; have := x.isLt; simp at this; omega
  | n + 1, x => by
    have hdiv_lt : x.val / 5 < 5 ^ n := by
      have hx : x.val < 5 * 5 ^ n := Nat.lt_of_lt_of_eq x.isLt (@Nat.pow_succ' 5 n)
      omega
    let tail : Fin (5 ^ n) := ⟨x.val / 5, hdiv_lt⟩
    have hdec_succ : (fun i : Fin n => f5Decode (n + 1) x i.succ) = f5Decode n tail := by
      funext i; apply Fin.ext; unfold f5Decode; dsimp only [tail, Fin.succ]
      have hpow : 5 ^ (i.val + 1) = 5 * 5 ^ i.val := @Nat.pow_succ' 5 i.val
      rw [hpow, ← Nat.div_div_eq_div_mul]
    apply Fin.ext
    have htail_val : (f5Encode n (fun i => f5Decode (n + 1) x i.succ)).val = tail.val := by
      have h1 := congrArg (fun g => (f5Encode n g).val) hdec_succ
      rw [h1, f5Encode_f5Decode n tail]
    show (f5Decode (n + 1) x ⟨0, Nat.zero_lt_succ n⟩).val +
        5 * (f5Encode n (fun i => f5Decode (n + 1) x i.succ)).val = x.val
    rw [htail_val]
    dsimp only [f5Decode, tail]
    rw [Nat.pow_zero, Nat.div_one]
    omega

theorem f5_ext {n : Nat} {x y : Fin (5 ^ n)}
    (h : ∀ i : Fin n, f5Decode n x i = f5Decode n y i) : x = y := by
  rw [← f5Encode_f5Decode n x, ← f5Encode_f5Decode n y]
  congr 1; exact funext h

def f5Zero (n : Nat) : Fin (5 ^ n) := ⟨0, Nat.pow_pos (by decide)⟩

def f5Add (n : Nat) (x y : Fin (5 ^ n)) : Fin (5 ^ n) :=
  f5Encode n (fun i => ⟨((f5Decode n x i).val + (f5Decode n y i).val) % 5, Nat.mod_lt _ (by decide)⟩)

def f5Neg (n : Nat) (x : Fin (5 ^ n)) : Fin (5 ^ n) :=
  f5Encode n (fun i => ⟨(5 - (f5Decode n x i).val) % 5, Nat.mod_lt _ (by decide)⟩)

def f5SMul (n : Nat) (c : Fin 5) (x : Fin (5 ^ n)) : Fin (5 ^ n) :=
  f5Encode n (fun i => ⟨(c.val * (f5Decode n x i).val) % 5, Nat.mod_lt _ (by decide)⟩)

theorem f5Decode_zero (n : Nat) (i : Fin n) : (f5Decode n (f5Zero n) i).val = 0 := by
  unfold f5Decode f5Zero; dsimp only; simp

theorem f5Decode_add (n : Nat) (x y : Fin (5 ^ n)) (i : Fin n) :
    (f5Decode n (f5Add n x y) i).val = ((f5Decode n x i).val + (f5Decode n y i).val) % 5 := by
  unfold f5Add; rw [f5Decode_f5Encode]

theorem f5Decode_neg (n : Nat) (x : Fin (5 ^ n)) (i : Fin n) :
    (f5Decode n (f5Neg n x) i).val = (5 - (f5Decode n x i).val) % 5 := by
  unfold f5Neg; rw [f5Decode_f5Encode]

theorem f5Decode_smul (n : Nat) (c : Fin 5) (x : Fin (5 ^ n)) (i : Fin n) :
    (f5Decode n (f5SMul n c x) i).val = (c.val * (f5Decode n x i).val) % 5 := by
  unfold f5SMul; rw [f5Decode_f5Encode]

/-- Exact finite abelian group `𝔽₅ⁿ = (ℤ/5ℤ)^n` as a `FinAbGroup (5 ^ n)`. -/
def f5Group (n : Nat) : FinAbGroup (5 ^ n) where
  zero := f5Zero n
  add := f5Add n
  neg := f5Neg n
  add_assoc := fun x y z => f5_ext fun i => Fin.ext (by
    simp only [f5Decode_add]; omega)
  add_comm := fun x y => f5_ext fun i => Fin.ext (by
    simp only [f5Decode_add]; omega)
  zero_add := fun x => f5_ext fun i => Fin.ext (by
    simp only [f5Decode_add, f5Decode_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt (f5Decode n x i).isLt)
  add_neg := fun x => f5_ext fun i => Fin.ext (by
    simp only [f5Decode_add, f5Decode_neg, f5Decode_zero]
    have := (f5Decode n x i).isLt; omega)

/-- Exact halving on `𝔽₅ⁿ` (`half x = 3 • x`, since `3 + 3 ≡ 1 (mod 5)`). -/
theorem hasHalving_f5 (n : Nat) : HasHalving (f5Group n) := by
  refine ⟨fun x => f5SMul n ⟨3, by decide⟩ x, ?_, ?_⟩
  · intro x; apply f5_ext; intro i; apply Fin.ext
    show (f5Decode n (f5Add n (f5SMul n ⟨3, by decide⟩ x) (f5SMul n ⟨3, by decide⟩ x)) i).val = _
    simp only [f5Decode_add, f5Decode_smul]
    have := (f5Decode n x i).isLt; omega
  · intro x; apply f5_ext; intro i; apply Fin.ext
    show (f5Decode n (f5SMul n ⟨3, by decide⟩ (f5Add n x x)) i).val = _
    simp only [f5Decode_smul, f5Decode_add]
    have := (f5Decode n x i).isLt; omega

/-- Inner product `r · x = ∑_{i < n} r_i x_i` over `𝔽₅ⁿ`. -/
def f5Dot (n : Nat) (r x : Fin (5 ^ n)) : Nat :=
  sumFin n (fun i => (f5Decode n r i).val * (f5Decode n x i).val)

/-- Additive character `χ_r(x) = ζ₅^{r · x} ∈ Z5` on `𝔽₅ⁿ`. -/
def f5Char (n : Nat) (r x : Fin (5 ^ n)) : Z5 :=
  Z5.zeta (f5Dot n r x)

theorem f5Dot_comm (n : Nat) (r x : Fin (5 ^ n)) : f5Dot n r x = f5Dot n x r := by
  unfold f5Dot sumFin
  exact sumNat_congr _ (fun i _ => Nat.mul_comm _ _)

private theorem sumNat_mod_congr {α : Type} (l : List α) (f g : α → Nat) (m : Nat)
    (h : ∀ x ∈ l, f x % m = g x % m) :
    sumNat l f % m = sumNat l g % m := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat]
    rw [Nat.add_mod, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)),
        ← Nat.add_mod]

theorem f5Dot_add_right (n : Nat) (r x y : Fin (5 ^ n)) :
    f5Dot n r (f5Add n x y) % 5 = (f5Dot n r x + f5Dot n r y) % 5 := by
  unfold f5Dot sumFin
  rw [← sumNat_add]
  refine sumNat_mod_congr (List.finRange n) _ _ 5 (fun i _ => ?_)
  rw [f5Decode_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]

theorem f5Dot_add_left (n : Nat) (r s x : Fin (5 ^ n)) :
    f5Dot n (f5Add n r s) x % 5 = (f5Dot n r x + f5Dot n s x) % 5 := by
  rw [f5Dot_comm n (f5Add n r s) x, f5Dot_add_right n x r s, f5Dot_comm n x r, f5Dot_comm n x s]

theorem f5Dot_neg_right (n : Nat) (r x : Fin (5 ^ n)) :
    (f5Dot n r x + f5Dot n r (f5Neg n x)) % 5 = 0 := by
  rw [← f5Dot_add_right]
  have hz : f5Add n x (f5Neg n x) = f5Zero n := (f5Group n).add_neg x
  rw [hz]
  unfold f5Dot sumFin
  have h0 : sumNat (List.finRange n) (fun i => (f5Decode n r i).val * (f5Decode n (f5Zero n) i).val) = 0 := by
    have : sumNat (List.finRange n) (fun i => (f5Decode n r i).val * (f5Decode n (f5Zero n) i).val) =
        sumNat (List.finRange n) (fun _ => 0) :=
      sumNat_congr _ (fun i _ => by rw [f5Decode_zero, Nat.mul_zero])
    rw [this, sumNat_const, Nat.mul_zero]
  rw [h0]

theorem f5Dot_smul_left (n : Nat) (c : Fin 5) (r x : Fin (5 ^ n)) :
    f5Dot n (f5SMul n c r) x % 5 = (c.val * f5Dot n r x) % 5 := by
  unfold f5Dot sumFin
  rw [← sumNat_mul_left]
  refine sumNat_mod_congr (List.finRange n) _ _ 5 (fun i _ => ?_)
  rw [f5Decode_smul]
  rw [Nat.mul_mod ((c.val * (f5Decode n r i).val) % 5), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

theorem f5Dot_zero_left (n : Nat) (x : Fin (5 ^ n)) : f5Dot n (f5Zero n) x = 0 := by
  unfold f5Dot sumFin
  have : sumNat (List.finRange n) (fun i => (f5Decode n (f5Zero n) i).val * (f5Decode n x i).val) =
      sumNat (List.finRange n) (fun _ => 0) :=
    sumNat_congr _ (fun i _ => by rw [f5Decode_zero, Nat.zero_mul])
  rw [this, sumNat_const, Nat.mul_zero]

theorem f5Dot_zero_right (n : Nat) (r : Fin (5 ^ n)) : f5Dot n r (f5Zero n) = 0 := by
  rw [f5Dot_comm, f5Dot_zero_left]

theorem f5Char_add_right (n : Nat) (r x y : Fin (5 ^ n)) :
    f5Char n r (f5Add n x y) = f5Char n r x * f5Char n r y := by
  unfold f5Char
  rw [← Z5.zeta_mod, f5Dot_add_right, Z5.zeta_mod, Z5.zeta_add]

theorem f5Char_add_left (n : Nat) (r s x : Fin (5 ^ n)) :
    f5Char n (f5Add n r s) x = f5Char n r x * f5Char n s x := by
  unfold f5Char
  rw [← Z5.zeta_mod, f5Dot_add_left, Z5.zeta_mod, Z5.zeta_add]

theorem f5Char_neg_right (n : Nat) (r x : Fin (5 ^ n)) :
    f5Char n r (f5Neg n x) = Z5.conj (f5Char n r x) := by
  unfold f5Char
  rw [Z5.conj_zeta]
  have h1 := f5Dot_neg_right n r x
  have hm1 : f5Dot n r (f5Neg n x) % 5 = (5 - f5Dot n r x % 5) % 5 := by omega
  rw [← Z5.zeta_mod (f5Dot n r (f5Neg n x)), hm1, Z5.zeta_mod]

theorem f5Char_sub_right (n : Nat) (r x y : Fin (5 ^ n)) :
    f5Char n r ((f5Group n).sub x y) = f5Char n r x * Z5.conj (f5Char n r y) := by
  show f5Char n r (f5Add n x (f5Neg n y)) = _
  rw [f5Char_add_right, f5Char_neg_right]

theorem f5Char_smul_left (n : Nat) (c : Fin 5) (r x : Fin (5 ^ n)) :
    f5Char n (f5SMul n c r) x = Z5.zeta (c.val * f5Dot n r x) := by
  unfold f5Char
  rw [← Z5.zeta_mod, f5Dot_smul_left, Z5.zeta_mod]

theorem f5Char_zero_left (n : Nat) (x : Fin (5 ^ n)) : f5Char n (f5Zero n) x = Z5.one := by
  unfold f5Char; rw [f5Dot_zero_left]; rfl

theorem f5Char_zero_right (n : Nat) (r : Fin (5 ^ n)) : f5Char n r (f5Zero n) = Z5.one := by
  unfold f5Char; rw [f5Dot_zero_right]; rfl

theorem f5Char_comm (n : Nat) (r x : Fin (5 ^ n)) : f5Char n r x = f5Char n x r := by
  unfold f5Char; rw [f5Dot_comm]

/-- Product-splitting of sums over `Fin (5 ^ (n + 1))` into `Fin 5 × Fin (5 ^ n)` in `Z5`. -/
theorem Z5.sumList_split_5 (n : Nat) (f : Fin (5 ^ (n + 1)) → Z5) :
    Z5.sumList (List.finRange (5 ^ (n + 1))) f =
    Z5.sumList (List.finRange 5) (fun a =>
      Z5.sumList (List.finRange (5 ^ n)) (fun y =>
        f ⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩)) := by
  -- Use flatMap of finRange 5 × finRange (5^n) which is a Nodup permutation of finRange (5^(n+1))!
  let pairs : List (Fin (5 ^ (n + 1))) :=
    (List.finRange 5).flatMap (fun a =>
      (List.finRange (5 ^ n)).map (fun y =>
        (⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩ : Fin (5 ^ (n + 1)))))
  have hsum_pairs : Z5.sumList pairs f =
      Z5.sumList (List.finRange 5) (fun a =>
        Z5.sumList (List.finRange (5 ^ n)) (fun y =>
          f ⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩)) := by
    have hflat : ∀ (l₁ : List (Fin 5)) (g : Fin 5 → List (Fin (5 ^ (n + 1)))),
        Z5.sumList (l₁.flatMap g) f = Z5.sumList l₁ (fun a => Z5.sumList (g a) f) := by
      intro l₁ g; induction l₁ with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons]
        have happ : ∀ (u v : List (Fin (5 ^ (n + 1)))),
            Z5.sumList (u ++ v) f = Z5.sumList u f + Z5.sumList v f := by
          intro u v; induction u with
          | nil => exact (Z5.zero_add _).symm
          | cons h tl ihu =>
            show f h + Z5.sumList (tl ++ v) f = (f h + Z5.sumList tl f) + Z5.sumList v f
            rw [ihu, Z5.add_assoc]
        rw [happ, ih]; rfl
    have hmap : ∀ (a : Fin 5) (l₂ : List (Fin (5 ^ n))),
        Z5.sumList (l₂.map (fun y =>
          (⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩ : Fin (5 ^ (n + 1))))) f =
        Z5.sumList l₂ (fun y =>
          f ⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩) := by
      intro a l₂; induction l₂ with
      | nil => rfl
      | cons y t ih => simp only [List.map_cons, Z5.sumList, ih]
    rw [hflat]
    exact Z5.sumList_congr _ (fun a _ => hmap a (List.finRange (5 ^ n)))
  rw [← hsum_pairs]
  have hnd : pairs.Nodup := by
    have hflat_nd : ∀ (l₁ : List (Fin 5)), l₁.Nodup →
        (l₁.flatMap (fun a =>
          (List.finRange (5 ^ n)).map (fun y =>
            (⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩ : Fin (5 ^ (n + 1)))))).Nodup := by
      intro l₁; induction l₁ with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd'; rw [List.nodup_cons] at hnd'; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd'.2, ?_⟩
        · exact nodup_map_inj (fun y₁ y₂ h => Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)) (List.nodup_finRange (5 ^ n))
        · intro x hx1 y hx2 hxy; subst hxy
          obtain ⟨y₁, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨a₂, ha₂, hx2'⟩ := List.mem_flatMap.mp hx2
          obtain ⟨y₂, _, hval⟩ := List.mem_map.mp hx2'
          have hv := congrArg Fin.val hval; dsimp only at hv
          have ha1 := a.isLt; have ha2lt := a₂.isLt
          have heq : a₂ = a := Fin.ext (by omega)
          exact hnd'.1 (heq ▸ ha₂)
    exact hflat_nd (List.finRange 5) (List.nodup_finRange 5)
  have hperm : (List.finRange (5 ^ (n + 1))).Perm pairs := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd).mpr (fun x => ?_)
    constructor
    · intro _
      have hx : x.val < 5 * 5 ^ n := Nat.lt_of_lt_of_eq x.isLt (@Nat.pow_succ' 5 n)
      refine List.mem_flatMap.mpr ⟨⟨x.val % 5, Nat.mod_lt _ (by decide)⟩, List.mem_finRange _,
        List.mem_map.mpr ⟨⟨x.val / 5, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp only; omega)⟩⟩
    · intro _; exact List.mem_finRange x
  have hsum_perm : ∀ {l₁ l₂ : List (Fin (5 ^ (n + 1)))}, l₁.Perm l₂ → Z5.sumList l₁ f = Z5.sumList l₂ f := by
    intro l₁ l₂ hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [Z5.sumList, ih]
    | swap x y l =>
      show f y + (f x + Z5.sumList l f) = f x + (f y + Z5.sumList l f)
      rw [← Z5.add_assoc, Z5.add_comm (f y) (f x), Z5.add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hsum_perm hperm

/-- **Exact `𝔽₅ⁿ` Character Orthogonality in `Z5`**:
    `∑_{x ∈ 𝔽₅ⁿ} χ_r(x) = 5^n` if `r = 0`, and `0` if `r ≠ 0`! -/
theorem f5_char_orthog : ∀ (n : Nat) (r : Fin (5 ^ n)),
    Z5.sumList (List.finRange (5 ^ n)) (fun x => f5Char n r x) =
    if r = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero
  | 0, r => by
    have hr : r = f5Zero 0 := Fin.ext (by have := r.isLt; simp at this; omega)
    subst hr
    simp only [↓reduceIte]
    decide
  | n + 1, r => by
    rw [Z5.sumList_split_5]
    have hr_lt : r.val < 5 * 5 ^ n := Nat.lt_of_lt_of_eq r.isLt (@Nat.pow_succ' 5 n)
    let r0 : Fin 5 := ⟨r.val % 5, Nat.mod_lt _ (by decide)⟩
    let rt : Fin (5 ^ n) := ⟨r.val / 5, by omega⟩
    have hchar_split : ∀ (a : Fin 5) (y : Fin (5 ^ n)),
        f5Char (n + 1) r ⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩ =
        Z5.zeta (r0.val * a.val) * f5Char n rt y := by
      intro a y
      unfold f5Char; rw [← Z5.zeta_add]; congr 1
      unfold f5Dot sumFin
      rw [List.finRange_succ, sumNat, sumNat_map]
      congr 1
      · unfold f5Decode; dsimp only [r0]
        simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      · refine sumNat_congr _ (fun i _ => ?_)
        unfold f5Decode; dsimp only [rt, Fin.succ]
        have hpow : 5 ^ (i.val + 1) = 5 * 5 ^ i.val := @Nat.pow_succ' 5 i.val
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have ha := a.isLt
        have hdiv : (a.val + 5 * y.val) / 5 = y.val := by omega
        rw [hdiv]
    have hrew :
        Z5.sumList (List.finRange 5) (fun a =>
          Z5.sumList (List.finRange (5 ^ n)) (fun y =>
            f5Char (n + 1) r ⟨a.val + 5 * y.val, by have := a.isLt; have := y.isLt; rw [Nat.pow_succ']; omega⟩)) =
        Z5.sumList (List.finRange 5) (fun a => Z5.zeta (r0.val * a.val)) *
          Z5.sumList (List.finRange (5 ^ n)) (fun y => f5Char n rt y) := by
      rw [← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun a _ => ?_)
      rw [← Z5.sumList_mul_left]
      exact Z5.sumList_congr _ (fun y _ => hchar_split a y)
    rw [hrew, Z5.char_orthog_5 r0.val, f5_char_orthog n rt]
    have hr0_mod : r0.val % 5 = r0.val := Nat.mod_eq_of_lt r0.isLt
    rw [hr0_mod]
    by_cases h0 : r0.val = 0
    · by_cases ht : rt = f5Zero n
      · have hrz : r = f5Zero (n + 1) := Fin.ext (by
          have hv := congrArg Fin.val ht; dsimp only [r0, rt, f5Zero] at h0 hv ⊢; omega)
        simp only [h0, ht, hrz, ↓reduceIte]
        rw [Z5.ofInt_mul]; congr 1
        rw [Nat.pow_succ', Int.natCast_mul]; rfl
      · have hne : r ≠ f5Zero (n + 1) := by
          intro heq; apply ht; apply Fin.ext
          have hv := congrArg Fin.val heq; dsimp only [rt, f5Zero] at hv ⊢; omega
        simp only [h0, ht, hne, ↓reduceIte]; exact Z5.mul_z5zero _
    · have hne : r ≠ f5Zero (n + 1) := by
        intro heq; apply h0
        have hv := congrArg Fin.val heq; dsimp only [r0, f5Zero] at hv ⊢; omega
      simp only [h0, hne, ↓reduceIte]; exact Z5.z5zero_mul _

/-- Exact `Z5` Fourier transform `f̂(r) = ∑_{x ∈ 𝔽₅ⁿ} f(x) · conj(χ_r(x))` on `𝔽₅ⁿ`. -/
def fourierF5 (n : Nat) (f : Fin (5 ^ n) → Int) (r : Fin (5 ^ n)) : Z5 :=
  Z5.sumList (List.finRange (5 ^ n)) (fun x => Z5.ofInt (f x) * Z5.conj (f5Char n r x))

theorem fourierF5_zero (n : Nat) (f : Fin (5 ^ n) → Int) :
    fourierF5 n f (f5Zero n) = Z5.ofInt (sumFinInt (5 ^ n) f) := by
  unfold fourierF5 sumFinInt
  rw [← Z5.sumList_ofInt]
  refine Z5.sumList_congr _ (fun x _ => ?_)
  rw [f5Char_zero_left]
  show Z5.ofInt (f x) * Z5.one = Z5.ofInt (f x)
  exact Z5.mul_one _

/-- **Exact `𝔽₅ⁿ` Fourier Inversion**: `∑_r f̂(r) χ_r(x) = 5^n · f(x)`. -/
theorem fourierF5_inversion (n : Nat) (f : Fin (5 ^ n) → Int) (x : Fin (5 ^ n)) :
    Z5.sumList (List.finRange (5 ^ n)) (fun r => fourierF5 n f r * f5Char n r x) =
    Z5.ofInt (((5 ^ n : Nat) : Int) * f x) := by
  have h1 : Z5.sumList (List.finRange (5 ^ n)) (fun r => fourierF5 n f r * f5Char n r x) =
      Z5.sumList (List.finRange (5 ^ n)) (fun y =>
        Z5.ofInt (f y) * Z5.sumList (List.finRange (5 ^ n)) (fun r => f5Char n r ((f5Group n).sub x y))) := by
    have hstep : Z5.sumList (List.finRange (5 ^ n)) (fun r => fourierF5 n f r * f5Char n r x) =
        Z5.sumList (List.finRange (5 ^ n)) (fun r =>
          Z5.sumList (List.finRange (5 ^ n)) (fun y =>
            Z5.ofInt (f y) * f5Char n r ((f5Group n).sub x y))) := by
      refine Z5.sumList_congr _ (fun r _ => ?_)
      unfold fourierF5
      rw [← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun y _ => ?_)
      rw [Z5.mul_assoc, f5Char_sub_right, Z5.mul_comm (Z5.conj (f5Char n r y)) (f5Char n r x)]
    rw [hstep, Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun y _ => Z5.sumList_mul_left _ _ _)
  rw [h1]
  have horth : ∀ y : Fin (5 ^ n),
      Z5.sumList (List.finRange (5 ^ n)) (fun r => f5Char n r ((f5Group n).sub x y)) =
      if y = x then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero := by
    intro y
    have hcomm : Z5.sumList (List.finRange (5 ^ n)) (fun r => f5Char n r ((f5Group n).sub x y)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun r => f5Char n ((f5Group n).sub x y) r) :=
      Z5.sumList_congr _ (fun r _ => f5Char_comm n r _)
    rw [hcomm, f5_char_orthog]
    by_cases hyx : y = x
    · subst hyx
      have hz : (f5Group n).sub y y = f5Zero n := (f5Group n).add_neg y
      simp only [hz, ↓reduceIte]
    · have hnz : (f5Group n).sub x y ≠ f5Zero n := by
        intro hz; apply hyx
        have h2 : (f5Group n).add ((f5Group n).sub x y) y = x := (f5Group n).neg_add_cancel_right x y
        rw [hz] at h2
        have h3 : (f5Group n).add (f5Zero n) y = y := (f5Group n).zero_add y
        rw [h3] at h2; exact h2
      simp only [hyx, hnz, ↓reduceIte]
  have hdelta : ∀ (l : List (Fin (5 ^ n))), l.Nodup → x ∈ l →
      Z5.sumList l (fun y => Z5.ofInt (f y) * (if y = x then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero)) =
      Z5.ofInt (((5 ^ n : Nat) : Int) * f x) := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a t ih =>
      intro hnd hm; rw [List.nodup_cons] at hnd
      show Z5.ofInt (f a) * _ + _ = _
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte]
        have h0 : Z5.sumList t (fun y => Z5.ofInt (f y) * (if y = a then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero)) =
            Z5.zero := by
          rw [Z5.sumList_congr t (fun y hy => by
            have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
            simp only [hne, ↓reduceIte]; exact Z5.mul_z5zero _), Z5.sumList_zero]
        rw [h0, Z5.add_z5zero, Z5.ofInt_mul, Int.mul_comm]
      · simp only [hax, ↓reduceIte]
        rw [Z5.mul_z5zero, Z5.z5zero_add]
        cases hm with
        | head => exact absurd rfl hax
        | tail _ h => exact ih hnd.2 h
  rw [Z5.sumList_congr _ (fun y _ => congrArg (fun z => Z5.ofInt (f y) * z) (horth y))]
  exact hdelta (List.finRange (5 ^ n)) (List.nodup_finRange _) (List.mem_finRange x)

/-- **Exact `𝔽₅ⁿ` Convolution Theorem**: `(f * g)^ = f̂ · ĝ`. -/
theorem fourierF5_conv (n : Nat) (f g : Fin (5 ^ n) → Int) (r : Fin (5 ^ n)) :
    fourierF5 n (convInt (f5Group n) f g) r = fourierF5 n f r * fourierF5 n g r := by
  unfold fourierF5 convInt sumFinInt
  have h1 : Z5.sumList (List.finRange (5 ^ n)) (fun z =>
        Z5.ofInt (sumInt (List.finRange (5 ^ n)) (fun x => f x * g ((f5Group n).sub z x))) *
          Z5.conj (f5Char n r z)) =
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.ofInt (f x) * Z5.conj (f5Char n r x) *
          Z5.sumList (List.finRange (5 ^ n)) (fun z =>
            Z5.ofInt (g ((f5Group n).sub z x)) * Z5.conj (f5Char n r ((f5Group n).sub z x)))) := by
    have hstep : Z5.sumList (List.finRange (5 ^ n)) (fun z =>
          Z5.ofInt (sumInt (List.finRange (5 ^ n)) (fun x => f x * g ((f5Group n).sub z x))) *
            Z5.conj (f5Char n r z)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun z =>
          Z5.sumList (List.finRange (5 ^ n)) (fun x =>
            (Z5.ofInt (f x) * Z5.conj (f5Char n r x)) *
              (Z5.ofInt (g ((f5Group n).sub z x)) * Z5.conj (f5Char n r ((f5Group n).sub z x))))) := by
      refine Z5.sumList_congr _ (fun z _ => ?_)
      rw [← Z5.sumList_ofInt, ← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun x _ => ?_)
      have hz : z = f5Add n x ((f5Group n).sub z x) := by
        have := (f5Group n).neg_add_cancel_right z x
        rw [(f5Group n).add_comm] at this; exact this.symm
      have hch : f5Char n r z = f5Char n r x * f5Char n r ((f5Group n).sub z x) := by
        conv => lhs; rw [hz]
        exact f5Char_add_right n r x _
      rw [hch, Z5.conj_mul, ← Z5.ofInt_mul]
      exact Z5.mul_swap4 _ _ _ _
    rw [hstep, Z5.sumList_swap]
    exact Z5.sumList_congr _ (fun x _ => Z5.sumList_mul_left _ _ _)
  rw [h1]
  have hre : ∀ x : Fin (5 ^ n),
      Z5.sumList (List.finRange (5 ^ n)) (fun z =>
        Z5.ofInt (g ((f5Group n).sub z x)) * Z5.conj (f5Char n r ((f5Group n).sub z x))) =
      Z5.sumList (List.finRange (5 ^ n)) (fun y => Z5.ofInt (g y) * Z5.conj (f5Char n r y)) := by
    intro x
    exact Z5.sumList_eq_of_bijection
      (fun z => (f5Group n).sub z x) (fun y => (f5Group n).add y x)
      (fun z => (f5Group n).neg_add_cancel_right z x)
      (fun y => (f5Group n).add_neg_cancel_right y x)
      (fun y => Z5.ofInt (g y) * Z5.conj (f5Char n r y))
  have h2 : Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.ofInt (f x) * Z5.conj (f5Char n r x) *
          Z5.sumList (List.finRange (5 ^ n)) (fun z =>
            Z5.ofInt (g ((f5Group n).sub z x)) * Z5.conj (f5Char n r ((f5Group n).sub z x)))) =
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        (Z5.ofInt (f x) * Z5.conj (f5Char n r x)) *
          Z5.sumList (List.finRange (5 ^ n)) (fun y => Z5.ofInt (g y) * Z5.conj (f5Char n r y))) :=
    Z5.sumList_congr _ (fun x _ => congrArg (Z5.mul _) (hre x))
  rw [h2, Z5.sumList_mul_right]

/-- **Exact `𝔽₅ⁿ` Correlation Theorem**: `(f ∘ g)^ = conj(f̂) · ĝ`. -/
theorem fourierF5_corr (n : Nat) (f g : Fin (5 ^ n) → Int) (r : Fin (5 ^ n)) :
    fourierF5 n (corrInt (f5Group n) f g) r = Z5.conj (fourierF5 n f r) * fourierF5 n g r := by
  unfold fourierF5 corrInt sumFinInt
  have hstep : Z5.sumList (List.finRange (5 ^ n)) (fun d =>
        Z5.ofInt (sumInt (List.finRange (5 ^ n)) (fun x => f x * g ((f5Group n).add x d))) *
          Z5.conj (f5Char n r d)) =
      Z5.sumList (List.finRange (5 ^ n)) (fun d =>
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          (Z5.ofInt (f x) * f5Char n r x) *
            (Z5.ofInt (g ((f5Group n).add x d)) * Z5.conj (f5Char n r ((f5Group n).add x d))))) := by
    refine Z5.sumList_congr _ (fun d _ => ?_)
    rw [← Z5.sumList_ofInt, ← Z5.sumList_mul_right]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    show Z5.ofInt (f x * g (f5Add n x d)) * Z5.conj (f5Char n r d) =
        (Z5.ofInt (f x) * f5Char n r x) * (Z5.ofInt (g (f5Add n x d)) * Z5.conj (f5Char n r (f5Add n x d)))
    rw [f5Char_add_right, Z5.conj_mul, ← Z5.ofInt_mul]
    -- Use f5Char n r x * conj (f5Char n r x) = 1!
    have hunit : f5Char n r x * Z5.conj (f5Char n r x) = Z5.one := Z5.zeta_mul_conj _
    have hcancel : (Z5.ofInt (f x) * f5Char n r x) *
          (Z5.ofInt (g (f5Add n x d)) * (Z5.conj (f5Char n r x) * Z5.conj (f5Char n r d))) =
        (Z5.ofInt (f x) * Z5.ofInt (g (f5Add n x d))) *
          ((f5Char n r x * Z5.conj (f5Char n r x)) * Z5.conj (f5Char n r d)) := by
      rw [Z5.mul_swap4, ← Z5.mul_assoc (f5Char n r x)]
    rw [hcancel, hunit, Z5.z5one_mul]
  rw [hstep, Z5.sumList_swap]
  have hpull : Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.sumList (List.finRange (5 ^ n)) (fun d =>
          (Z5.ofInt (f x) * f5Char n r x) *
            (Z5.ofInt (g ((f5Group n).add x d)) * Z5.conj (f5Char n r ((f5Group n).add x d))))) =
      Z5.sumList (List.finRange (5 ^ n)) (fun x => Z5.ofInt (f x) * f5Char n r x) *
        Z5.sumList (List.finRange (5 ^ n)) (fun y => Z5.ofInt (g y) * Z5.conj (f5Char n r y)) := by
    rw [← Z5.sumList_mul_right]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    rw [Z5.sumList_mul_left]
    congr 1
    exact Z5.sumList_eq_of_bijection
      (fun d => (f5Group n).add x d) (fun y => (f5Group n).sub y x)
      (fun d => by rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right d x)
      (fun y => by rw [(f5Group n).add_comm]; exact (f5Group n).neg_add_cancel_right y x)
      (fun y => Z5.ofInt (g y) * Z5.conj (f5Char n r y))
  rw [hpull]
  congr 1
  rw [Z5.sumList_conj]
  refine Z5.sumList_congr _ (fun x _ => ?_)
  rw [Z5.conj_mul, Z5.conj_ofInt, Z5.conj_conj]

/-- **Exact `𝔽₅ⁿ` Plancherel Identity**: `∑_r f̂(r) conj(ĝ(r)) = 5^n ∑_x f(x) g(x)`. -/
theorem plancherel_f5 (n : Nat) (f g : Fin (5 ^ n) → Int) :
    Z5.sumList (List.finRange (5 ^ n)) (fun r => fourierF5 n f r * Z5.conj (fourierF5 n g r)) =
    Z5.ofInt (((5 ^ n : Nat) : Int) * sumFinInt (5 ^ n) (fun x => f x * g x)) := by
  have h1 := fourierF5_inversion n (corrInt (f5Group n) g f) (f5Zero n)
  have hcorr0 : corrInt (f5Group n) g f (f5Zero n) = sumFinInt (5 ^ n) (fun x => f x * g x) := by
    unfold corrInt sumFinInt
    refine sumInt_congr _ (fun x _ => ?_)
    have hz : (f5Group n).add x (f5Zero n) = x := by rw [(f5Group n).add_comm]; exact (f5Group n).zero_add x
    rw [hz, Int.mul_comm]
  rw [hcorr0] at h1
  rw [← h1]
  refine Z5.sumList_congr _ (fun r _ => ?_)
  rw [fourierF5_corr, f5Char_zero_right, Z5.mul_z5one, Z5.mul_comm]

/-- **Exact `𝔽₅ⁿ` Parseval Identity in `ZSqrt5`**: `∑_r normSq2(f̂(r)) = 2 · 5^n ∑_x f(x)²`. -/
theorem parseval_f5 (n : Nat) (f : Fin (5 ^ n) → Int) :
    ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r => Z5.normSq2 (fourierF5 n f r)) =
    ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) * sumFinInt (5 ^ n) (fun x => f x * f x)) := by
  have h := congrArg Z5.realPart2 (plancherel_f5 n f f)
  rw [Z5.realPart2_sumList, Z5.realPart2_ofInt, ← Int.mul_assoc] at h
  exact h

/-- **Exact `𝔽₅ⁿ` 3-AP Fourier Identity**:
    `∑_r Â(r)² Â(3r) = 5^n · #{(x, d) ∈ (𝔽₅ⁿ)² : A(x) A(x+d) A(x+2d) = 1}` (since `3 ≡ -2 (mod 5)`). -/
theorem ap3_fourier_f5 (n : Nat) (A : Fin (5 ^ n) → Int) :
    Z5.sumList (List.finRange (5 ^ n))
      (fun r => fourierF5 n A r * fourierF5 n A r * fourierF5 n A (f5SMul n ⟨3, by decide⟩ r)) =
    Z5.ofInt (((5 ^ n : Nat) : Int) *
      sumFinInt (5 ^ n) (fun x =>
        sumFinInt (5 ^ n) (fun d => A x * A (f5Add n x d) * A (f5Add n (f5Add n x d) d)))) := by
  -- Use Plancherel between `convInt A A` and `z ↦ A(half z)`! Wait: `x + y = 2 z`!
  let half : Fin (5 ^ n) → Fin (5 ^ n) := fun z => f5SMul n ⟨3, by decide⟩ z
  have h2half : ∀ z, f5Add n (half z) (half z) = z := by
    intro z; apply f5_ext; intro i; apply Fin.ext
    simp only [half, f5Decode_add, f5Decode_smul]; have := (f5Decode n z i).isLt; omega
  have hhalf2 : ∀ z, half (f5Add n z z) = z := by
    intro z; apply f5_ext; intro i; apply Fin.ext
    simp only [half, f5Decode_smul, f5Decode_add]; have := (f5Decode n z i).isLt; omega
  have hconv : ∀ r, fourierF5 n A r * fourierF5 n A r = fourierF5 n (convInt (f5Group n) A A) r :=
    fun r => (fourierF5_conv n A A r).symm
  have h3r : ∀ r, fourierF5 n A (f5SMul n ⟨3, by decide⟩ r) =
      Z5.conj (fourierF5 n (fun z => A (half z)) r) := by
    intro r; unfold fourierF5
    rw [Z5.sumList_conj]
    have hbij := Z5.sumList_eq_of_bijection
      (fun y => f5Add n y y) half
      hhalf2 h2half
      (fun z => Z5.conj (Z5.ofInt (A (half z)) * Z5.conj (f5Char n r z)))
    rw [← hbij]
    refine Z5.sumList_congr _ (fun y _ => ?_)
    rw [hhalf2 y, Z5.conj_mul, Z5.conj_ofInt, Z5.conj_conj]
    congr 1
    rw [f5Char_smul_left, Z5.conj_zeta, f5Char_add_right]
    unfold f5Char; rw [← Z5.zeta_add, ← Z5.zeta_mod (5 - _), ← Z5.zeta_mod (_ + _)]
    congr 1; dsimp only; omega
  have hlhs : Z5.sumList (List.finRange (5 ^ n))
        (fun r => fourierF5 n A r * fourierF5 n A r * fourierF5 n A (f5SMul n ⟨3, by decide⟩ r)) =
      Z5.sumList (List.finRange (5 ^ n))
        (fun r => fourierF5 n (convInt (f5Group n) A A) r * Z5.conj (fourierF5 n (fun z => A (half z)) r)) :=
    Z5.sumList_congr _ (fun r _ => by rw [hconv r, h3r r])
  rw [hlhs, plancherel_f5]
  congr 1; congr 1
  -- Reindex ∑_z convInt A A z * A(half z) = ∑_{x,d} A(x) A(x+d) A(x+2d)!
  have hbij2 : sumFinInt (5 ^ n) (fun z => convInt (f5Group n) A A z * A (half z)) =
      sumFinInt (5 ^ n) (fun m => convInt (f5Group n) A A (f5Add n m m) * A m) := by
    rw [← sumFinInt_eq_of_bijection (fun m => f5Add n m m) half hhalf2 h2half
      (fun z => convInt (f5Group n) A A z * A (half z))]
    unfold sumFinInt
    exact sumInt_congr _ (fun m _ => by rw [hhalf2 m])
  rw [hbij2]
  unfold convInt sumFinInt
  have hpull : sumInt (List.finRange (5 ^ n)) (fun m =>
        sumInt (List.finRange (5 ^ n)) (fun x => A x * A ((f5Group n).sub (f5Add n m m) x)) * A m) =
      sumInt (List.finRange (5 ^ n)) (fun x =>
        sumInt (List.finRange (5 ^ n)) (fun m => A x * A m * A ((f5Group n).sub (f5Add n m m) x))) := by
    have h1 : sumInt (List.finRange (5 ^ n)) (fun m =>
          sumInt (List.finRange (5 ^ n)) (fun x => A x * A ((f5Group n).sub (f5Add n m m) x)) * A m) =
        sumInt (List.finRange (5 ^ n)) (fun m =>
          sumInt (List.finRange (5 ^ n)) (fun x => A x * A m * A ((f5Group n).sub (f5Add n m m) x))) := by
      refine sumInt_congr _ (fun m _ => ?_)
      rw [← sumInt_mul_right]
      exact sumInt_congr _ (fun x _ => by grind)
    rw [h1, sumInt_swap]
  rw [hpull]
  refine sumInt_congr _ (fun x _ => ?_)
  have htr := (f5Group n).sumFinInt_translate x
    (fun m => A x * A m * A ((f5Group n).sub (f5Add n m m) x))
  unfold sumFinInt at htr
  rw [← htr]
  refine sumInt_congr _ (fun d _ => ?_)
  have h2d : (f5Group n).sub (f5Add n ((f5Group n).add d x) ((f5Group n).add d x)) x =
      f5Add n (f5Add n x d) d := by
    apply f5_ext; intro i; apply Fin.ext
    show (f5Decode n (f5Add n (f5Add n (f5Add n d x) (f5Add n d x)) (f5Neg n x)) i).val =
        (f5Decode n (f5Add n (f5Add n x d) d) i).val
    simp only [f5Decode_add, f5Decode_neg]
    have := (f5Decode n x i).isLt; have := (f5Decode n d i).isLt; omega
  have hdx : (f5Group n).add d x = f5Add n x d := (f5Group n).add_comm d x
  rw [h2d, hdx]

/-! ### Exact Fourier Rank-Nullity, Equidistribution & Chang's Spectral Theorem over `𝔽₅ⁿ` -/

/-- All `5^d` tuples in `(Fin 5)^d`. -/
def allTuples5 : Nat → List (List (Fin 5))
  | 0 => [[]]
  | d + 1 => (List.finRange 5).flatMap (fun a => (allTuples5 d).map (fun t => a :: t))

theorem allTuples5_mem_iff : ∀ (d : Nat) (cs : List (Fin 5)),
    cs ∈ allTuples5 d ↔ cs.length = d
  | 0, cs => by
    simp only [allTuples5, List.mem_singleton]
    cases cs with | nil => simp | cons _ _ => simp
  | d + 1, cs => by
    simp only [allTuples5, List.mem_flatMap, List.mem_map]
    cases cs with
    | nil =>
      constructor
      · rintro ⟨_, _, _, _, h⟩; cases h
      · intro h; simp at h
    | cons a t =>
      constructor
      · rintro ⟨a', _, t', ht', h⟩
        injection h with ha ht; subst ha; subst ht
        have := (allTuples5_mem_iff d t').mp ht'
        simp [this]
      · intro hlen; simp only [List.length_cons] at hlen
        exact ⟨a, List.mem_finRange a, t, (allTuples5_mem_iff d t).mpr (by omega), rfl⟩

theorem allTuples5_nodup : ∀ d : Nat, (allTuples5 d).Nodup
  | 0 => by simp [allTuples5]
  | d + 1 => by
    unfold allTuples5
    have haux : ∀ (l : List (Fin 5)), l.Nodup →
        (l.flatMap (fun a => (allTuples5 d).map (fun t => a :: t))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a tl ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj (fun _ _ h => by injection h) (allTuples5_nodup d), ih hnd.2, ?_⟩
        intro x hx1 y hx2 hxy; subst hxy
        obtain ⟨t1, _, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨a2, ha2, hx2'⟩ := List.mem_flatMap.mp hx2
        obtain ⟨t2, _, h⟩ := List.mem_map.mp hx2'
        injection h with ha _; subst ha; exact hnd.1 ha2
    exact haux (List.finRange 5) (List.nodup_finRange 5)

/-- Linear combination `∑_j cs_j • L_j` in `𝔽₅ⁿ`. -/
def f5LinComb (n : Nat) : List (Fin (5 ^ n)) → List (Fin 5) → Fin (5 ^ n)
  | [], _ => f5Zero n
  | r :: rs, c :: cs => f5Add n (f5SMul n c r) (f5LinComb n rs cs)
  | _ :: _, [] => f5Zero n

/-- Linear independence over `𝔽₅`: the only zero linear combination is the all-zero coefficient list. -/
def f5LinIndep (n : Nat) (L : List (Fin (5 ^ n))) : Prop :=
  ∀ cs : List (Fin 5), cs.length = L.length → f5LinComb n L cs = f5Zero n → ∀ c ∈ cs, c.val = 0

/-- Linear subspace `ker(L) = {x ∈ 𝔽₅ⁿ : ∀ r ∈ L, r · x ≡ 0 (mod 5)}`. -/
def inSubspace (n : Nat) (L : List (Fin (5 ^ n))) (x : Fin (5 ^ n)) : Bool :=
  L.all (fun r => decide (f5Dot n r x % 5 = 0))

def subspaceInd (n : Nat) (L : List (Fin (5 ^ n))) (x : Fin (5 ^ n)) : Nat :=
  if inSubspace n L x then 1 else 0

/-- Target fiber predicate `eval(L, x) = v` (`∀ j, L_j · x ≡ v_j (mod 5)`). -/
def inFiber (n : Nat) : List (Fin (5 ^ n)) → List (Fin 5) → Fin (5 ^ n) → Bool
  | [], _, _ => true
  | r :: rs, v :: vs, x => decide (f5Dot n r x % 5 = v.val) && inFiber n rs vs x
  | _ :: _, [], _ => false

def fiberInd (n : Nat) (L : List (Fin (5 ^ n))) (v : List (Fin 5)) (x : Fin (5 ^ n)) : Nat :=
  if inFiber n L v x then 1 else 0

/-- Product of 5-point character orthogonality detectors for fiber `v` of `L`. -/
def prodFiberOrthog (n : Nat) : List (Fin (5 ^ n)) → List (Fin 5) → Fin (5 ^ n) → Z5
  | [], _, _ => Z5.one
  | r :: rs, v :: vs, x =>
    Z5.sumList (List.finRange 5) (fun t =>
      Z5.zeta (t.val * (f5Dot n r x + (5 - v.val)))) * prodFiberOrthog n rs vs x
  | _ :: _, [], _ => Z5.zero

theorem prodFiberOrthog_eq_ind (n : Nat) :
    ∀ (L : List (Fin (5 ^ n))) (v : List (Fin 5)) (_hlen : v.length = L.length) (x : Fin (5 ^ n)),
      prodFiberOrthog n L v x =
      if inFiber n L v x then Z5.ofInt ((5 ^ L.length : Nat) : Int) else Z5.zero
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | r :: rs, v :: vs, hlen, x => by
    simp only [List.length_cons] at hlen ⊢
    unfold prodFiberOrthog inFiber
    have hfirst : Z5.sumList (List.finRange 5) (fun t => Z5.zeta (t.val * (f5Dot n r x + (5 - v.val)))) =
        if f5Dot n r x % 5 = v.val then Z5.ofInt 5 else Z5.zero := by
      have hcomm : Z5.sumList (List.finRange 5) (fun t => Z5.zeta (t.val * (f5Dot n r x + (5 - v.val)))) =
          Z5.sumList (List.finRange 5) (fun t => Z5.zeta ((f5Dot n r x + (5 - v.val)) * t.val)) :=
        Z5.sumList_congr _ (fun t _ => by rw [Nat.mul_comm])
      rw [hcomm, Z5.char_orthog_5]
      have hv := v.isLt
      have hiff : (f5Dot n r x + (5 - v.val)) % 5 = 0 ↔ f5Dot n r x % 5 = v.val := by omega
      by_cases h : f5Dot n r x % 5 = v.val
      · simp only [h, hiff.mpr h, ↓reduceIte]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
    rw [hfirst, prodFiberOrthog_eq_ind n rs vs (by omega) x]
    by_cases h1 : f5Dot n r x % 5 = v.val
    · simp only [h1, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h2 : inFiber n rs vs x = true
      · simp only [h2, ↓reduceIte, Z5.ofInt_mul]
        congr 1; rw [Nat.pow_succ', Int.natCast_mul]; rfl
      · simp only [h2]; exact Z5.mul_z5zero _
    · simp only [h1, ↓reduceIte]; exact Z5.z5zero_mul _

/-- Dot product of two `Fin 5` coefficient lists. -/
def dotList5 : List (Fin 5) → List (Fin 5) → Nat
  | [], _ => 0
  | a :: as, b :: bs => a.val * b.val + dotList5 as bs
  | _ :: _, [] => 0

theorem prodFiberOrthog_expand (n : Nat) :
    ∀ (L : List (Fin (5 ^ n))) (v : List (Fin 5)) (_hlen : v.length = L.length) (x : Fin (5 ^ n)),
      prodFiberOrthog n L v x =
      Z5.sumList (allTuples5 L.length) (fun cs =>
        Z5.conj (Z5.zeta (dotList5 cs v)) * f5Char n (f5LinComb n L cs) x)
  | [], [], _, x => by
    unfold prodFiberOrthog allTuples5 Z5.sumList dotList5 f5LinComb
    rw [f5Char_zero_left]
    show Z5.one = Z5.conj (Z5.zeta 0) * Z5.one + Z5.zero
    decide
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | r :: rs, v :: vs, hlen, x => by
    simp only [List.length_cons] at hlen ⊢
    unfold prodFiberOrthog allTuples5
    rw [prodFiberOrthog_expand n rs vs (by omega) x]
    have hflat : ∀ (l₁ : List (Fin 5)) (g : Fin 5 → List (List (Fin 5))) (F : List (Fin 5) → Z5),
        Z5.sumList (l₁.flatMap g) F = Z5.sumList l₁ (fun a => Z5.sumList (g a) F) := by
      intro l₁ g F; induction l₁ with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons]
        have happ : ∀ u v : List (List (Fin 5)), Z5.sumList (u ++ v) F = Z5.sumList u F + Z5.sumList v F := by
          intro u v; induction u with
          | nil => exact (Z5.zero_add _).symm
          | cons h tl ihu =>
            show F h + Z5.sumList (tl ++ v) F = (F h + Z5.sumList tl F) + Z5.sumList v F
            rw [ihu, Z5.add_assoc]
        rw [happ, ih]; rfl
    have hmap : ∀ (t : Fin 5) (l₂ : List (List (Fin 5))) (F : List (Fin 5) → Z5),
        Z5.sumList (l₂.map (fun cs => t :: cs)) F = Z5.sumList l₂ (fun cs => F (t :: cs)) := by
      intro t l₂ F; induction l₂ with
      | nil => rfl
      | cons a tl ih => simp only [List.map_cons, Z5.sumList, ih]
    rw [hflat, ← Z5.sumList_mul_right]
    refine Z5.sumList_congr _ (fun t _ => ?_)
    rw [hmap, ← Z5.sumList_mul_left]
    refine Z5.sumList_congr _ (fun cs _ => ?_)
    dsimp only [dotList5, f5LinComb]
    rw [Z5.zeta_add, Z5.conj_mul, f5Char_add_left, f5Char_smul_left]
    have hfac : Z5.zeta (t.val * (f5Dot n r x + (5 - v.val))) =
        Z5.conj (Z5.zeta (t.val * v.val)) * Z5.zeta (t.val * f5Dot n r x) := by
      rw [Z5.conj_zeta, ← Z5.zeta_add, ← Z5.zeta_mod (t.val * _), ← Z5.zeta_mod (_ + _)]
      congr 1; have hv := v.isLt; have ht := t.isLt
      have h1 : t.val * (f5Dot n r x + (5 - v.val)) + t.val * v.val = t.val * f5Dot n r x + t.val * 5 := by
        rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
      omega
    rw [hfac]
    exact Z5.mul_swap4 _ _ _ _

/-- **EXACT FOURIER RANK-NULLITY & EQUIDISTRIBUTION ON `𝔽₅ⁿ` (`linIndep_fiber_card_eq`)**:
    For ANY `𝔽₅`-linearly independent list `L` and ANY target vector `v ∈ (Fin 5)^{|L|}`,
    EVERY fiber `{x ∈ 𝔽₅ⁿ : (L_j · x mod 5)_j = v}` has EXACT size `5^n / 5^{|L|}`:
      `5 ^ L.length * sumFin (5 ^ n) (fiberInd n L v) = 5 ^ n`! -/
theorem linIndep_fiber_card_eq (n : Nat) (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L)
    (v : List (Fin 5)) (hlen : v.length = L.length) :
    5 ^ L.length * sumFin (5 ^ n) (fiberInd n L v) = 5 ^ n := by
  have hlhs : Z5.sumList (List.finRange (5 ^ n)) (fun x => prodFiberOrthog n L v x) =
      Z5.ofInt (((5 ^ L.length * sumFin (5 ^ n) (fiberInd n L v) : Nat) : Int)) := by
    rw [Z5.sumList_congr _ (fun x _ => prodFiberOrthog_eq_ind n L v hlen x)]
    rw [Int.natCast_mul]
    unfold sumFin fiberInd
    rw [sumInt_ofNat, ← sumInt_mul_left, ← Z5.sumList_ofInt]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    cases h : inFiber n L v x with
    | true => simp only [↓reduceIte, Int.ofNat_one, Int.mul_one]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.mul_zero]; rfl
  have hrhs : Z5.sumList (List.finRange (5 ^ n)) (fun x => prodFiberOrthog n L v x) =
      Z5.ofInt ((5 ^ n : Nat) : Int) := by
    rw [Z5.sumList_congr _ (fun x _ => prodFiberOrthog_expand n L v hlen x), Z5.sumList_swap]
    have hinner : ∀ cs ∈ allTuples5 L.length,
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.conj (Z5.zeta (dotList5 cs v)) * f5Char n (f5LinComb n L cs) x) =
        if cs = List.replicate L.length ⟨0, by decide⟩ then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero := by
      intro cs hcs
      have hcs_len : cs.length = L.length := (allTuples5_mem_iff L.length cs).mp hcs
      rw [Z5.sumList_mul_left, f5_char_orthog]
      by_cases h0 : cs = List.replicate L.length ⟨0, by decide⟩
      · subst h0
        have hlc0 : ∀ (M : List (Fin (5 ^ n))),
            f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
          intro M; induction M with
          | nil => rfl
          | cons r rs ih =>
            simp only [List.length_cons, List.replicate_succ, f5LinComb, ih]
            have hsm : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by
              rw [f5Decode_smul, f5Decode_zero]; simp)
            rw [hsm]; exact (f5Group n).zero_add (f5Zero n)
        have hdot0 : ∀ (k : Nat) (w : List (Fin 5)),
            dotList5 (List.replicate k ⟨0, by decide⟩) w = 0 := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro w; cases w with
            | nil => rfl
            | cons b bs => simp only [List.replicate_succ, dotList5, Nat.zero_mul, Nat.zero_add, ih]
        simp only [hlc0 L, hdot0 L.length v, ↓reduceIte]
        have h1 : Z5.conj (Z5.zeta 0) = Z5.one := rfl
        rw [h1, Z5.z5one_mul]
      · have hne : f5LinComb n L cs ≠ f5Zero n := by
          intro hz; apply h0
          have hall0 := hli cs hcs_len hz
          have hrep : ∀ (u : List (Fin 5)), (∀ c ∈ u, c.val = 0) → u = List.replicate u.length ⟨0, by decide⟩ := by
            intro u; induction u with
            | nil => intro _; rfl
            | cons a t ih =>
              intro ha; simp only [List.length_cons, List.replicate_succ]
              have ha0 : a = ⟨0, by decide⟩ := Fin.ext (ha a (List.mem_cons_self ..))
              have ht := ih (fun c hc => ha c (List.mem_cons_of_mem a hc))
              rw [ha0]; conv => lhs; rw [ht]
          have hr := hrep cs hall0; rw [hcs_len] at hr; exact hr
        simp only [h0, hne, ↓reduceIte]; exact Z5.mul_z5zero _
    rw [Z5.sumList_congr _ hinner]
    have hdelta : ∀ (l : List (List (Fin 5))) (z : List (Fin 5)), l.Nodup → z ∈ l →
        Z5.sumList l (fun cs => if cs = z then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) =
        Z5.ofInt ((5 ^ n : Nat) : Int) := by
      intro l z; induction l with
      | nil => intro _ hm; cases hm
      | cons a t ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        show Z5.add (if a = z then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) _ = _
        change (if a = z then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) + _ = _
        by_cases haz : a = z
        · subst haz; simp only [↓reduceIte]
          have h0 : Z5.sumList t (fun cs => if cs = a then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) = Z5.zero := by
            have h0' : Z5.sumList t (fun cs => if cs = a then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) =
                Z5.sumList t (fun _ => Z5.zero) :=
              Z5.sumList_congr t (fun cs hcs => by
                have hne : cs ≠ a := fun h => hnd.1 (h ▸ hcs)
                simp only [hne, ↓reduceIte])
            rw [h0', Z5.sumList_zero]
          rw [h0, Z5.add_z5zero]
        · simp only [haz, ↓reduceIte, Z5.z5zero_add]
          cases hm with
          | head => exact absurd rfl haz
          | tail _ h => exact ih hnd.2 h
    exact hdelta (allTuples5 L.length) (List.replicate L.length ⟨0, by decide⟩)
      (allTuples5_nodup L.length) ((allTuples5_mem_iff L.length _).mpr (List.length_replicate))
  have heq := hlhs.symm.trans hrhs
  have ha0 := congrArg Z5.a0 heq
  dsimp only [Z5.ofInt] at ha0
  exact Int.ofNat.inj ha0

theorem inFiber_zero_iff_inSubspace (n : Nat) :
    ∀ (L : List (Fin (5 ^ n))) (x : Fin (5 ^ n)),
      inFiber n L (List.replicate L.length ⟨0, by decide⟩) x = inSubspace n L x
  | [], _ => rfl
  | r :: rs, x => by
    simp only [List.length_cons, List.replicate_succ, inFiber, inSubspace, List.all_cons,
      inFiber_zero_iff_inSubspace n rs x]

/-- Exact subspace cardinality for linearly independent `L`: `5 ^ |L| * |ker(L)| = 5^n`. -/
theorem subspace_card_eq_of_linIndep (n : Nat) (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L) :
    5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n := by
  have h := linIndep_fiber_card_eq n L hli (List.replicate L.length ⟨0, by decide⟩) List.length_replicate
  have heq : sumFin (5 ^ n) (fiberInd n L (List.replicate L.length ⟨0, by decide⟩)) =
      sumFin (5 ^ n) (subspaceInd n L) := by
    unfold sumFin fiberInd subspaceInd
    exact sumNat_congr _ (fun x _ => by rw [inFiber_zero_iff_inSubspace])
  rw [← heq]; exact h

/-- Universal subspace lower bound for ANY list `L` (linearly independent or not!): `5^n ≤ 5^{|L|} |ker(L)|`. -/
theorem subspace_card_ge (n : Nat) (L : List (Fin (5 ^ n))) :
    5 ^ n ≤ 5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) := by
  let v0 := List.replicate L.length (⟨0, by decide⟩ : Fin 5)
  have hlhs : Z5.sumList (List.finRange (5 ^ n)) (fun x => prodFiberOrthog n L v0 x) =
      Z5.ofInt (((5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) : Nat) : Int)) := by
    rw [Z5.sumList_congr _ (fun x _ => prodFiberOrthog_eq_ind n L v0 List.length_replicate x)]
    rw [Int.natCast_mul]
    unfold sumFin subspaceInd
    rw [sumInt_ofNat, ← sumInt_mul_left, ← Z5.sumList_ofInt]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    rw [inFiber_zero_iff_inSubspace]
    cases h : inSubspace n L x with
    | true => simp only [↓reduceIte, Int.ofNat_one, Int.mul_one]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.mul_zero]; rfl
  have hrhs : Z5.sumList (List.finRange (5 ^ n)) (fun x => prodFiberOrthog n L v0 x) =
      Z5.ofInt (((5 ^ n * ((allTuples5 L.length).filter (fun cs => decide (f5LinComb n L cs = f5Zero n))).length : Nat) : Int)) := by
    rw [Z5.sumList_congr _ (fun x _ => prodFiberOrthog_expand n L v0 List.length_replicate x), Z5.sumList_swap]
    have hdot0 : ∀ (cs : List (Fin 5)), dotList5 cs v0 = 0 := by
      intro cs
      have haux : ∀ (u : List (Fin 5)) (k : Nat), dotList5 u (List.replicate k ⟨0, by decide⟩) = 0 := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons a t ih =>
          intro k; cases k with
          | zero => rfl
          | succ k => simp only [List.replicate_succ, dotList5, Nat.mul_zero, Nat.zero_add, ih]
      exact haux cs L.length
    have hinner : ∀ cs : List (Fin 5),
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.conj (Z5.zeta (dotList5 cs v0)) * f5Char n (f5LinComb n L cs) x) =
        if f5LinComb n L cs = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero := by
      intro cs
      rw [Z5.sumList_mul_left, hdot0 cs]
      have h1 : Z5.conj (Z5.zeta 0) = Z5.one := rfl
      rw [h1, Z5.z5one_mul, f5_char_orthog]
    rw [Z5.sumList_congr _ (fun cs _ => hinner cs)]
    have hcnt : ∀ l : List (List (Fin 5)),
        Z5.sumList l (fun cs => if f5LinComb n L cs = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) =
        Z5.ofInt (((5 ^ n * (l.filter (fun cs => decide (f5LinComb n L cs = f5Zero n))).length : Nat) : Int)) := by
      intro l; induction l with
      | nil => rfl
      | cons cs t ih =>
        show Z5.add (if f5LinComb n L cs = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) _ = _
        change (if f5LinComb n L cs = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) + _ = _
        rw [ih, List.filter_cons]
        by_cases h : f5LinComb n L cs = f5Zero n
        · simp only [h, decide_true, ↓reduceIte, List.length_cons, Z5.ofInt_add]
          congr 1; rw [Nat.mul_succ, Int.natCast_add]; omega
        · rw [decide_eq_false h]; simp only [h, Bool.false_eq_true, ↓reduceIte, Z5.z5zero_add]
    exact hcnt (allTuples5 L.length)
  have heq : 5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) =
      5 ^ n * ((allTuples5 L.length).filter (fun cs => decide (f5LinComb n L cs = f5Zero n))).length := by
    have ha0 := congrArg Z5.a0 (hlhs.symm.trans hrhs)
    dsimp only [Z5.ofInt] at ha0; exact Int.ofNat.inj ha0
  have hge1 : 1 ≤ ((allTuples5 L.length).filter (fun cs => decide (f5LinComb n L cs = f5Zero n))).length := by
    have hlc0 : ∀ (M : List (Fin (5 ^ n))),
        f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
      intro M; induction M with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.length_cons, List.replicate_succ, f5LinComb, ih]
        have hsm : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by
          rw [f5Decode_smul, f5Decode_zero]; simp)
        rw [hsm]; exact (f5Group n).zero_add (f5Zero n)
    have hmem : v0 ∈ (allTuples5 L.length).filter (fun cs => decide (f5LinComb n L cs = f5Zero n)) :=
      List.mem_filter.mpr ⟨(allTuples5_mem_iff L.length v0).mpr List.length_replicate, decide_eq_true (hlc0 L)⟩
    exact List.length_pos_of_mem hmem
  rw [heq]
  calc 5 ^ n = 5 ^ n * 1 := (Nat.mul_one _).symm
    _ ≤ 5 ^ n * _ := Nat.mul_le_mul_left _ hge1

/-- Decidable span membership `r ∈ span_{𝔽₅}(L)`. -/
def inSpanF5 (n : Nat) (L : List (Fin (5 ^ n))) (r : Fin (5 ^ n)) : Bool :=
  (allTuples5 L.length).any (fun cs => decide (f5LinComb n L cs = r))

theorem inSpanF5_iff (n : Nat) (L : List (Fin (5 ^ n))) (r : Fin (5 ^ n)) :
    inSpanF5 n L r = true ↔ ∃ cs : List (Fin 5), cs.length = L.length ∧ f5LinComb n L cs = r := by
  unfold inSpanF5
  rw [List.any_eq_true]
  constructor
  · rintro ⟨cs, hmem, heq⟩
    exact ⟨cs, (allTuples5_mem_iff L.length cs).mp hmem, of_decide_eq_true heq⟩
  · rintro ⟨cs, hlen, heq⟩
    exact ⟨cs, (allTuples5_mem_iff L.length cs).mpr hlen, decide_eq_true heq⟩

/-- Additive/scaling rules for `f5LinComb`. -/
theorem f5LinComb_smul (n : Nat) (c : Fin 5) :
    ∀ (L : List (Fin (5 ^ n))) (cs : List (Fin 5)), cs.length = L.length →
      f5SMul n c (f5LinComb n L cs) =
      f5LinComb n L (cs.map (fun a => ⟨(c.val * a.val) % 5, Nat.mod_lt _ (by decide)⟩))
  | [], [], _ => f5_ext fun i => Fin.ext (by
      dsimp only [f5LinComb]; rw [f5Decode_smul, f5Decode_zero]; simp)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, a :: as, h => by
    simp only [List.length_cons] at h
    simp only [List.map_cons, f5LinComb]
    have ih := f5LinComb_smul n c rs as (by omega)
    apply f5_ext; intro i; apply Fin.ext
    rw [← ih, f5Decode_smul, f5Decode_add, f5Decode_add, f5Decode_smul, f5Decode_smul, f5Decode_smul]
    have ha : (c.val * ((a.val * (f5Decode n r i).val) % 5)) % 5 =
        ((c.val * a.val) % 5 * (f5Decode n r i).val) % 5 := by
      have hL : (c.val * ((a.val * (f5Decode n r i).val) % 5)) % 5 =
          (c.val * (a.val * (f5Decode n r i).val)) % 5 := by
        rw [Nat.mul_mod c.val, Nat.mod_mod, ← Nat.mul_mod]
      have hR : ((c.val * a.val) % 5 * (f5Decode n r i).val) % 5 =
          (c.val * a.val * (f5Decode n r i).val) % 5 := by
        rw [Nat.mul_mod ((c.val * a.val) % 5), Nat.mod_mod, ← Nat.mul_mod]
      rw [hL, hR, Nat.mul_assoc]
    have h1 : (c.val * (((a.val * (f5Decode n r i).val) % 5 + (f5Decode n (f5LinComb n rs as) i).val) % 5)) % 5 =
        ((c.val * ((a.val * (f5Decode n r i).val) % 5)) + c.val * (f5Decode n (f5LinComb n rs as) i).val) % 5 := by
      rw [Nat.mul_mod c.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
    rw [h1, Nat.add_mod, ha]

/-- Adding `r ∉ span(L)` preserves linear independence! -/
theorem f5LinIndep_cons_of_not_inSpan (n : Nat) (L : List (Fin (5 ^ n))) (r : Fin (5 ^ n))
    (hli : f5LinIndep n L) (hnot : inSpanF5 n L r = false) :
    f5LinIndep n (r :: L) := by
  intro cs hlen hzero
  cases cs with
  | nil => simp at hlen
  | cons a t =>
    simp only [List.length_cons] at hlen
    dsimp only [f5LinComb] at hzero
    by_cases ha0 : a.val = 0
    · have hsm : f5SMul n a r = f5Zero n := f5_ext fun i => Fin.ext (by
        rw [f5Decode_smul, ha0, Nat.zero_mul, f5Decode_zero])
      rw [hsm] at hzero
      change (f5Group n).add (f5Group n).zero (f5LinComb n L t) = f5Zero n at hzero
      rw [(f5Group n).zero_add] at hzero
      have ht0 := hli t (by omega) hzero
      intro c hc; cases hc with
      | head => exact ha0
      | tail _ hc' => exact ht0 c hc'
    · -- Since a ≠ 0 mod 5, multiply by (-a⁻¹) mod 5 to get r ∈ span(L), contradiction!
      exfalso
      have hinv : ∃ b : Fin 5, (b.val * a.val) % 5 = 4 := by
        have hfin : ∀ a : Fin 5, a.val ≠ 0 → ∃ b : Fin 5, (b.val * a.val) % 5 = 4 := by decide
        exact hfin a ha0
      obtain ⟨b, hb⟩ := hinv
      let cs' : List (Fin 5) := t.map (fun x => ⟨(b.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩)
      have hr_eq : f5LinComb n L cs' = r := by
        have hsm0 : f5SMul n b (f5Add n (f5SMul n a r) (f5LinComb n L t)) = f5Zero n := by
          rw [hzero]; exact f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
        have hlin : f5LinComb n L cs' = f5SMul n b (f5LinComb n L t) :=
          (f5LinComb_smul n b L t (by omega)).symm
        rw [hlin]
        apply f5_ext; intro i; apply Fin.ext
        have hi := congrArg (fun z => (f5Decode n z i).val) hsm0
        rw [f5Decode_smul, f5Decode_add, f5Decode_smul, f5Decode_zero] at hi
        rw [f5Decode_smul]
        have hi' : (b.val * (((a.val * (f5Decode n r i).val) % 5 + (f5Decode n (f5LinComb n L t) i).val) % 5)) % 5 = 0 := hi
        have hi'' : (b.val * ((a.val * (f5Decode n r i).val) % 5 + (f5Decode n (f5LinComb n L t) i).val)) % 5 = 0 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hi'; exact hi'
        have hba : (b.val * ((a.val * (f5Decode n r i).val) % 5)) % 5 = (4 * (f5Decode n r i).val) % 5 := by
          have h1 : (b.val * ((a.val * (f5Decode n r i).val) % 5)) % 5 =
              (b.val * (a.val * (f5Decode n r i).val)) % 5 := by
            rw [Nat.mul_mod b.val, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1, ← Nat.mul_assoc, Nat.mul_mod (b.val * a.val), hb]
          have h4 : (4 : Nat) = 4 % 5 := rfl
          conv => lhs; rw [h4]
          rw [← Nat.mul_mod]
        rw [Nat.mul_add, Nat.add_mod, hba] at hi''
        have hrlt := (f5Decode n r i).isLt
        omega
      have hin : inSpanF5 n L r = true := (inSpanF5_iff n L r).mpr ⟨cs', by simp [cs']; omega, hr_eq⟩
      rw [hnot] at hin; cases hin

/-- Greedy maximal linearly independent basis of any decidable predicate `P : Fin (5^n) → Bool`. -/
def greedyBasisF5 (n : Nat) (P : Fin (5 ^ n) → Bool) : List (Fin (5 ^ n)) → List (Fin (5 ^ n))
  | [] => []
  | r :: rs =>
    let rest := greedyBasisF5 n P rs
    if P r && !inSpanF5 n rest r then r :: rest else rest

theorem greedyBasisF5_props (n : Nat) (P : Fin (5 ^ n) → Bool) :
    ∀ xs : List (Fin (5 ^ n)),
      f5LinIndep n (greedyBasisF5 n P xs) ∧
      (∀ r ∈ greedyBasisF5 n P xs, P r = true) ∧
      (∀ r ∈ xs, P r = true → inSpanF5 n (greedyBasisF5 n P xs) r = true)
  | [] => by
      refine ⟨?_, ?_, ?_⟩
      · intro cs hlen _ c hc
        cases cs with
        | nil => cases hc
        | cons _ _ => simp [greedyBasisF5] at hlen
      · intro _ h; cases h
      · intro _ h _; cases h
  | r :: rs => by
    obtain ⟨hli, hP, hspan⟩ := greedyBasisF5_props n P rs
    simp only [greedyBasisF5]
    by_cases hcond : (P r && !inSpanF5 n (greedyBasisF5 n P rs) r) = true
    · simp only [hcond, ↓reduceIte]
      have hPr : P r = true := (Bool.and_eq_true _ _).mp hcond |>.1
      have hnot : inSpanF5 n (greedyBasisF5 n P rs) r = false := by
        have h := (Bool.and_eq_true _ _).mp hcond |>.2
        cases hin : inSpanF5 n (greedyBasisF5 n P rs) r <;> simp [hin] at h ⊢
      refine ⟨f5LinIndep_cons_of_not_inSpan n _ r hli hnot, ?_, ?_⟩
      · intro s hs; cases hs with
        | head => exact hPr
        | tail _ hs' => exact hP s hs'
      · intro s hs hPs; cases hs with
        | head =>
          refine (inSpanF5_iff n (r :: greedyBasisF5 n P rs) r).mpr
            ⟨(⟨1, by decide⟩ : Fin 5) :: List.replicate (greedyBasisF5 n P rs).length ⟨0, by decide⟩,
             by simp, ?_⟩
          simp only [f5LinComb]
          have hlc0 : ∀ M : List (Fin (5 ^ n)),
              f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
            intro M; induction M with
            | nil => rfl
            | cons a t ih =>
              simp only [List.length_cons, List.replicate_succ, f5LinComb, ih]
              have : f5SMul n ⟨0, by decide⟩ a = f5Zero n := f5_ext fun i => Fin.ext (by
                rw [f5Decode_smul, f5Decode_zero]; simp)
              rw [this]; exact (f5Group n).zero_add _
          rw [hlc0]
          have hadd0 : f5Add n (f5SMul n ⟨1, by decide⟩ r) (f5Zero n) = f5SMul n ⟨1, by decide⟩ r := by
            show (f5Group n).add (f5SMul n ⟨1, by decide⟩ r) (f5Group n).zero = _
            rw [(f5Group n).add_comm]; exact (f5Group n).zero_add _
          rw [hadd0]
          exact f5_ext fun i => Fin.ext (by
            rw [f5Decode_smul, Nat.one_mul, Nat.mod_eq_of_lt (f5Decode n r i).isLt])
        | tail _ hs' =>
          obtain ⟨cs, hlen, heq⟩ := (inSpanF5_iff n _ s).mp (hspan s hs' hPs)
          refine (inSpanF5_iff n (r :: greedyBasisF5 n P rs) s).mpr ⟨(⟨0, by decide⟩ : Fin 5) :: cs, by simp [hlen], ?_⟩
          simp only [f5LinComb]
          have h0 : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by
            rw [f5Decode_smul, f5Decode_zero]; simp)
          rw [h0]
          show (f5Group n).add (f5Group n).zero (f5LinComb n (greedyBasisF5 n P rs) cs) = s
          rw [(f5Group n).zero_add, heq]
    · have hcf : (P r && !inSpanF5 n (greedyBasisF5 n P rs) r) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hli, hP, ?_⟩
      intro s hs hPs; cases hs with
      | head =>
        cases hin : inSpanF5 n (greedyBasisF5 n P rs) r with
        | true => rfl
        | false =>
          exfalso; apply hcond
          rw [hPs, hin]; rfl
      | tail _ hs' => exact hspan s hs' hPs

/-- Exact Fourier transform of a subspace indicator `1_{ker(L)}` for linearly independent `L`:
    `1_{ker(L)}^(r) = |ker(L)|` if `r ∈ span(L)`, and `0` if `r ∉ span(L)`! -/
theorem fourierF5_subspace (n : Nat) (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L) (r : Fin (5 ^ n)) :
    fourierF5 n (fun x => (subspaceInd n L x : Int)) r =
    if inSpanF5 n L r then Z5.ofInt (sumFin (5 ^ n) (subspaceInd n L) : Int) else Z5.zero := by
  by_cases hspan : inSpanF5 n L r = true
  · simp only [hspan, ↓reduceIte]
    obtain ⟨cs, hlen, hr_eq⟩ := (inSpanF5_iff n L r).mp hspan
    have hdot0 : ∀ x : Fin (5 ^ n), inSubspace n L x = true → f5Dot n r x % 5 = 0 := by
      intro x hx
      rw [← hr_eq]
      have haux : ∀ (M : List (Fin (5 ^ n))) (ds : List (Fin 5)),
          ds.length = M.length → inSubspace n M x = true → f5Dot n (f5LinComb n M ds) x % 5 = 0 := by
        intro M; induction M with
        | nil => intro ds _ _; simp [f5LinComb, f5Dot_zero_left]
        | cons a t ih =>
          intro ds hdl hsub
          cases ds with
          | nil => simp at hdl
          | cons d dt =>
            simp only [List.length_cons] at hdl
            simp only [inSubspace, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsub
            simp only [f5LinComb]
            rw [f5Dot_add_left, Nat.add_mod, f5Dot_smul_left, Nat.mul_mod, hsub.1,
                ih dt (by omega) hsub.2]
            simp
      exact haux L cs hlen hx
    unfold fourierF5 sumFin
    rw [sumInt_ofNat, ← Z5.sumList_ofInt]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    unfold subspaceInd
    cases hx : inSubspace n L x with
    | true =>
      simp only [hx, ↓reduceIte, Int.ofNat_one]
      have hch : f5Char n r x = Z5.one := by
        unfold f5Char; rw [← Z5.zeta_mod, hdot0 x hx]; rfl
      rw [hch]; exact Z5.mul_z5one _
    | false => simp only [hx, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero]; exact Z5.z5zero_mul _
  · have hfalse : inSpanF5 n L r = false := Bool.eq_false_iff.mpr hspan
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    -- Since r ∉ span(L), `r :: L` is linearly independent, so the 5 fibers {x ∈ ker(L) : r·x ≡ t}
    -- all have EQUAL size `|ker(L)| / 5`!
    have hli2 : f5LinIndep n (r :: L) := f5LinIndep_cons_of_not_inSpan n L r hli hfalse
    have hfib : ∀ t : Fin 5,
        5 ^ (L.length + 1) * sumFin (5 ^ n) (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩)) =
        5 ^ n := fun t =>
      linIndep_fiber_card_eq n (r :: L) hli2 (t :: List.replicate L.length ⟨0, by decide⟩)
        (by simp)
    -- Every t : Fin 5 has the SAME count c = fiber_count(0)!
    let c0 := sumFin (5 ^ n) (fiberInd n (r :: L) (⟨0, by decide⟩ :: List.replicate L.length ⟨0, by decide⟩))
    have hfib_eq : ∀ t : Fin 5,
        sumFin (5 ^ n) (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩)) = c0 := by
      intro t
      have h1 := hfib t
      have h0 := hfib ⟨0, by decide⟩
      have heq : 5 ^ (L.length + 1) * sumFin (5 ^ n) (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩)) =
          5 ^ (L.length + 1) * c0 := h1.trans h0.symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq
    -- Group fourierF5 by t = f5Dot n r x % 5!
    have hgroup : fourierF5 n (fun x => (subspaceInd n L x : Int)) r =
        Z5.sumList (List.finRange 5) (fun t =>
          Z5.ofInt (sumFin (5 ^ n) (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩)) : Int) *
            Z5.conj (Z5.zeta t.val)) := by
      have h1 : ∀ t : Fin 5,
          Z5.ofInt (sumFin (5 ^ n) (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩)) : Int) *
            Z5.conj (Z5.zeta t.val) =
          Z5.sumList (List.finRange (5 ^ n)) (fun x =>
            Z5.ofInt (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩) x : Int) *
              Z5.conj (Z5.zeta t.val)) := by
        intro t; unfold sumFin; rw [sumInt_ofNat, ← Z5.sumList_ofInt, Z5.sumList_mul_right]
      rw [Z5.sumList_congr _ (fun t _ => h1 t), Z5.sumList_swap]
      unfold fourierF5
      refine Z5.sumList_congr _ (fun x _ => ?_)
      let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
      have hdelta : ∀ (l : List (Fin 5)), l.Nodup → tx ∈ l →
          Z5.sumList l (fun t =>
            Z5.ofInt (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩) x : Int) *
              Z5.conj (Z5.zeta t.val)) =
          Z5.ofInt (subspaceInd n L x : Int) * Z5.conj (f5Char n r x) := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a tl ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd
          show Z5.ofInt _ * _ + _ = _
          by_cases ha : a = tx
          · subst ha
            have h0 : Z5.sumList tl (fun t =>
                  Z5.ofInt (fiberInd n (r :: L) (t :: List.replicate L.length ⟨0, by decide⟩) x : Int) *
                    Z5.conj (Z5.zeta t.val)) = Z5.zero := by
              rw [Z5.sumList_congr tl (fun t ht => by
                have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                  have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                unfold fiberInd inFiber
                simp only [decide_eq_false hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  Int.ofNat_zero]
                exact Z5.z5zero_mul _), Z5.sumList_zero]
            rw [h0, Z5.add_z5zero]
            unfold fiberInd inFiber subspaceInd f5Char
            rw [inFiber_zero_iff_inSubspace, ← Z5.zeta_mod (f5Dot n r x)]
            simp only [tx, decide_true, Bool.true_and]
          · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
            have hzero : Z5.ofInt (fiberInd n (r :: L) (a :: List.replicate L.length ⟨0, by decide⟩) x : Int) *
                Z5.conj (Z5.zeta a.val) = Z5.zero := by
              unfold fiberInd inFiber
              simp only [decide_eq_false hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Int.ofNat_zero]
              exact Z5.z5zero_mul _
            rw [hzero, Z5.z5zero_add]
            cases hm with
            | head => exact absurd rfl ha
            | tail _ h => exact ih hnd.2 h
      exact (hdelta (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)).symm
    rw [hgroup, Z5.sumList_congr _ (fun t _ => by rw [hfib_eq t]), Z5.sumList_mul_left]
    have hsum_z : Z5.sumList (List.finRange 5) (fun t => Z5.conj (Z5.zeta t.val)) = Z5.zero := by decide
    rw [hsum_z, Z5.mul_z5zero]

/-- Helper: `a^m ≤ b^m → a ≤ b` for `Nat` and `m ≥ 1`. -/
theorem nat_le_of_pow_le {a b m : Nat} (hm : 1 ≤ m) (h : a ^ m ≤ b ^ m) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hpow : b ^ m < a ^ m := Nat.pow_lt_pow_left hlt (by omega)
    omega

/-- Large-spectrum membership predicate `r ∈ Spec_{num/den}(A)` on `𝔽₅ⁿ` (exact `ZSqrt5` inequality):
    `den^2 * |Â(r)|^2 ≥ num^2 * |A|^2` (equivalently `2 * num^2 * |A|^2 ≤ den^2 * normSq2(Â(r))`). -/
def inLargeSpecF5 (n : Nat) (A : Fin (5 ^ n) → Nat) (num den : Nat) (r : Fin (5 ^ n)) : Prop :=
  ZSqrt5.le
    (ZSqrt5.ofInt (2 * (num : Int) ^ 2 * (sumFin (5 ^ n) A : Int) ^ 2))
    (ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) ^ 2)) (Z5.normSq2 (fourierF5 n (fun x => (A x : Int)) r)))

def inLargeSpecF5Bool (n : Nat) (A : Fin (5 ^ n) → Nat) (num den : Nat) (r : Fin (5 ^ n)) : Bool :=
  ZSqrt5.decLe
    (ZSqrt5.ofInt (2 * (num : Int) ^ 2 * (sumFin (5 ^ n) A : Int) ^ 2))
    (ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) ^ 2)) (Z5.normSq2 (fourierF5 n (fun x => (A x : Int)) r)))

theorem inLargeSpecF5Bool_iff (n : Nat) (A : Fin (5 ^ n) → Nat) (num den : Nat) (r : Fin (5 ^ n)) :
    inLargeSpecF5Bool n A num den r = true ↔ inLargeSpecF5 n A num den r :=
  ZSqrt5.decLe_iff _ _

private theorem alg_5cg (c g a : Int) : 5 * (c * g) = (5 * c - a) * g + a * g := by grind
private theorem alg_bg (b s S : Int) : b * (5 * s - S) = 5 * (b * s) - S * b := by grind
private theorem alg_sq_scale (num cardA den B : Int)
    (h : 25 * (2 * num ^ 2 * cardA ^ 2) ≤ den ^ 2 * (2 * B ^ 2)) :
    (5 * num * cardA) ^ 2 ≤ (den * B) ^ 2 := by
  have e1 : 25 * (2 * num ^ 2 * cardA ^ 2) = 2 * (5 * num * cardA) ^ 2 := by grind
  have e2 : den ^ 2 * (2 * B ^ 2) = 2 * (den * B) ^ 2 := by grind
  omega
private theorem alg_diff_sq (x y : Int) : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by grind
private theorem alg_const_mul (num L cardA : Int) :
    5 * num * L * cardA = L * (5 * num * cardA) := by grind
private theorem alg_mom_assoc (a b c d : Int) : a * (b * c * d) = a * b * c * d := by grind
private theorem alg_cancel_pos {p x y : Int} (hp : 0 < p) (h : p * x ≤ p * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hpos := Int.mul_pos hp (by omega : 0 < x - y)
    have e : p * (x - y) = p * x - p * y := Int.mul_sub p x y
    omega
private theorem alg_mom_cancel (a b c d e : Int) (h : a * b ≤ c * a * d * e) :
    a * b ≤ a * (c * d * e) := by
  have eq1 : c * a * d * e = a * (c * d * e) := by grind
  omega
private theorem alg_256 (L : Int) : 256 * L = 4 * L * 8 ^ 2 := by omega
private theorem alg_chang_L (num L : Nat) : (5 * num * L) ^ 2 = (25 * num ^ 2 * L) * L := by grind
private theorem alg_chang_L2 (a b c d : Nat) : a * b * (c * d) = a * (c * d * b) := by grind
private theorem alg_chang_R1 (den R : Nat) : den ^ 2 * (2 * (2 * R) * 256) = 1024 * R * den ^ 2 := by grind
private theorem alg_chang_R2 (d2 c1 p2 cA r2 p256 lR : Nat) :
    d2 * c1 * (p2 * cA * r2 * (p256 * lR)) = d2 * (p2 * r2 * p256) * (c1 * cA * lR) := by grind
private theorem alg_km_dist (c : Int) (x y : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.ofInt c) (ZSqrt5.add x y) =
    ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt c) x) (ZSqrt5.mul (ZSqrt5.ofInt c) y) := by
  rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.add; dsimp only; congr 1 <;> grind
private theorem alg_km_re1 (d v f b : Int) : d * v * (f * b) = d * f * b * v := by grind
private theorem alg_km_re2 (d v b s : Int) : d * v * (b * s) = d * v * b * s := by grind
private theorem alg_km_tail (d N f num cA cV cB : Int)
    (h : 2 * d * N * (cV * cB * cA) ≤ f * num * cA * (cV * cB * cA)) :
    2 * d * cV * cB * N * cA ≤ f * num * cA ^ 2 * cV * cB := by
  have e1 : 2 * d * N * (cV * cB * cA) = 2 * d * cV * cB * N * cA := by grind
  have e2 : f * num * cA * (cV * cB * cA) = f * num * cA ^ 2 * cV * cB := by grind
  omega
private theorem alg_km_low (f cV d num cA cB N S : Int)
    (h : 2 * f * cV * ((d + num) * cA ^ 2 * cB) ≤ 2 * f * cV * (d * N * S)) :
    2 * f * cV * ((d + num) * cA ^ 2 * cB) ≤ d * cV * (f * (2 * N * S)) := by
  have e : 2 * f * cV * (d * N * S) = d * cV * (f * (2 * N * S)) := by grind
  omega
private theorem alg_km_key (f cB d num cA cV N SV : Int)
    (htot : 2 * f * cV * ((d + num) * cA ^ 2 * cB) ≤
      d * f * cB * (2 * N * SV) + d * cV * cB * (2 * N * cA))
    (htail : 2 * d * cV * cB * N * cA ≤ f * num * cA ^ 2 * cV * cB) :
    f * cB * ((2 * d + num) * cA ^ 2 * cV) ≤ f * cB * (2 * d * N * SV) := by
  have e1 : 2 * f * cV * ((d + num) * cA ^ 2 * cB) =
      f * cB * ((2 * d + num) * cA ^ 2 * cV) + f * num * cA ^ 2 * cV * cB := by grind
  have e2 : d * f * cB * (2 * N * SV) = f * cB * (2 * d * N * SV) := by grind
  have e3 : d * cV * cB * (2 * N * cA) = 2 * d * cV * cB * N * cA := by grind
  omega
private theorem alg_km_pig (cA dn cV : Nat) : cA * (dn * cA * cV) = dn * cA ^ 2 * cV := by grind
private theorem alg_sanders_tdens (a b c : Nat) : a * (2 * b * c) = (a * 2 * b) * c := by grind
private theorem alg_sanders_swap3 (a b c : Int) : a * (b * c) = b * (a * c) := by grind
private theorem alg_sanders_neg_sq (x : Int) : x ^ 2 = (0 - x) ^ 2 := by grind
private theorem alg_sanders_cast3 (a b c : Int) : a * b * c = a * (b * c) := by grind
private theorem alg_sanders_k (R : Nat) : 128 * (R + 1) ^ 3 = 4 * (32 * (R + 1) * (R + 1) ^ 2) := by grind
private theorem alg_sanders_k2 (k : Nat) : k ^ 2 = k * k := by grind
private theorem alg_sanders_mul4 (m p k : Nat) (hk : k = 4 * (32 * m * p ^ 2)) :
    4 * (32 * m * p ^ 2 * k) = k * k := by rw [hk]; grind
private theorem alg_sanders_facL (a b c d : Nat) : a * b * c * d = a * (b * c * d) := by grind
private theorem alg_sanders_comb (p m k : Nat) : p ^ 2 * 4 * (2 * m) * (4 * k) = 32 * m * p ^ 2 * k := by grind
private theorem alg_sanders_facR (p2 f4 r2 cA m2 k4 c2m : Nat) :
    p2 * (f4 * 2 * (r2 * cA) * m2 * (k4 * c2m)) = 2 * r2 * (p2 * f4 * m2 * k4 * cA * c2m) := by grind
private theorem alg_sanders_rt (R : Nat) : R * (128 * (R + 1) ^ 3) + 1 = 128 * R * (R + 1) ^ 3 + 1 := by grind
private theorem alg_sanders_2x (N F : Int) : N * F + N * F = 2 * N * F := by grind
private theorem alg_sanders_sq (x : Int) : x * x = x ^ 2 := by grind
private theorem alg_sanders_pow2 (c p : Int) : c ^ 2 * p = p * c ^ 2 := by grind
private theorem alg_sanders_zero4 (a b : Int) : 2 * (a * b * 2) = 4 * a * b := by grind
private theorem alg_sanders_negsub (c : Int) (z : ZSqrt5) :
    ZSqrt5.sub ZSqrt5.zero (ZSqrt5.mul (ZSqrt5.ofInt (-2 * c)) z) =
    ZSqrt5.mul (ZSqrt5.ofInt (2 * c)) z := by
  rcases z with ⟨_, _⟩; unfold ZSqrt5.sub ZSqrt5.zero ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
private theorem alg_sanders_negbd (f c : Int) (w z : ZSqrt5) :
    ZSqrt5.sub (ZSqrt5.mul (ZSqrt5.ofInt f) (ZSqrt5.mul (ZSqrt5.ofInt (-2)) w))
      (ZSqrt5.mul (ZSqrt5.ofInt (-2 * c)) z) =
    ZSqrt5.sub (ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt c) z))
      (ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt f) w)) := by
  rcases w with ⟨_, _⟩; rcases z with ⟨_, _⟩; unfold ZSqrt5.sub ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
private theorem alg_sanders_posR (f cA cT N Fx : Int)
    (hposL : 0 < 4 * cA * cT * (f * cA - N))
    (hint : f * (4 * cA ^ 2 * cT) + -2 * cT * (2 * N * cA) ≤ f * (2 * (2 * N * Fx))) :
    0 < f * (4 * N) * Fx := by
  have e1 : 4 * cA * cT * (f * cA - N) = f * (4 * cA ^ 2 * cT) + -2 * cT * (2 * N * cA) := by grind
  have e2 : f * (2 * (2 * N * Fx)) = f * (4 * N) * Fx := by grind
  omega

/-- **Chang's (2002) Spectral Structure Theorem over `𝔽₅ⁿ` (Zero-Mathlib, Exact Constants)**:
    For ANY `n`, ANY `0/1` subset `A ⊆ 𝔽₅ⁿ` with `|A| > 0`, ANY `R ≥ 1` with `5^n ≤ 2^R * |A|`,
    ANY threshold `num / den` (`num ≥ 1, den ≥ 1`), and ANY `𝔽₅`-linearly independent list
    `L ⊆ Spec_{num/den}(A)`:
      `25 * num^2 * L.length ≤ 1024 * R * den^2`  (i.e. `dim(span(L)) = O(η⁻² log₂(5^n / |A|))`)! -/
theorem chang_spectral_theorem_f5 (n : Nat) (A : Fin (5 ^ n) → Nat)
    (hA01 : ∀ x, A x = 0 ∨ A x = 1) (hApos : 0 < sumFin (5 ^ n) A)
    (R : Nat) (hR : 1 ≤ R) (hDens : 5 ^ n ≤ 2 ^ R * sumFin (5 ^ n) A)
    (num den : Nat) (_hnum : 1 ≤ num) (_hden : 1 ≤ den)
    (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L)
    (hspec : ∀ r ∈ L, inLargeSpecF5 n A num den r) :
    25 * num ^ 2 * L.length ≤ 1024 * R * den ^ 2 := by
  by_cases hL0 : L.length = 0
  · rw [hL0, Nat.mul_zero]; exact Nat.zero_le _
  have hLpos : 1 ≤ L.length := by omega
  let cardA := sumFin (5 ^ n) A
  -- For each r : Fin (5^n), construct exact mean-zero bounded g_r : Fin 5 → Int (|g_r(t)| ≤ 8)
  -- with ∑_{x ∈ 𝔽₅ⁿ} A(x) g_r(r · x) = ∑_{t<5} |5 c_t(r) - |A|| ≥ (5 num / den) |A|!
  let cCount : Fin (5 ^ n) → Fin 5 → Int := fun r t =>
    sumFinInt (5 ^ n) (fun x => if f5Dot n r x % 5 = t.val then (A x : Int) else 0)
  let bVec : Fin (5 ^ n) → Fin 5 → Int := fun r t => 5 * cCount r t - (cardA : Int)
  let sVec : Fin (5 ^ n) → Fin 5 → Int := fun r t => if 0 ≤ bVec r t then 1 else -1
  let gVec : Fin (5 ^ n) → Fin 5 → Int := fun r t => 5 * sVec r t - sumFinInt 5 (sVec r)
  have hc_sum : ∀ r : Fin (5 ^ n), sumFinInt 5 (cCount r) = (cardA : Int) := by
    intro r; dsimp only [cCount, sumFinInt]; rw [sumInt_swap]
    have hpt : ∀ x : Fin (5 ^ n),
        sumInt (List.finRange 5) (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) else 0) = (A x : Int) := by
      intro x
      let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
      have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
          sumInt l (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) else 0) = (A x : Int) := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a tl ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
          by_cases ha : a = tx
          · subst ha
            have heq : f5Dot n r x % 5 = tx.val := rfl
            simp only [heq, ↓reduceIte]
            have h0 : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) else 0) = 0 := by
              have h0' : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) else 0) =
                  sumInt tl (fun _ => (0 : Int)) :=
                sumInt_congr tl (fun t ht => by
                  have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                    have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                  simp only [hne, ↓reduceIte])
              rw [h0', sumInt_const, Int.mul_zero]
            rw [h0, Int.add_zero]
          · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
            simp only [hne, ↓reduceIte, Int.zero_add]
            cases hm with
            | head => exact absurd rfl ha
            | tail _ h => exact ih hnd.2 h
      exact haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)
    rw [sumInt_congr _ (fun x _ => hpt x)]; exact (sumInt_ofNat _ _).symm
  have hg_zero : ∀ r : Fin (5 ^ n), sumFinInt 5 (gVec r) = 0 := by
    intro r; dsimp only [gVec]; unfold sumFinInt
    rw [sumInt_sub, sumInt_mul_left, sumInt_const, List.length_finRange]; omega
  have hg_bd : ∀ r : Fin (5 ^ n), ∀ t : Fin 5, -(8 : Int) ≤ gVec r t ∧ gVec r t ≤ 8 := by
    intro r t; dsimp only [gVec]
    have hs_mem : ∀ u : Fin 5, sVec r u = 1 ∨ sVec r u = -1 := by
      intro u; dsimp only [sVec]; by_cases h : 0 ≤ bVec r u
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
    have hsum_split : sumFinInt 5 (sVec r) = sVec r t +
        sumFinInt 5 (fun u => if u = t then 0 else sVec r u) := by
      unfold sumFinInt
      have h1 : ∀ u : Fin 5, sVec r u = (if u = t then sVec r t else 0) + (if u = t then 0 else sVec r u) := by
        intro u; by_cases h : u = t
        · subst h; simp only [↓reduceIte, Int.add_zero]
        · simp only [h, ↓reduceIte, Int.zero_add]
      rw [sumInt_congr _ (fun u _ => h1 u), sumInt_add]
      congr 1
      have haux : ∀ l : List (Fin 5), l.Nodup → t ∈ l →
          sumInt l (fun u => if u = t then sVec r t else 0) = sVec r t := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a tl ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
          by_cases ha : a = t
          · subst ha; simp only [↓reduceIte]
            have h0 : sumInt tl (fun u => if u = a then sVec r a else 0) = 0 := by
              have h0' : sumInt tl (fun u => if u = a then sVec r a else 0) = sumInt tl (fun _ => (0 : Int)) :=
                sumInt_congr tl (fun u hu => by
                  have hne : u ≠ a := fun h => hnd.1 (h ▸ hu)
                  simp only [hne, ↓reduceIte])
              rw [h0', sumInt_const, Int.mul_zero]
            omega
          · simp only [ha, ↓reduceIte, Int.zero_add]
            cases hm with
            | head => exact absurd rfl ha
            | tail _ h => exact ih hnd.2 h
      exact haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange t)
    have hrest_bd : -(4 : Int) ≤ sumFinInt 5 (fun u => if u = t then 0 else sVec r u) ∧
        sumFinInt 5 (fun u => if u = t then 0 else sVec r u) ≤ 4 := by
      unfold sumFinInt
      have hhi : sumInt (List.finRange 5) (fun u => if u = t then 0 else sVec r u) ≤
          sumInt (List.finRange 5) (fun u => if u = t then 0 else 1) :=
        sumInt_le _ (fun u _ => by
          by_cases h : u = t
          · simp only [h, ↓reduceIte]; omega
          · simp only [h, ↓reduceIte]; rcases hs_mem u with hs | hs <;> omega)
      have hlo : sumInt (List.finRange 5) (fun u => if u = t then 0 else -1) ≤
          sumInt (List.finRange 5) (fun u => if u = t then 0 else sVec r u) :=
        sumInt_le _ (fun u _ => by
          by_cases h : u = t
          · simp only [h, ↓reduceIte]; omega
          · simp only [h, ↓reduceIte]; rcases hs_mem u with hs | hs <;> omega)
      have h4 : sumInt (List.finRange 5) (fun u => if u = t then (0 : Int) else 1) = 4 := by
        have hfin : ∀ t : Fin 5, sumInt (List.finRange 5) (fun u => if u = t then (0 : Int) else 1) = 4 := by decide
        exact hfin t
      have hm4 : sumInt (List.finRange 5) (fun u => if u = t then (0 : Int) else -1) = -4 := by
        have hfin : ∀ t : Fin 5, sumInt (List.finRange 5) (fun u => if u = t then (0 : Int) else -1) = -4 := by decide
        exact hfin t
      omega
    rcases hs_mem t with hs | hs <;> omega
  -- Exact Fourier-to-L1 bridge for each r ∈ L:
  -- 5 * num * |A| ≤ den * ∑_{x ∈ 𝔽₅ⁿ} A(x) * gVec r (r · x mod 5)
  have hinner_ge : ∀ r ∈ L,
      5 * (num : Int) * (cardA : Int) ≤
      (den : Int) * sumFinInt (5 ^ n) (fun x => (A x : Int) * gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) := by
    intro r hr
    -- Step 1: ∑_x A(x) g_r(r·x) = ∑_t |b_t(r)|
    have hsum_eq : sumFinInt (5 ^ n) (fun x => (A x : Int) * gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) =
        sumFinInt 5 (fun t => ((bVec r t).natAbs : Int)) := by
      have hgroup : sumFinInt (5 ^ n) (fun x => (A x : Int) * gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) =
          sumFinInt 5 (fun t => cCount r t * gVec r t) := by
        dsimp only [cCount, sumFinInt]
        have h1 : ∀ t : Fin 5,
            sumInt (List.finRange (5 ^ n)) (fun x => if f5Dot n r x % 5 = t.val then (A x : Int) else 0) * gVec r t =
            sumInt (List.finRange (5 ^ n)) (fun x => if f5Dot n r x % 5 = t.val then (A x : Int) * gVec r t else 0) := by
          intro t; rw [← sumInt_mul_right]
          exact sumInt_congr _ (fun x _ => by
            by_cases h : f5Dot n r x % 5 = t.val
            · simp only [h, ↓reduceIte]
            · simp only [h, ↓reduceIte, Int.zero_mul])
        rw [sumInt_congr _ (fun t _ => h1 t), sumInt_swap]
        refine sumInt_congr _ (fun x _ => ?_)
        let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
        have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
            sumInt l (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) * gVec r t else 0) =
            (A x : Int) * gVec r tx := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons a tl ih =>
            intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
            by_cases ha : a = tx
            · subst ha
              have heq : f5Dot n r x % 5 = tx.val := rfl
              simp only [heq, ↓reduceIte]
              have h0 : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) * gVec r t else 0) = 0 := by
                have h0' : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (A x : Int) * gVec r t else 0) =
                    sumInt tl (fun _ => (0 : Int)) :=
                  sumInt_congr tl (fun t ht => by
                    have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                      have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                    simp only [hne, ↓reduceIte])
                rw [h0', sumInt_const, Int.mul_zero]
              rw [h0, Int.add_zero]
            · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
              simp only [hne, ↓reduceIte, Int.zero_add]
              cases hm with
              | head => exact absurd rfl ha
              | tail _ h => exact ih hnd.2 h
        exact (haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)).symm
      rw [hgroup]
      have h5 : 5 * sumFinInt 5 (fun t => cCount r t * gVec r t) =
          5 * sumFinInt 5 (fun t => ((bVec r t).natAbs : Int)) := by
        unfold sumFinInt
        rw [← sumInt_mul_left, ← sumInt_mul_left]
        have hsub : sumInt (List.finRange 5) (fun t => 5 * (cCount r t * gVec r t)) =
            sumInt (List.finRange 5) (fun t => bVec r t * gVec r t) := by
          have h1 : ∀ t : Fin 5, 5 * (cCount r t * gVec r t) =
              bVec r t * gVec r t + (cardA : Int) * gVec r t := fun t => alg_5cg (cCount r t) (gVec r t) (cardA : Int)
          rw [sumInt_congr _ (fun t _ => h1 t), sumInt_add, sumInt_mul_left]
          have hz := hg_zero r; unfold sumFinInt at hz; rw [hz, Int.mul_zero, Int.add_zero]
        rw [hsub]
        have hb0 : sumInt (List.finRange 5) (bVec r) = 0 := by
          dsimp only [bVec]; rw [sumInt_sub, sumInt_mul_left, sumInt_const, List.length_finRange]
          have hcs := hc_sum r; unfold sumFinInt at hcs; rw [hcs]; omega
        have h2 : sumInt (List.finRange 5) (fun t => bVec r t * gVec r t) =
            sumInt (List.finRange 5) (fun t => 5 * (bVec r t * sVec r t)) := by
          have h3 : ∀ t : Fin 5, bVec r t * gVec r t =
              5 * (bVec r t * sVec r t) - sumFinInt 5 (sVec r) * bVec r t :=
            fun t => alg_bg (bVec r t) (sVec r t) (sumFinInt 5 (sVec r))
          rw [sumInt_congr _ (fun t _ => h3 t), sumInt_sub, sumInt_mul_left, sumInt_mul_left, hb0, Int.mul_zero, Int.sub_zero]
        rw [h2]
        refine sumInt_congr _ (fun t _ => ?_)
        congr 1; dsimp only [sVec]
        by_cases h : 0 ≤ bVec r t
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte]; omega
      omega
    rw [hsum_eq]
    -- Step 2: 5 * Â(r) = ∑_{t<5} b_t(r) ζ₅^{-t}
    have h5hat : Z5.ofInt 5 * fourierF5 n (fun x => (A x : Int)) r =
        Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (bVec r t) * Z5.conj (Z5.zeta t.val)) := by
      have hgroupF : fourierF5 n (fun x => (A x : Int)) r =
          Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cCount r t) * Z5.conj (Z5.zeta t.val)) := by
        have h1 : ∀ t : Fin 5,
            Z5.ofInt (cCount r t) * Z5.conj (Z5.zeta t.val) =
            Z5.sumList (List.finRange (5 ^ n)) (fun x =>
              Z5.ofInt (if f5Dot n r x % 5 = t.val then (A x : Int) else 0) * Z5.conj (Z5.zeta t.val)) := by
          intro t; dsimp only [cCount, sumFinInt]; rw [← Z5.sumList_ofInt, Z5.sumList_mul_right]
        rw [Z5.sumList_congr _ (fun t _ => h1 t), Z5.sumList_swap]
        unfold fourierF5
        refine Z5.sumList_congr _ (fun x _ => ?_)
        let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
        have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
            Z5.sumList l (fun t =>
              Z5.ofInt (if f5Dot n r x % 5 = t.val then (A x : Int) else 0) * Z5.conj (Z5.zeta t.val)) =
            Z5.ofInt (A x : Int) * Z5.conj (f5Char n r x) := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons a tl ih =>
            intro hnd hm; rw [List.nodup_cons] at hnd
            show Z5.ofInt _ * _ + _ = _
            by_cases ha : a = tx
            · subst ha
              have heq : f5Dot n r x % 5 = tx.val := rfl
              simp only [heq, ↓reduceIte]
              have h0 : Z5.sumList tl (fun t =>
                    Z5.ofInt (if f5Dot n r x % 5 = t.val then (A x : Int) else 0) * Z5.conj (Z5.zeta t.val)) =
                  Z5.zero := by
                rw [Z5.sumList_congr tl (fun t ht => by
                  have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                    have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                  simp only [hne, ↓reduceIte]; exact Z5.z5zero_mul _), Z5.sumList_zero]
              rw [h0, Z5.add_z5zero]
              unfold f5Char; rw [← Z5.zeta_mod (f5Dot n r x)]
            · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
              simp only [hne, ↓reduceIte]
              have h0 : Z5.ofInt 0 * Z5.conj (Z5.zeta a.val) = Z5.zero := Z5.z5zero_mul _
              rw [h0, Z5.z5zero_add]
              cases hm with
              | head => exact absurd rfl ha
              | tail _ h => exact ih hnd.2 h
        exact (haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)).symm
      rw [hgroupF, ← Z5.sumList_mul_left]
      have hsum_zeta : Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cardA : Int) * Z5.conj (Z5.zeta t.val)) =
          Z5.zero := by
        rw [Z5.sumList_mul_left]
        have hz : Z5.sumList (List.finRange 5) (fun t => Z5.conj (Z5.zeta t.val)) = Z5.zero := by decide
        rw [hz, Z5.mul_z5zero]
      have hdiff : Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (bVec r t) * Z5.conj (Z5.zeta t.val)) +
            Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cardA : Int) * Z5.conj (Z5.zeta t.val)) =
          Z5.sumList (List.finRange 5) (fun t => Z5.ofInt 5 * (Z5.ofInt (cCount r t) * Z5.conj (Z5.zeta t.val))) := by
        rw [← Z5.sumList_add]
        refine Z5.sumList_congr _ (fun t _ => ?_)
        rw [← Z5.add_mul, Z5.ofInt_add, ← Z5.mul_assoc, Z5.ofInt_mul]
        congr 1; dsimp only [bVec]; congr 1; omega
      rw [hsum_zeta, Z5.add_z5zero] at hdiff
      exact hdiff.symm
    -- Step 3: Chain Z5.normSq2_five_sum_le with hspec r hr!
    have htri := Z5.normSq2_five_sum_le (bVec r)
    rw [← h5hat] at htri
    have hns5 : Z5.normSq2 (Z5.ofInt 5 * fourierF5 n (fun x => (A x : Int)) r) =
        ZSqrt5.mul (ZSqrt5.ofInt 25) (Z5.normSq2 (fourierF5 n (fun x => (A x : Int)) r)) := by
      have hm := Z5.normSq2_mul (Z5.ofInt 5) (fourierF5 n (fun x => (A x : Int)) r)
      rw [Z5.normSq2_ofInt] at hm
      have h25 : ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt 25) (Z5.normSq2 (fourierF5 n (fun x => (A x : Int)) r))) =
          ZSqrt5.mul (ZSqrt5.ofInt (2 * 5 * 5)) (Z5.normSq2 (fourierF5 n (fun x => (A x : Int)) r)) := by
        rw [ZSqrt5.mul_ofInt_assoc]; rfl
      rw [← h25] at hm
      exact alg_zsqrt5_mul2_cancel hm
    rw [hns5] at htri
    have hsp := hspec r hr
    unfold inLargeSpecF5 at hsp
    have hden2 : (0 : Int) ≤ (den : Int) ^ 2 := int_sq_nonneg (den : Int)
    have hchain1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by decide : (0 : Int) ≤ 25)) hsp
    have hchain2 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt hden2) htri
    rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_ofInt_ofInt] at hchain1
    rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_ofInt_ofInt, Int.mul_comm ((den : Int) ^ 2) 25] at hchain2
    have hboth := ZSqrt5.le_trans hchain1 hchain2
    have hint := ZSqrt5.ofInt_le_ofInt_iff.mp hboth
    have hsq_le : (5 * (num : Int) * (cardA : Int)) ^ 2 ≤
        ((den : Int) * sumFinInt 5 (fun t => ((bVec r t).natAbs : Int))) ^ 2 :=
      alg_sq_scale (num : Int) (cardA : Int) (den : Int) (sumFinInt 5 (fun t => ((bVec r t).natAbs : Int))) hint
    have hnnL : 0 ≤ 5 * (num : Int) * (cardA : Int) := by
      have : ((5 * num * cardA : Nat) : Int) = 5 * (num : Int) * (cardA : Int) := by
        simp only [Int.natCast_mul]; rfl
      rw [← this]; exact Int.natCast_nonneg _
    have hnnR : 0 ≤ (den : Int) * sumFinInt 5 (fun t => ((bVec r t).natAbs : Int)) := by
      refine Int.mul_nonneg (Int.natCast_nonneg _) ?_
      unfold sumFinInt; exact sumInt_nonneg _ (fun t _ => Int.natCast_nonneg _)
    by_cases hle : 5 * (num : Int) * (cardA : Int) ≤
        (den : Int) * sumFinInt 5 (fun t => ((bVec r t).natAbs : Int))
    · exact hle
    · exfalso
      have hdiff_pos : 0 < (5 * (num : Int) * (cardA : Int)) ^ 2 -
          ((den : Int) * sumFinInt 5 (fun t => ((bVec r t).natAbs : Int))) ^ 2 := by
        rw [alg_diff_sq]; exact Int.mul_pos (by omega) (by omega)
      omega
  -- Now sum over all r ∈ L! Define F(x) = ∑_{r ∈ L} gVec r (r·x mod 5)
  let F : Fin (5 ^ n) → Int := fun x =>
    sumInt L (fun r => gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩)
  have hAF : 5 * (num : Int) * (L.length : Int) * (cardA : Int) ≤
      (den : Int) * sumFinInt (5 ^ n) (fun x => (A x : Int) * F x) := by
    have hswap : sumFinInt (5 ^ n) (fun x => (A x : Int) * F x) =
        sumInt L (fun r => sumFinInt (5 ^ n) (fun x => (A x : Int) * gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩)) := by
      unfold sumFinInt; dsimp only [F]
      have h1 : ∀ x : Fin (5 ^ n),
          (A x : Int) * sumInt L (fun r => gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) =
          sumInt L (fun r => (A x : Int) * gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) :=
        fun x => (sumInt_mul_left L _ _).symm
      rw [sumInt_congr _ (fun x _ => h1 x), sumInt_swap]
    rw [hswap, ← sumInt_mul_left]
    have hconst : 5 * (num : Int) * (L.length : Int) * (cardA : Int) =
        sumInt L (fun _ => 5 * (num : Int) * (cardA : Int)) := by
      rw [sumInt_const]; exact alg_const_mul (num : Int) (L.length : Int) (cardA : Int)
    rw [hconst]
    exact sumInt_le L (fun r hr => hinner_ge r hr)
  -- Apply Nat weighted Hölder (exponent 2 * R) to A(x) * |F(x)|!
  have hAF_nat : 5 * num * L.length * cardA ≤
      den * sumFin (5 ^ n) (fun x => A x * (F x).natAbs) := by
    have hle1 : sumFinInt (5 ^ n) (fun x => (A x : Int) * F x) ≤
        ((sumFin (5 ^ n) (fun x => A x * (F x).natAbs) : Nat) : Int) := by
      unfold sumFin sumFinInt
      rw [sumInt_ofNat]
      refine sumInt_le _ (fun x _ => ?_)
      rw [Int.natCast_mul]
      refine Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
      omega
    have hle2 := Int.mul_le_mul_of_nonneg_left hle1 (Int.natCast_nonneg den)
    have hle3 := Int.le_trans hAF hle2
    have hLcast : ((5 * num * L.length * cardA : Nat) : Int) =
        5 * (num : Int) * (L.length : Int) * (cardA : Int) := by
      simp only [Int.natCast_mul]; rfl
    have hRcast : ((den * sumFin (5 ^ n) (fun x => A x * (F x).natAbs) : Nat) : Int) =
        (den : Int) * ((sumFin (5 ^ n) (fun x => A x * (F x).natAbs) : Nat) : Int) :=
      Int.natCast_mul _ _
    rw [← hLcast, ← hRcast] at hle3
    exact Int.ofNat_le.mp hle3
  have hholder := nat_weighted_holder (List.finRange (5 ^ n)) A (fun x => (F x).natAbs) (2 * R) (by omega)
  have hA_le_1 : sumNat (List.finRange (5 ^ n)) (fun x => A x * (F x).natAbs ^ (2 * R)) ≤
      sumNat (List.finRange (5 ^ n)) (fun x => (F x).natAbs ^ (2 * R)) := by
    refine sumNat_le _ (fun x _ => ?_)
    rcases hA01 x with h0 | h1
    · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
    · rw [h1, Nat.one_mul]; exact Nat.le_refl _
  -- Exact moment bound via linIndep_fiber_card_eq + mz_symmetrized_moment_int!
  have hmoment_int :
      5 ^ L.length * sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) ≤
      ((5 ^ n : Nat) : Int) * ((5 ^ L.length : Nat) : Int) * (doubleFact R : Int) *
        (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R := by
    -- Express ∑_{x} F(x)^{2R} as sum over tuples v ∈ allTuples5 L.length of |fiber(v)| * (sumListTuple gs v)^{2R}!
    let gs : List (Fin 5 → Int) := L.map gVec
    have hgs_len : gs.length = L.length := by simp [gs]
    have hsum_tuples :
        5 ^ L.length * sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) =
        ((5 ^ n : Nat) : Int) * sumInt (allTuples5 L.length) (fun v => (sumListTuple gs v) ^ (2 * R)) := by
      -- For each x, let evalL x := L.map (fun r => ⟨f5Dot n r x % 5, ...⟩) ∈ allTuples5 L.length!
      let evalL : Fin (5 ^ n) → List (Fin 5) := fun x =>
        L.map (fun r => ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩)
      have heval_mem : ∀ x : Fin (5 ^ n), evalL x ∈ allTuples5 L.length := fun x =>
        (allTuples5_mem_iff L.length _).mpr (by simp [evalL])
      have hF_eq : ∀ x : Fin (5 ^ n), F x = sumListTuple gs (evalL x) := by
        intro x
        have haux : ∀ M : List (Fin (5 ^ n)),
            sumInt M (fun r => gVec r ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) =
            sumListTuple (M.map gVec) (M.map (fun r => ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩)) := by
          intro M; induction M with
          | nil => rfl
          | cons r rs ih => simp only [List.map_cons, sumInt, sumListTuple, ih]
        exact haux L
      have hfib_iff : ∀ (v : List (Fin 5)), v.length = L.length → ∀ x : Fin (5 ^ n),
          inFiber n L v x = decide (evalL x = v) := by
        intro v hv x
        have haux : ∀ (M : List (Fin (5 ^ n))) (w : List (Fin 5)), w.length = M.length →
            inFiber n M w x = decide (M.map (fun r => ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩) = w) := by
          intro M; induction M with
          | nil => intro w hw; cases w with | nil => rfl | cons _ _ => simp at hw
          | cons r rs ih =>
            intro w hw; cases w with
            | nil => simp at hw
            | cons b bs =>
              simp only [List.length_cons] at hw
              simp only [inFiber, List.map_cons, ih bs (by omega)]
              by_cases h1 : f5Dot n r x % 5 = b.val
              · have hfin : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = b := Fin.ext h1
                by_cases h2 : rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = bs
                · have heq : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                      rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b :: bs := by
                    rw [hfin, h2]
                  rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true heq]; rfl
                · have hne : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                      rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ b :: bs := by
                    intro h; injection h with _ h'; exact h2 h'
                  rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hne]; rfl
              · have hne : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                    rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ b :: bs := by
                  intro h; injection h with h' _; exact h1 (congrArg Fin.val h')
                simp only [decide_eq_false h1, Bool.false_and, decide_eq_false hne]
        exact haux L v hv
      -- Group ∑_x F(x)^{2R} by v = evalL x!
      have hgroup : sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) =
          sumInt (allTuples5 L.length) (fun v =>
            (sumFin (5 ^ n) (fiberInd n L v) : Int) * (sumListTuple gs v) ^ (2 * R)) := by
        have h1 : ∀ v ∈ allTuples5 L.length,
            (sumFin (5 ^ n) (fiberInd n L v) : Int) * (sumListTuple gs v) ^ (2 * R) =
            sumFinInt (5 ^ n) (fun x => if evalL x = v then (sumListTuple gs v) ^ (2 * R) else 0) := by
          intro v hv
          have hvlen := (allTuples5_mem_iff L.length v).mp hv
          unfold sumFin sumFinInt
          rw [sumInt_ofNat, ← sumInt_mul_right]
          refine sumInt_congr _ (fun x _ => ?_)
          unfold fiberInd
          rw [hfib_iff v hvlen x]
          by_cases h : evalL x = v
          · simp only [h, decide_true, ↓reduceIte, Int.ofNat_one, Int.one_mul]
          · rw [decide_eq_false h]; simp only [h, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.zero_mul]
        rw [sumInt_congr _ h1]; unfold sumFinInt; rw [sumInt_swap]
        refine sumInt_congr _ (fun x _ => ?_)
        rw [hF_eq x]
        have hdelta : ∀ (l : List (List (Fin 5))), l.Nodup → evalL x ∈ l →
            sumInt l (fun v => if evalL x = v then (sumListTuple gs v) ^ (2 * R) else 0) =
            (sumListTuple gs (evalL x)) ^ (2 * R) := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons a t ih =>
            intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
            by_cases ha : evalL x = a
            · subst ha; simp only [↓reduceIte]
              have h0 : sumInt t (fun v => if evalL x = v then (sumListTuple gs v) ^ (2 * R) else 0) = 0 := by
                have h0' : sumInt t (fun v => if evalL x = v then (sumListTuple gs v) ^ (2 * R) else 0) =
                    sumInt t (fun _ => (0 : Int)) :=
                  sumInt_congr t (fun v hv => by
                    have hne : evalL x ≠ v := fun h => hnd.1 (h ▸ hv)
                    simp only [hne, ↓reduceIte])
                rw [h0', sumInt_const, Int.mul_zero]
              omega
            · simp only [ha, ↓reduceIte, Int.zero_add]
              cases hm with
              | head => exact absurd rfl ha
              | tail _ h => exact ih hnd.2 h
        exact (hdelta (allTuples5 L.length) (allTuples5_nodup L.length) (heval_mem x)).symm
      rw [hgroup, ← sumInt_mul_left, ← sumInt_mul_left]
      refine sumInt_congr _ (fun v hv => ?_)
      have hvlen := (allTuples5_mem_iff L.length v).mp hv
      have hcard := linIndep_fiber_card_eq n L hli v hvlen
      have hcard_int : ((5 ^ L.length : Nat) : Int) * (sumFin (5 ^ n) (fiberInd n L v) : Int) =
          ((5 ^ n : Nat) : Int) := by
        rw [← Int.natCast_mul, hcard]
      have hpow_cast : (5 : Int) ^ L.length = ((5 ^ L.length : Nat) : Int) := (Int.natCast_pow 5 L.length).symm
      rw [hpow_cast, ← Int.mul_assoc, hcard_int]
    -- Show tupleList 5 d = allTuples5 d identically!
    have htups_eq : ∀ d : Nat, tupleList 5 d = allTuples5 d := by
      intro d; induction d with
      | zero => rfl
      | succ d ih => simp only [tupleList, allTuples5, ih]
    rw [hsum_tuples, ← hgs_len, ← htups_eq gs.length]
    have hmz := mz_symmetrized_moment_int (M := 5) (by decide) 8 (by decide) gs
      (fun g hg => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
        exact ⟨hg_zero r, hg_bd r⟩)
      R
    rw [hgs_len] at hmz ⊢
    have h5n_nn : (0 : Int) ≤ ((5 ^ n : Nat) : Int) := Int.natCast_nonneg _
    have hmul := Int.mul_le_mul_of_nonneg_left hmz h5n_nn
    have hcast : ((5 ^ L.length : Nat) : Int) = (5 : Int) ^ L.length := Int.natCast_pow 5 L.length
    rw [hcast]
    calc ((5 ^ n : Nat) : Int) * sumInt (tupleList 5 L.length) (fun v => (sumListTuple gs v) ^ (2 * R))
        ≤ ((5 ^ n : Nat) : Int) * ((5 : Int) ^ L.length * (doubleFact R : Int) *
            (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R) := hmul
      _ = ((5 ^ n : Nat) : Int) * (5 : Int) ^ L.length * (doubleFact R : Int) *
            (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R := alg_mom_assoc _ _ _ _
  -- Cancel 5^L.length and convert moment bound to Nat!
  have hmoment_nat :
      sumNat (List.finRange (5 ^ n)) (fun x => (F x).natAbs ^ (2 * R)) ≤
      5 ^ n * doubleFact R * (256 * L.length) ^ R := by
    have hcastF : ((sumNat (List.finRange (5 ^ n)) (fun x => (F x).natAbs ^ (2 * R)) : Nat) : Int) =
        sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) := by
      unfold sumFinInt; rw [sumInt_ofNat]
      refine sumInt_congr _ (fun x _ => ?_)
      rw [Int.natCast_pow, Int.pow_mul, Int.pow_mul]
      congr 1; exact int_natAbs_sq_local (F x)
    have hpos5 : (0 : Int) < ((5 ^ L.length : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hcancel : sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) ≤
        ((5 ^ n : Nat) : Int) * (doubleFact R : Int) * (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R := by
      have h1 : ((5 ^ L.length : Nat) : Int) * sumFinInt (5 ^ n) (fun x => (F x) ^ (2 * R)) ≤
          ((5 ^ L.length : Nat) : Int) * (((5 ^ n : Nat) : Int) * (doubleFact R : Int) *
            (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R) := by
        have hp : (5 : Int) ^ L.length = ((5 ^ L.length : Nat) : Int) := (Int.natCast_pow 5 L.length).symm
        rw [hp] at hmoment_int
        exact alg_mom_cancel _ _ _ _ _ hmoment_int
      exact alg_cancel_pos hpos5 h1
    rw [← hcastF] at hcancel
    have hrhs_cast : ((5 ^ n * doubleFact R * (256 * L.length) ^ R : Nat) : Int) =
        ((5 ^ n : Nat) : Int) * (doubleFact R : Int) * (4 * (L.length : Int) * (8 : Int) ^ 2) ^ R := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      congr 2; exact alg_256 (L.length : Int)
    rw [← hrhs_cast] at hcancel
    exact Int.ofNat_le.mp hcancel
  -- Chain Hölder + moment bound + density bound + doubleFact ≤ (2R)^R!
  have hchain :
      (5 * num * L.length * cardA) ^ (2 * R) ≤
      den ^ (2 * R) * cardA ^ (2 * R - 1) * (5 ^ n * doubleFact R * (256 * L.length) ^ R) := by
    calc (5 * num * L.length * cardA) ^ (2 * R)
        ≤ (den * sumFin (5 ^ n) (fun x => A x * (F x).natAbs)) ^ (2 * R) :=
          Nat.pow_le_pow_left hAF_nat (2 * R)
      _ = den ^ (2 * R) * (sumNat (List.finRange (5 ^ n)) (fun x => A x * (F x).natAbs)) ^ (2 * R) :=
          Nat.mul_pow _ _ _
      _ ≤ den ^ (2 * R) * (cardA ^ (2 * R - 1) *
            sumNat (List.finRange (5 ^ n)) (fun x => A x * (F x).natAbs ^ (2 * R))) :=
          Nat.mul_le_mul_left _ hholder
      _ ≤ den ^ (2 * R) * (cardA ^ (2 * R - 1) *
            sumNat (List.finRange (5 ^ n)) (fun x => (F x).natAbs ^ (2 * R))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA_le_1)
      _ ≤ den ^ (2 * R) * (cardA ^ (2 * R - 1) * (5 ^ n * doubleFact R * (256 * L.length) ^ R)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmoment_nat)
      _ = den ^ (2 * R) * cardA ^ (2 * R - 1) * (5 ^ n * doubleFact R * (256 * L.length) ^ R) :=
          (Nat.mul_assoc _ _ _).symm
  -- Use 5^n ≤ 2^R * cardA and doubleFact R ≤ (2 * R)^R!
  have hchain2 :
      (25 * num ^ 2 * L.length) ^ R * (cardA ^ (2 * R - 1) * cardA * L.length ^ R) ≤
      (1024 * R * den ^ 2) ^ R * (cardA ^ (2 * R - 1) * cardA * L.length ^ R) := by
    have hL_eq : (5 * num * L.length * cardA) ^ (2 * R) =
        (25 * num ^ 2 * L.length) ^ R * (cardA ^ (2 * R - 1) * cardA * L.length ^ R) := by
      have h2R : 2 * R = (2 * R - 1) + 1 := by omega
      have hcard : cardA ^ (2 * R) = cardA ^ (2 * R - 1) * cardA := by
        conv => lhs; rw [h2R, Nat.pow_succ]
      have h5n : (5 * num * L.length) ^ (2 * R) = (25 * num ^ 2 * L.length) ^ R * L.length ^ R := by
        rw [Nat.pow_mul, ← Nat.mul_pow]
        congr 1; exact alg_chang_L num L.length
      rw [Nat.mul_pow, h5n, hcard]; exact alg_chang_L2 _ _ _ _
    have hR_le : den ^ (2 * R) * cardA ^ (2 * R - 1) * (5 ^ n * doubleFact R * (256 * L.length) ^ R) ≤
        (1024 * R * den ^ 2) ^ R * (cardA ^ (2 * R - 1) * cardA * L.length ^ R) := by
      have h1 : 5 ^ n * doubleFact R ≤ (2 ^ R * cardA) * (2 * R) ^ R :=
        Nat.mul_le_mul hDens (doubleFact_le_pow R)
      have h2 : den ^ (2 * R) * cardA ^ (2 * R - 1) * (5 ^ n * doubleFact R * (256 * L.length) ^ R) ≤
          den ^ (2 * R) * cardA ^ (2 * R - 1) * (((2 ^ R * cardA) * (2 * R) ^ R) * (256 * L.length) ^ R) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      have h3 : den ^ (2 * R) * cardA ^ (2 * R - 1) * (((2 ^ R * cardA) * (2 * R) ^ R) * (256 * L.length) ^ R) =
          (1024 * R * den ^ 2) ^ R * (cardA ^ (2 * R - 1) * cardA * L.length ^ R) := by
        have hden_pow : den ^ (2 * R) = (den ^ 2) ^ R := Nat.pow_mul den 2 R
        have h256 : (256 * L.length) ^ R = 256 ^ R * L.length ^ R := Nat.mul_pow 256 L.length R
        have hcomb : (den ^ 2) ^ R * (2 ^ R * (2 * R) ^ R * 256 ^ R) = (1024 * R * den ^ 2) ^ R := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
          congr 1; exact alg_chang_R1 den R
        rw [hden_pow, h256, ← hcomb]
        exact alg_chang_R2 _ _ _ _ _ _ _
      rw [← h3]; exact h2
    rw [← hL_eq]; exact Nat.le_trans hchain hR_le
  have hfac_pos : 0 < cardA ^ (2 * R - 1) * cardA * L.length ^ R :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hApos) hApos) (Nat.pow_pos hLpos)
  have hpow_le : (25 * num ^ 2 * L.length) ^ R ≤ (1024 * R * den ^ 2) ^ R :=
    Nat.le_of_mul_le_mul_right hchain2 hfac_pos
  exact nat_le_of_pow_le hR hpow_le

/-! ## Section 6: Sanders (2012) Quasipolynomial Bogolyubov–Ruzsa & Kelley–Meka Spectral Increment on `𝔽₅ⁿ` -/

/-- `p`-fold iterated self-correlation `(f ∘ f)^{*p}` in `𝔽₅ⁿ`. -/
def corrPowF5 (n : Nat) (f : Fin (5 ^ n) → Int) : Nat → (Fin (5 ^ n) → Int)
  | 0 => fun x => if x = f5Zero n then 1 else 0
  | p + 1 => convInt (f5Group n) (corrInt (f5Group n) f f) (corrPowF5 n f p)

theorem fourierF5_corrPow (n : Nat) (f : Fin (5 ^ n) → Int) :
    ∀ (p : Nat) (r : Fin (5 ^ n)),
      fourierF5 n (corrPowF5 n f p) r =
      let w := fourierF5 n f r * Z5.conj (fourierF5 n f r)
      Nat.rec Z5.one (fun _ acc => w * acc) p
  | 0, r => by
    unfold corrPowF5 fourierF5
    have hdelta : ∀ (l : List (Fin (5 ^ n))), l.Nodup → f5Zero n ∈ l →
        Z5.sumList l (fun x => Z5.ofInt (if x = f5Zero n then 1 else 0) * Z5.conj (f5Char n r x)) = Z5.one := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons a t ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        show Z5.ofInt _ * _ + _ = _
        by_cases ha : a = f5Zero n
        · subst ha; simp only [↓reduceIte]
          have h0 : Z5.sumList t (fun x => Z5.ofInt (if x = f5Zero n then 1 else 0) * Z5.conj (f5Char n r x)) = Z5.zero := by
            rw [Z5.sumList_congr t (fun x hx => by
              have hne : x ≠ f5Zero n := fun h => hnd.1 (h ▸ hx)
              simp only [hne, ↓reduceIte]; exact Z5.z5zero_mul _), Z5.sumList_zero]
          rw [h0, Z5.add_z5zero, f5Char_zero_right]; rfl
        · simp only [ha, ↓reduceIte]
          have h0 : Z5.ofInt 0 * Z5.conj (f5Char n r a) = Z5.zero := Z5.z5zero_mul _
          rw [h0, Z5.z5zero_add]
          cases hm with
          | head => exact absurd rfl ha
          | tail _ h => exact ih hnd.2 h
    exact hdelta (List.finRange (5 ^ n)) (List.nodup_finRange _) (List.mem_finRange _)
  | p + 1, r => by
    simp only [corrPowF5]
    rw [fourierF5_conv, fourierF5_corr, fourierF5_corrPow n f p r, Z5.mul_comm (Z5.conj _)]

/-- Power of a `Z5` element `w^p` (`Nat.rec`). -/
def Z5.npow (w : Z5) : Nat → Z5
  | 0 => Z5.one
  | p + 1 => w * Z5.npow w p

theorem Z5.isReal_npow {w : Z5} (hw : Z5.IsReal w) : ∀ p : Nat, Z5.IsReal (Z5.npow w p)
  | 0 => Z5.isReal_one
  | p + 1 => Z5.isReal_mul hw (Z5.isReal_npow hw p)

theorem Z5.realPart2_npow_nonneg {w : Z5} (hw : Z5.IsReal w) (hnn : ZSqrt5.nonneg (Z5.realPart2 w)) :
    ∀ p : Nat, ZSqrt5.nonneg (Z5.realPart2 (Z5.npow w p))
  | 0 => ZSqrt5.nonneg_ofInt (by decide : (0 : Int) ≤ 2)
  | p + 1 => by
    have ih := Z5.realPart2_npow_nonneg hw hnn p
    have hm := Z5.realPart2_mul_of_isReal hw (Z5.isReal_npow hw p)
    have hnn2 : ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.realPart2 (w * Z5.npow w p))) := by
      rw [hm]; exact ZSqrt5.nonneg_mul hnn ih
    exact (ZSqrt5.mul_ofInt_nonneg_iff (by decide : (0 : Int) < 2) _).mp hnn2

/-- Exact upper bound on real `Z5.npow` from `c * w ≤ B`: `c^p * realPart2(w^p) ≤ 2 * B^p`! -/
theorem Z5.realPart2_npow_le_ofInt {w : Z5} (hw : Z5.IsReal w) (hnn : ZSqrt5.nonneg (Z5.realPart2 w))
    {c B : Int} (hc : 0 < c) (hB : 0 ≤ B)
    (hbd : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt c) (Z5.realPart2 w)) (ZSqrt5.ofInt (2 * B))) :
    ∀ p : Nat,
      ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt (c ^ p)) (Z5.realPart2 (Z5.npow w p)))
        (ZSqrt5.ofInt (2 * B ^ p))
  | 0 => by
    have h1 : Z5.realPart2 Z5.one = ZSqrt5.ofInt 2 := rfl
    simp only [Z5.npow, Int.pow_zero, h1, ZSqrt5.mul_ofInt_ofInt, Int.one_mul, Int.mul_one]
    exact ZSqrt5.le_refl _
  | p + 1 => by
    have ih := Z5.realPart2_npow_le_ofInt hw hnn hc hB hbd p
    have hnn_p := Z5.realPart2_npow_nonneg hw hnn p
    have hcp : (0 : Int) ≤ c ^ p := Int.pow_nonneg (by omega)
    have hBp : (0 : Int) ≤ B ^ p := Int.pow_nonneg hB
    -- Multiply (c * realPart2 w ≤ 2 B) by (c^p * realPart2 (w^p) ≤ 2 B^p):
    have h1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt hcp) hnn_p) hbd
    have h2 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by omega : 0 ≤ 2 * B)) ih
    have h2' : ZSqrt5.le
        (ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt (c ^ p)) (Z5.realPart2 (Z5.npow w p))) (ZSqrt5.ofInt (2 * B)))
        (ZSqrt5.mul (ZSqrt5.ofInt (2 * B ^ p)) (ZSqrt5.ofInt (2 * B))) := by
      rw [ZSqrt5.mul_comm _ (ZSqrt5.ofInt (2 * B)), ZSqrt5.mul_comm (ZSqrt5.ofInt (2 * B ^ p))]
      exact h2
    have h12 := ZSqrt5.le_trans h1 h2'
    -- Simplify LHS to 2 * c^(p+1) * realPart2 (w^(p+1)) and RHS to 2 * (2 * B^(p+1))!
    have hlhs : ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt (c ^ p)) (Z5.realPart2 (Z5.npow w p)))
          (ZSqrt5.mul (ZSqrt5.ofInt c) (Z5.realPart2 w)) =
        ZSqrt5.mul (ZSqrt5.ofInt 2)
          (ZSqrt5.mul (ZSqrt5.ofInt (c ^ (p + 1))) (Z5.realPart2 (Z5.npow w (p + 1)))) := by
      simp only [Z5.npow]
      have hm := Z5.realPart2_mul_of_isReal hw (Z5.isReal_npow hw p)
      rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm 2, ← ZSqrt5.mul_ofInt_assoc, hm]
      have hcp1 : c ^ (p + 1) = c ^ p * c := Int.pow_succ c p
      rw [hcp1, ← ZSqrt5.mul_ofInt_ofInt]
      -- Commutative-associative ring identity in ZSqrt5
      rcases Z5.realPart2 w with ⟨a1, b1⟩
      rcases Z5.realPart2 (Z5.npow w p) with ⟨a2, b2⟩
      unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
    have hrhs : ZSqrt5.mul (ZSqrt5.ofInt (2 * B ^ p)) (ZSqrt5.ofInt (2 * B)) =
        ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.ofInt (2 * B ^ (p + 1))) := by
      rw [ZSqrt5.mul_ofInt_ofInt, ZSqrt5.mul_ofInt_ofInt, Int.pow_succ]; congr 1; grind
    rw [hlhs, hrhs] at h12
    exact ZSqrt5.le_of_mul_ofInt_le (by decide) h12

/-- Trivial `L^∞` Fourier bound for `0/1` indicator `B`: `|B̂(r)|² ≤ |B|²` (`normSq2(B̂(r)) ≤ 2 |B|²`). -/
theorem fourierF5_normSq2_le_card_sq (n : Nat) (B : Fin (5 ^ n) → Nat) (r : Fin (5 ^ n)) :
    ZSqrt5.le (Z5.normSq2 (fourierF5 n (fun x => (B x : Int)) r))
      (ZSqrt5.ofInt (2 * (sumFin (5 ^ n) B : Int) ^ 2)) := by
  let cCount : Fin 5 → Int := fun t =>
    sumFinInt (5 ^ n) (fun x => if f5Dot n r x % 5 = t.val then (B x : Int) else 0)
  have hgroup : fourierF5 n (fun x => (B x : Int)) r =
      Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cCount t) * Z5.conj (Z5.zeta t.val)) := by
    have h1 : ∀ t : Fin 5,
        Z5.ofInt (cCount t) * Z5.conj (Z5.zeta t.val) =
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.ofInt (if f5Dot n r x % 5 = t.val then (B x : Int) else 0) * Z5.conj (Z5.zeta t.val)) := by
      intro t; dsimp only [cCount, sumFinInt]; rw [← Z5.sumList_ofInt, Z5.sumList_mul_right]
    rw [Z5.sumList_congr _ (fun t _ => h1 t), Z5.sumList_swap]
    unfold fourierF5
    refine Z5.sumList_congr _ (fun x _ => ?_)
    let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
    have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
        Z5.sumList l (fun t =>
          Z5.ofInt (if f5Dot n r x % 5 = t.val then (B x : Int) else 0) * Z5.conj (Z5.zeta t.val)) =
        Z5.ofInt (B x : Int) * Z5.conj (f5Char n r x) := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons a tl ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        show Z5.ofInt _ * _ + _ = _
        by_cases ha : a = tx
        · subst ha
          have heq : f5Dot n r x % 5 = tx.val := rfl
          simp only [heq, ↓reduceIte]
          have h0 : Z5.sumList tl (fun t =>
                Z5.ofInt (if f5Dot n r x % 5 = t.val then (B x : Int) else 0) * Z5.conj (Z5.zeta t.val)) = Z5.zero := by
            rw [Z5.sumList_congr tl (fun t ht => by
              have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                have : t = tx := Fin.ext h.symm; exact this ▸ ht)
              simp only [hne, ↓reduceIte]; exact Z5.z5zero_mul _), Z5.sumList_zero]
          rw [h0, Z5.add_z5zero]; unfold f5Char; rw [← Z5.zeta_mod (f5Dot n r x)]
        · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp only [hne, ↓reduceIte]
          have h0 : Z5.ofInt 0 * Z5.conj (Z5.zeta a.val) = Z5.zero := Z5.z5zero_mul _
          rw [h0, Z5.z5zero_add]
          cases hm with
          | head => exact absurd rfl ha
          | tail _ h => exact ih hnd.2 h
    exact (haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)).symm
  have htri := Z5.normSq2_five_sum_le cCount
  rw [← hgroup] at htri
  have hsum : sumFinInt 5 (fun t => ((cCount t).natAbs : Int)) = (sumFin (5 ^ n) B : Int) := by
    have hnn : ∀ t : Fin 5, ((cCount t).natAbs : Int) = cCount t := by
      intro t
      have hc : 0 ≤ cCount t := sumInt_nonneg _ (fun x _ => by
        by_cases h : f5Dot n r x % 5 = t.val
        · simp only [h, ↓reduceIte]; exact Int.natCast_nonneg _
        · simp only [h, ↓reduceIte]; omega)
      exact Int.natAbs_of_nonneg hc
    unfold sumFinInt; rw [sumInt_congr _ (fun t _ => hnn t)]
    dsimp only [cCount, sumFinInt]; rw [sumInt_swap]
    have hpt : ∀ x : Fin (5 ^ n),
        sumInt (List.finRange 5) (fun t => if f5Dot n r x % 5 = t.val then (B x : Int) else 0) = (B x : Int) := by
      intro x
      let tx : Fin 5 := ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩
      have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
          sumInt l (fun t => if f5Dot n r x % 5 = t.val then (B x : Int) else 0) = (B x : Int) := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a tl ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
          by_cases ha : a = tx
          · subst ha
            have heq : f5Dot n r x % 5 = tx.val := rfl
            simp only [heq, ↓reduceIte]
            have h0 : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (B x : Int) else 0) = 0 := by
              have h0' : sumInt tl (fun t => if f5Dot n r x % 5 = t.val then (B x : Int) else 0) =
                  sumInt tl (fun _ => (0 : Int)) :=
                sumInt_congr tl (fun t ht => by
                  have hne : f5Dot n r x % 5 ≠ t.val := fun h => hnd.1 (by
                    have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                  simp only [hne, ↓reduceIte])
              rw [h0', sumInt_const, Int.mul_zero]
            rw [h0, Int.add_zero]
          · have hne : f5Dot n r x % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
            simp only [hne, ↓reduceIte, Int.zero_add]
            cases hm with
            | head => exact absurd rfl ha
            | tail _ h => exact ih hnd.2 h
      exact haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)
    rw [sumInt_congr _ (fun x _ => hpt x)]; exact (sumInt_ofNat _ _).symm
  rw [hsum] at htri; exact htri

/-- `corrPowF5 n B p d` is nonnegative for nonnegative `B`, and `> 0` implies `d ∈ p(B - B)`! -/
theorem corrPowF5_nonneg (n : Nat) (B : Fin (5 ^ n) → Nat) :
    ∀ (p : Nat) (d : Fin (5 ^ n)), 0 ≤ corrPowF5 n (fun x => (B x : Int)) p d
  | 0, d => by
    unfold corrPowF5; by_cases h : d = f5Zero n <;> simp only [h, ↓reduceIte] <;> omega
  | p + 1, d => by
    unfold corrPowF5 convInt sumFinInt
    refine sumInt_nonneg _ (fun x _ => Int.mul_nonneg ?_ (corrPowF5_nonneg n B p _))
    rw [← corrInt_ofNat]; exact Int.natCast_nonneg _

/-- Exact `p`-fold difference set membership: `d` is a sum of `p` differences `b₁ - b₂` with `b₁, b₂ ∈ B`. -/
def InIterDiff (n : Nat) (B : Fin (5 ^ n) → Nat) : Nat → Fin (5 ^ n) → Prop
  | 0, d => d = f5Zero n
  | p + 1, d => ∃ b₁ b₂ d' : Fin (5 ^ n), B b₁ = 1 ∧ B b₂ = 1 ∧
      InIterDiff n B p d' ∧ d = f5Add n ((f5Group n).sub b₁ b₂) d'

theorem inIterDiff_of_corrPowF5_pos (n : Nat) (B : Fin (5 ^ n) → Nat) (hB01 : ∀ x, B x = 0 ∨ B x = 1) :
    ∀ (p : Nat) (d : Fin (5 ^ n)),
      0 < corrPowF5 n (fun x => (B x : Int)) p d → InIterDiff n B p d
  | 0, d, hpos => by
    unfold corrPowF5 at hpos
    by_cases h : d = f5Zero n
    · exact h
    · simp only [h, ↓reduceIte] at hpos; omega
  | p + 1, d, hpos => by
    unfold corrPowF5 convInt sumFinInt at hpos
    -- Some summand x has corrInt B B x * corrPowF5 B p (d - x) > 0!
    have hex : ∃ x ∈ List.finRange (5 ^ n),
        0 < corrInt (f5Group n) (fun y => (B y : Int)) (fun y => (B y : Int)) x *
            corrPowF5 n (fun y => (B y : Int)) p ((f5Group n).sub d x) := by
      have haux : ∀ (l : List (Fin (5 ^ n))) (g : Fin (5 ^ n) → Int),
          0 < sumInt l g → ∃ x ∈ l, 0 < g x := by
        intro l g; induction l with
        | nil => intro h; simp [sumInt] at h
        | cons a t ih =>
          intro h; simp only [sumInt] at h
          by_cases ha : 0 < g a
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨x, hx, hgx⟩ := ih (by omega)
            exact ⟨x, List.mem_cons_of_mem a hx, hgx⟩
      exact haux _ _ hpos
    obtain ⟨x, _, hprod⟩ := hex
    have hc_nn : 0 ≤ corrInt (f5Group n) (fun y => (B y : Int)) (fun y => (B y : Int)) x := by
      rw [← corrInt_ofNat]; exact Int.natCast_nonneg _
    have hp_nn : 0 ≤ corrPowF5 n (fun y => (B y : Int)) p ((f5Group n).sub d x) :=
      corrPowF5_nonneg n B p _
    have hc_pos : 0 < corrInt (f5Group n) (fun y => (B y : Int)) (fun y => (B y : Int)) x := by
      by_cases h : 0 < corrInt (f5Group n) (fun y => (B y : Int)) (fun y => (B y : Int)) x
      · exact h
      · exfalso
        have h0 : corrInt (f5Group n) (fun y => (B y : Int)) (fun y => (B y : Int)) x = 0 := by omega
        rw [h0, Int.zero_mul] at hprod; omega
    have hp_pos : 0 < corrPowF5 n (fun y => (B y : Int)) p ((f5Group n).sub d x) := by
      by_cases h : 0 < corrPowF5 n (fun y => (B y : Int)) p ((f5Group n).sub d x)
      · exact h
      · exfalso
        have h0 : corrPowF5 n (fun y => (B y : Int)) p ((f5Group n).sub d x) = 0 := by omega
        rw [h0, Int.mul_zero] at hprod; omega
    -- Extract y with B y = 1 and B (y + x) = 1!
    unfold corrInt sumFinInt at hc_pos
    have hex2 : ∃ y ∈ List.finRange (5 ^ n), 0 < (B y : Int) * (B ((f5Group n).add y x) : Int) := by
      have haux : ∀ (l : List (Fin (5 ^ n))) (g : Fin (5 ^ n) → Int),
          0 < sumInt l g → ∃ y ∈ l, 0 < g y := by
        intro l g; induction l with
        | nil => intro h; simp [sumInt] at h
        | cons a t ih =>
          intro h; simp only [sumInt] at h
          by_cases ha : 0 < g a
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨y, hy, hgy⟩ := ih (by omega)
            exact ⟨y, List.mem_cons_of_mem a hy, hgy⟩
      exact haux _ _ hc_pos
    obtain ⟨y, _, hyprod⟩ := hex2
    have hBy : B y = 1 := by
      rcases hB01 y with h | h
      · rw [h] at hyprod; simp at hyprod
      · exact h
    have hByx : B ((f5Group n).add y x) = 1 := by
      rcases hB01 ((f5Group n).add y x) with h | h
      · rw [h] at hyprod; simp at hyprod
      · exact h
    have hsub : (f5Group n).sub ((f5Group n).add y x) y = x := by
      rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right x y
    refine ⟨(f5Group n).add y x, y, (f5Group n).sub d x, hByx, hBy,
      inIterDiff_of_corrPowF5_pos n B hB01 p _ hp_pos, ?_⟩
    rw [hsub]
    have hd : f5Add n x ((f5Group n).sub d x) = d := by
      show (f5Group n).add x ((f5Group n).sub d x) = d
      rw [(f5Group n).add_comm]; exact (f5Group n).neg_add_cancel_right d x
    exact hd.symm

/-- **Theorem 6A — Unconditional Kelley–Meka `L^{2p}` Spectral Density Increment on `𝔽₅ⁿ`**:
    Given `0/1` subsets `A, B ⊆ 𝔽₅ⁿ` (`|A| > 0`, `|B| > 0`), `R_B ≥ 1` with `5^n ≤ 2^{R_B} |B|`,
    `p ≥ 1`, and `ε = num / den > 0` (`4^p * num * |A| ≥ 2 * den * 5^n`) such that
      `den * 5^n * ∑_d (A ∘ A)(d) * (B ∘ B)^{*p}(d) ≥ (den + num) * |A|^2 * |B|^{2p}`:
    there exists a linearly independent basis `L` of a subspace `V = ker(L) ≤ 𝔽₅ⁿ` with
    Chang codimension `25 * L.length ≤ 4096 * R_B` (`5^{|L|} * |V| = 5^n`) and `x ∈ A` such that
      `2 * den * 5^n * |A ∩ (x + V)| ≥ (2 * den + num) * |A| * |V|`! -/
theorem km_spectral_density_increment_f5 (n : Nat) (A B : Fin (5 ^ n) → Nat)
    (hA01 : ∀ x, A x = 0 ∨ A x = 1) (hB01 : ∀ x, B x = 0 ∨ B x = 1)
    (hApos : 0 < sumFin (5 ^ n) A) (hBpos : 0 < sumFin (5 ^ n) B)
    (RB : Nat) (hRB : 1 ≤ RB) (hBDens : 5 ^ n ≤ 2 ^ RB * sumFin (5 ^ n) B)
    (p num den : Nat) (_hp : 1 ≤ p) (_hnum : 1 ≤ num) (_hden : 1 ≤ den)
    (hPScale : 2 * den * 5 ^ n ≤ 4 ^ p * num * sumFin (5 ^ n) A)
    (hCorr : ((den + num : Nat) : Int) * (sumFin (5 ^ n) A : Int) ^ 2 * (sumFin (5 ^ n) B : Int) ^ (2 * p) ≤
      (den : Int) * ((5 ^ n : Nat) : Int) *
        sumFinInt (5 ^ n) (fun d =>
          corrInt (f5Group n) (fun x => (A x : Int)) (fun x => (A x : Int)) d *
          corrPowF5 n (fun x => (B x : Int)) p d)) :
    ∃ (L : List (Fin (5 ^ n))) (x : Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * RB ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      A x = 1 ∧
      (2 * den + num) * sumFin (5 ^ n) A * sumFin (5 ^ n) (subspaceInd n L) ≤
      2 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y) := by
  let cardA := sumFin (5 ^ n) A
  let cardB := sumFin (5 ^ n) B
  -- Step 1: Construct greedy basis L of Spec_{1/2}(B)
  let L := greedyBasisF5 n (inLargeSpecF5Bool n B 1 2) (List.finRange (5 ^ n))
  obtain ⟨hli, hL_specB, hL_span⟩ := greedyBasisF5_props n (inLargeSpecF5Bool n B 1 2) (List.finRange (5 ^ n))
  have hL_codim : 25 * L.length ≤ 4096 * RB := by
    have hch := chang_spectral_theorem_f5 n B hB01 hBpos RB hRB hBDens 1 2 (by decide) (by decide) L hli
      (fun r hr => (inLargeSpecF5Bool_iff n B 1 2 r).mp (hL_specB r hr))
    omega
  have hVcard : 5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n :=
    subspace_card_eq_of_linIndep n L hli
  -- Step 2: Plancherel identity on (A ∘ A) and (B ∘ B)^{*p}
  let Af : Fin (5 ^ n) → Int := fun x => (A x : Int)
  let Bf : Fin (5 ^ n) → Int := fun x => (B x : Int)
  let wA : Fin (5 ^ n) → Z5 := fun r => fourierF5 n Af r * Z5.conj (fourierF5 n Af r)
  let wB : Fin (5 ^ n) → Z5 := fun r => fourierF5 n Bf r * Z5.conj (fourierF5 n Bf r)
  have hplanch :
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r => Z5.realPart2 (wA r * Z5.npow (wB r) p)) =
      ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) *
        sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * corrPowF5 n Bf p d)) := by
    have hpl := plancherel_f5 n (corrInt (f5Group n) Af Af) (corrPowF5 n Bf p)
    have hcongr : Z5.sumList (List.finRange (5 ^ n))
          (fun r => fourierF5 n (corrInt (f5Group n) Af Af) r * Z5.conj (fourierF5 n (corrPowF5 n Bf p) r)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun r => wA r * Z5.npow (wB r) p) := by
      refine Z5.sumList_congr _ (fun r _ => ?_)
      rw [fourierF5_corr, Z5.mul_comm (Z5.conj _), fourierF5_corrPow]
      congr 1
      have hnp : ∀ k : Nat, Z5.conj (Nat.rec Z5.one (fun _ acc => wB r * acc) k) = Z5.npow (wB r) k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          show Z5.conj (wB r * _) = wB r * Z5.npow (wB r) k
          rw [Z5.conj_mul, ih]
          have hc : Z5.conj (wB r) = wB r := by
            dsimp only [wB]; rw [Z5.conj_mul, Z5.conj_conj, Z5.mul_comm]
          rw [hc]
      exact hnp p
    rw [hcongr] at hpl
    have hrp := congrArg Z5.realPart2 hpl
    rw [Z5.realPart2_sumList, Z5.realPart2_ofInt, ← Int.mul_assoc] at hrp
    exact hrp
  -- Step 3: Split ∑_r into inSpanF5 n L r vs ¬ inSpanF5 n L r!
  have hterm_bd_in : ∀ r : Fin (5 ^ n),
      ZSqrt5.le (Z5.realPart2 (wA r * Z5.npow (wB r) p))
        (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
    intro r
    have hB1 : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt 1) (Z5.realPart2 (wB r)))
        (ZSqrt5.ofInt (2 * (cardB : Int) ^ 2)) := by
      rw [ZSqrt5.one_mul]; exact fourierF5_normSq2_le_card_sq n B r
    have hBp := Z5.realPart2_npow_le_ofInt (Z5.isReal_mul_conj _) (Z5.normSq2_nonneg _)
      (by decide : (0 : Int) < 1) (int_sq_nonneg _) hB1 p
    rw [Int.one_pow, ZSqrt5.one_mul, ← Int.pow_mul] at hBp
    have hmul := ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg (fourierF5 n Af r)) hBp
    change ZSqrt5.le (ZSqrt5.mul (Z5.realPart2 (wA r)) (Z5.realPart2 (Z5.npow (wB r) p))) _ at hmul
    rw [← Z5.realPart2_mul_of_isReal (Z5.isReal_mul_conj _) (Z5.isReal_npow (Z5.isReal_mul_conj _) p)] at hmul
    have hrhs : ZSqrt5.mul (Z5.normSq2 (fourierF5 n Af r)) (ZSqrt5.ofInt (2 * (cardB : Int) ^ (2 * p))) =
        ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
      rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_comm]
    rw [hrhs] at hmul
    exact ZSqrt5.le_of_mul_ofInt_le (by decide) hmul
  have hterm_bd_out : ∀ r : Fin (5 ^ n), inSpanF5 n L r = false →
      ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (wA r * Z5.npow (wB r) p)))
        (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
    intro r hout
    -- Since r ∉ span(L), r ∉ Spec_{1/2}(B), so 4 * normSq2(B̂(r)) ≤ 2 * |B|²!
    have hnot_spec : ¬ inLargeSpecF5 n B 1 2 r := by
      intro hsp
      have htb := (inLargeSpecF5Bool_iff n B 1 2 r).mpr hsp
      have hin := hL_span r (List.mem_finRange r) htb
      rw [hout] at hin; cases hin
    have hB4 : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt 4) (Z5.realPart2 (wB r)))
        (ZSqrt5.ofInt (2 * (cardB : Int) ^ 2)) := by
      rcases ZSqrt5.le_total
        (ZSqrt5.ofInt (2 * (1 : Int) ^ 2 * (cardB : Int) ^ 2))
        (ZSqrt5.mul (ZSqrt5.ofInt ((2 : Int) ^ 2)) (Z5.normSq2 (fourierF5 n Bf r))) with h | h
      · exact absurd h hnot_spec
      · have h1 : (2 : Int) ^ 2 = 4 := rfl
        have h2 : 2 * (1 : Int) ^ 2 * (cardB : Int) ^ 2 = 2 * (cardB : Int) ^ 2 := by omega
        rw [h1, h2] at h; exact h
    have hBp := Z5.realPart2_npow_le_ofInt (Z5.isReal_mul_conj _) (Z5.normSq2_nonneg _)
      (by decide : (0 : Int) < 4) (int_sq_nonneg _) hB4 p
    rw [← Int.pow_mul] at hBp
    have hmul := ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg (fourierF5 n Af r)) hBp
    have hlhs : ZSqrt5.mul (Z5.normSq2 (fourierF5 n Af r))
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (Z5.npow (wB r) p))) =
        ZSqrt5.mul (ZSqrt5.ofInt 2)
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (wA r * Z5.npow (wB r) p))) := by
      rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm 2, ← ZSqrt5.mul_ofInt_assoc,
          Z5.realPart2_mul_of_isReal (Z5.isReal_mul_conj _) (Z5.isReal_npow (Z5.isReal_mul_conj _) p)]
      rw [ZSqrt5.mul_comm (Z5.normSq2 _), ZSqrt5.mul_assoc, ZSqrt5.mul_comm (Z5.realPart2 (Z5.npow _ p))]
      rfl
    have hrhs : ZSqrt5.mul (Z5.normSq2 (fourierF5 n Af r)) (ZSqrt5.ofInt (2 * (cardB : Int) ^ (2 * p))) =
        ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
      rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_comm]
    rw [hlhs, hrhs] at hmul
    exact ZSqrt5.le_of_mul_ofInt_le (by decide) hmul
  -- Combine over all r ∈ 𝔽₅ⁿ:
  -- 4^p * ∑_r realPart2(wA * wB^p) ≤ |B|^{2p} * (4^p * ∑_{r ∈ span(L)} normSq2(Â(r)) + ∑_r normSq2(Â(r)))!
  have hcomb :
      ZSqrt5.le
        (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p))
          (ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r => Z5.realPart2 (wA r * Z5.npow (wB r) p))))
        (ZSqrt5.add
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p)))
            (ZSqrt5.sumList (List.finRange (5 ^ n))
              (fun r => if inSpanF5 n L r then Z5.normSq2 (fourierF5 n Af r) else ZSqrt5.zero)))
          (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p)))
            (ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r => Z5.normSq2 (fourierF5 n Af r))))) := by
    rw [← ZSqrt5.sumList_mul_left, ← ZSqrt5.sumList_mul_left, ← ZSqrt5.sumList_mul_left]
    have hsum_add : ∀ (l : List (Fin (5 ^ n))) (f g : Fin (5 ^ n) → ZSqrt5),
        ZSqrt5.add (ZSqrt5.sumList l f) (ZSqrt5.sumList l g) =
        ZSqrt5.sumList l (fun r => ZSqrt5.add (f r) (g r)) := by
      intro l f g; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [ZSqrt5.sumList, ← ih]
        rcases f a with ⟨_, _⟩; rcases g a with ⟨_, _⟩
        rcases ZSqrt5.sumList t f with ⟨_, _⟩; rcases ZSqrt5.sumList t g with ⟨_, _⟩
        unfold ZSqrt5.add; dsimp only; congr 1 <;> omega
    rw [hsum_add]
    refine ZSqrt5.sumList_le _ (fun r _ => ?_)
    have h4p_nn : (0 : Int) ≤ (4 : Int) ^ p := Int.pow_nonneg (by decide)
    have hBp_nn : (0 : Int) ≤ (cardB : Int) ^ (2 * p) := Int.pow_nonneg (Int.natCast_nonneg _)
    cases hsp : inSpanF5 n L r with
    | true =>
      simp only [↓reduceIte]
      have h1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h4p_nn) (hterm_bd_in r)
      rw [ZSqrt5.mul_ofInt_assoc] at h1
      have hnn2 : ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) :=
        ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt hBp_nn) (Z5.normSq2_nonneg _)
      have hadd0 : ZSqrt5.le
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))
          (ZSqrt5.add
            (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))
            (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))) := by
        unfold ZSqrt5.le
        have : ZSqrt5.sub (ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))
              (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))))
            (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) =
            ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) := by
          rcases ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) with ⟨_, _⟩
          rcases ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) with ⟨_, _⟩
          unfold ZSqrt5.sub ZSqrt5.add; dsimp only; congr 1 <;> omega
        rw [this]; exact hnn2
      exact ZSqrt5.le_trans h1 hadd0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p))) ZSqrt5.zero = ZSqrt5.zero := by
        unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [h0]
      have hzadd : ZSqrt5.add ZSqrt5.zero
          (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) =
          ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) := by
        rcases ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) with ⟨_, _⟩
        unfold ZSqrt5.add ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [hzadd]
      exact hterm_bd_out r hsp
  -- Step 4: Evaluate ∑_{r ∈ span(L)} normSq2(Â(r)) via Plancherel between (A ∘ A) and 1_{ker(L)}!
  have hsub_parseval :
      ZSqrt5.mul (ZSqrt5.ofInt (sumFin (5 ^ n) (subspaceInd n L) : Int))
        (ZSqrt5.sumList (List.finRange (5 ^ n))
          (fun r => if inSpanF5 n L r then Z5.normSq2 (fourierF5 n Af r) else ZSqrt5.zero)) =
      ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) *
        sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int))) := by
    have hpl := plancherel_f5 n (corrInt (f5Group n) Af Af) (fun x => (subspaceInd n L x : Int))
    have hrp := congrArg Z5.realPart2 hpl
    rw [Z5.realPart2_sumList, Z5.realPart2_ofInt, ← Int.mul_assoc] at hrp
    rw [← hrp, ← ZSqrt5.sumList_mul_left]
    refine congrArg (ZSqrt5.sumList (List.finRange (5 ^ n))) (funext fun r => ?_)
    rw [fourierF5_corr, Z5.mul_comm (Z5.conj _), fourierF5_subspace n L hli r]
    cases hsp : inSpanF5 n L r with
    | true =>
      simp only [↓reduceIte]
      rw [Z5.conj_ofInt, Z5.mul_comm, Z5.realPart2_ofInt_mul]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcz : Z5.conj Z5.zero = Z5.zero := rfl
      rw [hcz, Z5.mul_z5zero]
      unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero Z5.realPart2 Z5.zero; dsimp only; congr 1 <;> omega
  -- Evaluate total Parseval ∑_r normSq2(Â(r)) = 2 * 5^n * |A|!
  have htot_parseval :
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r => Z5.normSq2 (fourierF5 n Af r)) =
      ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) * (cardA : Int)) := by
    rw [parseval_f5]
    congr 1; congr 1
    unfold cardA sumFinInt sumFin; rw [sumInt_ofNat]
    refine sumInt_congr _ (fun x _ => ?_)
    dsimp only [Af]
    rcases hA01 x with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Now multiply hcomb by `den * |V|` so ALL terms become `ZSqrt5.ofInt`!
  let cardV := sumFin (5 ^ n) (subspaceInd n L)
  have hcardV_pos : 0 < cardV := by
    by_cases h0 : cardV = 0
    · exfalso; dsimp only [cardV] at h0; rw [h0, Nat.mul_zero] at hVcard
      have := Nat.pow_pos (a := 5) (n := n) (by decide); omega
    · omega
  have hmul_comb := ZSqrt5.mul_le_mul_of_nonneg_left
    (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (Int.natCast_nonneg den) (Int.natCast_nonneg cardV))) hcomb
  rw [hplanch, htot_parseval] at hmul_comb
  -- Distribute RHS into ZSqrt5.ofInt!
  have hrhs_eq :
      ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) * (cardV : Int)))
        (ZSqrt5.add
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p)))
            (ZSqrt5.sumList (List.finRange (5 ^ n))
              (fun r => if inSpanF5 n L r then Z5.normSq2 (fourierF5 n Af r) else ZSqrt5.zero)))
          (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p)))
            (ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) * (cardA : Int))))) =
      ZSqrt5.ofInt (
        (den : Int) * (4 : Int) ^ p * (cardB : Int) ^ (2 * p) *
          (2 * ((5 ^ n : Nat) : Int) *
            sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int))) +
        (den : Int) * (cardV : Int) * (cardB : Int) ^ (2 * p) *
          (2 * ((5 ^ n : Nat) : Int) * (cardA : Int))) := by
    rw [alg_km_dist]
    have hterm1 : ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) * (cardV : Int)))
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p * (cardB : Int) ^ (2 * p)))
            (ZSqrt5.sumList (List.finRange (5 ^ n))
              (fun r => if inSpanF5 n L r then Z5.normSq2 (fourierF5 n Af r) else ZSqrt5.zero))) =
        ZSqrt5.ofInt ((den : Int) * (4 : Int) ^ p * (cardB : Int) ^ (2 * p) *
          (2 * ((5 ^ n : Nat) : Int) *
            sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int)))) := by
      rw [ZSqrt5.mul_ofInt_assoc, alg_km_re1, ← ZSqrt5.mul_ofInt_assoc, hsub_parseval, ZSqrt5.mul_ofInt_ofInt]
    have hterm2 : ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) * (cardV : Int)))
          (ZSqrt5.mul (ZSqrt5.ofInt ((cardB : Int) ^ (2 * p)))
            (ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) * (cardA : Int)))) =
        ZSqrt5.ofInt ((den : Int) * (cardV : Int) * (cardB : Int) ^ (2 * p) *
          (2 * ((5 ^ n : Nat) : Int) * (cardA : Int))) := by
      rw [ZSqrt5.mul_ofInt_ofInt, ZSqrt5.mul_ofInt_ofInt]; congr 1; exact alg_km_re2 _ _ _ _
    rw [hterm1, hterm2]
    unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1
  rw [hrhs_eq, ZSqrt5.mul_ofInt_ofInt, ZSqrt5.mul_ofInt_ofInt] at hmul_comb
  have hint := ZSqrt5.ofInt_le_ofInt_iff.mp hmul_comb
  -- Combine hint with hCorr and hPScale!
  have hsum_V_int :
      ((2 * den + num : Nat) : Int) * (cardA : Int) ^ 2 * (cardV : Int) ≤
      2 * (den : Int) * ((5 ^ n : Nat) : Int) *
        sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int)) := by
    have h4p_pos : (0 : Int) < (4 : Int) ^ p := by
      have : ((4 ^ p : Nat) : Int) = (4 : Int) ^ p := Int.natCast_pow 4 p
      rw [← this]; exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hB2p_pos : (0 : Int) < (cardB : Int) ^ (2 * p) := by
      have : ((cardB ^ (2 * p) : Nat) : Int) = (cardB : Int) ^ (2 * p) := Int.natCast_pow cardB (2 * p)
      rw [← this]; exact Int.natCast_pos.mpr (Nat.pow_pos hBpos)
    have hfac_pos : (0 : Int) < (4 : Int) ^ p * (cardB : Int) ^ (2 * p) := Int.mul_pos h4p_pos hB2p_pos
    have hPScale_int : 2 * (den : Int) * ((5 ^ n : Nat) : Int) ≤
        (4 : Int) ^ p * (num : Int) * (cardA : Int) := by
      have h1 : ((2 * den * 5 ^ n : Nat) : Int) ≤ ((4 ^ p * num * cardA : Nat) : Int) :=
        Int.ofNat_le.mpr hPScale
      simp only [Int.natCast_mul, Int.natCast_pow] at h1; exact h1
    have htail : 2 * (den : Int) * (cardV : Int) * (cardB : Int) ^ (2 * p) * ((5 ^ n : Nat) : Int) * (cardA : Int) ≤
        (4 : Int) ^ p * (num : Int) * (cardA : Int) ^ 2 * (cardV : Int) * (cardB : Int) ^ (2 * p) := by
      have hnn : 0 ≤ (cardV : Int) * (cardB : Int) ^ (2 * p) * (cardA : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)) (Int.natCast_nonneg _)
      exact alg_km_tail _ _ _ _ _ _ _ (Int.mul_le_mul_of_nonneg_right hPScale_int hnn)
    have hden_add : ((den + num : Nat) : Int) = (den : Int) + (num : Int) := Int.natCast_add _ _
    have hlow : 2 * (4 : Int) ^ p * (cardV : Int) *
          (((den : Int) + (num : Int)) * (cardA : Int) ^ 2 * (cardB : Int) ^ (2 * p)) ≤
        (den : Int) * (cardV : Int) * ((4 : Int) ^ p *
          (2 * ((5 ^ n : Nat) : Int) *
            sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * corrPowF5 n Bf p d))) := by
      rw [hden_add] at hCorr
      exact alg_km_low _ _ _ _ _ _ _ _ (Int.mul_le_mul_of_nonneg_left hCorr
        (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (by omega : 0 ≤ (4 : Int) ^ p)) (Int.natCast_nonneg cardV)))
    have htot := Int.le_trans hlow hint
    have h2dn : ((2 * den + num : Nat) : Int) = 2 * (den : Int) + (num : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]; rfl
    have hkey : (4 : Int) ^ p * (cardB : Int) ^ (2 * p) *
          (((2 * den + num : Nat) : Int) * (cardA : Int) ^ 2 * (cardV : Int)) ≤
        (4 : Int) ^ p * (cardB : Int) ^ (2 * p) *
          (2 * (den : Int) * ((5 ^ n : Nat) : Int) *
            sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int))) := by
      rw [h2dn]; exact alg_km_key _ _ _ _ _ _ _ _ htot htail
    exact alg_cancel_pos hfac_pos hkey
  -- Step 5: Swap ∑_d (A ∘ A)(d) 1_V(d) = ∑_{x ∈ A} |A ∩ (x + V)| and apply pigeonhole!
  have hswapV : sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) Af Af d * (subspaceInd n L d : Int)) =
      ((sumFin (5 ^ n) (fun x => A x * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) : Nat) : Int) := by
    unfold corrInt sumFinInt sumFin
    rw [sumInt_ofNat]
    have h1 : sumInt (List.finRange (5 ^ n)) (fun d =>
          sumInt (List.finRange (5 ^ n)) (fun x => Af x * Af ((f5Group n).add x d)) * (subspaceInd n L d : Int)) =
        sumInt (List.finRange (5 ^ n)) (fun d =>
          sumInt (List.finRange (5 ^ n)) (fun x => Af x * (Af ((f5Group n).add x d) * (subspaceInd n L d : Int)))) := by
      refine sumInt_congr _ (fun d _ => ?_)
      rw [← sumInt_mul_right]
      exact sumInt_congr _ (fun x _ => Int.mul_assoc _ _ _)
    rw [h1, sumInt_swap]
    refine sumInt_congr _ (fun x _ => ?_)
    rw [Int.natCast_mul, sumInt_ofNat, sumInt_mul_left]
    congr 1
  rw [hswapV] at hsum_V_int
  have hsum_V_nat : (2 * den + num) * cardA ^ 2 * cardV ≤
      2 * den * 5 ^ n * sumFin (5 ^ n) (fun x => A x * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) := by
    have hL : (((2 * den + num) * cardA ^ 2 * cardV : Nat) : Int) =
        ((2 * den + num : Nat) : Int) * (cardA : Int) ^ 2 * (cardV : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
    have hR : ((2 * den * 5 ^ n * sumFin (5 ^ n) (fun x => A x * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) : Nat) : Int) =
        2 * (den : Int) * ((5 ^ n : Nat) : Int) *
          ((sumFin (5 ^ n) (fun x => A x * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) : Nat) : Int) := by
      simp only [Int.natCast_mul]; rfl
    rw [← hL, ← hR] at hsum_V_int
    exact Int.ofNat_le.mp hsum_V_int
  -- Pigeonhole over x ∈ A!
  let aList := (List.finRange (5 ^ n)).filter (fun x => decide (A x = 1))
  have haList_len : aList.length = cardA := by
    have haux : ∀ l : List (Fin (5 ^ n)), (l.filter (fun x => decide (A x = 1))).length = sumNat l A := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons, sumNat]
        rcases hA01 a with h0 | h1
        · simp [h0, ih]
        · simp [h1, ih]; omega
    exact haux (List.finRange (5 ^ n))
  have haList_sum : sumFin (5 ^ n) (fun x => A x * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) =
      sumNat aList (fun x => sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) := by
    have haux : ∀ (l : List (Fin (5 ^ n))) (g : Fin (5 ^ n) → Nat),
        sumNat l (fun x => A x * g x) = sumNat (l.filter (fun x => decide (A x = 1))) g := by
      intro l g; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [sumNat, List.filter_cons]
        rcases hA01 a with h0 | h1
        · simp [h0, ih]
        · simp [h1, ih, sumNat]
    exact haux (List.finRange (5 ^ n)) _
  rw [haList_sum] at hsum_V_nat
  have haList_ne : aList ≠ [] := by
    intro h; rw [h] at haList_len; simp at haList_len; omega
  have havg := exists_ge_avg_nat aList haList_ne
    (fun x => 2 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y))
  obtain ⟨x, hx_mem, hx_ge⟩ := havg
  have hAx : A x = 1 := of_decide_eq_true (List.mem_filter.mp hx_mem).2
  rw [sumNat_mul_left, haList_len] at hx_ge
  have hmul_le : cardA * ((2 * den + num) * cardA * cardV) ≤
      cardA * (2 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A ((f5Group n).add x y) * subspaceInd n L y)) := by
    rw [alg_km_pig]; exact Nat.le_trans hsum_V_nat hx_ge
  have hfinal := Nat.le_of_mul_le_mul_left hmul_le hApos
  exact ⟨L, x, hli, hL_codim, hVcard, hAx, hfinal⟩

/-- Exact 3-fold difference set `3A - 3A` in `𝔽₅ⁿ`. -/
def In3Aminus3A (n : Nat) (A : Fin (5 ^ n) → Nat) (x : Fin (5 ^ n)) : Prop :=
  ∃ a₁ a₂ a₃ b₁ b₂ b₃ : Fin (5 ^ n),
    A a₁ = 1 ∧ A a₂ = 1 ∧ A a₃ = 1 ∧ A b₁ = 1 ∧ A b₂ = 1 ∧ A b₃ = 1 ∧
    x = (f5Group n).sub (f5Add n (f5Add n a₁ a₂) a₃) (f5Add n (f5Add n b₁ b₂) b₃)

/-- Exact 2-fold difference set `2A - 2A` in `𝔽₅ⁿ`. -/
def In2Aminus2A (n : Nat) (A : Fin (5 ^ n) → Nat) (x : Fin (5 ^ n)) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : Fin (5 ^ n),
    A a₁ = 1 ∧ A a₂ = 1 ∧ A b₁ = 1 ∧ A b₂ = 1 ∧
    x = (f5Group n).sub (f5Add n a₁ a₂) (f5Add n b₁ b₂)

/-- **Theorem 6B — Sanders (2012) Quasipolynomial Bogolyubov–Ruzsa Theorem over `𝔽₅ⁿ` (Zero-Mathlib)**:
    For ANY `n`, ANY `0/1` subset `A ⊆ 𝔽₅ⁿ` with `|A| > 0`, and ANY `R ≥ 1` with `5^n ≤ 2^R * |A|`:
    there exists an `𝔽₅`-linearly independent list `L` defining the subspace `V = ker(L) ≤ 𝔽₅ⁿ` such that:
    1. **Quasipolynomial `O(R⁴)` codimension**:
         `25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1)`
    2. **Exact subspace size**: `5 ^ L.length * |V| = 5^n`
    3. **Bogolyubov–Ruzsa containment**: `∀ x ∈ V, x ∈ 3A - 3A`! -/
theorem sanders_quasipolynomial_bogolyubov_ruzsa_f5 (n : Nat) (A : Fin (5 ^ n) → Nat)
    (hA01 : ∀ x, A x = 0 ∨ A x = 1) (hApos : 0 < sumFin (5 ^ n) A)
    (R : Nat) (hR : 1 ≤ R) (hDens : 5 ^ n ≤ 2 ^ R * sumFin (5 ^ n) A) :
    ∃ L : List (Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1) ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      ∀ x : Fin (5 ^ n), inSubspace n L x = true → In3Aminus3A n A x := by
  let N := 5 ^ n
  let G := f5Group n
  let cardA := sumFin N A
  have hNpos : 0 < N := Nat.pow_pos (by decide)
  -- Step 1: Construct U = 1_{A - A} so corrNat G U A a = |A| for every a ∈ A!
  let inDiff : Fin N → Bool := fun z =>
    (List.finRange N).any (fun a => decide (A a = 1) && decide (A (G.sub a z) = 1))
  let U : Fin N → Nat := fun z => if inDiff z then 1 else 0
  have hU01 : ∀ z, U z = 0 ∨ U z = 1 := by
    intro z; dsimp only [U]; cases inDiff z <;> simp
  have hU_iff : ∀ z, U z = 1 ↔ ∃ a₁ a₂ : Fin N, A a₁ = 1 ∧ A a₂ = 1 ∧ z = G.sub a₁ a₂ := by
    intro z; dsimp only [U]
    constructor
    · intro h
      have htr : inDiff z = true := by
        cases hc : inDiff z
        · rw [hc] at h; simp at h
        · rfl
      obtain ⟨a₁, _, hboth⟩ := List.any_eq_true.mp htr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      refine ⟨a₁, G.sub a₁ z, hboth.1, hboth.2, ?_⟩
      -- a₁ - (a₁ - z) = z!
      unfold FinAbGroup.sub
      rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg a₁), ← G.add_assoc,
          G.add_comm a₁ z, G.add_assoc z a₁, G.add_neg, G.add_comm z G.zero, G.zero_add]
    · rintro ⟨a₁, a₂, h1, h2, rfl⟩
      have htr : inDiff (G.sub a₁ a₂) = true := by
        refine List.any_eq_true.mpr ⟨a₁, List.mem_finRange a₁, ?_⟩
        have hsub : G.sub a₁ (G.sub a₁ a₂) = a₂ := by
          unfold FinAbGroup.sub
          rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg a₁), ← G.add_assoc,
              G.add_comm a₁ a₂, G.add_assoc a₂ a₁, G.add_neg, G.add_comm a₂ G.zero, G.zero_add]
        rw [hsub, h1, h2]; decide
      simp only [htr, ↓reduceIte]
  have hcorr_on_A : ∀ a : Fin N, A a = 1 → corrNat G U A a = cardA := by
    intro a hAa
    have hre : (corrNat G U A a : Int) = (cardA : Int) := by
      rw [corrInt_ofNat]
      unfold corrInt
      have htr := G.sumFinInt_translate a (fun y => (U (G.sub y a) : Int) * (A y : Int))
      have hshift : sumFinInt N (fun x => (U x : Int) * (A (G.add x a) : Int)) =
          sumFinInt N (fun y => (U (G.sub y a) : Int) * (A y : Int)) := by
        rw [← htr]; unfold sumFinInt
        exact sumInt_congr _ (fun x _ => by unfold FinAbGroup.sub; rw [G.add_neg_cancel_right])
      rw [hshift]
      unfold sumFinInt cardA sumFin; rw [sumInt_ofNat]
      refine sumInt_congr _ (fun y _ => ?_)
      rcases hA01 y with h0 | h1
      · simp [h0]
      · have hUy : U (G.sub y a) = 1 := (hU_iff _).mpr ⟨y, a, h1, hAa, rfl⟩
        simp [h1, hUy]
    exact Int.ofNat.inj hre
  -- Step 2: Apply Croot–Sisask L^{2m} with p = R + 1, m = R + 1, k = 128 * (R + 1)^3!
  let p := R + 1
  let m := R + 1
  let k := 128 * (R + 1) ^ 3
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have hpos : 0 < (R + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos R)
    omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨T, hT01, hTsub, hTsize, hTcs⟩ :=
    croot_sisask_l2m_finab hNpos G U A hU01 hA01 hApos k m hk1 hm1
  have hTpos : 0 < sumFin N T := by
    by_cases h0 : sumFin N T = 0
    · exfalso; rw [h0, Nat.mul_zero, Nat.zero_mul] at hTsize
      exact Nat.not_lt.mpr hTsize (Nat.pow_pos hApos)
    · omega
  -- Density bound for T: N ≤ 2^{R * k + 1} * |T|!
  let RT := R * k + 1
  have hRT1 : 1 ≤ RT := by omega
  have hTDens : N ≤ 2 ^ RT * sumFin N T := by
    -- From N ≤ 2^R * |A|, N^k ≤ 2^{R*k} * |A|^k ≤ 2^{R*k} * (2 * |T| * N^{k-1}) = 2^{R*k+1} * |T| * N^{k-1}!
    have hNk : N ^ k ≤ 2 ^ (R * k) * cardA ^ k := by
      have h1 : N ^ k ≤ (2 ^ R * cardA) ^ k := Nat.pow_le_pow_left hDens k
      rw [Nat.mul_pow, ← Nat.pow_mul 2 R k] at h1
      exact h1
    have hstep := Nat.le_trans hNk (Nat.mul_le_mul_left (2 ^ (R * k)) hTsize)
    have hsplit : N ^ k = N * N ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk_eq, Nat.pow_succ']
    have hrhs : 2 ^ (R * k) * (2 * sumFin N T * N ^ (k - 1)) = (2 ^ RT * sumFin N T) * N ^ (k - 1) := by
      have hpow : 2 ^ RT = 2 ^ (R * k) * 2 := by dsimp only [RT]; rw [Nat.pow_succ]
      rw [hpow]; exact alg_sanders_tdens _ _ _
    rw [hsplit, hrhs] at hstep
    exact Nat.le_of_mul_le_mul_right hstep (Nat.pow_pos hNpos)
  -- Step 3: Prove p(T - T) ⊆ 2A - 2A via csShiftError_sum_le!
  have hpTT_sub : ∀ h : Fin N, InIterDiff n T p h → In2Aminus2A n A h := by
    intro h hh
    -- Convert InIterDiff n T p h into a list Lh of length p of elements (t₁ - t₂) with t₁, t₂ ∈ T!
    have hex_list : ∀ (q : Nat) (x : Fin N), InIterDiff n T q x →
        ∃ Lh : List (Fin N), Lh.length = q ∧
          (∀ d ∈ Lh, ∃ t₁ t₂ : Fin N, T t₁ = 1 ∧ T t₂ = 1 ∧ d = G.sub t₁ t₂) ∧
          x = Lh.foldr G.add G.zero := by
      intro q; induction q with
      | zero =>
        intro x hx
        refine ⟨[], rfl, ?_, hx⟩
        intro _ hm; cases hm
      | succ q ih =>
        intro x ⟨b₁, b₂, d', hb1, hb2, hd', hx⟩
        obtain ⟨Lh, hlen, hmem, hd'eq⟩ := ih d' hd'
        refine ⟨G.sub b₁ b₂ :: Lh, by simp [hlen], ?_, ?_⟩
        · intro d hd; cases hd with
          | head => exact ⟨b₁, b₂, hb1, hb2, rfl⟩
          | tail _ hd' => exact hmem d hd'
        · simp only [List.foldr_cons, ← hd'eq]; exact hx
    obtain ⟨Lh, hLh_len, hLh_mem, hLh_sum⟩ := hex_list p h hh
    -- Bound k^(2m) * csShiftError(h) ≤ p^(2m) * E!
    let E : Int := (2 ^ (2 * m + 1) : Int) * (N : Int) * (doubleFact m : Int) *
        (4 * (k : Int) * (cardA : Int) ^ 2) ^ m
    have hE_each : ∀ d ∈ Lh, (k : Int) ^ (2 * m) * csShiftError G U A m d ≤ E := by
      intro d hd
      obtain ⟨t₁, t₂, ht1, ht2, rfl⟩ := hLh_mem d hd
      exact hTcs t₁ t₂ ht1 ht2
    -- Apply csShiftError_sum_le: csShiftError(foldr add 0 Lh) ≤ p^(2m) * (E / k^(2m)) in exact integers!
    have hsum_err : (k : Int) ^ (2 * m) * csShiftError G U A m h ≤ ((p : Int) ^ (2 * m)) * E := by
      rw [hLh_sum]
      -- Since csShiftError_sum_le needs `∀ d ∈ Lh, csShiftError d ≤ E'`, scale by k^(2m)!
      -- Actually prove directly: csShiftError_sum_le on `k^(2m) * csShiftError`? Even cleaner:
      -- Prove the exact telescoping for `Lh` multiplied by `k^(2m)` directly from `csShiftError_sum_le`!
      -- Wait: `csShiftError_sum_le` has `∀ d ∈ Lh, csShiftError G U S m d ≤ E`!
      -- Let's check: does `k^(2m)` divide `E`? Not necessarily! So let's multiply `csShiftError_sum_le`
      -- directly with `E_max = max` — OR even better: take `E_max = max_{d ∈ Lh} csShiftError(d)`!
      let Emax : Int := Lh.foldr (fun d acc => max (csShiftError G U A m d) acc) 0
      have hle_max : ∀ d ∈ Lh, csShiftError G U A m d ≤ Emax := by
        have haux : ∀ (l : List (Fin N)) (d : Fin N), d ∈ l →
            csShiftError G U A m d ≤ l.foldr (fun x acc => max (csShiftError G U A m x) acc) 0 := by
          intro l d; induction l with
          | nil => intro hm; cases hm
          | cons a t ih =>
            intro hm; simp only [List.foldr_cons]
            cases hm with
            | head => exact Int.le_max_left _ _
            | tail _ hm' => exact Int.le_trans (ih hm') (Int.le_max_right _ _)
        exact haux Lh
      have hmax_le : (k : Int) ^ (2 * m) * Emax ≤ E := by
        have hE_nn : 0 ≤ E := by
          dsimp only [E]
          refine Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by decide))
            (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
            (Int.pow_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (int_sq_nonneg _)))
        have haux : ∀ (l : List (Fin N)),
            (∀ d ∈ l, (k : Int) ^ (2 * m) * csShiftError G U A m d ≤ E) →
            (k : Int) ^ (2 * m) * l.foldr (fun x acc => max (csShiftError G U A m x) acc) 0 ≤ E := by
          intro l; induction l with
          | nil => intro _; simp only [List.foldr_nil, Int.mul_zero]; exact hE_nn
          | cons a t ih =>
            intro hall; simp only [List.foldr_cons]
            have ha := hall a (List.mem_cons_self ..)
            have ht := ih (fun d hd => hall d (List.mem_cons_of_mem a hd))
            by_cases hcmp : csShiftError G U A m a ≤ t.foldr (fun x acc => max (csShiftError G U A m x) acc) 0
            · rw [Int.max_eq_right hcmp]; exact ht
            · rw [Int.max_eq_left (by omega)]; exact ha
        exact haux Lh hE_each
      have hEmax_nn : 0 ≤ Emax := by
        have haux : ∀ l : List (Fin N), 0 ≤ l.foldr (fun x acc => max (csShiftError G U A m x) acc) 0 := by
          intro l; induction l with
          | nil => exact Int.le_refl 0
          | cons a t ih => simp only [List.foldr_cons]; exact Int.le_trans ih (Int.le_max_right _ _)
        exact haux Lh
      have hcs_sum := csShiftError_sum_le G U A m hm1 Emax hEmax_nn Lh hle_max
      have hfold_eq : Lh.foldr G.add G.zero = sumFinList G Lh := by
        have haux : ∀ l : List (Fin N), l.foldr G.add G.zero = sumFinList G l := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih => simp only [List.foldr_cons, sumFinList, ih]
        exact haux Lh
      rw [hLh_len] at hcs_sum
      rw [hfold_eq]
      have hk2m_nn : (0 : Int) ≤ (k : Int) ^ (2 * m) := Int.pow_nonneg (Int.natCast_nonneg _)
      have hp2m_nn : (0 : Int) ≤ (p : Int) ^ (2 * m) := Int.pow_nonneg (Int.natCast_nonneg _)
      calc (k : Int) ^ (2 * m) * csShiftError G U A m (sumFinList G Lh)
          ≤ (k : Int) ^ (2 * m) * ((p : Int) ^ (2 * m) * Emax) :=
            Int.mul_le_mul_of_nonneg_left hcs_sum hk2m_nn
        _ = (p : Int) ^ (2 * m) * ((k : Int) ^ (2 * m) * Emax) := alg_sanders_swap3 _ _ _
        _ ≤ (p : Int) ^ (2 * m) * E := Int.mul_le_mul_of_nonneg_left hmax_le hp2m_nn
    -- Suppose for contradiction that corrNat G U A (a + h) = 0 for EVERY a ∈ A!
    by_cases hex : ∃ a : Fin N, A a = 1 ∧ 0 < corrNat G U A (G.add a h)
    · obtain ⟨a, hAa, hpos⟩ := hex
      -- Extract y with U y = 1 and A (y + (a + h)) = 1!
      unfold corrNat sumFin at hpos
      have hex_y : ∃ y ∈ List.finRange N, 0 < U y * A (G.add y (G.add a h)) := by
        have haux : ∀ (l : List (Fin N)) (g : Fin N → Nat), 0 < sumNat l g → ∃ y ∈ l, 0 < g y := by
          intro l g; induction l with
          | nil => intro h0; simp [sumNat] at h0
          | cons b t ih =>
            intro h0; simp only [sumNat] at h0
            by_cases hb : 0 < g b
            · exact ⟨b, List.mem_cons_self .., hb⟩
            · obtain ⟨y, hy, hgy⟩ := ih (by omega); exact ⟨y, List.mem_cons_of_mem b hy, hgy⟩
        exact haux _ _ hpos
      obtain ⟨y, _, hyprod⟩ := hex_y
      have hUy : U y = 1 := by
        rcases hU01 y with h0 | h1
        · rw [h0] at hyprod; simp at hyprod
        · exact h1
      have hAyah : A (G.add y (G.add a h)) = 1 := by
        rcases hA01 (G.add y (G.add a h)) with h0 | h1
        · rw [h0] at hyprod; simp at hyprod
        · exact h1
      obtain ⟨a₁, a₂, hAa1, hAa2, hy_eq⟩ := (hU_iff y).mp hUy
      refine ⟨G.add y (G.add a h), a₂, a, a₁, hAyah, hAa2, hAa, hAa1, ?_⟩
      -- Check: (y + (a + h) + a₂) - (a + a₁) = h since y = a₁ - a₂!
      rw [hy_eq]
      exact finab_sanders_2a2a G h a a₁ a₂
    · -- Contradiction! Every a ∈ A contributes |A|^(2m) to csShiftError(h)!
      exfalso
      have hlow_err : (cardA : Int) * (cardA : Int) ^ (2 * m) ≤ csShiftError G U A m h := by
        unfold csShiftError sumFinInt
        have hpt : ∀ x : Fin N,
            (A x : Int) * (cardA : Int) ^ (2 * m) ≤
            ((corrNat G U A (G.add x h) : Int) - (corrNat G U A x : Int)) ^ (2 * m) := by
          intro x
          rcases hA01 x with h0 | h1
          · rw [h0, Int.ofNat_zero, Int.zero_mul, Int.pow_mul]
            exact Int.pow_nonneg (int_sq_nonneg _)
          · have hz : corrNat G U A (G.add x h) = 0 := by
              by_cases hpos : 0 < corrNat G U A (G.add x h)
              · exact absurd ⟨x, h1, hpos⟩ hex
              · omega
            rw [h1, Int.ofNat_one, Int.one_mul, hz, hcorr_on_A x h1]
            rw [Int.pow_mul, Int.pow_mul]
            have hsq : ((0 : Int) - (cardA : Int)) ^ 2 = (cardA : Int) ^ 2 := (alg_sanders_neg_sq _).symm
            rw [Int.ofNat_zero, hsq]; exact Int.le_refl _
        calc (cardA : Int) * (cardA : Int) ^ (2 * m)
            = sumInt (List.finRange N) (fun x => (A x : Int) * (cardA : Int) ^ (2 * m)) := by
              rw [sumInt_mul_right, ← sumInt_ofNat]; rfl
          _ ≤ sumInt (List.finRange N) (fun x =>
                ((corrNat G U A (G.add x h) : Int) - (corrNat G U A x : Int)) ^ (2 * m)) :=
              sumInt_le _ (fun x _ => hpt x)
      have hk2m_nn : (0 : Int) ≤ (k : Int) ^ (2 * m) := Int.pow_nonneg (Int.natCast_nonneg _)
      have hcomb_int := Int.le_trans (Int.mul_le_mul_of_nonneg_left hlow_err hk2m_nn) hsum_err
      have hcomb_nat : k ^ (2 * m) * cardA * cardA ^ (2 * m) ≤
          p ^ (2 * m) * (2 ^ (2 * m + 1) * N * doubleFact m * (4 * k * cardA ^ 2) ^ m) := by
        have hL : ((k ^ (2 * m) * cardA * cardA ^ (2 * m) : Nat) : Int) =
            (k : Int) ^ (2 * m) * ((cardA : Int) * (cardA : Int) ^ (2 * m)) := by
          simp only [Int.natCast_mul, Int.natCast_pow]; exact alg_sanders_cast3 _ _ _
        have hR : ((p ^ (2 * m) * (2 ^ (2 * m + 1) * N * doubleFact m * (4 * k * cardA ^ 2) ^ m) : Nat) : Int) =
            (p : Int) ^ (2 * m) * E := by
          dsimp only [E]; simp only [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [← hL, ← hR] at hcomb_int
        exact Int.ofNat_le.mp hcomb_int
      have hstep2 : k ^ (2 * m) * cardA * cardA ^ (2 * m) ≤
          p ^ (2 * m) * (2 ^ (2 * m + 1) * (2 ^ R * cardA) * (2 * m) ^ m * (4 * k * cardA ^ 2) ^ m) := by
        refine Nat.le_trans hcomb_nat (Nat.mul_le_mul_left _ ?_)
        refine Nat.mul_le_mul_right _ ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul_left _ hDens) (doubleFact_le_pow m)
      have hfactor_L : k ^ (2 * m) * cardA * cardA ^ (2 * m) =
          4 ^ m * ((32 * m * p ^ 2 * k) ^ m * cardA * cardA ^ (2 * m)) := by
        have hk_eq : k = 4 * (32 * m * p ^ 2) := alg_sanders_k R
        have hk2 : k ^ (2 * m) = (k * k) ^ m := Nat.pow_mul k 2 m |>.trans (congrArg (· ^ m) (alg_sanders_k2 k))
        have hmul : 4 ^ m * (32 * m * p ^ 2 * k) ^ m = (k * k) ^ m := by
          rw [← Nat.mul_pow, alg_sanders_mul4 m p k hk_eq]
        rw [hk2, ← hmul]; exact alg_sanders_facL _ _ _ _
      have hfactor_R : p ^ (2 * m) * (2 ^ (2 * m + 1) * (2 ^ R * cardA) * (2 * m) ^ m * (4 * k * cardA ^ 2) ^ m) =
          2 ^ (R + 1) * ((32 * m * p ^ 2 * k) ^ m * cardA * cardA ^ (2 * m)) := by
        have h2m1 : 2 ^ (2 * m + 1) = 4 ^ m * 2 := by
          rw [Nat.pow_succ, Nat.pow_mul]
        have hp2 : p ^ (2 * m) = (p ^ 2) ^ m := Nat.pow_mul p 2 m
        have h4k : (4 * k * cardA ^ 2) ^ m = (4 * k) ^ m * cardA ^ (2 * m) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
        have h2R1 : 2 * 2 ^ R = 2 ^ (R + 1) := by rw [Nat.pow_succ']
        have hcomb_m : (p ^ 2) ^ m * 4 ^ m * (2 * m) ^ m * (4 * k) ^ m = (32 * m * p ^ 2 * k) ^ m := by
          rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow, alg_sanders_comb]
        rw [h2m1, hp2, h4k, ← h2R1, ← hcomb_m]
        exact alg_sanders_facR _ _ _ _ _ _ _
      rw [hfactor_L, hfactor_R] at hstep2
      have hpos_fac : 0 < (32 * m * p ^ 2 * k) ^ m * cardA * cardA ^ (2 * m) := by
        have h1 : 0 < 32 * m * p ^ 2 * k :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by omega))) (by omega)
        exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos h1) hApos) (Nat.pow_pos hApos)
      have h4_le_2 : 4 ^ (R + 1) ≤ 2 ^ (R + 1) := Nat.le_of_mul_le_mul_right hstep2 hpos_fac
      have h2_lt_4 : 2 ^ (R + 1) < 4 ^ (R + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
      omega
  -- Step 4: Construct greedy basis L of Spec_{1/2}(T) and bound codim(L) by Chang!
  let L : List (Fin (5 ^ n)) := greedyBasisF5 n (inLargeSpecF5Bool n T 1 2) (List.finRange (5 ^ n))
  obtain ⟨hli, hL_specT, hL_span⟩ := greedyBasisF5_props n (inLargeSpecF5Bool n T 1 2) (List.finRange (5 ^ n))
  have hL_codim : 25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1) := by
    have hspecT : ∀ r ∈ L, inLargeSpecF5 n T 1 2 r := fun r hr =>
      (inLargeSpecF5Bool_iff n T 1 2 r).mp (hL_specT r hr)
    have hch := chang_spectral_theorem_f5 n T hT01 hTpos RT hRT1 hTDens 1 2 (by decide) (by decide) L hli hspecT
    have hRT_eq : RT = 128 * R * (R + 1) ^ 3 + 1 := alg_sanders_rt R
    rw [hRT_eq] at hch
    have h1 : 25 * 1 ^ 2 * L.length = 25 * L.length := by rw [Nat.one_pow, Nat.mul_one]
    have h2 : 1024 * (128 * R * (R + 1) ^ 3 + 1) * 2 ^ 2 = 4096 * (128 * R * (R + 1) ^ 3 + 1) := by
      have h4 : (2 : Nat) ^ 2 = 4 := rfl
      rw [h4, Nat.mul_comm (1024 * _), ← Nat.mul_assoc]
    rw [h1, h2] at hch; exact hch
  have hVcard : 5 ^ L.length * sumFin N (subspaceInd n L) = N :=
    subspace_card_eq_of_linIndep n L hli
  -- Step 5: Prove ∀ x ∈ ker(L), F(x) = ((A ∘ A) * (T ∘ T)^{*p})(x) > 0 via exact Z5 Fourier inversion!
  refine ⟨L, hli, hL_codim, hVcard, ?_⟩
  intro x hxV
  let Af : Fin N → Int := fun y => (A y : Int)
  let Tf : Fin N → Int := fun y => (T y : Int)
  let F : Fin N → Int := convInt G (corrInt G Af Af) (corrPowF5 n Tf p)
  have hFx_pos : 0 < F x := by
    let wA : Fin N → Z5 := fun r => fourierF5 n Af r * Z5.conj (fourierF5 n Af r)
    let wT : Fin N → Z5 := fun r => fourierF5 n Tf r * Z5.conj (fourierF5 n Tf r)
    let wAll : Fin N → Z5 := fun r => wA r * Z5.npow (wT r) p
    have hwAll_real : ∀ r, Z5.IsReal (wAll r) :=
      fun r => Z5.isReal_mul (Z5.isReal_mul_conj _) (Z5.isReal_npow (Z5.isReal_mul_conj _) p)
    have hwAll_nn : ∀ r, ZSqrt5.nonneg (Z5.realPart2 (wAll r)) := by
      intro r
      have hm := Z5.realPart2_mul_of_isReal (Z5.isReal_mul_conj (fourierF5 n Af r))
        (Z5.isReal_npow (Z5.isReal_mul_conj (fourierF5 n Tf r)) p)
      have hnn2 : ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.realPart2 (wAll r))) := by
        rw [hm]
        exact ZSqrt5.nonneg_mul (Z5.normSq2_nonneg _) (Z5.realPart2_npow_nonneg (Z5.isReal_mul_conj _) (Z5.normSq2_nonneg _) p)
      exact (ZSqrt5.mul_ofInt_nonneg_iff (by decide : (0 : Int) < 2) _).mp hnn2
    -- Fourier inversion: Z5.ofInt (2 * N * F x) = ∑_r wAll r * (χ_r(x) + conj(χ_r(x)))!
    have hinv : Z5.ofInt (2 * (N : Int) * F x) =
        Z5.sumList (List.finRange N) (fun r => wAll r * (f5Char n r x + Z5.conj (f5Char n r x))) := by
      have h1 := fourierF5_inversion n F x
      have hfF : ∀ r, fourierF5 n F r = wAll r := by
        intro r; dsimp only [F, wAll, wA, wT]
        rw [fourierF5_conv, fourierF5_corr, Z5.mul_comm (Z5.conj _), fourierF5_corrPow]
        congr 1
        have hnp : ∀ q : Nat, Nat.rec Z5.one (fun _ acc => wT r * acc) q = Z5.npow (wT r) q := by
          intro q; induction q with | zero => rfl | succ q ih => exact congrArg (Z5.mul (wT r)) ih
        exact hnp p
      rw [Z5.sumList_congr _ (fun r _ => congrArg (fun z => z * f5Char n r x) (hfF r))] at h1
      have h2 := congrArg Z5.conj h1
      rw [Z5.conj_ofInt, Z5.sumList_conj] at h2
      have h2' : Z5.sumList (List.finRange N) (fun r => wAll r * Z5.conj (f5Char n r x)) =
          Z5.ofInt ((N : Int) * F x) := by
        rw [← h2]
        refine Z5.sumList_congr _ (fun r _ => ?_)
        rw [Z5.conj_mul]
        have hcr : Z5.conj (wAll r) = wAll r := Z5.conj_eq_self_of_isReal (hwAll_real r)
        rw [hcr]
      have hsum : Z5.sumList (List.finRange N) (fun r => wAll r * f5Char n r x) +
            Z5.sumList (List.finRange N) (fun r => wAll r * Z5.conj (f5Char n r x)) =
          Z5.ofInt ((N : Int) * F x) + Z5.ofInt ((N : Int) * F x) := by
        rw [h1, h2']
      rw [← Z5.sumList_add, Z5.ofInt_add] at hsum
      have h2eq : (N : Int) * F x + (N : Int) * F x = 2 * (N : Int) * F x := alg_sanders_2x (N : Int) (F x)
      rw [h2eq] at hsum
      rw [← hsum]
      exact Z5.sumList_congr _ (fun r _ => (Z5.mul_add _ _ _).symm)
    -- Apply Z5.realPart2 and multiply by 4^p!
    have hrp := congrArg Z5.realPart2 hinv
    rw [Z5.realPart2_ofInt, Z5.realPart2_sumList] at hrp
    have hcardT : (0 : Int) ≤ (sumFin N T : Int) := Int.natCast_nonneg _
    let cardT := sumFin N T
    have hwAll_zero : Z5.realPart2 (wAll (f5Zero n) * (f5Char n (f5Zero n) x + Z5.conj (f5Char n (f5Zero n) x))) =
        ZSqrt5.ofInt (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)) := by
      have hch0 : f5Char n (f5Zero n) x + Z5.conj (f5Char n (f5Zero n) x) = Z5.ofInt 2 := by
        rw [f5Char_zero_left]; decide
      have hwA0 : wA (f5Zero n) = Z5.ofInt ((cardA : Int) ^ 2) := by
        dsimp only [wA]; rw [fourierF5_zero, Z5.conj_ofInt, Z5.ofInt_mul]
        congr 1; unfold cardA sumFin sumFinInt; rw [← sumInt_ofNat]; exact alg_sanders_sq _
      have hwT0 : wT (f5Zero n) = Z5.ofInt ((cardT : Int) ^ 2) := by
        dsimp only [wT]; rw [fourierF5_zero, Z5.conj_ofInt, Z5.ofInt_mul]
        congr 1; unfold cardT sumFin sumFinInt; rw [← sumInt_ofNat]; exact alg_sanders_sq _
      have hnp0 : ∀ q : Nat, Z5.npow (Z5.ofInt ((cardT : Int) ^ 2)) q = Z5.ofInt ((cardT : Int) ^ (2 * q)) := by
        intro q; induction q with
        | zero => rfl
        | succ q ih =>
          simp only [Z5.npow, ih, Z5.ofInt_mul]; congr 1
          have : 2 * (q + 1) = 2 * q + 2 := by omega
          rw [this, Int.pow_add]; exact alg_sanders_pow2 _ _
      dsimp only [wAll]; rw [hch0, hwA0, hwT0, hnp0 p, Z5.ofInt_mul, Z5.ofInt_mul, Z5.realPart2_ofInt]
      congr 1; exact alg_sanders_zero4 _ _
    have hterm_ge : ∀ r : Fin N,
        ZSqrt5.le
          (ZSqrt5.add
            (if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
             else ZSqrt5.zero)
            (ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))))
          (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p))
            (Z5.realPart2 (wAll r * (f5Char n r x + Z5.conj (f5Char n r x))))) := by
      intro r
      have h4p_nn : (0 : Int) ≤ (4 : Int) ^ p := Int.pow_nonneg (by decide)
      have hneg_nn : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))
          ZSqrt5.zero := by
        unfold ZSqrt5.le
        rw [alg_sanders_negsub]
        exact ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide) (Int.pow_nonneg hcardT)))
          (Z5.normSq2_nonneg _)
      by_cases hr0 : r = f5Zero n
      · subst hr0; simp only [↓reduceIte, hwAll_zero, ZSqrt5.mul_ofInt_ofInt]
        have hadd := ZSqrt5.add_le_add (ZSqrt5.le_refl (ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))))) hneg_nn
        have hz : ZSqrt5.add (ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))) ZSqrt5.zero =
            ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))) := by
          unfold ZSqrt5.add ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
        rw [hz] at hadd; exact hadd
      · simp only [hr0, ↓reduceIte]
        have hzadd : ZSqrt5.add ZSqrt5.zero
            (ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) =
            ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) := by
          rcases ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)) with ⟨_, _⟩
          unfold ZSqrt5.add ZSqrt5.zero; dsimp only; congr 1 <;> omega
        rw [hzadd]
        cases hsp : inSpanF5 n L r with
        | true =>
          -- Since r ∈ span(L) and x ∈ ker(L), f5Char n r x = 1, so RHS ≥ 0 ≥ LHS!
          obtain ⟨cs, hlen, hr_eq⟩ := (inSpanF5_iff n L r).mp hsp
          have hdot0 : f5Dot n r x % 5 = 0 := by
            rw [← hr_eq]
            have haux : ∀ (M : List (Fin N)) (ds : List (Fin 5)),
                ds.length = M.length → inSubspace n M x = true → f5Dot n (f5LinComb n M ds) x % 5 = 0 := by
              intro M; induction M with
              | nil => intro ds _ _; simp [f5LinComb, f5Dot_zero_left]
              | cons a t ih =>
                intro ds hdl hsub; cases ds with
                | nil => simp at hdl
                | cons d dt =>
                  simp only [List.length_cons] at hdl
                  simp only [inSubspace, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsub
                  simp only [f5LinComb]
                  rw [f5Dot_add_left, Nat.add_mod, f5Dot_smul_left, Nat.mul_mod, hsub.1,
                      ih dt (by omega) hsub.2]; simp
            exact haux L cs hlen hxV
          have hch1 : f5Char n r x + Z5.conj (f5Char n r x) = Z5.ofInt 2 := by
            have h1 : f5Char n r x = Z5.one := by unfold f5Char; rw [← Z5.zeta_mod, hdot0]; rfl
            rw [h1]; decide
          rw [hch1, Z5.mul_comm, Z5.realPart2_ofInt_mul]
          have hrhs_nn : ZSqrt5.le ZSqrt5.zero
              (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.realPart2 (wAll r)))) := by
            unfold ZSqrt5.le
            have hsub0 : ∀ z : ZSqrt5, ZSqrt5.sub z ZSqrt5.zero = z := by
              intro z; rcases z with ⟨_, _⟩; unfold ZSqrt5.sub ZSqrt5.zero; dsimp only; congr 1 <;> omega
            rw [hsub0]
            exact ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt h4p_nn)
              (ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (by decide)) (hwAll_nn r))
          exact ZSqrt5.le_trans hneg_nn hrhs_nn
        | false =>
          -- Since r ∉ span(L), r ∉ Spec_{1/2}(T), so 4^p * realPart2(wAll r) ≤ |T|^{2p} * normSq2(Â(r))!
          have hnot_spec : ¬ inLargeSpecF5 n T 1 2 r := by
            intro hsp'
            have htb := (inLargeSpecF5Bool_iff n T 1 2 r).mpr hsp'
            have hin := hL_span r (List.mem_finRange r) htb
            rw [hsp] at hin; cases hin
          have hT4 : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt 4) (Z5.realPart2 (wT r)))
              (ZSqrt5.ofInt (2 * (cardT : Int) ^ 2)) := by
            rcases ZSqrt5.le_total
              (ZSqrt5.ofInt (2 * (1 : Int) ^ 2 * (cardT : Int) ^ 2))
              (ZSqrt5.mul (ZSqrt5.ofInt ((2 : Int) ^ 2)) (Z5.normSq2 (fourierF5 n Tf r))) with h | h
            · exact absurd h hnot_spec
            · have h1 : (2 : Int) ^ 2 = 4 := rfl
              have h2 : 2 * (1 : Int) ^ 2 * (cardT : Int) ^ 2 = 2 * (cardT : Int) ^ 2 := by omega
              rw [h1, h2] at h; exact h
          have hTp := Z5.realPart2_npow_le_ofInt (Z5.isReal_mul_conj _) (Z5.normSq2_nonneg _)
            (by decide : (0 : Int) < 4) (int_sq_nonneg _) hT4 p
          rw [← Int.pow_mul] at hTp
          have hAll_bd : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (wAll r)))
              (ZSqrt5.mul (ZSqrt5.ofInt ((cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
            have hmul := ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg (fourierF5 n Af r)) hTp
            have hlhs : ZSqrt5.mul (Z5.normSq2 (fourierF5 n Af r))
                  (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (Z5.npow (wT r) p))) =
                ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (Z5.realPart2 (wAll r))) := by
              rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm 2, ← ZSqrt5.mul_ofInt_assoc,
                  Z5.realPart2_mul_of_isReal (Z5.isReal_mul_conj _) (Z5.isReal_npow (Z5.isReal_mul_conj _) p)]
              rw [ZSqrt5.mul_comm (Z5.normSq2 _), ZSqrt5.mul_assoc, ZSqrt5.mul_comm (Z5.realPart2 (Z5.npow _ p))]
              rfl
            have hrhs : ZSqrt5.mul (Z5.normSq2 (fourierF5 n Af r)) (ZSqrt5.ofInt (2 * (cardT : Int) ^ (2 * p))) =
                ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt ((cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r))) := by
              rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_comm]
            rw [hlhs, hrhs] at hmul
            exact ZSqrt5.le_of_mul_ofInt_le (by decide) hmul
          -- Now use realPart2 (χ_r(x) + conj(χ_r(x))) ≥ -4!
          have hcos := (Z5.realPart2_zeta_plus_conj_bounds (f5Dot n r x)).1
          have hstep1 := ZSqrt5.mul_le_mul_of_nonneg_left (hwAll_nn r) hcos
          rw [← Z5.realPart2_mul_of_isReal (hwAll_real r) (Z5.isReal_zeta_plus_conj _)] at hstep1
          have hstep2 : ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt (-2)) (Z5.realPart2 (wAll r)))
              (Z5.realPart2 (wAll r * (f5Char n r x + Z5.conj (f5Char n r x)))) := by
            have hL : ZSqrt5.mul (Z5.realPart2 (wAll r)) (ZSqrt5.ofInt (-4)) =
                ZSqrt5.mul (ZSqrt5.ofInt 2) (ZSqrt5.mul (ZSqrt5.ofInt (-2)) (Z5.realPart2 (wAll r))) := by
              rw [ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_comm]; rfl
            rw [hL] at hstep1
            exact ZSqrt5.le_of_mul_ofInt_le (by decide) hstep1
          have hstep3 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h4p_nn) hstep2
          -- Negate hAll_bd (* -2): -2 * |T|^{2p} * normSq2(Â(r)) ≤ -2 * 4^p * realPart2(wAll r)!
          have hneg_bd : ZSqrt5.le
              (ZSqrt5.mul (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p))) (Z5.normSq2 (fourierF5 n Af r)))
              (ZSqrt5.mul (ZSqrt5.ofInt ((4 : Int) ^ p)) (ZSqrt5.mul (ZSqrt5.ofInt (-2)) (Z5.realPart2 (wAll r)))) := by
            have h2 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by decide : (0 : Int) ≤ 2)) hAll_bd
            unfold ZSqrt5.le at h2 ⊢
            rw [alg_sanders_negbd]; exact h2
          exact ZSqrt5.le_trans hneg_bd hstep3
    -- Sum hterm_ge over all r ∈ 𝔽₅ⁿ!
    have hsum_all := ZSqrt5.sumList_le (List.finRange N) (fun r _ => hterm_ge r)
    rw [ZSqrt5.sumList_mul_left, ← hrp, ZSqrt5.mul_ofInt_ofInt] at hsum_all
    -- Split LHS sum into r=0 term + (-2 * |T|^{2p}) * Parseval!
    have hsum_add : ∀ (l : List (Fin N)) (f g : Fin N → ZSqrt5),
        ZSqrt5.sumList l (fun r => ZSqrt5.add (f r) (g r)) =
        ZSqrt5.add (ZSqrt5.sumList l f) (ZSqrt5.sumList l g) := by
      intro l f g; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [ZSqrt5.sumList, ih]
        rcases f a with ⟨_, _⟩; rcases g a with ⟨_, _⟩
        rcases ZSqrt5.sumList t f with ⟨_, _⟩; rcases ZSqrt5.sumList t g with ⟨_, _⟩
        unfold ZSqrt5.add; dsimp only; congr 1 <;> omega
    rw [hsum_add, ZSqrt5.sumList_mul_left] at hsum_all
    have hdelta0 : ZSqrt5.sumList (List.finRange N) (fun r =>
          if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
          else ZSqrt5.zero) =
        ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))) := by
      have haux : ∀ (l : List (Fin N)), l.Nodup → f5Zero n ∈ l →
          ZSqrt5.sumList l (fun r =>
            if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
            else ZSqrt5.zero) =
          ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))) := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a t ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd; simp only [ZSqrt5.sumList]
          by_cases ha : a = f5Zero n
          · subst ha; simp only [↓reduceIte]
            have h0 : ZSqrt5.sumList t (fun r =>
                  if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
                  else ZSqrt5.zero) = ZSqrt5.zero := by
              have haux0 : ∀ (l' : List (Fin N)), (∀ r ∈ l', r ≠ f5Zero n) →
                  ZSqrt5.sumList l' (fun r =>
                    if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
                    else ZSqrt5.zero) = ZSqrt5.zero := by
                intro l'; induction l' with
                | nil => intro _; rfl
                | cons b tl iht =>
                  intro hall; simp only [ZSqrt5.sumList]
                  have hne := hall b (List.mem_cons_self ..)
                  simp only [hne, ↓reduceIte, iht (fun r hr => hall r (List.mem_cons_of_mem b hr))]; rfl
              exact haux0 t (fun r hr h => hnd.1 (h ▸ hr))
            rw [h0]; unfold ZSqrt5.add ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
          · simp only [ha, ↓reduceIte]
            have hrec : ZSqrt5.sumList t (fun r =>
                  if r = f5Zero n then ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)))
                  else ZSqrt5.zero) =
                ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))) := by
              cases hm with
              | head => exact absurd rfl ha
              | tail _ h => exact ih hnd.2 h
            rw [hrec]; unfold ZSqrt5.add ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
      exact haux (List.finRange N) (List.nodup_finRange _) (List.mem_finRange _)
    have hparsev : ZSqrt5.sumList (List.finRange N) (fun r => Z5.normSq2 (fourierF5 n Af r)) =
        ZSqrt5.ofInt (2 * (N : Int) * (cardA : Int)) := by
      rw [parseval_f5]; congr 1; congr 1
      unfold sumFinInt cardA sumFin; rw [sumInt_ofNat]
      refine sumInt_congr _ (fun y _ => ?_)
      dsimp only [Af]
      rcases hA01 y with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hdelta0, hparsev, ZSqrt5.mul_ofInt_ofInt] at hsum_all
    have hadd_ofInt : ZSqrt5.add
        (ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p))))
        (ZSqrt5.ofInt (-2 * (cardT : Int) ^ (2 * p) * (2 * (N : Int) * (cardA : Int)))) =
        ZSqrt5.ofInt ((4 : Int) ^ p * (4 * (cardA : Int) ^ 2 * (cardT : Int) ^ (2 * p)) +
          -2 * (cardT : Int) ^ (2 * p) * (2 * (N : Int) * (cardA : Int))) := rfl
    rw [hadd_ofInt] at hsum_all
    have hint := ZSqrt5.ofInt_le_ofInt_iff.mp hsum_all
    -- Since p = R + 1, 4^p = 4^{R+1} > 2^R ≥ N / |A|, so LHS > 0!
    have h4p_gt : N < 4 ^ p * cardA := by
      have h2lt4 : 2 ^ R < 4 ^ p := by
        have h1 : 2 ^ R < 2 ^ (R + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have h2 : 2 ^ (R + 1) < 4 ^ (R + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        dsimp only [p]; omega
      calc N ≤ 2 ^ R * cardA := hDens
        _ < 4 ^ p * cardA := Nat.mul_lt_mul_of_pos_right h2lt4 hApos
    have h4p_gt_int : (N : Int) < (4 : Int) ^ p * (cardA : Int) := by
      have h1 : ((N : Nat) : Int) < ((4 ^ p * cardA : Nat) : Int) := Int.ofNat_lt.mpr h4p_gt
      simp only [Int.natCast_mul, Int.natCast_pow] at h1; exact h1
    have hposL : 0 < 4 * (cardA : Int) * (cardT : Int) ^ (2 * p) * ((4 : Int) ^ p * (cardA : Int) - (N : Int)) := by
      have hT2p : (0 : Int) < (cardT : Int) ^ (2 * p) := by
        have : ((cardT ^ (2 * p) : Nat) : Int) = (cardT : Int) ^ (2 * p) := Int.natCast_pow cardT (2 * p)
        rw [← this]; exact Int.natCast_pos.mpr (Nat.pow_pos hTpos)
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (Int.natCast_pos.mpr hApos)) hT2p) (by omega)
    have hposR : 0 < (4 : Int) ^ p * (4 * (N : Int)) * F x :=
      alg_sanders_posR ((4 : Int) ^ p) (cardA : Int) ((cardT : Int) ^ (2 * p)) (N : Int) (F x) hposL hint
    by_cases hFx : 0 < F x
    · exact hFx
    · exfalso
      have h4N : 0 < (4 : Int) ^ p * (4 * (N : Int)) := by
        have h4p : (0 : Int) < (4 : Int) ^ p := by
          have : ((4 ^ p : Nat) : Int) = (4 : Int) ^ p := Int.natCast_pow 4 p
          rw [← this]; exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
        exact Int.mul_pos h4p (Int.mul_pos (by decide) (Int.natCast_pos.mpr hNpos))
      have hneg := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ (4 : Int) ^ p * (4 * (N : Int))) (by omega : F x ≤ 0)
      omega
  -- Step 6: F x > 0 implies ∃ d₁ ∈ A - A and d₂ ∈ p(T - T) ⊆ 2A - 2A with x = d₁ + d₂ ∈ 3A - 3A!
  unfold F convInt sumFinInt at hFx_pos
  have hex_d : ∃ d₁ ∈ List.finRange N,
      0 < corrInt G Af Af d₁ * corrPowF5 n Tf p (G.sub x d₁) := by
    have haux : ∀ (l : List (Fin N)) (g : Fin N → Int), 0 < sumInt l g → ∃ y ∈ l, 0 < g y := by
      intro l g; induction l with
      | nil => intro h; simp [sumInt] at h
      | cons a t ih =>
        intro h; simp only [sumInt] at h
        by_cases ha : 0 < g a
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨y, hy, hgy⟩ := ih (by omega); exact ⟨y, List.mem_cons_of_mem a hy, hgy⟩
    exact haux _ _ hFx_pos
  obtain ⟨d₁, _, hdprod⟩ := hex_d
  have hc_nn : 0 ≤ corrInt G Af Af d₁ := by rw [← corrInt_ofNat]; exact Int.natCast_nonneg _
  have hp_nn : 0 ≤ corrPowF5 n Tf p (G.sub x d₁) := corrPowF5_nonneg n T p _
  have hc_pos : 0 < corrInt G Af Af d₁ := by
    by_cases h : 0 < corrInt G Af Af d₁
    · exact h
    · exfalso
      have h0 : corrInt G Af Af d₁ = 0 := by omega
      rw [h0, Int.zero_mul] at hdprod
      omega
  have hp_pos : 0 < corrPowF5 n Tf p (G.sub x d₁) := by
    by_cases h : 0 < corrPowF5 n Tf p (G.sub x d₁)
    · exact h
    · exfalso
      have h0 : corrPowF5 n Tf p (G.sub x d₁) = 0 := by omega
      rw [h0, Int.mul_zero] at hdprod
      omega
  -- Extract d₁ ∈ A - A from hc_pos and d₂ = x - d₁ ∈ 2A - 2A from hp_pos + hpTT_sub!
  unfold corrInt sumFinInt at hc_pos
  have hex_a : ∃ y ∈ List.finRange N, 0 < Af y * Af (G.add y d₁) := by
    have haux : ∀ (l : List (Fin N)) (g : Fin N → Int), 0 < sumInt l g → ∃ y ∈ l, 0 < g y := by
      intro l g; induction l with
      | nil => intro h; simp [sumInt] at h
      | cons a t ih =>
        intro h; simp only [sumInt] at h
        by_cases ha : 0 < g a
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨y, hy, hgy⟩ := ih (by omega); exact ⟨y, List.mem_cons_of_mem a hy, hgy⟩
    exact haux _ _ hc_pos
  obtain ⟨b₃, _, hprodA⟩ := hex_a
  have hAb3 : A b₃ = 1 := by
    rcases hA01 b₃ with h0 | h1
    · dsimp only [Af] at hprodA; rw [h0] at hprodA; simp at hprodA
    · exact h1
  have hAa3 : A (G.add b₃ d₁) = 1 := by
    rcases hA01 (G.add b₃ d₁) with h0 | h1
    · dsimp only [Af] at hprodA; rw [h0] at hprodA; simp at hprodA
    · exact h1
  have hd2_mem : InIterDiff n T p (G.sub x d₁) := inIterDiff_of_corrPowF5_pos n T hT01 p _ hp_pos
  obtain ⟨a₁, a₂, b₁, b₂, hAa1, hAa2, hAb1, hAb2, hd2_eq⟩ := hpTT_sub (G.sub x d₁) hd2_mem
  refine ⟨a₁, a₂, G.add b₃ d₁, b₁, b₂, b₃, hAa1, hAa2, hAa3, hAb1, hAb2, hAb3, ?_⟩
  have hx_eq : x = G.add d₁ (G.sub x d₁) := by
    rw [G.add_comm]; exact (G.neg_add_cancel_right x d₁).symm
  rw [hx_eq, hd2_eq]
  exact finab_sanders_3a3a G d₁ a₁ a₂ b₁ b₂ b₃

end Wave8Apex
