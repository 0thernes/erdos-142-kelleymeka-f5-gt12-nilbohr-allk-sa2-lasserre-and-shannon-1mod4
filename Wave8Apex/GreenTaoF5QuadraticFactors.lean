import Wave8Apex.KelleyMekaAndSandersF5

namespace Wave8Apex

/-!
# Pillar 2: Exact Quadratic Factors, Rank Regularization, 4-AP Nil-Bohr Counting,
  and Quasipolynomial $U^3(\mathbb{F}_5^n)$ Architecture (Zero-Mathlib Lean 4.36.0)

This module builds directly atop Pillar 1 (`Wave8Apex.KelleyMekaAndSandersF5`) to establish
the full algebraic, spectral, and structural machinery of the Green–Tao (2012) $\mathbb{F}_5^n$
4-AP and quadratic-factor program in zero-Mathlib Lean 4:

1. **Exact Symmetric Quadratic & Bilinear Forms on $\mathbb{F}_5^n$**:
   - Exact polarization identity `evalQuad_add` ($Q(x+y) \equiv Q(x) + 2 B(x,y) + Q(y) \pmod 5$),
   - Exact 2nd finite difference `evalQuad_second_diff` ($\Delta_a \Delta_b Q(x) \equiv 2 B(a,b) \pmod 5$),
   - Exact 4-AP 3rd finite-difference annihilation `evalQuad_third_diff_ap4`
     ($Q(x) + 2 Q(x+d) + 3 Q(x+2d) + 4 Q(x+3d) \equiv 0 \pmod 5$, i.e. $\Delta_d^3 Q \equiv 0$).
2. **Exact Quadratic Gauss Sum Formula & Bias–Rank Theorem**:
   - Exact closed-form norm identity `f5_quad_form_exact_normSq2`: for EVERY symmetric matrix $M$
     over $\mathbb{F}_5^n$ and EVERY linear shift $r \in \mathbb{F}_5^n$,
     $$|S(M, r)|^2 = \begin{cases} 5^n |\ker(M)| & \text{if } r \in \mathrm{rowSpace}(M), \\ 0 & \text{otherwise}, \end{cases}$$
   - Exact Bias–Rank bound `f5_quad_form_bias_rank`: $5^{\mathrm{rank}(M)} |S(M, r)|^2 \le 5^{2n}$.
3. **Linear-Cost Quadratic Factor Rank Regularization (`quad_factor_rank_regularize_f5`)**:
   - Every quadratic factor $(L, Q_1, \dots, Q_{d_2})$ refines to a rank-$R$ regular factor
     $(L', Q'_1, \dots, Q'_{d'_2})$ with $d'_2 \le d_2$ and **linear cost** $|L'| \le |L| + d_2 R$
     (zero tower blowup).
4. **Quadratic-Factor Atom Equidistribution & 4-AP Nil-Bohr Counting Lemma**:
   - `quad_factor_atom_equidist_f5`: $5^R (5^{d_1+d_2} |\mathrm{atom}(a,b)| - 5^n)^2 \le 5^{2n + 2(d_1+d_2)}$,
   - `quad_factor_ap4_counting_f5`: $5^R (5^{2d_1+3d_2} \mathrm{AP}_4(\mathrm{atom}(a,b)) - 5^{2n})^2 \le 5^{4n + 4d_1 + 6d_2}$,
     capturing the exact $5^{+d_2}$ quadratic manifold enhancement from $\Delta_d^3 Q = 0$.
5. **Exact $U^3(\mathbb{F}_5^n)$ Derivative-Fourier Identity, Gowers Phase-Energy Lemma,
   Ruzsa (1999) Finite-Field Freiman Theorem, Sanders Popular-Difference Subspace Bridge,
   and Unconditional Quadratic-Phase Density Increment**:
   - `gowersU3F5_eq_deriv_fourier`, `u3_phase_energy_f5` ($S^4 \le 5^{9n} E(\Gamma)$),
   - `ruzsa_freiman_f5` ($|\mathrm{span}(A)| \le 5^{|X|} |A - A|$),
   - `u3_popular_diff_sanders_subspace_f5` (directly invoking Pillar 1's
     `sanders_quasipolynomial_bogolyubov_ruzsa_f5`),
   - `quad_phase_density_increment_f5` (dichotomy: rank $\ge R \implies$ quadratic level-set
     increment; rank $< R \implies$ linear subspace increment of codimension $\le R + 1$).
-/

/-! ### Section 1: Symmetric Matrices, Quadratic & Bilinear Forms on `𝔽₅ⁿ` -/

private theorem z5_mul_swap4 (a b c d : Z5) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Z5.mul_assoc, Z5.mul_assoc, ← Z5.mul_assoc b, Z5.mul_comm b c, Z5.mul_assoc]

private theorem z5_conj_of_isReal {z : Z5} (h : Z5.IsReal z) : Z5.conj z = z := by
  rcases z with ⟨a0, a1, a2, a3⟩; rcases h with ⟨h1, h2⟩
  unfold Z5.conj; dsimp only at h1 h2 ⊢; congr 1 <;> omega

private theorem nodup_map_inj_gt {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj_gt hinj hnd.2⟩
    intro hm; obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj b a hab ▸ hb)

private theorem alg_zsqrt5_mul2_cancel {x y : ZSqrt5}
    (h : ZSqrt5.mul (ZSqrt5.ofInt 2) x = ZSqrt5.mul (ZSqrt5.ofInt 2) y) : x = y := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  unfold ZSqrt5.mul ZSqrt5.ofInt at h; dsimp only at h
  injection h with ha hb; congr 1 <;> omega

private theorem Z5.add_z5zero (x : Z5) : x + Z5.zero = x := Z5.add_zero x
private theorem Z5.z5zero_add (x : Z5) : Z5.zero + x = x := Z5.zero_add x
private theorem Z5.mul_z5zero (x : Z5) : x * Z5.zero = Z5.zero := by
  rcases x with ⟨_,_,_,_⟩; show Z5.mul _ Z5.zero = Z5.zero; unfold Z5.mul Z5.zero; dsimp only; congr 1 <;> omega
private theorem Z5.z5zero_mul (x : Z5) : Z5.zero * x = Z5.zero := by
  rw [Z5.mul_comm]; exact Z5.mul_z5zero x
private theorem Z5.z5one_mul (x : Z5) : Z5.one * x = x := by
  rw [Z5.mul_comm]; exact Z5.mul_one x
private theorem Z5.mul_z5one (x : Z5) : x * Z5.one = x := Z5.mul_one x
private theorem ZSqrt5.one_mul (z : ZSqrt5) : ZSqrt5.mul (ZSqrt5.ofInt 1) z = z := by
  rcases z with ⟨a, b⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> omega

private theorem Z5.normSq2_eq_rp (x : Z5) : Z5.normSq2 x = Z5.realPart2 (x * Z5.conj x) := rfl
private theorem Z5.normSq2_zero : Z5.normSq2 Z5.zero = ZSqrt5.zero := rfl
private theorem Z5.normSq2_conj (x : Z5) : Z5.normSq2 (Z5.conj x) = Z5.normSq2 x := by
  rw [Z5.normSq2_eq_rp, Z5.normSq2_eq_rp, Z5.conj_conj, Z5.mul_comm]

private theorem zsqrt5_ofInt_mul_assoc (c : Int) (x y : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.ofInt c) (ZSqrt5.mul x y) = ZSqrt5.mul x (ZSqrt5.mul (ZSqrt5.ofInt c) y) := by
  rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind

private theorem zsqrt5_mul_zero_ofInt (c : Int) (x : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.ofInt c) (ZSqrt5.mul (ZSqrt5.ofInt 0) x) = ZSqrt5.ofInt 0 := by
  rcases x with ⟨_, _⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> omega

private theorem gt_alg_u3_1 (d nu q : Int) : (2 * nu + 4 * d * 1) * (q * q) = d * (2 * q * (2 * q)) + 2 * nu * (q * q) := by grind
private theorem gt_alg_u3_0 (d nu q : Int) : (2 * nu + 4 * d * 0) * (q * q) = nu * q * (2 * q) := by grind
private theorem gt_alg_u3_lowL (N nu q : Int) : 4 * N * (nu * q) = 4 * nu * N * q := by grind
private theorem gt_alg_u3_lowR (N d u : Int) : 4 * N * (d * u) = d * (4 * N * u) := by grind
private theorem gt_alg_u3_diff (d s nu N q : Int) :
    (4 * d * s - 2 * nu * N) * q = (2 * nu * N + 4 * d * s) * q - 4 * nu * N * q := by grind
private theorem gt_alg_u3_2d2 (d : Int) : 2 * d * d = 2 * d ^ 2 := by grind
private theorem gt_alg_u3_L2 (nu q r : Int) : nu * q * (nu * r) = nu ^ 2 * (q * r) := by grind
private theorem gt_alg_u3_R2 (nu q d s : Int) : nu * q * (2 * d * s) = 2 * d * (nu * q * s) := by grind
private theorem gt_alg_u3_sq (c : Int) (z : ZSqrt5) :
    ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt c) z) (ZSqrt5.mul (ZSqrt5.ofInt c) z) =
    ZSqrt5.mul (ZSqrt5.ofInt (c * c)) (ZSqrt5.mul z z) := by
  rcases z with ⟨_, _⟩; unfold ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
private theorem gt_alg_u3_16 (d : Int) : (2 * d ^ 2) * (2 * d ^ 2) * ((2 * d ^ 2) * (2 * d ^ 2)) = 16 * d ^ 8 := by grind
private theorem gt_alg_u3_l12 (nu p q : Int) (h : p * q = (p * p) * (p * p)) :
    (nu ^ 8 * p) * q = (nu ^ 2 * p) * (nu ^ 2 * p) * ((nu ^ 2 * p) * (nu ^ 2 * p)) := by rw [Int.mul_assoc, h]; grind
private theorem gt_alg_u3_r12 (d e q : Int) : (256 * d ^ 8 * e) * q = 16 * d ^ 8 * (16 * q * e) := by grind
private theorem gt_alg_pig_step (k g : Int) : (k + 1) * g = g + k * g := by grind

/-- A symmetric `n × n` matrix over `𝔽₅`. -/
def IsSymMatrix (n : Nat) (M : Fin n → Fin n → Fin 5) : Prop :=
  ∀ i j : Fin n, M i j = M j i

/-- Bilinear pairing `B_M(x, y) = ∑_{i, j} M_{i,j} x_i y_j` in `Nat` (evaluated mod 5). -/
def evalBilin (n : Nat) (M : Fin n → Fin n → Fin 5) (x y : Fin (5 ^ n)) : Nat :=
  sumFin n (fun i => sumFin n (fun j => (M i j).val * (f5Decode n x i).val * (f5Decode n y j).val))

/-- Quadratic form `Q_M(x) = B_M(x, x) = ∑_{i, j} M_{i,j} x_i x_j` in `Nat` (evaluated mod 5). -/
def evalQuad (n : Nat) (M : Fin n → Fin n → Fin 5) (x : Fin (5 ^ n)) : Nat :=
  evalBilin n M x x

/-- Row `i` of matrix `M` encoded as a vector in `𝔽₅ⁿ`. -/
def matRow (n : Nat) (M : Fin n → Fin n → Fin 5) (i : Fin n) : Fin (5 ^ n) :=
  f5Encode n (fun j => M i j)

/-- List of all `n` row vectors of `M` in `𝔽₅ⁿ`. -/
def matRows (n : Nat) (M : Fin n → Fin n → Fin 5) : List (Fin (5 ^ n)) :=
  (List.finRange n).map (matRow n M)

/-- Matrix-vector product `M * h` in `𝔽₅ⁿ`: `(M h)_i = (row_i · h) mod 5`. -/
def f5MatVec (n : Nat) (M : Fin n → Fin n → Fin 5) (h : Fin (5 ^ n)) : Fin (5 ^ n) :=
  f5Encode n (fun i => ⟨f5Dot n (matRow n M i) h % 5, Nat.mod_lt _ (by decide)⟩)

/-- Helper congruence for modular sums over lists. -/
private theorem sumNat_mod5_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x % 5 = g x % 5) :
    sumNat l f % 5 = sumNat l g % 5 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat]
    rw [Nat.add_mod, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)),
        ← Nat.add_mod]

theorem f5Decode_matRow (n : Nat) (M : Fin n → Fin n → Fin 5) (i j : Fin n) :
    f5Decode n (matRow n M i) j = M i j := by
  unfold matRow; exact f5Decode_f5Encode n (fun j => M i j) j

theorem f5Decode_matVec (n : Nat) (M : Fin n → Fin n → Fin 5) (h : Fin (5 ^ n)) (i : Fin n) :
    (f5Decode n (f5MatVec n M h) i).val = f5Dot n (matRow n M i) h % 5 := by
  unfold f5MatVec; rw [f5Decode_f5Encode]

/-- Exact link between `evalBilin` and `f5Dot` with `f5MatVec`:
    `B_M(x, y) ≡ x · (M y) (mod 5)`. -/
theorem evalBilin_mod5_eq_dot_matVec (n : Nat) (M : Fin n → Fin n → Fin 5) (x y : Fin (5 ^ n)) :
    evalBilin n M x y % 5 = f5Dot n x (f5MatVec n M y) % 5 := by
  unfold evalBilin f5Dot sumFin
  refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
  rw [f5Decode_matVec]
  have hrow : f5Dot n (matRow n M i) y =
      sumNat (List.finRange n) (fun j => (M i j).val * (f5Decode n y j).val) := by
    unfold f5Dot sumFin
    exact sumNat_congr _ (fun j _ => by rw [f5Decode_matRow])
  rw [hrow, Nat.mul_mod ((f5Decode n x i).val), Nat.mod_mod, ← Nat.mul_mod, ← sumNat_mul_left]
  refine congrArg (· % 5) (sumNat_congr _ (fun j _ => ?_))
  have h1 : (M i j).val * (f5Decode n x i).val * (f5Decode n y j).val =
      (f5Decode n x i).val * ((M i j).val * (f5Decode n y j).val) := by
    rw [Nat.mul_comm (M i j).val, Nat.mul_assoc]
  exact h1

/-- Symmetry of `evalBilin` for symmetric matrices `M`. -/
theorem evalBilin_symm (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x y : Fin (5 ^ n)) :
    evalBilin n M x y = evalBilin n M y x := by
  unfold evalBilin sumFin
  rw [sumNat_swap]
  refine sumNat_congr _ (fun j _ => sumNat_congr _ (fun i _ => ?_))
  rw [hM i j]
  rw [Nat.mul_assoc, Nat.mul_comm (f5Decode n x i).val, ← Nat.mul_assoc]

/-- Right-additivity of `evalBilin` mod 5. -/
theorem evalBilin_add_right (n : Nat) (M : Fin n → Fin n → Fin 5) (x y z : Fin (5 ^ n)) :
    evalBilin n M x (f5Add n y z) % 5 = (evalBilin n M x y + evalBilin n M x z) % 5 := by
  unfold evalBilin sumFin
  rw [← sumNat_add]
  refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
  rw [← sumNat_add]
  refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
  rw [f5Decode_add, Nat.mul_mod ((M i j).val * (f5Decode n x i).val), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_add]

/-- Left-additivity of `evalBilin` mod 5. -/
theorem evalBilin_add_left (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x y z : Fin (5 ^ n)) :
    evalBilin n M (f5Add n x y) z % 5 = (evalBilin n M x z + evalBilin n M y z) % 5 := by
  rw [evalBilin_symm n M hM (f5Add n x y) z, evalBilin_add_right,
      evalBilin_symm n M hM z x, evalBilin_symm n M hM z y]

/-- Right scalar multiplication of `evalBilin` mod 5. -/
theorem evalBilin_smul_right (n : Nat) (M : Fin n → Fin n → Fin 5) (c : Fin 5) (x y : Fin (5 ^ n)) :
    evalBilin n M x (f5SMul n c y) % 5 = (c.val * evalBilin n M x y) % 5 := by
  unfold evalBilin sumFin
  rw [← sumNat_mul_left]
  refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
  rw [← sumNat_mul_left]
  refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
  rw [f5Decode_smul, Nat.mul_mod ((M i j).val * (f5Decode n x i).val), Nat.mod_mod, ← Nat.mul_mod]
  congr 1
  rw [← Nat.mul_assoc, Nat.mul_comm _ c.val, Nat.mul_assoc]

/-- Left scalar multiplication of `evalBilin` mod 5. -/
theorem evalBilin_smul_left (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (c : Fin 5) (x y : Fin (5 ^ n)) :
    evalBilin n M (f5SMul n c x) y % 5 = (c.val * evalBilin n M x y) % 5 := by
  rw [evalBilin_symm n M hM (f5SMul n c x) y, evalBilin_smul_right, evalBilin_symm n M hM y x]

/-- **Exact Quadratic Polarization Identity on `𝔽₅ⁿ`**:
    `Q_M(x + y) ≡ Q_M(x) + 2 B_M(x, y) + Q_M(y) (mod 5)`. -/
theorem evalQuad_add (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x y : Fin (5 ^ n)) :
    evalQuad n M (f5Add n x y) % 5 =
    (evalQuad n M x + 2 * evalBilin n M x y + evalQuad n M y) % 5 := by
  unfold evalQuad
  rw [evalBilin_add_left n M hM x y (f5Add n x y), Nat.add_mod,
      evalBilin_add_right n M x x y, evalBilin_add_right n M y x y,
      evalBilin_symm n M hM y x]
  have h1 : ((evalBilin n M x x + evalBilin n M x y) % 5 + (evalBilin n M x y + evalBilin n M y y) % 5) % 5 =
      (evalBilin n M x x + evalBilin n M x y + (evalBilin n M x y + evalBilin n M y y)) % 5 := by
    rw [← Nat.add_mod]
  rw [h1]; congr 1; omega

/-- **Exact Quadratic Scaling on `𝔽₅ⁿ`**: `Q_M(c • x) ≡ c² Q_M(x) (mod 5)`. -/
theorem evalQuad_smul (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (c : Fin 5) (x : Fin (5 ^ n)) :
    evalQuad n M (f5SMul n c x) % 5 = (c.val * c.val * evalQuad n M x) % 5 := by
  unfold evalQuad
  rw [evalBilin_smul_left n M hM]
  have h1 : (c.val * evalBilin n M x (f5SMul n c x)) % 5 =
      (c.val * (c.val * evalBilin n M x x)) % 5 := by
    rw [Nat.mul_mod c.val, evalBilin_smul_right, ← Nat.mul_mod]
  rw [h1, ← Nat.mul_assoc]

/-- **Exact Quadratic 2nd Finite-Difference Identity on `𝔽₅ⁿ`**:
    `Q(x+a+b) - Q(x+a) - Q(x+b) + Q(x) ≡ 2 B(a, b) (mod 5)`. -/
theorem evalQuad_second_diff (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x a b : Fin (5 ^ n)) :
    (evalQuad n M (f5Add n (f5Add n x a) b) + 4 * evalQuad n M (f5Add n x a) +
      4 * evalQuad n M (f5Add n x b) + evalQuad n M x) % 5 =
    (2 * evalBilin n M a b) % 5 := by
  have hxa := evalQuad_add n M hM x a
  have hxb := evalQuad_add n M hM x b
  have hxab : evalQuad n M (f5Add n (f5Add n x a) b) % 5 =
      (evalQuad n M (f5Add n x a) + 2 * evalBilin n M (f5Add n x a) b + evalQuad n M b) % 5 :=
    evalQuad_add n M hM (f5Add n x a) b
  have hb := evalBilin_add_left n M hM x a b
  have h1 : (evalQuad n M (f5Add n (f5Add n x a) b) + 4 * evalQuad n M (f5Add n x a) +
      4 * evalQuad n M (f5Add n x b) + evalQuad n M x) % 5 =
      (evalQuad n M (f5Add n (f5Add n x a) b) % 5 + 4 * (evalQuad n M (f5Add n x a) % 5) +
       4 * (evalQuad n M (f5Add n x b) % 5) + evalQuad n M x) % 5 := by
    have p1 := Nat.mod_lt (evalQuad n M (f5Add n (f5Add n x a) b)) (by decide : 0 < 5)
    have p2 := Nat.mod_lt (evalQuad n M (f5Add n x a)) (by decide : 0 < 5)
    have p3 := Nat.mod_lt (evalQuad n M (f5Add n x b)) (by decide : 0 < 5)
    omega
  rw [h1, hxab]
  have h2 : ((evalQuad n M (f5Add n x a) + 2 * evalBilin n M (f5Add n x a) b + evalQuad n M b) % 5 +
      4 * (evalQuad n M (f5Add n x a) % 5) + 4 * (evalQuad n M (f5Add n x b) % 5) + evalQuad n M x) % 5 =
      (evalQuad n M (f5Add n x a) % 5 + 2 * (evalBilin n M (f5Add n x a) b % 5) + evalQuad n M b +
       4 * (evalQuad n M (f5Add n x a) % 5) + 4 * (evalQuad n M (f5Add n x b) % 5) + evalQuad n M x) % 5 := by
    omega
  rw [h2, hxa, hxb, hb]
  omega

/-- **Exact 4-AP 3rd Finite-Difference Annihilation (`Δ_d^3 Q ≡ 0 mod 5`)**:
    For EVERY symmetric quadratic form `Q_M` on `𝔽₅ⁿ` and EVERY `(x, d)`:
      `Q(x) + 2 Q(x+d) + 3 Q(x+2d) + 4 Q(x+3d) ≡ 0 (mod 5)`!
    Equivalently, `Q(x+3d) ≡ Q(x) + 2 Q(x+d) + 3 Q(x+2d) (mod 5)` — forcing the 4th term
    of every 4-AP onto the quadratic manifold (exact `5^{+d_2}` enhancement!). -/
theorem evalQuad_third_diff_ap4 (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x d : Fin (5 ^ n)) :
    (evalQuad n M x +
      2 * evalQuad n M (f5Add n x d) +
      3 * evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
      4 * evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d))) % 5 = 0 := by
  have h1 := evalQuad_add n M hM x d
  have h2 : evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5 =
      (evalQuad n M x + 4 * evalBilin n M x d + 4 * evalQuad n M d) % 5 := by
    rw [evalQuad_add n M hM]
    have hb2 := evalBilin_smul_right n M ⟨2, by decide⟩ x d
    have hq2 := evalQuad_smul n M hM ⟨2, by decide⟩ d
    have hstep : (evalQuad n M x + 2 * evalBilin n M x (f5SMul n ⟨2, by decide⟩ d) +
        evalQuad n M (f5SMul n ⟨2, by decide⟩ d)) % 5 =
      (evalQuad n M x + 2 * (evalBilin n M x (f5SMul n ⟨2, by decide⟩ d) % 5) +
        evalQuad n M (f5SMul n ⟨2, by decide⟩ d) % 5) % 5 := by omega
    rw [hstep, hb2, hq2]; dsimp only; omega
  have h3 : evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) % 5 =
      (evalQuad n M x + evalBilin n M x d + 4 * evalQuad n M d) % 5 := by
    rw [evalQuad_add n M hM]
    have hb3 := evalBilin_smul_right n M ⟨3, by decide⟩ x d
    have hq3 := evalQuad_smul n M hM ⟨3, by decide⟩ d
    have hstep : (evalQuad n M x + 2 * evalBilin n M x (f5SMul n ⟨3, by decide⟩ d) +
        evalQuad n M (f5SMul n ⟨3, by decide⟩ d)) % 5 =
      (evalQuad n M x + 2 * (evalBilin n M x (f5SMul n ⟨3, by decide⟩ d) % 5) +
        evalQuad n M (f5SMul n ⟨3, by decide⟩ d) % 5) % 5 := by omega
    rw [hstep, hb3, hq3]; dsimp only; omega
  have hmod : (evalQuad n M x + 2 * evalQuad n M (f5Add n x d) +
      3 * evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
      4 * evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d))) % 5 =
      (evalQuad n M x + 2 * (evalQuad n M (f5Add n x d) % 5) +
       3 * (evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5) +
       4 * (evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) % 5)) % 5 := by omega
  rw [hmod, h1, h2, h3]; omega

/-- Equivalent closed form for the 4th term of a 4-AP:
    `Q(x+3d) ≡ Q(x) + 2 Q(x+d) + 3 Q(x+2d) (mod 5)`. -/
theorem evalQuad_ap4_fourth_term (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x d : Fin (5 ^ n)) :
    evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) % 5 =
    (evalQuad n M x + 2 * evalQuad n M (f5Add n x d) +
      3 * evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d))) % 5 := by
  have h := evalQuad_third_diff_ap4 n M hM x d
  omega

/-- Row basis of `M`: maximal `𝔽₅`-linearly independent subset of `matRows n M`. -/
def rowBasis (n : Nat) (M : Fin n → Fin n → Fin 5) : List (Fin (5 ^ n)) :=
  greedyBasisF5 n (fun _ => true) (matRows n M)

/-- Exact rank of symmetric matrix `M` over `𝔽₅`. -/
def matRank (n : Nat) (M : Fin n → Fin n → Fin 5) : Nat :=
  (rowBasis n M).length

theorem rowBasis_linIndep (n : Nat) (M : Fin n → Fin n → Fin 5) :
    f5LinIndep n (rowBasis n M) :=
  (greedyBasisF5_props n (fun _ => true) (matRows n M)).1

theorem rowBasis_subset_rows (n : Nat) (M : Fin n → Fin n → Fin 5) :
    ∀ v ∈ rowBasis n M, v ∈ matRows n M := by
  have haux : ∀ xs : List (Fin (5 ^ n)), ∀ v ∈ greedyBasisF5 n (fun _ => true) xs, v ∈ xs := by
    intro xs; induction xs with
    | nil => intro v hv; cases hv
    | cons r rs ih =>
      intro v hv; simp only [greedyBasisF5] at hv
      cases hc : (true && !inSpanF5 n (greedyBasisF5 n (fun _ => true) rs) r)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hv
        exact List.mem_cons_of_mem r (ih v hv)
      · simp only [hc, ↓reduceIte] at hv
        cases hv with
        | head => exact List.mem_cons_self ..
        | tail _ h' => exact List.mem_cons_of_mem r (ih v h')
  exact haux (matRows n M)

theorem rowBasis_spans_rows (n : Nat) (M : Fin n → Fin n → Fin 5) (i : Fin n) :
    inSpanF5 n (rowBasis n M) (matRow n M i) = true :=
  (greedyBasisF5_props n (fun _ => true) (matRows n M)).2.2
    (matRow n M i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) rfl

theorem f5MatVec_eq_zero_iff_inSubspace_rowBasis (n : Nat) (M : Fin n → Fin n → Fin 5)
    (h : Fin (5 ^ n)) :
    f5MatVec n M h = f5Zero n ↔ inSubspace n (rowBasis n M) h = true := by
  constructor
  · intro hz
    unfold inSubspace
    refine List.all_eq_true.mpr (fun v hv => decide_eq_true ?_)
    have hvrow := rowBasis_subset_rows n M v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvrow
    have hi := congrArg (fun z => (f5Decode n z i).val) hz
    rw [f5Decode_matVec, f5Decode_zero] at hi
    exact hi
  · intro hsub
    apply f5_ext; intro i; apply Fin.ext
    rw [f5Decode_matVec, f5Decode_zero]
    obtain ⟨cs, hlen, heq⟩ := (inSpanF5_iff n (rowBasis n M) (matRow n M i)).mp (rowBasis_spans_rows n M i)
    rw [← heq]
    have haux : ∀ (L : List (Fin (5 ^ n))) (ds : List (Fin 5)),
        ds.length = L.length → inSubspace n L h = true → f5Dot n (f5LinComb n L ds) h % 5 = 0 := by
      intro L; induction L with
      | nil => intro ds _ _; simp [f5LinComb, f5Dot_zero_left]
      | cons r rs ih =>
        intro ds hdl hs; cases ds with
        | nil => simp at hdl
        | cons d dt =>
          simp only [List.length_cons] at hdl
          simp only [inSubspace, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
          simp only [f5LinComb]
          rw [f5Dot_add_left, Nat.add_mod, f5Dot_smul_left, Nat.mul_mod, hs.1,
              ih dt (by omega) hs.2]; simp
    exact haux (rowBasis n M) cs hlen hsub

/-- Every element in `ker(M)` has `Q_M(h) ≡ 0 (mod 5)` and `B_M(x, h) ≡ 0 (mod 5)`. -/
theorem evalBilin_zero_of_inKer (n : Nat) (M : Fin n → Fin n → Fin 5)
    (x h : Fin (5 ^ n)) (hker : inSubspace n (rowBasis n M) h = true) :
    evalBilin n M x h % 5 = 0 := by
  rw [evalBilin_mod5_eq_dot_matVec]
  have hz : f5MatVec n M h = f5Zero n := (f5MatVec_eq_zero_iff_inSubspace_rowBasis n M h).mpr hker
  rw [hz, f5Dot_zero_right]

theorem evalQuad_zero_of_inKer (n : Nat) (M : Fin n → Fin n → Fin 5)
    (h : Fin (5 ^ n)) (hker : inSubspace n (rowBasis n M) h = true) :
    evalQuad n M h % 5 = 0 :=
  evalBilin_zero_of_inKer n M h h hker

/-- Exact kernel size identity: `5 ^ (matRank n M) * |ker(M)| = 5 ^ n`. -/
theorem matKer_card_eq (n : Nat) (M : Fin n → Fin n → Fin 5) :
    5 ^ matRank n M * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) = 5 ^ n :=
  subspace_card_eq_of_linIndep n (rowBasis n M) (rowBasis_linIndep n M)

/-! ### Section 2: Exact Quadratic Gauss Sum Identity & Bias–Rank Theorem on `𝔽₅ⁿ` -/

/-- Exact `Z5` quadratic Gauss sum `S(M, r) = ∑_{x ∈ 𝔽₅ⁿ} ζ₅^{Q_M(x) + r · x}`. -/
def quadGaussSum (n : Nat) (M : Fin n → Fin n → Fin 5) (r : Fin (5 ^ n)) : Z5 :=
  Z5.sumList (List.finRange (5 ^ n)) (fun x => Z5.zeta (evalQuad n M x + f5Dot n r x))

/-- **Exact Closed-Form Quadratic Gauss Sum Norm Identity (`f5_quad_form_exact_normSq2`)**:
    For EVERY `n`, EVERY symmetric matrix `M` over `𝔽₅ⁿ`, and EVERY linear shift `r ∈ 𝔽₅ⁿ`:
      `normSq2 (quadGaussSum n M r) = 2 * 5^n * |ker(M)|`  if `r ∈ rowSpace(M)`,
      `normSq2 (quadGaussSum n M r) = 0`                   if `r ∉ rowSpace(M)`! -/
theorem f5_quad_form_exact_normSq2 (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (r : Fin (5 ^ n)) :
    Z5.normSq2 (quadGaussSum n M r) =
    if inSpanF5 n (rowBasis n M) r then
      ZSqrt5.ofInt (2 * ((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) : Int))
    else ZSqrt5.zero := by
  -- Step 1: Exact Weyl squaring in Z5: S * conj(S) = 5^n * ∑_{h ∈ ker(M)} χ_r(h)!
  have hmul : quadGaussSum n M r * Z5.conj (quadGaussSum n M r) =
      Z5.ofInt ((5 ^ n : Nat) : Int) *
        fourierF5 n (fun h => (subspaceInd n (rowBasis n M) h : Int)) (f5Neg n r) := by
    unfold quadGaussSum
    rw [Z5.sumList_conj, ← Z5.sumList_mul_right]
    have hstep1 :
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.zeta (evalQuad n M x + f5Dot n r x) *
            Z5.sumList (List.finRange (5 ^ n)) (fun y => Z5.conj (Z5.zeta (evalQuad n M y + f5Dot n r y)))) =
        Z5.sumList (List.finRange (5 ^ n)) (fun y =>
          Z5.sumList (List.finRange (5 ^ n)) (fun h =>
            Z5.zeta (evalQuad n M h + f5Dot n r h) *
              f5Char n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M h)) y)) := by
      have hre1 : ∀ x : Fin (5 ^ n),
          Z5.zeta (evalQuad n M x + f5Dot n r x) *
            Z5.sumList (List.finRange (5 ^ n)) (fun y => Z5.conj (Z5.zeta (evalQuad n M y + f5Dot n r y))) =
          Z5.sumList (List.finRange (5 ^ n)) (fun y =>
            Z5.zeta (evalQuad n M x + f5Dot n r x) * Z5.conj (Z5.zeta (evalQuad n M y + f5Dot n r y))) :=
        fun x => (Z5.sumList_mul_left _ _ _).symm
      rw [Z5.sumList_congr _ (fun x _ => hre1 x), Z5.sumList_swap]
      refine Z5.sumList_congr _ (fun y _ => ?_)
      -- Change variables x = y + h!
      have hbij := Z5.sumList_eq_of_bijection
        (fun h : Fin (5 ^ n) => f5Add n y h)
        (fun x : Fin (5 ^ n) => (f5Group n).sub x y)
        (fun h => by
          show (f5Group n).sub ((f5Group n).add y h) y = h
          rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right h y)
        (fun x => by
          show (f5Group n).add y ((f5Group n).sub x y) = x
          rw [(f5Group n).add_comm]; exact (f5Group n).neg_add_cancel_right x y)
        (fun x => Z5.zeta (evalQuad n M x + f5Dot n r x) * Z5.conj (Z5.zeta (evalQuad n M y + f5Dot n r y)))
      rw [← hbij]
      refine Z5.sumList_congr _ (fun h _ => ?_)
      rw [Z5.conj_zeta, ← Z5.zeta_add]
      unfold f5Char; rw [← Z5.zeta_add, ← Z5.zeta_mod (_ + (5 - _)), ← Z5.zeta_mod (_ + f5Dot _ _ _)]
      congr 1
      have hqa := evalQuad_add n M hM y h
      have hda := f5Dot_add_right n r y h
      have hsm := f5Dot_smul_left n ⟨2, by decide⟩ (f5MatVec n M h) y
      have hbm := evalBilin_mod5_eq_dot_matVec n M y h
      rw [f5Dot_comm n (f5MatVec n M h) y] at hsm
      have hbm' : evalBilin n M y h % 5 = f5Dot n y (f5MatVec n M h) % 5 := hbm
      have h5lt : (evalQuad n M y + f5Dot n r y) % 5 < 5 := Nat.mod_lt _ (by decide)
      have hL : (evalQuad n M (f5Add n y h) + f5Dot n r (f5Add n y h) + (5 - (evalQuad n M y + f5Dot n r y) % 5)) % 5 =
          (evalQuad n M (f5Add n y h) % 5 + f5Dot n r (f5Add n y h) % 5 + (5 - (evalQuad n M y + f5Dot n r y) % 5)) % 5 := by
        omega
      have hR : (evalQuad n M h + f5Dot n r h + f5Dot n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M h)) y) % 5 =
          (evalQuad n M h + f5Dot n r h + f5Dot n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M h)) y % 5) % 5 := by
        omega
      rw [hL, hR, hqa, hda, hsm]; dsimp only
      omega
    rw [hstep1, Z5.sumList_swap]
    have hinner : ∀ h : Fin (5 ^ n),
        Z5.sumList (List.finRange (5 ^ n)) (fun y =>
          Z5.zeta (evalQuad n M h + f5Dot n r h) *
            f5Char n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M h)) y) =
        Z5.ofInt ((5 ^ n : Nat) : Int) *
          (Z5.ofInt (subspaceInd n (rowBasis n M) h : Int) * Z5.conj (f5Char n (f5Neg n r) h)) := by
      intro h
      rw [Z5.sumList_mul_left, f5_char_orthog]
      have h2zero : f5SMul n ⟨2, by decide⟩ (f5MatVec n M h) = f5Zero n ↔
          inSubspace n (rowBasis n M) h = true := by
        rw [← f5MatVec_eq_zero_iff_inSubspace_rowBasis]
        constructor
        · intro hz; apply f5_ext; intro i; apply Fin.ext
          have hi := congrArg (fun z => (f5Decode n z i).val) hz
          rw [f5Decode_smul, f5Decode_zero] at hi
          have hlt := (f5Decode n (f5MatVec n M h) i).isLt
          rw [f5Decode_zero]; dsimp only at hi; omega
        · intro hz; rw [hz]; exact f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
      unfold subspaceInd
      cases hker : inSubspace n (rowBasis n M) h with
      | true =>
        have h2z : f5SMul n ⟨2, by decide⟩ (f5MatVec n M h) = f5Zero n := h2zero.mpr hker
        simp only [h2z, ↓reduceIte, Int.ofNat_one]
        have h1z : Z5.ofInt 1 = Z5.one := rfl
        rw [h1z, Z5.z5one_mul, Z5.mul_comm]
        congr 1
        have hq0 : evalQuad n M h % 5 = 0 := evalQuad_zero_of_inKer n M h hker
        have hch : Z5.conj (f5Char n (f5Neg n r) h) = f5Char n r h := by
          rw [f5Char_comm n (f5Neg n r) h, f5Char_neg_right, Z5.conj_conj, f5Char_comm]
        rw [hch]; unfold f5Char
        rw [← Z5.zeta_mod (evalQuad n M h + f5Dot n r h), ← Z5.zeta_mod (f5Dot n r h)]
        congr 1; omega
      | false =>
        have h2nz : f5SMul n ⟨2, by decide⟩ (f5MatVec n M h) ≠ f5Zero n := by
          intro hz; have := h2zero.mp hz; rw [hker] at this; cases this
        simp only [h2nz, Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero]
        have h0z : Z5.ofInt 0 = Z5.zero := rfl
        rw [h0z, Z5.mul_z5zero, Z5.z5zero_mul, Z5.mul_z5zero]
    rw [Z5.sumList_congr _ (fun h _ => hinner h), Z5.sumList_mul_left]
    rfl
  -- Step 2: Evaluate fourierF5 of ker(M) at (-r) via fourierF5_subspace!
  have hspan_neg : inSpanF5 n (rowBasis n M) (f5Neg n r) = inSpanF5 n (rowBasis n M) r := by
    have himp : ∀ u : Fin (5 ^ n), inSpanF5 n (rowBasis n M) u = true →
        inSpanF5 n (rowBasis n M) (f5Neg n u) = true := by
      intro u hu
      obtain ⟨cs, hlen, heq⟩ := (inSpanF5_iff n _ u).mp hu
      have h4u : f5Neg n u = f5SMul n ⟨4, by decide⟩ u := f5_ext fun i => Fin.ext (by
        rw [f5Decode_neg, f5Decode_smul]; dsimp only; have := (f5Decode n u i).isLt; omega)
      refine (inSpanF5_iff n _ _).mpr ⟨cs.map (fun a => ⟨(4 * a.val) % 5, Nat.mod_lt _ (by decide)⟩),
        by simp [hlen], ?_⟩
      rw [← f5LinComb_smul n ⟨4, by decide⟩ _ cs hlen, heq, h4u]
    cases hs : inSpanF5 n (rowBasis n M) r with
    | true => exact himp r hs
    | false =>
      cases hsn : inSpanF5 n (rowBasis n M) (f5Neg n r) with
      | false => rfl
      | true =>
        have hnn := himp (f5Neg n r) hsn
        have hneg2 : f5Neg n (f5Neg n r) = r := (f5Group n).neg_neg r
        rw [hneg2, hs] at hnn; cases hnn
  rw [fourierF5_subspace n (rowBasis n M) (rowBasis_linIndep n M) (f5Neg n r), hspan_neg] at hmul
  rw [Z5.normSq2_eq_rp, hmul]
  cases hsp : inSpanF5 n (rowBasis n M) r with
  | true =>
    simp only [↓reduceIte, Z5.ofInt_mul, Z5.realPart2_ofInt, ← Int.mul_assoc]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Z5.mul_z5zero]; rfl

/-- **Exact Quadratic Bias–Rank Theorem over `𝔽₅ⁿ` (`f5_quad_form_bias_rank`)**:
    For EVERY symmetric matrix `M` over `𝔽₅ⁿ` and EVERY linear shift `r ∈ 𝔽₅ⁿ`:
      `5 ^ (matRank n M) * normSq2 (quadGaussSum n M r) ≤ 2 * 5^(2n)`!
    (i.e. `|S(M, r)| ≤ 5^{n - rank(M)/2}` with zero floating-point error!) -/
theorem f5_quad_form_bias_rank (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (r : Fin (5 ^ n)) :
    ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ matRank n M : Nat) : Int)) (Z5.normSq2 (quadGaussSum n M r)))
      (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
  rw [f5_quad_form_exact_normSq2 n M hM r]
  cases hsp : inSpanF5 n (rowBasis n M) r with
  | true =>
    simp only [↓reduceIte, ZSqrt5.mul_ofInt_ofInt]
    apply ZSqrt5.ofInt_le_ofInt_iff.mpr
    have hker := matKer_card_eq n M
    have h2n : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by rw [Nat.two_mul, Nat.pow_add]
    have hcast : ((5 ^ matRank n M : Nat) : Int) *
        (2 * ((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) : Int)) =
        2 * ((5 ^ (2 * n) : Nat) : Int) := by
      have h1 : 5 ^ matRank n M * (2 * 5 ^ n * sumFin (5 ^ n) (subspaceInd n (rowBasis n M))) =
          2 * 5 ^ (2 * n) := by
        rw [h2n]
        calc 5 ^ matRank n M * (2 * 5 ^ n * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)))
            = 2 * 5 ^ n * (5 ^ matRank n M * sumFin (5 ^ n) (subspaceInd n (rowBasis n M))) := by
              rw [Nat.mul_comm (5 ^ matRank n M), Nat.mul_assoc, Nat.mul_comm (sumFin _ _), ← Nat.mul_assoc]
          _ = 2 * 5 ^ n * 5 ^ n := by rw [hker]
          _ = 2 * (5 ^ n * 5 ^ n) := Nat.mul_assoc _ _ _
      have h2 := congrArg (fun k : Nat => (k : Int)) h1
      simp only [Int.natCast_mul] at h2; exact h2
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ matRank n M : Nat) : Int)) ZSqrt5.zero = ZSqrt5.ofInt 0 := by
      unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
    rw [hz]
    exact ZSqrt5.ofInt_le_ofInt_iff.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))

/-- Monotonicity corollary: if `rk ≤ matRank n M`, then `5 ^ rk * normSq2(S(M, r)) ≤ 2 * 5^(2n)`. -/
theorem f5_quad_form_bias_of_rank_ge (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (r : Fin (5 ^ n)) (rk : Nat) (hrk : rk ≤ matRank n M) :
    ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ rk : Nat) : Int)) (Z5.normSq2 (quadGaussSum n M r)))
      (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
  have hpow : ((5 ^ rk : Nat) : Int) ≤ ((5 ^ matRank n M : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hrk)
  have h1 : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ rk : Nat) : Int)) (Z5.normSq2 (quadGaussSum n M r)))
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ matRank n M : Nat) : Int)) (Z5.normSq2 (quadGaussSum n M r))) := by
    rw [ZSqrt5.mul_comm (ZSqrt5.ofInt ((5 ^ rk : Nat) : Int)),
        ZSqrt5.mul_comm (ZSqrt5.ofInt ((5 ^ matRank n M : Nat) : Int))]
    exact ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg _) (ZSqrt5.ofInt_le_ofInt_iff.mpr hpow)
  exact ZSqrt5.le_trans h1 (f5_quad_form_bias_rank n M hM r)

/-! ### Section 3: Linear-Cost Quadratic Factor Rank Regularization (`|L'| ≤ |L| + |Qs| · R`) -/

/-- Exact `𝔽₅`-linear combination of a list of `n × n` matrices over `𝔽₅`. -/
def matLinComb (n : Nat) :
    List (Fin n → Fin n → Fin 5) → List (Fin 5) → (Fin n → Fin n → Fin 5)
  | [], _ => fun _ _ => ⟨0, by decide⟩
  | _, [] => fun _ _ => ⟨0, by decide⟩
  | M :: Ms, c :: cs =>
    fun i j => ⟨(c.val * (M i j).val + (matLinComb n Ms cs i j).val) % 5, Nat.mod_lt _ (by decide)⟩

theorem isSymMatrix_matLinComb (n : Nat) :
    ∀ (Qs : List (Fin n → Fin n → Fin 5)) (cs : List (Fin 5)),
      (∀ M ∈ Qs, IsSymMatrix n M) → IsSymMatrix n (matLinComb n Qs cs)
  | [], _, _ => fun _ _ => rfl
  | _ :: _, [], _ => fun _ _ => rfl
  | M :: Ms, c :: cs, hsym => fun i j => by
    apply Fin.ext; dsimp only [matLinComb]
    rw [hsym M (List.mem_cons_self ..) i j,
        isSymMatrix_matLinComb n Ms cs (fun N hN => hsym N (List.mem_cons_of_mem M hN)) i j]

theorem evalQuad_matLinComb (n : Nat) :
    ∀ (Qs : List (Fin n → Fin n → Fin 5)) (cs : List (Fin 5)) (x : Fin (5 ^ n)),
      evalQuad n (matLinComb n Qs cs) x % 5 =
      (sumNat (List.zip cs Qs) (fun p => p.1.val * evalQuad n p.2 x)) % 5
  | [], cs, x => by
    unfold matLinComb evalQuad evalBilin sumFin
    have h0 : sumNat (List.finRange n) (fun i =>
        sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val)) = 0 := by
      have h1 : ∀ i, sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) = 0 := by
        intro i
        have h1' : sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) =
            sumNat (List.finRange n) (fun _ => 0) :=
          sumNat_congr _ (fun j _ => by dsimp only; simp)
        rw [h1', sumNat_const, Nat.mul_zero]
      rw [sumNat_congr _ (fun i _ => h1 i), sumNat_const, Nat.mul_zero]
    have hzip : List.zip cs ([] : List (Fin n → Fin n → Fin 5)) = [] := by cases cs <;> rfl
    rw [h0, hzip]; rfl
  | _ :: _, [], x => by
    unfold matLinComb evalQuad evalBilin sumFin
    have h0 : sumNat (List.finRange n) (fun i =>
        sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val)) = 0 := by
      have h1 : ∀ i, sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) = 0 := by
        intro i
        have h1' : sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) =
            sumNat (List.finRange n) (fun _ => 0) :=
          sumNat_congr _ (fun j _ => by dsimp only; simp)
        rw [h1', sumNat_const, Nat.mul_zero]
      rw [sumNat_congr _ (fun i _ => h1 i), sumNat_const, Nat.mul_zero]
    rw [h0]; rfl
  | M :: Ms, c :: cs, x => by
    simp only [List.zip_cons_cons, sumNat]
    have ih := evalQuad_matLinComb n Ms cs x
    have hstep : evalQuad n (matLinComb n (M :: Ms) (c :: cs)) x % 5 =
        (c.val * evalQuad n M x + evalQuad n (matLinComb n Ms cs) x) % 5 := by
      unfold evalQuad evalBilin sumFin
      rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
      rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
      have hMdef : (matLinComb n (M :: Ms) (c :: cs) i j).val =
          (c.val * (M i j).val + (matLinComb n Ms cs i j).val) % 5 := rfl
      rw [hMdef]
      have h1 : ((c.val * (M i j).val + (matLinComb n Ms cs i j).val) % 5 * (f5Decode n x i).val * (f5Decode n x j).val) % 5 =
          ((c.val * (M i j).val + (matLinComb n Ms cs i j).val) * ((f5Decode n x i).val * (f5Decode n x j).val)) % 5 := by
        rw [Nat.mul_assoc, Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, Nat.add_mul]
      congr 1
      have ha : c.val * (M i j).val * ((f5Decode n x i).val * (f5Decode n x j).val) =
          c.val * ((M i j).val * (f5Decode n x i).val * (f5Decode n x j).val) := by
        rw [Nat.mul_assoc c.val, Nat.mul_assoc (M i j).val]
      have hb : (matLinComb n Ms cs i j).val * ((f5Decode n x i).val * (f5Decode n x j).val) =
          (matLinComb n Ms cs i j).val * (f5Decode n x i).val * (f5Decode n x j).val :=
        (Nat.mul_assoc _ _ _).symm
      rw [ha, hb]
    rw [hstep, Nat.add_mod, ih, ← Nat.add_mod]

/-- Rank-`R` regularity of a list of symmetric quadratic forms `Qs`:
    EVERY nonzero `𝔽₅`-linear combination of `Qs` has rank `≥ R`. -/
def IsRankRegular (n : Nat) (Qs : List (Fin n → Fin n → Fin 5)) (R : Nat) : Prop :=
  ∀ cs ∈ allTuples5 Qs.length,
    cs ≠ List.replicate Qs.length ⟨0, by decide⟩ →
    R ≤ matRank n (matLinComb n Qs cs)

/-- Atom evaluation map of a quadratic factor `(L, Qs)` at `x ∈ 𝔽₅ⁿ`:
    pair of `Fin 5` lists `( (r · x mod 5)_{r ∈ L}, (Q(x) mod 5)_{Q ∈ Qs} )`. -/
def quadFactorEval (n : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5))
    (x : Fin (5 ^ n)) : List (Fin 5) × List (Fin 5) :=
  (L.map (fun r => ⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩),
   Qs.map (fun M => ⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩))

/-- Factor `(L', Qs')` refines `(L, Qs)` iff same `(L', Qs')`-atom implies same `(L, Qs)`-atom! -/
def QuadFactorRefines (n : Nat)
    (L' : List (Fin (5 ^ n))) (Qs' : List (Fin n → Fin n → Fin 5))
    (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5)) : Prop :=
  ∀ x y : Fin (5 ^ n),
    quadFactorEval n L' Qs' x = quadFactorEval n L' Qs' y →
    quadFactorEval n L Qs x = quadFactorEval n L Qs y

/-- Key refinement lemma: if `x` and `y` agree on all linear forms in `rowBasis n M`, then
    `Q_M(x) ≡ Q_M(y) (mod 5)`! -/
theorem evalQuad_eq_of_rowBasis_eq (n : Nat) (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M)
    (x y : Fin (5 ^ n))
    (hagree : ∀ r ∈ rowBasis n M, f5Dot n r x % 5 = f5Dot n r y % 5) :
    evalQuad n M x % 5 = evalQuad n M y % 5 := by
  let h := (f5Group n).sub x y
  have hker : inSubspace n (rowBasis n M) h = true := by
    unfold inSubspace
    refine List.all_eq_true.mpr (fun r hr => decide_eq_true ?_)
    have hsub : f5Dot n r h % 5 = (f5Dot n r x + f5Dot n r (f5Neg n y)) % 5 := f5Dot_add_right n r x (f5Neg n y)
    have hneg := f5Dot_neg_right n r y
    have hag := hagree r hr
    omega
  have hx : x = f5Add n y h := by
    show x = (f5Group n).add y ((f5Group n).sub x y)
    rw [(f5Group n).add_comm]; exact ((f5Group n).neg_add_cancel_right x y).symm
  rw [hx, evalQuad_add n M hM y h]
  have hbh := evalBilin_zero_of_inKer n M y h hker
  have hqh := evalQuad_zero_of_inKer n M h hker
  omega

/-- Remove index `j` from a list. -/
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: t, 0 => t
  | a :: t, k + 1 => a :: removeAt t k

private theorem removeAt_length {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → (removeAt l k).length + 1 = l.length
  | [], _, hk => by simp at hk
  | _ :: t, 0, _ => rfl
  | _ :: t, k + 1, hk => by
    simp only [List.length_cons, removeAt] at hk ⊢
    have ih := removeAt_length t k (by omega)
    omega

private theorem mem_removeAt_imp {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α), x ∈ removeAt l k → x ∈ l
  | [], _, _, h => by cases h
  | a :: t, 0, x, h => List.mem_cons_of_mem a h
  | a :: t, k + 1, x, h => by
    simp only [removeAt] at h
    cases h with
    | head => exact List.mem_cons_self ..
    | tail _ h' => exact List.mem_cons_of_mem a (mem_removeAt_imp t k x h')

private theorem sumNat_zip_split {α : Type} (f : Fin 5 → α → Nat) :
    ∀ (cs : List (Fin 5)) (Qs : List α) (k : Nat)
      (hl : cs.length = Qs.length) (hk : k < Qs.length),
      sumNat (List.zip cs Qs) (fun p => f p.1 p.2) =
      f (cs.get ⟨k, by omega⟩) (Qs.get ⟨k, hk⟩) +
      sumNat (List.zip (removeAt cs k) (removeAt Qs k)) (fun p => f p.1 p.2)
  | [], _, _, hl, hk => by simp at hl; omega
  | _ :: _, [], _, _, hk => by simp at hk
  | c :: cs, Q :: Qs, 0, _, _ => rfl
  | c :: cs, Q :: Qs, k + 1, hl, hk => by
    simp only [List.length_cons] at hl hk
    simp only [List.zip_cons_cons, sumNat, removeAt, List.get_eq_getElem, List.getElem_cons_succ]
    have ih := sumNat_zip_split f cs Qs k (by omega) (by omega)
    simp only [List.get_eq_getElem] at ih
    rw [ih]; omega

private theorem list_map_eq_iff {α β : Type} (l : List α) (g₁ g₂ : α → β) :
    l.map g₁ = l.map g₂ ↔ ∀ x ∈ l, g₁ x = g₂ x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.cons.injEq, ih]
    constructor
    · rintro ⟨ha, ht⟩ x hx; cases hx with | head => exact ha | tail _ h' => exact ht x h'
    · intro hall; exact ⟨hall a (List.mem_cons_self ..), fun x hx => hall x (List.mem_cons_of_mem a hx)⟩

/-- Helper: given any nonzero `cs` with `cs.length = Qs.length`, find an index `k` with `(cs.get k).val ≠ 0`. -/
private theorem exists_nonzero_idx :
    ∀ (cs : List (Fin 5)), cs ≠ List.replicate cs.length ⟨0, by decide⟩ →
      ∃ (k : Nat) (hk : k < cs.length), (cs.get ⟨k, hk⟩).val ≠ 0
  | [], hne => absurd rfl hne
  | c :: cs, hne => by
    by_cases hc : c.val ≠ 0
    · exact ⟨0, Nat.zero_lt_succ _, hc⟩
    · have hc0 : c = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
      have hcs_ne : cs ≠ List.replicate cs.length ⟨0, by decide⟩ := by
        intro heq; apply hne
        simp only [List.length_cons, List.replicate_succ]
        rw [hc0]; conv => lhs; rw [heq]
      obtain ⟨k, hk, hnz⟩ := exists_nonzero_idx cs hcs_ne
      exact ⟨k + 1, Nat.succ_lt_succ hk, hnz⟩

/-- **Theorem 2A — Linear-Cost Quadratic Factor Rank Regularization (`quad_factor_rank_regularize_f5`)**:
    For EVERY `n`, EVERY quadratic factor `(L, Qs)` of symmetric matrices, and EVERY rank target `R`:
    there exists a refinement `(L', Qs')` such that:
    1. Every `M ∈ Qs'` is symmetric (`IsSymMatrix n M`),
    2. `(L', Qs')` is **rank-`R` regular** (`IsRankRegular n Qs' R`),
    3. `Qs'.length ≤ Qs.length`,
    4. **Linear linear-form cost**: `L'.length ≤ L.length + Qs.length * R` (ZERO tower blowup!),
    5. **Exact refinement**: `QuadFactorRefines n L' Qs' L Qs`! -/
theorem quad_factor_rank_regularize_f5 (n : Nat) (R : Nat) :
    ∀ (d2 : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5)),
      Qs.length = d2 →
      (∀ M ∈ Qs, IsSymMatrix n M) →
      ∃ (L' : List (Fin (5 ^ n))) (Qs' : List (Fin n → Fin n → Fin 5)),
        (∀ M ∈ Qs', IsSymMatrix n M) ∧
        IsRankRegular n Qs' R ∧
        Qs'.length ≤ Qs.length ∧
        L'.length ≤ L.length + Qs.length * R ∧
        QuadFactorRefines n L' Qs' L Qs
  | 0, L, Qs, hlen, hsym => by
    refine ⟨L, Qs, hsym, ?_, Nat.le_refl _, by omega, fun _ _ h => h⟩
    intro cs hcs hne
    have hcslen := (allTuples5_mem_iff Qs.length cs).mp hcs
    rw [hlen] at hcslen
    cases cs with
    | nil => rw [hlen] at hne; exact absurd rfl hne
    | cons _ _ => simp at hcslen
  | d2 + 1, L, Qs, hlen, hsym => by
    -- Check decidably whether any nonzero cs ∈ allTuples5 Qs.length violates rank ≥ R!
    let badList := (allTuples5 Qs.length).filter (fun cs =>
      decide (cs ≠ List.replicate Qs.length ⟨0, by decide⟩) &&
      decide (matRank n (matLinComb n Qs cs) < R))
    cases hbad : badList with
    | nil =>
      refine ⟨L, Qs, hsym, ?_, Nat.le_refl _, by omega, fun _ _ h => h⟩
      intro cs hcs hne
      by_cases hge : R ≤ matRank n (matLinComb n Qs cs)
      · exact hge
      · exfalso
        have hmem : cs ∈ badList := List.mem_filter.mpr ⟨hcs, by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hne, by omega⟩⟩
        rw [hbad] at hmem; cases hmem
    | cons cs _ =>
      have hmem : cs ∈ badList := by rw [hbad]; exact List.mem_cons_self ..
      have hf := List.mem_filter.mp hmem
      have hcs_len : cs.length = Qs.length := (allTuples5_mem_iff Qs.length cs).mp hf.1
      have hcond := (Bool.and_eq_true _ _).mp hf.2
      have hne : cs ≠ List.replicate Qs.length ⟨0, by decide⟩ := of_decide_eq_true hcond.1
      have hrk_lt : matRank n (matLinComb n Qs cs) < R := of_decide_eq_true hcond.2
      -- Drop a quadratic form Qs[k] with cs[k] ≠ 0, and add rowBasis(matLinComb n Qs cs) (< R linear forms)!
      have hne' : cs ≠ List.replicate cs.length ⟨0, by decide⟩ := by rw [hcs_len]; exact hne
      obtain ⟨k, hk_cs, hck_nz⟩ := exists_nonzero_idx cs hne'
      have hk : k < Qs.length := by omega
      let Mcomb := matLinComb n Qs cs
      have hMcomb_sym : IsSymMatrix n Mcomb := isSymMatrix_matLinComb n Qs cs hsym
      let L1 := L ++ rowBasis n Mcomb
      let Qs1 := removeAt Qs k
      have hQs1_len : Qs1.length = d2 := by
        dsimp only [Qs1]; have := removeAt_length Qs k hk; omega
      have hQs1_sym : ∀ M ∈ Qs1, IsSymMatrix n M :=
        fun M hM => hsym M (mem_removeAt_imp Qs k M hM)
      -- One-step refinement: (L1, Qs1) refines (L, Qs)!
      have href1 : QuadFactorRefines n L1 Qs1 L Qs := by
        intro x y hxy
        unfold quadFactorEval at hxy ⊢
        injection hxy with hLxy hQxy
        have hLall : ∀ r ∈ L1, (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
            ⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ :=
          (list_map_eq_iff L1 _ _).mp hLxy
        have hQ1all : ∀ M ∈ Qs1, (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
            ⟨evalQuad n M y % 5, Nat.mod_lt _ (by decide)⟩ :=
          (list_map_eq_iff Qs1 _ _).mp hQxy
        -- 1. L agrees on x and y
        have hL_eq : L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
            L.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) :=
          (list_map_eq_iff L _ _).mpr (fun r hr => hLall r (List.mem_append_left _ hr))
        -- 2. Mcomb agrees on x and y (since rowBasis n Mcomb ⊆ L1)
        have hMcomb_eq : evalQuad n Mcomb x % 5 = evalQuad n Mcomb y % 5 :=
          evalQuad_eq_of_rowBasis_eq n Mcomb hMcomb_sym x y (fun r hr =>
            congrArg Fin.val (hLall r (List.mem_append_right _ hr)))
        -- 3. Every Q ∈ Qs1 agrees on x and y, so Qs[k] agrees too because cs[k] ≠ 0 mod 5!
        have hQk_eq : evalQuad n (Qs.get ⟨k, hk⟩) x % 5 = evalQuad n (Qs.get ⟨k, hk⟩) y % 5 := by
          have hcx := evalQuad_matLinComb n Qs cs x
          have hcy := evalQuad_matLinComb n Qs cs y
          rw [sumNat_zip_split (fun c M => c.val * evalQuad n M x) cs Qs k hcs_len hk] at hcx
          rw [sumNat_zip_split (fun c M => c.val * evalQuad n M y) cs Qs k hcs_len hk] at hcy
          have hrest_eq :
              sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 x) % 5 =
              sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 y) % 5 := by
            refine sumNat_mod5_congr _ _ _ (fun p hp => ?_)
            have hp2 : p.2 ∈ Qs1 := (List.of_mem_zip hp).2
            have heq := congrArg Fin.val (hQ1all p.2 hp2)
            dsimp only at heq
            rw [Nat.mul_mod p.1.val, heq, ← Nat.mul_mod]
          have hcomb_eq :
              ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) x +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 x)) % 5 =
              ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) y +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 y)) % 5 := by
            rw [← hcx, ← hcy]; exact hMcomb_eq
          have hck_lt := (cs.get ⟨k, hk_cs⟩).isLt
          have hdiff : ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) x) % 5 =
              ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) y) % 5 := by
            have hmod1 : ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) x +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 x)) % 5 =
              (((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) x) % 5 +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 x) % 5) % 5 :=
              Nat.add_mod _ _ 5
            have hmod2 : ((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) y +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 y)) % 5 =
              (((cs.get ⟨k, hk_cs⟩).val * evalQuad n (Qs.get ⟨k, hk⟩) y) % 5 +
                sumNat (List.zip (removeAt cs k) Qs1) (fun p => p.1.val * evalQuad n p.2 y) % 5) % 5 :=
              Nat.add_mod _ _ 5
            rw [hmod1, hmod2, hrest_eq] at hcomb_eq
            omega
          have hcancel : ∀ a u v : Nat, 1 ≤ a → a < 5 → (a * u) % 5 = (a * v) % 5 → u % 5 = v % 5 := by
            intro a u v ha1 ha5 heq
            have hfin : ∀ a u v : Fin 5, a.val ≠ 0 → (a.val * u.val) % 5 = (a.val * v.val) % 5 → u.val = v.val := by
              decide
            have h1 := hfin ⟨a, ha5⟩ ⟨u % 5, Nat.mod_lt _ (by decide)⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩
              (by dsimp only; omega) (by
                dsimp only
                rw [Nat.mul_mod_mod, Nat.mul_mod_mod]; exact heq)
            exact h1
          exact hcancel (cs.get ⟨k, hk_cs⟩).val _ _ (by omega) hck_lt hdiff
        have hQ_eq : Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
            Qs.map (fun M => (⟨evalQuad n M y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) := by
          refine (list_map_eq_iff Qs _ _).mpr (fun M hM => ?_)
          have haux : ∀ (l : List (Fin n → Fin n → Fin 5)) (idx : Nat) (hidx : idx < l.length)
              (M : Fin n → Fin n → Fin 5), M ∈ l → M = l.get ⟨idx, hidx⟩ ∨ M ∈ removeAt l idx := by
            intro l; induction l with
            | nil => intro _ _ _ h; cases h
            | cons a t ih =>
              intro idx hidx M hM; cases idx with
              | zero =>
                cases hM with
                | head => exact Or.inl rfl
                | tail _ h' => exact Or.inr h'
              | succ idx' =>
                cases hM with
                | head => exact Or.inr (List.mem_cons_self ..)
                | tail _ h' =>
                  rcases ih idx' (by simp at hidx; omega) M h' with heq | hmem'
                  · exact Or.inl heq
                  · exact Or.inr (List.mem_cons_of_mem a hmem')
          rcases haux Qs k hk M hM with rfl | hmem1
          · exact Fin.ext hQk_eq
          · exact hQ1all M hmem1
        rw [hL_eq, hQ_eq]
      -- Apply IH to (L1, Qs1) of length d2!
      obtain ⟨L', Qs', hsym', hreg', hQlen', hLlen', href2⟩ :=
        quad_factor_rank_regularize_f5 n R d2 L1 Qs1 hQs1_len hQs1_sym
      refine ⟨L', Qs', hsym', hreg', by omega, ?_, fun x y h => href1 x y (href2 x y h)⟩
      have hL1_len : L1.length = L.length + matRank n Mcomb := by
        dsimp only [L1, matRank]; exact List.length_append
      have hmul : d2 * R + matRank n Mcomb ≤ (d2 + 1) * R := by
        dsimp only [Mcomb]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hL1_len, hQs1_len] at hLlen'
      rw [hlen]; omega

/-! ### Section 4: Quadratic-Factor Atom Equidistribution & 4-AP Nil-Bohr Counting Lemma -/

/-- Exact `ZSqrt5` triangle inequality for `normSq2` of a sum over a list `l`:
    if EVERY `i ∈ l` satisfies `c * normSq2 (f i) ≤ 2 * B²`, then
    `c * normSq2 (∑_{i ∈ l} f i) ≤ 2 * (l.length)² * B²`!
    Proof: Cauchy–Schwarz on `Z5` norms (`|∑_{i ∈ l} f i|² ≤ |l| ∑ |f i|²`)! -/
theorem z5_sumList_normSq2_le_len_sq {α : Type} (l : List α) (f : α → Z5) :
    ZSqrt5.le (Z5.normSq2 (Z5.sumList l f))
      (ZSqrt5.mul (ZSqrt5.ofInt (l.length : Int)) (ZSqrt5.sumList l (fun x => Z5.normSq2 (f x)))) := by
  induction l with
  | nil =>
    unfold Z5.sumList ZSqrt5.sumList Z5.normSq2 Z5.zero Z5.mul Z5.conj
      ZSqrt5.le ZSqrt5.sub ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero ZSqrt5.nonneg
    dsimp only; exact Or.inl ⟨by omega, by omega⟩
  | cons a t ih =>
    cases t with
    | nil =>
      show ZSqrt5.le (Z5.normSq2 (f a + Z5.zero))
        (ZSqrt5.mul (ZSqrt5.ofInt 1) (ZSqrt5.add (Z5.normSq2 (f a)) ZSqrt5.zero))
      rw [Z5.add_z5zero, ZSqrt5.one_mul]
      have hz : ZSqrt5.add (Z5.normSq2 (f a)) ZSqrt5.zero = Z5.normSq2 (f a) := by
        rcases Z5.normSq2 (f a) with ⟨_, _⟩; unfold ZSqrt5.add ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [hz]; exact ZSqrt5.le_refl _
    | cons b tl =>
      let t' := b :: tl
      let k : Int := (t'.length : Int)
      have hk_pos : (0 : Int) < k := by dsimp only [k, t']; simp
      let s := Z5.sumList t' f
      have hid :
          ZSqrt5.add
            (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a + s)))
            (Z5.normSq2 (Z5.ofInt k * f a + Z5.ofInt (-1) * s)) =
          ZSqrt5.mul (ZSqrt5.ofInt (k + 1))
            (ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a))) (Z5.normSq2 s)) := by
        rcases f a with ⟨a0, a1, a2, a3⟩; rcases s with ⟨s0, s1, s2, s3⟩
        show ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (Z5.add _ _)))
            (Z5.normSq2 (Z5.add (Z5.mul (Z5.ofInt k) _) (Z5.mul (Z5.ofInt (-1)) _))) = _
        unfold Z5.normSq2 Z5.add Z5.mul Z5.conj Z5.ofInt ZSqrt5.add ZSqrt5.mul ZSqrt5.ofInt
        dsimp only; congr 1 <;> grind
      have hle1 : ZSqrt5.le
          (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a + s)))
          (ZSqrt5.mul (ZSqrt5.ofInt (k + 1))
            (ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a))) (Z5.normSq2 s))) := by
        rw [← hid]; unfold ZSqrt5.le
        have hsub : ZSqrt5.sub
            (ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a + s)))
              (Z5.normSq2 (Z5.ofInt k * f a + Z5.ofInt (-1) * s)))
            (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a + s))) =
            Z5.normSq2 (Z5.ofInt k * f a + Z5.ofInt (-1) * s) := by
          rcases ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a + s)) with ⟨_, _⟩
          rcases Z5.normSq2 (Z5.ofInt k * f a + Z5.ofInt (-1) * s) with ⟨_, _⟩
          unfold ZSqrt5.sub ZSqrt5.add; dsimp only; congr 1 <;> omega
        rw [hsub]; exact Z5.normSq2_nonneg _
      have hle2 : ZSqrt5.le
          (ZSqrt5.mul (ZSqrt5.ofInt (k + 1))
            (ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a))) (Z5.normSq2 s)))
          (ZSqrt5.mul (ZSqrt5.ofInt k)
            (ZSqrt5.mul (ZSqrt5.ofInt (k + 1))
              (ZSqrt5.add (Z5.normSq2 (f a)) (ZSqrt5.sumList t' (fun x => Z5.normSq2 (f x)))))) := by
        have hadd := ZSqrt5.add_le_add (ZSqrt5.le_refl (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a)))) ih
        have hdist : ZSqrt5.add (ZSqrt5.mul (ZSqrt5.ofInt k) (Z5.normSq2 (f a)))
              (ZSqrt5.mul (ZSqrt5.ofInt k) (ZSqrt5.sumList t' (fun x => Z5.normSq2 (f x)))) =
            ZSqrt5.mul (ZSqrt5.ofInt k) (ZSqrt5.add (Z5.normSq2 (f a)) (ZSqrt5.sumList t' (fun x => Z5.normSq2 (f x)))) := by
          rcases Z5.normSq2 (f a) with ⟨_, _⟩
          rcases ZSqrt5.sumList t' (fun x => Z5.normSq2 (f x)) with ⟨_, _⟩
          unfold ZSqrt5.add ZSqrt5.mul ZSqrt5.ofInt; dsimp only; congr 1 <;> grind
        rw [hdist] at hadd
        have hm := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by omega : 0 ≤ k + 1)) hadd
        rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm (k + 1) k, ← ZSqrt5.mul_ofInt_assoc] at hm
        exact hm
      have hchain := ZSqrt5.le_of_mul_ofInt_le hk_pos (ZSqrt5.le_trans hle1 hle2)
      have hlen : ((a :: t').length : Int) = k + 1 := by
        dsimp only [k]; simp only [List.length_cons, Int.natCast_add]; rfl
      show ZSqrt5.le (Z5.normSq2 (f a + s)) _
      simp only [ZSqrt5.sumList]
      rw [hlen]; exact hchain

/-- Factor atom indicator: `1` iff `(L(x), Qs(x)) = (a, b)`. -/
def quadAtomInd (n : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5))
    (a b : List (Fin 5)) (x : Fin (5 ^ n)) : Nat :=
  if quadFactorEval n L Qs x = (a, b) then 1 else 0

/-- Exact product character orthogonality for a quadratic factor `(L, Qs)` at target `(a, b)`:
    `∑_{u, v} ζ₅^{-(u·a + v·b)} ζ₅^{(u·L)·x + (v·Q)(x)} = 5^{|L|+|Qs|} · 1_{atom(a,b)}(x)`! -/
def prodQuadOrthog (n : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5))
    (a b : List (Fin 5)) (x : Fin (5 ^ n)) : Z5 :=
  Z5.sumList (allTuples5 L.length) (fun u =>
    Z5.sumList (allTuples5 Qs.length) (fun v =>
      Z5.conj (Z5.zeta (dotList5 u a + dotList5 v b)) *
      Z5.zeta (evalQuad n (matLinComb n Qs v) x + f5Dot n (f5LinComb n L u) x)))

private theorem prodQuadOrthog_split (n : Nat) (L : List (Fin (5 ^ n)))
    (Qs : List (Fin n → Fin n → Fin 5)) (a b : List (Fin 5)) (x : Fin (5 ^ n)) :
    prodQuadOrthog n L Qs a b x =
    Z5.sumList (allTuples5 L.length) (fun u =>
      Z5.conj (Z5.zeta (dotList5 u a)) * f5Char n (f5LinComb n L u) x) *
    Z5.sumList (allTuples5 Qs.length) (fun v =>
      Z5.conj (Z5.zeta (dotList5 v b)) * Z5.zeta (evalQuad n (matLinComb n Qs v) x)) := by
  unfold prodQuadOrthog
  rw [← Z5.sumList_mul_right]
  refine Z5.sumList_congr _ (fun u _ => ?_)
  rw [← Z5.sumList_mul_left]
  refine Z5.sumList_congr _ (fun v _ => ?_)
  unfold f5Char
  rw [Z5.zeta_add, Z5.conj_mul, Z5.zeta_add]
  -- (c1 * c2) * (z2 * z1) = (c1 * z1) * (c2 * z2)
  rw [Z5.mul_comm (Z5.zeta (evalQuad n (matLinComb n Qs v) x)), z5_mul_swap4]

private theorem sumTuples_quad_orthog (n : Nat) :
    ∀ (Qs : List (Fin n → Fin n → Fin 5)) (b : List (Fin 5)), b.length = Qs.length →
      ∀ x : Fin (5 ^ n),
        Z5.sumList (allTuples5 Qs.length) (fun v =>
          Z5.conj (Z5.zeta (dotList5 v b)) * Z5.zeta (evalQuad n (matLinComb n Qs v) x)) =
        if Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b then
          Z5.ofInt ((5 ^ Qs.length : Nat) : Int)
        else Z5.zero
  | [], [], _, x => by
    unfold allTuples5 Z5.sumList dotList5 matLinComb evalQuad evalBilin sumFin
    have h0 : sumNat (List.finRange n) (fun i =>
        sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val)) = 0 := by
      have h1 : ∀ i, sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) = 0 := by
        intro i
        have h1' : sumNat (List.finRange n) (fun j => (⟨0, by decide⟩ : Fin 5).val * (f5Decode n x i).val * (f5Decode n x j).val) =
            sumNat (List.finRange n) (fun _ => 0) :=
          sumNat_congr _ (fun j _ => by dsimp only; simp)
        rw [h1', sumNat_const, Nat.mul_zero]
      rw [sumNat_congr _ (fun i _ => h1 i), sumNat_const, Nat.mul_zero]
    rw [h0]; simp only [List.map_nil, List.length_nil, Nat.pow_zero, ↓reduceIte]; decide
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | M :: Ms, bt :: bs, hlen, x => by
    simp only [List.length_cons] at hlen ⊢
    unfold allTuples5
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
    rw [hflat]
    have hfac : Z5.sumList (List.finRange 5) (fun t =>
          Z5.sumList ((allTuples5 Ms.length).map (fun vs => t :: vs)) (fun v =>
            Z5.conj (Z5.zeta (dotList5 v (bt :: bs))) * Z5.zeta (evalQuad n (matLinComb n (M :: Ms) v) x))) =
        Z5.sumList (List.finRange 5) (fun t =>
          Z5.conj (Z5.zeta (t.val * bt.val)) * Z5.zeta (t.val * evalQuad n M x)) *
        Z5.sumList (allTuples5 Ms.length) (fun vs =>
          Z5.conj (Z5.zeta (dotList5 vs bs)) * Z5.zeta (evalQuad n (matLinComb n Ms vs) x)) := by
      rw [← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun t _ => ?_)
      rw [hmap, ← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun vs _ => ?_)
      dsimp only [dotList5]
      rw [Z5.zeta_add, Z5.conj_mul]
      have hq : Z5.zeta (evalQuad n (matLinComb n (M :: Ms) (t :: vs)) x) =
          Z5.zeta (t.val * evalQuad n M x) * Z5.zeta (evalQuad n (matLinComb n Ms vs) x) := by
        rw [← Z5.zeta_add, ← Z5.zeta_mod (evalQuad n (matLinComb n (M :: Ms) (t :: vs)) x),
            ← Z5.zeta_mod (t.val * evalQuad n M x + _)]
        congr 1
        rw [evalQuad_matLinComb n (M :: Ms) (t :: vs) x]
        simp only [List.zip_cons_cons, sumNat]
        rw [Nat.add_mod, ← evalQuad_matLinComb n Ms vs x, ← Nat.add_mod]
      rw [hq, z5_mul_swap4]
    rw [hfac, sumTuples_quad_orthog n Ms bs (by omega) x]
    have hfirst : Z5.sumList (List.finRange 5) (fun t =>
          Z5.conj (Z5.zeta (t.val * bt.val)) * Z5.zeta (t.val * evalQuad n M x)) =
        if evalQuad n M x % 5 = bt.val then Z5.ofInt 5 else Z5.zero := by
      have hrew : ∀ t : Fin 5,
          Z5.conj (Z5.zeta (t.val * bt.val)) * Z5.zeta (t.val * evalQuad n M x) =
          Z5.zeta ((evalQuad n M x + (5 - bt.val)) * t.val) := by
        intro t; rw [Z5.conj_zeta, ← Z5.zeta_add, ← Z5.zeta_mod (_ + _), ← Z5.zeta_mod (_ * t.val)]
        congr 1; have hbt := bt.isLt; have ht := t.isLt
        have h1 : (evalQuad n M x + (5 - bt.val)) * t.val + t.val * bt.val =
            t.val * evalQuad n M x + 5 * t.val := by
          rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm t.val bt.val, ← Nat.add_mul,
              Nat.sub_add_cancel (by omega : bt.val ≤ 5), Nat.mul_comm _ t.val]
        omega
      rw [Z5.sumList_congr _ (fun t _ => hrew t), Z5.char_orthog_5]
      have hbt := bt.isLt
      have hiff : (evalQuad n M x + (5 - bt.val)) % 5 = 0 ↔ evalQuad n M x % 5 = bt.val := by omega
      by_cases h : evalQuad n M x % 5 = bt.val
      · simp only [h, hiff.mpr h, ↓reduceIte]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
    rw [hfirst]
    simp only [List.map_cons]
    by_cases h1 : evalQuad n M x % 5 = bt.val
    · have hfin : (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = bt := Fin.ext h1
      by_cases h2 : Ms.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = bs
      · simp only [h1, h2, ↓reduceIte, Z5.ofInt_mul]
        congr 1; rw [Nat.pow_succ', Int.natCast_mul]; rfl
      · simp only [h1, h2, ↓reduceIte, Z5.mul_z5zero]
        have hne : (⟨bt.val, bt.isLt⟩ : Fin 5) ::
            Ms.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ bt :: bs := by
          intro h; injection h with _ h'; exact h2 h'
        simp only [hne, ↓reduceIte]
    · have hne : (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
          Ms.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ bt :: bs := by
        intro h; injection h with h' _; exact h1 (congrArg Fin.val h')
      simp only [h1, hne, ↓reduceIte, Z5.z5zero_mul]

theorem prodQuadOrthog_eq_ind (n : Nat) (L : List (Fin (5 ^ n)))
    (Qs : List (Fin n → Fin n → Fin 5)) (a b : List (Fin 5))
    (ha : a.length = L.length) (hb : b.length = Qs.length) (x : Fin (5 ^ n)) :
    prodQuadOrthog n L Qs a b x =
    Z5.ofInt (((5 ^ (L.length + Qs.length) * quadAtomInd n L Qs a b x : Nat) : Int)) := by
  rw [prodQuadOrthog_split, ← prodFiberOrthog_expand n L a ha x, prodFiberOrthog_eq_ind n L a ha x,
      sumTuples_quad_orthog n Qs b hb x]
  have hfib_eq : inFiber n L a x =
      decide (L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a) := by
    have haux : ∀ (M : List (Fin (5 ^ n))) (w : List (Fin 5)), w.length = M.length →
        inFiber n M w x = decide (M.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = w) := by
      intro M; induction M with
      | nil => intro w hw; cases w with | nil => rfl | cons _ _ => simp at hw
      | cons r rs ih =>
        intro w hw; cases w with
        | nil => simp at hw
        | cons t ts =>
          simp only [List.length_cons] at hw
          simp only [inFiber, List.map_cons, ih ts (by omega)]
          by_cases h1 : f5Dot n r x % 5 = t.val
          · have hfin : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = t := Fin.ext h1
            by_cases h2 : rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = ts
            · have heq : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                  rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = t :: ts := by
                rw [hfin, h2]
              rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true heq]; rfl
            · have hne : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                  rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ t :: ts := by
                intro h; injection h with _ h'; exact h2 h'
              rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hne]; rfl
          · have hne : (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                rs.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ t :: ts := by
              intro h; injection h with h' _; exact h1 (congrArg Fin.val h')
            rw [decide_eq_false h1, decide_eq_false hne]; rfl
    exact haux L a ha
  rw [hfib_eq]; unfold quadAtomInd quadFactorEval
  by_cases h1 : L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a
  · by_cases h2 : Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
    · simp only [h1, h2, decide_true, ↓reduceIte, Nat.mul_one, Z5.ofInt_mul]
      congr 1; rw [Nat.pow_add, Int.natCast_mul]
    · simp only [h1, h2, decide_true, Prod.mk.injEq, and_false, ↓reduceIte, Nat.mul_zero, Z5.mul_z5zero]; rfl
  · rw [decide_eq_false h1]
    simp only [h1, Prod.mk.injEq, false_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Z5.z5zero_mul]; rfl

private theorem allTuples5_length (d : Nat) : (allTuples5 d).length = 5 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold allTuples5
    have hflat : ∀ (l₁ : List (Fin 5)) (g : Fin 5 → List (List (Fin 5))) (m : Nat),
        (∀ a ∈ l₁, (g a).length = m) → (l₁.flatMap g).length = l₁.length * m := by
      intro l₁ g m h; induction l₁ with
      | nil => simp
      | cons a t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          h a (List.mem_cons_self ..), iht (fun b hb => h b (List.mem_cons_of_mem a hb))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat _ _ (5 ^ d) (fun _ _ => by simp [ih]), List.length_finRange, Nat.pow_succ']

private theorem normSq2_mul_unit_zeta (k : Nat) (z : Z5) :
    Z5.normSq2 (Z5.conj (Z5.zeta k) * z) = Z5.normSq2 z := by
  have hm := Z5.normSq2_mul (Z5.conj (Z5.zeta k)) z
  rw [Z5.normSq2_conj, Z5.normSq2_zeta] at hm
  exact alg_zsqrt5_mul2_cancel hm

private theorem prod_pairs_flatMap_sumList {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → β → Z5) :
    Z5.sumList (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))) (fun p => F p.1 p.2) =
    Z5.sumList l₁ (fun a => Z5.sumList l₂ (fun b => F a b)) := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    have happ : ∀ u v : List (α × β), Z5.sumList (u ++ v) (fun p => F p.1 p.2) =
        Z5.sumList u (fun p => F p.1 p.2) + Z5.sumList v (fun p => F p.1 p.2) := by
      intro u v; induction u with
      | nil => exact (Z5.zero_add _).symm
      | cons h tl ihu =>
        show F h.1 h.2 + Z5.sumList (tl ++ v) (fun p => F p.1 p.2) =
          (F h.1 h.2 + Z5.sumList tl (fun p => F p.1 p.2)) + Z5.sumList v (fun p => F p.1 p.2)
        rw [ihu, Z5.add_assoc]
    have hmap : ∀ l : List β, Z5.sumList (l.map (fun b => (a, b))) (fun p => F p.1 p.2) =
        Z5.sumList l (fun b => F a b) := by
      intro l; induction l with | nil => rfl | cons b tl ihl => simp only [List.map_cons, Z5.sumList, ihl]
    rw [happ, hmap, ih]; rfl

private theorem prod_pairs_length {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **Theorem 2B — Quadratic-Factor Atom Equidistribution (`quad_factor_atom_equidist_f5`)**:
    For EVERY rank-`R` regular quadratic factor `(L, Qs)` (`L` linearly independent, `Qs` symmetric)
    and EVERY atom `(a, b) ∈ 𝔽₅^{d₁} × 𝔽₅^{d₂}`:
      `5^R * (5^{d₁ + d₂} * |atom(a, b)| - 5^n)^2 ≤ 5^{2n + 2(d₁ + d₂)}`! -/
theorem quad_factor_atom_equidist_f5 (n R : Nat)
    (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L)
    (Qs : List (Fin n → Fin n → Fin 5)) (hsym : ∀ M ∈ Qs, IsSymMatrix n M)
    (hreg : IsRankRegular n Qs R)
    (a b : List (Fin 5)) (ha : a.length = L.length) (hb : b.length = Qs.length) :
    ((5 ^ R : Nat) : Int) *
      (((5 ^ (L.length + Qs.length) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
        ((5 ^ n : Nat) : Int)) ^ 2 ≤
    ((5 ^ (2 * n + 2 * (L.length + Qs.length)) : Nat) : Int) := by
  let d1 := L.length
  let d2 := Qs.length
  let zeroU := List.replicate d1 (⟨0, by decide⟩ : Fin 5)
  let zeroV := List.replicate d2 (⟨0, by decide⟩ : Fin 5)
  let pairs := (allTuples5 d1).flatMap (fun u => (allTuples5 d2).map (fun v => (u, v)))
  let term : List (Fin 5) × List (Fin 5) → Z5 := fun p =>
    Z5.conj (Z5.zeta (dotList5 p.1 a + dotList5 p.2 b)) *
    quadGaussSum n (matLinComb n Qs p.2) (f5LinComb n L p.1)
  -- Express 5^{d1+d2} |atom(a,b)| as ∑_{(u,v) ∈ pairs} term(u,v)
  have hexpand :
      Z5.ofInt (((5 ^ (d1 + d2) * sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Nat) : Int)) =
      Z5.sumList pairs term := by
    have hlhs : Z5.ofInt (((5 ^ (d1 + d2) * sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Nat) : Int)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun x => prodQuadOrthog n L Qs a b x) := by
      rw [Z5.sumList_congr _ (fun x _ => prodQuadOrthog_eq_ind n L Qs a b ha hb x)]
      unfold sumFin
      rw [Z5.sumList_ofInt, ← sumInt_ofNat]
      congr 1
      rw [← sumNat_mul_left]
    rw [hlhs]; dsimp only [pairs, term]
    rw [prod_pairs_flatMap_sumList (allTuples5 d1) (allTuples5 d2) (fun u v =>
      Z5.conj (Z5.zeta (dotList5 u a + dotList5 v b)) * quadGaussSum n (matLinComb n Qs v) (f5LinComb n L u))]
    unfold prodQuadOrthog
    rw [Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun u _ => ?_)
    rw [Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun v _ => ?_)
    dsimp only [term, quadGaussSum]
    exact Z5.sumList_mul_left _ _ _
  -- Separate (zeroU, zeroV) term (= 5^n) from the rest!
  have hmain : term (zeroU, zeroV) = Z5.ofInt ((5 ^ n : Nat) : Int) := by
    dsimp only [term, quadGaussSum]
    have hdu : dotList5 zeroU a = 0 := by
      have haux : ∀ (k : Nat) (w : List (Fin 5)), dotList5 (List.replicate k ⟨0, by decide⟩) w = 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro w; cases w with
          | nil => rfl
          | cons _ t => simp only [List.replicate_succ, dotList5, Nat.zero_mul, Nat.zero_add, ih]
      exact haux d1 a
    have hdv : dotList5 zeroV b = 0 := by
      have haux : ∀ (k : Nat) (w : List (Fin 5)), dotList5 (List.replicate k ⟨0, by decide⟩) w = 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro w; cases w with
          | nil => rfl
          | cons _ t => simp only [List.replicate_succ, dotList5, Nat.zero_mul, Nat.zero_add, ih]
      exact haux d2 b
    have hlu : f5LinComb n L zeroU = f5Zero n := by
      have haux : ∀ M : List (Fin (5 ^ n)), f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
        intro M; induction M with
        | nil => rfl
        | cons r rs ih =>
          simp only [List.length_cons, List.replicate_succ, f5LinComb, ih]
          have h0 : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
          rw [h0]; exact (f5Group n).zero_add _
      exact haux L
    have hqv : ∀ x : Fin (5 ^ n), evalQuad n (matLinComb n Qs zeroV) x % 5 = 0 := by
      intro x; rw [evalQuad_matLinComb]
      have haux : ∀ (M : List (Fin n → Fin n → Fin 5)),
          sumNat (List.zip (List.replicate M.length (⟨0, by decide⟩ : Fin 5)) M) (fun p => p.1.val * evalQuad n p.2 x) = 0 := by
        intro M; induction M with
        | nil => rfl
        | cons Q Qt ih =>
          simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, sumNat, Nat.zero_mul, Nat.zero_add, ih]
      rw [haux Qs]
    rw [hdu, hdv, hlu]
    have h1 : Z5.conj (Z5.zeta (0 + 0)) = Z5.one := rfl
    rw [h1, Z5.z5one_mul]
    have hsum1 : Z5.sumList (List.finRange (5 ^ n)) (fun x => Z5.zeta (evalQuad n (matLinComb n Qs zeroV) x + f5Dot n (f5Zero n) x)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun _ => Z5.ofInt 1) := by
      refine Z5.sumList_congr _ (fun x _ => ?_)
      rw [f5Dot_zero_left, Nat.add_zero, ← Z5.zeta_mod, hqv x]; rfl
    rw [hsum1, Z5.sumList_ofInt, sumInt_const, Int.mul_one, List.length_finRange]
  -- Define error term err(p) = if p = (zeroU, zeroV) then 0 else term(p)
  let err : List (Fin 5) × List (Fin 5) → Z5 := fun p =>
    if p = (zeroU, zeroV) then Z5.zero else term p
  have hpairs_nodup : pairs.Nodup := by
    have haux : ∀ (l₁ : List (List (Fin 5))), l₁.Nodup →
        (l₁.flatMap (fun u => (allTuples5 d2).map (fun v => (u, v)))).Nodup := by
      intro l₁; induction l₁ with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · exact nodup_map_inj_gt (fun v₁ v₂ h => by injection h) (allTuples5_nodup d2)
        · intro x hx1 y hx2 hxy; subst hxy
          obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨a₂, ha₂, hx2'⟩ := List.mem_flatMap.mp hx2
          obtain ⟨v₂, _, hveq⟩ := List.mem_map.mp hx2'
          injection hveq with haeq _
          exact hnd.1 (haeq ▸ ha₂)
    exact haux (allTuples5 d1) (allTuples5_nodup d1)
  have hzero_mem : (zeroU, zeroV) ∈ pairs :=
    List.mem_flatMap.mpr ⟨zeroU, (allTuples5_mem_iff d1 zeroU).mpr List.length_replicate,
      List.mem_map.mpr ⟨zeroV, (allTuples5_mem_iff d2 zeroV).mpr List.length_replicate, rfl⟩⟩
  have hsplit_main : Z5.sumList pairs term = Z5.ofInt ((5 ^ n : Nat) : Int) + Z5.sumList pairs err := by
    have hdecomp : ∀ l : List (List (Fin 5) × List (Fin 5)), l.Nodup → (zeroU, zeroV) ∈ l →
        Z5.sumList l term = term (zeroU, zeroV) + Z5.sumList l err := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons p t ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        show term p + Z5.sumList t term = term (zeroU, zeroV) + (err p + Z5.sumList t err)
        by_cases hp : p = (zeroU, zeroV)
        · subst hp
          have he0 : err (zeroU, zeroV) = Z5.zero := by dsimp only [err]; simp only [↓reduceIte]
          have htail : Z5.sumList t term = Z5.sumList t err :=
            Z5.sumList_congr t (fun q hq => by
              have hne : q ≠ (zeroU, zeroV) := fun h => hnd.1 (h ▸ hq)
              dsimp only [err]; simp only [hne, ↓reduceIte])
          rw [he0, Z5.z5zero_add, htail]
        · have hep : err p = term p := by dsimp only [err]; simp only [hp, ↓reduceIte]
          cases hm with
          | head => exact absurd rfl hp
          | tail _ hm' =>
            rw [ih hnd.2 hm', hep, ← Z5.add_assoc, Z5.add_comm (term p) (term (zeroU, zeroV)), Z5.add_assoc]
    rw [hdecomp pairs hpairs_nodup hzero_mem, hmain]
  have hdiff_eq :
      Z5.ofInt (((5 ^ (d1 + d2) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
        ((5 ^ n : Nat) : Int)) =
      Z5.sumList pairs err := by
    have hadd : Z5.ofInt (((5 ^ (d1 + d2) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
          ((5 ^ n : Nat) : Int)) + Z5.ofInt ((5 ^ n : Nat) : Int) =
        Z5.ofInt ((5 ^ n : Nat) : Int) + Z5.sumList pairs err := by
      rw [Z5.ofInt_add]
      have h1 : ((5 ^ (d1 + d2) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
          ((5 ^ n : Nat) : Int) + ((5 ^ n : Nat) : Int) =
          (((5 ^ (d1 + d2) * sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Nat) : Int)) := by
        rw [Int.natCast_mul]; omega
      rw [h1, hexpand, hsplit_main]
    have hadd' : Z5.ofInt ((5 ^ n : Nat) : Int) +
          Z5.ofInt (((5 ^ (d1 + d2) : Nat) : Int) * (sumFin (5 ^ n) (quadAtomInd n L Qs a b) : Int) -
            ((5 ^ n : Nat) : Int)) =
        Z5.ofInt ((5 ^ n : Nat) : Int) + Z5.sumList pairs err := by
      rw [Z5.add_comm]; exact hadd
    generalize he : Z5.sumList pairs err = e at hadd' ⊢
    rcases e with ⟨e0, e1, e2, e3⟩
    change Z5.add (Z5.ofInt _) (Z5.ofInt _) = Z5.add (Z5.ofInt _) ⟨e0, e1, e2, e3⟩ at hadd'
    show Z5.ofInt _ = ⟨e0, e1, e2, e3⟩
    unfold Z5.ofInt Z5.add at hadd'; unfold Z5.ofInt; dsimp only at hadd' ⊢
    injection hadd' with h0 h1 h2 h3; congr 1 <;> omega
  -- Bound 5^R * normSq2 (err p) ≤ 2 * 5^{2n} for EVERY p ∈ pairs!
  have herr_bd : ∀ p ∈ pairs,
      ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) (Z5.normSq2 (err p)))
        (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
    intro p hp
    obtain ⟨u, hu, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp'
    by_cases hp0 : (u, v) = (zeroU, zeroV)
    · dsimp only [err]; simp only [hp0, ↓reduceIte]
      rw [Z5.normSq2_zero]
      have hz : ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) ZSqrt5.zero = ZSqrt5.ofInt 0 := by
        unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [hz]; exact ZSqrt5.ofInt_le_ofInt_iff.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
    · dsimp only [err]; simp only [hp0, ↓reduceIte]
      dsimp only [term]; rw [normSq2_mul_unit_zeta]
      by_cases hv0 : v = zeroV
      · -- Since v = 0 and (u, v) ≠ (0, 0), u ≠ 0, so f5LinComb n L u ≠ 0, so quadGaussSum = 0!
        have hu_ne : u ≠ zeroU := fun h => hp0 (by rw [h, hv0])
        have hulen := (allTuples5_mem_iff d1 u).mp hu
        have hlu_ne : f5LinComb n L u ≠ f5Zero n := by
          intro hz; apply hu_ne
          have hall0 := hli u hulen hz
          have hrep : ∀ w : List (Fin 5), (∀ c ∈ w, c.val = 0) → w = List.replicate w.length ⟨0, by decide⟩ := by
            intro w; induction w with
            | nil => intro _; rfl
            | cons a t ih =>
              intro hall; simp only [List.length_cons, List.replicate_succ]
              have ha0 : a = ⟨0, by decide⟩ := Fin.ext (hall a (List.mem_cons_self ..))
              have ht := ih (fun c hc => hall c (List.mem_cons_of_mem a hc))
              rw [ha0]; conv => lhs; rw [ht]
          have hr := hrep u hall0; rw [hulen] at hr; exact hr
        have hsum0 : quadGaussSum n (matLinComb n Qs v) (f5LinComb n L u) = Z5.zero := by
          subst hv0; unfold quadGaussSum
          have hqv : ∀ x : Fin (5 ^ n), evalQuad n (matLinComb n Qs zeroV) x % 5 = 0 := by
            intro x; rw [evalQuad_matLinComb]
            have haux : ∀ (M : List (Fin n → Fin n → Fin 5)),
                sumNat (List.zip (List.replicate M.length (⟨0, by decide⟩ : Fin 5)) M) (fun p => p.1.val * evalQuad n p.2 x) = 0 := by
              intro M; induction M with
              | nil => rfl
              | cons Q Qt ih =>
                simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, sumNat, Nat.zero_mul, Nat.zero_add, ih]
            rw [haux Qs]
          have hrew : Z5.sumList (List.finRange (5 ^ n)) (fun x => Z5.zeta (evalQuad n (matLinComb n Qs zeroV) x + f5Dot n (f5LinComb n L u) x)) =
              Z5.sumList (List.finRange (5 ^ n)) (fun x => f5Char n (f5LinComb n L u) x) := by
            refine Z5.sumList_congr _ (fun x _ => ?_)
            unfold f5Char; rw [← Z5.zeta_mod (_ + _), ← Z5.zeta_mod (f5Dot _ _ _)]; congr 1; have := hqv x; omega
          rw [hrew, f5_char_orthog]; simp only [hlu_ne, ↓reduceIte]
        rw [hsum0, Z5.normSq2_zero]
        have hz : ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) ZSqrt5.zero = ZSqrt5.ofInt 0 := by
          unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
        rw [hz]; exact ZSqrt5.ofInt_le_ofInt_iff.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      · -- Since v ≠ 0 and Qs is rank-R regular, rank(v · Q) ≥ R!
        exact f5_quad_form_bias_of_rank_ge n (matLinComb n Qs v)
          (isSymMatrix_matLinComb n Qs v hsym) (f5LinComb n L u) R (hreg v hv hv0)
  -- Apply z5_sumList_normSq2_le_len_sq to `pairs`!
  have hcs := z5_sumList_normSq2_le_len_sq pairs err
  have h5R_nn : (0 : Int) ≤ ((5 ^ R : Nat) : Int) := Int.natCast_nonneg _
  have hm1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h5R_nn) hcs
  rw [← hdiff_eq, Z5.normSq2_ofInt, ZSqrt5.mul_ofInt_ofInt] at hm1
  have hsum_bd : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) (ZSqrt5.sumList pairs (fun p => Z5.normSq2 (err p))))
      (ZSqrt5.ofInt ((pairs.length : Int) * (2 * ((5 ^ (2 * n) : Nat) : Int)))) := by
    rw [← ZSqrt5.sumList_mul_left]
    have hle_sum := ZSqrt5.sumList_le pairs herr_bd
    have hconst : ∀ (l : List (List (Fin 5) × List (Fin 5))) (c : Int),
        ZSqrt5.sumList l (fun _ => ZSqrt5.ofInt c) = ZSqrt5.ofInt ((l.length : Int) * c) := by
      intro l c; induction l with
      | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp
      | cons _ t ih =>
        simp only [ZSqrt5.sumList, ih, List.length_cons, Int.natCast_add]
        unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
    rw [hconst] at hle_sum; exact hle_sum
  have hpairs_len : pairs.length = 5 ^ (d1 + d2) := by
    dsimp only [pairs]; rw [prod_pairs_length, allTuples5_length, allTuples5_length, Nat.pow_add]
  have hm2 : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
        (ZSqrt5.mul (ZSqrt5.ofInt (pairs.length : Int)) (ZSqrt5.sumList pairs (fun p => Z5.normSq2 (err p)))))
      (ZSqrt5.ofInt ((pairs.length : Int) * ((pairs.length : Int) * (2 * ((5 ^ (2 * n) : Nat) : Int))))) := by
    rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm ((5 ^ R : Nat) : Int), ← ZSqrt5.mul_ofInt_assoc]
    have h := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg pairs.length)) hsum_bd
    rw [ZSqrt5.mul_ofInt_ofInt] at h; exact h
  have hfinal := ZSqrt5.ofInt_le_ofInt_iff.mp (ZSqrt5.le_trans hm1 hm2)
  rw [hpairs_len] at hfinal
  have hpow_eq : ((5 ^ (2 * n + 2 * (d1 + d2)) : Nat) : Int) =
      ((5 ^ (d1 + d2) : Nat) : Int) * (((5 ^ (d1 + d2) : Nat) : Int) * ((5 ^ (2 * n) : Nat) : Int)) := by
    have h1 : 5 ^ (2 * n + 2 * (d1 + d2)) = 5 ^ (d1 + d2) * (5 ^ (d1 + d2) * 5 ^ (2 * n)) := by
      have e : 2 * n + 2 * (d1 + d2) = (d1 + d2) + ((d1 + d2) + 2 * n) := by omega
      rw [e, Nat.pow_add 5 (d1 + d2) ((d1 + d2) + 2 * n), Nat.pow_add 5 (d1 + d2) (2 * n)]
    have h2 := congrArg (fun k : Nat => (k : Int)) h1
    simp only [Int.natCast_mul] at h2; exact h2
  have hsq : ∀ (c x : Int), c * (2 * x * x) = 2 * (c * x ^ 2) := fun c x => by grind
  have hR2 : ∀ (p q : Int), p * (p * (2 * q)) = 2 * (p * (p * q)) := fun p q => by grind
  rw [hsq, hR2, ← hpow_eq] at hfinal
  dsimp only [d1, d2] at hfinal; omega

/-- Exact 4-AP count inside an atom `(a, b)` of a quadratic factor `(L, Qs)`. -/
def quadAtomAP4Count (n : Nat) (L : List (Fin (5 ^ n))) (Qs : List (Fin n → Fin n → Fin 5))
    (a b : List (Fin 5)) : Nat :=
  sumFin (5 ^ n) (fun x => sumFin (5 ^ n) (fun d =>
    quadAtomInd n L Qs a b x *
    quadAtomInd n L Qs a b (f5Add n x d) *
    quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) *
    quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨3, by decide⟩ d))))

/-- Key 4-AP quadratic manifold collapse:
    For EVERY `(x, d)` on `𝔽₅ⁿ`:
    `(x, x+d, x+2d, x+3d)` all lie in `atom(a, b)` IF AND ONLY IF:
    - `L(x) = a` AND `L(d) = 0` (`2 d₁` linear constraints, NOT `4 d₁`!), AND
    - `Q(x) = b` AND `Q(x+d) = b` AND `Q(x+2d) = b` (`3 d₂` quadratic constraints, NOT `4 d₂`!). -/
theorem quadAtomInd_ap4_collapse (n : Nat) (L : List (Fin (5 ^ n)))
    (Qs : List (Fin n → Fin n → Fin 5)) (hsym : ∀ M ∈ Qs, IsSymMatrix n M)
    (a b : List (Fin 5)) (x d : Fin (5 ^ n)) :
    quadAtomInd n L Qs a b x *
    quadAtomInd n L Qs a b (f5Add n x d) *
    quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) *
    quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) =
    (if L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a ∧
        L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
          List.replicate L.length ⟨0, by decide⟩ ∧
        Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b ∧
        Qs.map (fun M => (⟨evalQuad n M (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b ∧
        Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
     then 1 else 0) := by
  -- Helper: L(x + c•d) = L(x) when L(d) = 0; and L(x) = L(x+d) ⇒ L(d) = 0!
  have hLd0_iff :
      (L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a ∧
       L.map (fun r => (⟨f5Dot n r (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a) ↔
      (L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a ∧
       L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
         List.replicate L.length ⟨0, by decide⟩) := by
    constructor
    · rintro ⟨hx, hxd⟩
      refine ⟨hx, ?_⟩
      have heq : L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
          L.map (fun r => (⟨f5Dot n r (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) := hx.trans hxd.symm
      have hall := (list_map_eq_iff L _ _).mp heq
      have haux : ∀ M : List (Fin (5 ^ n)),
          (∀ r ∈ M, f5Dot n r d % 5 = 0) →
          M.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
          List.replicate M.length ⟨0, by decide⟩ := by
        intro M; induction M with
        | nil => intro _; rfl
        | cons r rs ih =>
          intro h; simp only [List.map_cons, List.length_cons, List.replicate_succ]
          have h0 : (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨0, by decide⟩ :=
            Fin.ext (h r (List.mem_cons_self ..))
          rw [h0, ih (fun s hs => h s (List.mem_cons_of_mem r hs))]
      exact haux L (fun r hr => by
        have h1 := congrArg Fin.val (hall r hr); dsimp only at h1
        have h2 := f5Dot_add_right n r x d; omega)
    · rintro ⟨hx, hd0⟩
      refine ⟨hx, ?_⟩
      rw [← hx]
      refine (list_map_eq_iff L _ _).mpr (fun r hr => Fin.ext ?_)
      have haux : ∀ M : List (Fin (5 ^ n)),
          M.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
          List.replicate M.length ⟨0, by decide⟩ → ∀ r ∈ M, f5Dot n r d % 5 = 0 := by
        intro M; induction M with
        | nil => intro _ _ hm; cases hm
        | cons s st ih =>
          intro heq r hm; simp only [List.map_cons, List.length_cons, List.replicate_succ] at heq
          injection heq with hs hst
          cases hm with
          | head => exact congrArg Fin.val hs
          | tail _ h' => exact ih hst r h'
      have h0 := haux L hd0 r hr
      dsimp only; rw [f5Dot_add_right]; omega
  have hL_shift :
      L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
        List.replicate L.length ⟨0, by decide⟩ →
      ∀ c : Fin 5,
        L.map (fun r => (⟨f5Dot n r (f5Add n x (f5SMul n c d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
        L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) := by
    intro hd0 c
    refine (list_map_eq_iff L _ _).mpr (fun r hr => Fin.ext ?_)
    have haux : ∀ M : List (Fin (5 ^ n)),
        M.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
        List.replicate M.length ⟨0, by decide⟩ → ∀ r ∈ M, f5Dot n r d % 5 = 0 := by
      intro M; induction M with
      | nil => intro _ _ hm; cases hm
      | cons s st ih =>
        intro heq r hm; simp only [List.map_cons, List.length_cons, List.replicate_succ] at heq
        injection heq with hs hst
        cases hm with
        | head => exact congrArg Fin.val hs
        | tail _ h' => exact ih hst r h'
    have h0 := haux L hd0 r hr
    dsimp only; rw [f5Dot_add_right, f5Dot_comm n r (f5SMul n c d), Nat.add_mod, f5Dot_smul_left, f5Dot_comm n d r]
    have hsm : (c.val * f5Dot n r d) % 5 = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero]
    rw [hsm, Nat.add_zero, Nat.mod_mod]
  have hQ_fourth :
      Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b →
      Qs.map (fun M => (⟨evalQuad n M (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b →
      Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b →
      Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b := by
    intro h0 h1 h2
    rw [← h0]
    have h01 := (list_map_eq_iff Qs _ _).mp (h0.trans h1.symm)
    have h02 := (list_map_eq_iff Qs _ _).mp (h0.trans h2.symm)
    refine (list_map_eq_iff Qs _ _).mpr (fun M hM => Fin.ext ?_)
    have e1 := congrArg Fin.val (h01 M hM); dsimp only at e1
    have e2 := congrArg Fin.val (h02 M hM); dsimp only at e2
    dsimp only
    rw [evalQuad_ap4_fourth_term n M (hsym M hM) x d]
    have hmod : (evalQuad n M x + 2 * evalQuad n M (f5Add n x d) +
        3 * evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d))) % 5 =
      (evalQuad n M x % 5 + 2 * (evalQuad n M (f5Add n x d) % 5) +
        3 * (evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5)) % 5 := by omega
    rw [hmod, ← e1, ← e2]; omega
  unfold quadAtomInd quadFactorEval
  by_cases hcond :
      L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a ∧
      L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) =
        List.replicate L.length ⟨0, by decide⟩ ∧
      Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b ∧
      Qs.map (fun M => (⟨evalQuad n M (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b ∧
      Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
  · obtain ⟨hLx, hLd, hQ0, hQ1, hQ2⟩ := hcond
    have hL1 := (hLd0_iff.mpr ⟨hLx, hLd⟩).2
    have hL2 : L.map (fun r => (⟨f5Dot n r (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a := by
      rw [hL_shift hLd ⟨2, by decide⟩, hLx]
    have hL3 : L.map (fun r => (⟨f5Dot n r (f5Add n x (f5SMul n ⟨3, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a := by
      rw [hL_shift hLd ⟨3, by decide⟩, hLx]
    have hQ3 := hQ_fourth hQ0 hQ1 hQ2
    simp only [hLx, hL1, hL2, hL3, hLd, hQ0, hQ1, hQ2, hQ3, and_self, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]
    by_cases h0 : (L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)),
        Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5))) = (a, b)
    · by_cases h1 : (L.map (fun r => (⟨f5Dot n r (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)),
          Qs.map (fun M => (⟨evalQuad n M (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5))) = (a, b)
      · by_cases h2 : (L.map (fun r => (⟨f5Dot n r (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)),
            Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5))) = (a, b)
        · exfalso; apply hcond
          injection h0 with hLx hQ0; injection h1 with hL1 hQ1; injection h2 with _ hQ2
          exact ⟨hLx, (hLd0_iff.mp ⟨hLx, hL1⟩).2, hQ0, hQ1, hQ2⟩
        · simp only [h2, ↓reduceIte, Nat.mul_zero, Nat.zero_mul]
      · simp only [h1, ↓reduceIte, Nat.mul_zero, Nat.zero_mul]
    · simp only [h0, ↓reduceIte, Nat.zero_mul]

/-- Exact bilinear-phase sum over `(x, d) ∈ 𝔽₅ⁿ × 𝔽₅ⁿ`:
    `∑_{x, d} ζ₅^{2 B_M(x, d) + r₁·x + r₂·d}` has `normSq2 ≤ 2 * 5^{2n} * |ker(M)|²`
    (in fact `5^R * normSq2 ≤ 2 * 5^{4n}` when `rank(M) ≥ R`!). -/
private theorem bilin_2var_sum_bias (n R : Nat) (M : Fin n → Fin n → Fin 5) (_hM : IsSymMatrix n M)
    (hrk : R ≤ matRank n M) (r1 r2 : Fin (5 ^ n)) :
    ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
        (Z5.normSq2 (Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.sumList (List.finRange (5 ^ n)) (fun d =>
            Z5.zeta (2 * evalBilin n M x d + f5Dot n r1 x + f5Dot n r2 d))))))
      (ZSqrt5.ofInt (2 * ((5 ^ (4 * n) : Nat) : Int))) := by
  -- Swap sum: outer d, inner x! For each fixed d, the x-sum is a pure linear character sum!
  have hswap :
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.sumList (List.finRange (5 ^ n)) (fun d =>
          Z5.zeta (2 * evalBilin n M x d + f5Dot n r1 x + f5Dot n r2 d))) =
      Z5.sumList (List.finRange (5 ^ n)) (fun d =>
        f5Char n r2 d *
          Z5.sumList (List.finRange (5 ^ n)) (fun x =>
            f5Char n (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1) x)) := by
    rw [Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun d _ => ?_)
    rw [← Z5.sumList_mul_left]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    unfold f5Char; rw [← Z5.zeta_add, ← Z5.zeta_mod (_ + _ + _), ← Z5.zeta_mod (_ + _)]
    congr 1
    have hda := f5Dot_add_left n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1 x
    have hsm := f5Dot_smul_left n ⟨2, by decide⟩ (f5MatVec n M d) x
    have hbm := evalBilin_mod5_eq_dot_matVec n M x d
    rw [f5Dot_comm n (f5MatVec n M d) x] at hsm; dsimp only at hsm
    omega
  rw [hswap]
  -- Evaluate inner x-sum via f5_char_orthog: equals 5^n iff 2 M d + r1 = 0!
  let S : Fin (5 ^ n) → Bool := fun d => decide (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1 = f5Zero n)
  -- At most |ker(M)| values of d satisfy S d = true!
  have hcnt_le : (List.finRange (5 ^ n) |>.filter S).length ≤ sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) := by
    cases hfil : (List.finRange (5 ^ n)).filter S with
    | nil => exact Nat.zero_le _
    | cons d0 _ =>
      have hd0_mem : d0 ∈ (List.finRange (5 ^ n)).filter S := by rw [hfil]; exact List.mem_cons_self ..
      have hd0_eq : f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d0)) r1 = f5Zero n :=
        of_decide_eq_true (List.mem_filter.mp hd0_mem).2
      -- Every d with S d = true has d - d0 ∈ ker(M)!
      have hsub_ker : ∀ d : Fin (5 ^ n), S d = true →
          inSubspace n (rowBasis n M) ((f5Group n).sub d d0) = true := by
        intro d hd
        have hdeq : f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1 = f5Zero n :=
          of_decide_eq_true hd
        rw [← f5MatVec_eq_zero_iff_inSubspace_rowBasis]
        apply f5_ext; intro i; apply Fin.ext
        rw [f5Decode_matVec, f5Decode_zero]
        have hdiff : f5SMul n ⟨2, by decide⟩ (f5MatVec n M d) = f5SMul n ⟨2, by decide⟩ (f5MatVec n M d0) := by
          have h1 := congrArg (fun z => (f5Group n).sub z r1) (hdeq.trans hd0_eq.symm)
          show _ = _
          have hc1 : (f5Group n).sub (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1) r1 =
              f5SMul n ⟨2, by decide⟩ (f5MatVec n M d) := (f5Group n).add_neg_cancel_right _ r1
          have hc2 : (f5Group n).sub (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d0)) r1) r1 =
              f5SMul n ⟨2, by decide⟩ (f5MatVec n M d0) := (f5Group n).add_neg_cancel_right _ r1
          rw [hc1, hc2] at h1; exact h1
        have hi := congrArg (fun z => (f5Decode n z i).val) hdiff
        rw [f5Decode_smul, f5Decode_smul, f5Decode_matVec, f5Decode_matVec] at hi
        have hadd := f5Dot_add_right n (matRow n M i) d (f5Neg n d0)
        have hneg := f5Dot_neg_right n (matRow n M i) d0
        show f5Dot n (matRow n M i) (f5Add n d (f5Neg n d0)) % 5 = 0
        dsimp only at hi; omega
      -- Translate sumFin of ker(M) by d0 to bound filter length!
      have htrans := (f5Group n).sumFinInt_translate d0 (fun y => (subspaceInd n (rowBasis n M) ((f5Group n).sub y d0) : Int))
      have hcard_eq : sumFin (5 ^ n) (fun d => subspaceInd n (rowBasis n M) ((f5Group n).sub d d0)) =
          sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) := by
        have h1 : ((sumFin (5 ^ n) (fun d => subspaceInd n (rowBasis n M) ((f5Group n).sub d d0)) : Nat) : Int) =
            ((sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) : Nat) : Int) := by
          unfold sumFin; rw [sumInt_ofNat, sumInt_ofNat]
          have h2 : sumFinInt (5 ^ n) (fun x => (subspaceInd n (rowBasis n M) ((f5Group n).sub ((f5Group n).add x d0) d0) : Int)) =
              sumFinInt (5 ^ n) (fun x => (subspaceInd n (rowBasis n M) x : Int)) := by
            unfold sumFinInt
            exact sumInt_congr _ (fun x _ => by
              have hc : (f5Group n).sub ((f5Group n).add x d0) d0 = x := (f5Group n).add_neg_cancel_right x d0
              rw [hc])
          exact htrans.symm.trans h2
        exact Int.ofNat.inj h1
      rw [← hfil, ← hcard_eq]
      have hle_sum : ∀ l : List (Fin (5 ^ n)),
          (l.filter S).length ≤ sumNat l (fun d => subspaceInd n (rowBasis n M) ((f5Group n).sub d d0)) := by
        intro l; induction l with
        | nil => exact Nat.le_refl 0
        | cons a t ih =>
          simp only [List.filter_cons, sumNat]
          cases ha : S a with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true =>
            simp only [↓reduceIte, List.length_cons]
            have h1 : subspaceInd n (rowBasis n M) ((f5Group n).sub a d0) = 1 := by
              unfold subspaceInd; rw [hsub_ker a ha]; rfl
            rw [h1]; omega
      exact hle_sum (List.finRange (5 ^ n))
  -- Rewrite the d-sum as 5^n * ∑_{d ∈ filter S} χ_{r2}(d)!
  have hrew_fil :
      Z5.sumList (List.finRange (5 ^ n)) (fun d =>
        f5Char n r2 d * Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          f5Char n (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1) x)) =
      Z5.ofInt ((5 ^ n : Nat) : Int) *
        Z5.sumList ((List.finRange (5 ^ n)).filter S) (fun d => f5Char n r2 d) := by
    rw [← Z5.sumList_mul_left]
    have haux : ∀ l : List (Fin (5 ^ n)),
        Z5.sumList l (fun d => f5Char n r2 d * Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          f5Char n (f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1) x)) =
        Z5.sumList (l.filter S) (fun d => Z5.ofInt ((5 ^ n : Nat) : Int) * f5Char n r2 d) := by
      intro l; induction l with
      | nil => rfl
      | cons d t ih =>
        simp only [Z5.sumList, List.filter_cons]
        rw [f5_char_orthog]
        by_cases h : f5Add n (f5SMul n ⟨2, by decide⟩ (f5MatVec n M d)) r1 = f5Zero n
        · have hSd : S d = true := decide_eq_true h
          simp only [h, hSd, ↓reduceIte, Z5.sumList]
          rw [ih, Z5.mul_comm (f5Char n r2 d)]
        · have hSd : S d = false := decide_eq_false h
          simp only [h, hSd, Bool.false_eq_true, ↓reduceIte]
          change f5Char n r2 d * Z5.zero + _ = _
          rw [Z5.mul_z5zero, Z5.z5zero_add, ih]
    exact haux (List.finRange (5 ^ n))
  rw [hrew_fil]
  -- Apply Z5.normSq2_mul and z5_sumList_normSq2_le_len_sq!
  have hm := Z5.normSq2_mul (Z5.ofInt ((5 ^ n : Nat) : Int))
    (Z5.sumList ((List.finRange (5 ^ n)).filter S) (fun d => f5Char n r2 d))
  rw [Z5.normSq2_ofInt] at hm
  have hns_eq : Z5.normSq2 (Z5.ofInt ((5 ^ n : Nat) : Int) *
        Z5.sumList ((List.finRange (5 ^ n)).filter S) (fun d => f5Char n r2 d)) =
      ZSqrt5.mul (ZSqrt5.ofInt (((5 ^ (2 * n) : Nat) : Int)))
        (Z5.normSq2 (Z5.sumList ((List.finRange (5 ^ n)).filter S) (fun d => f5Char n r2 d))) := by
    apply alg_zsqrt5_mul2_cancel
    rw [hm, ZSqrt5.mul_ofInt_assoc]
    congr 1; congr 1
    have h2n : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by rw [Nat.two_mul, Nat.pow_add]
    have h1 := congrArg (fun k : Nat => (k : Int)) h2n
    simp only [Int.natCast_mul] at h1; rw [h1]; grind
  rw [hns_eq]
  have hcs := z5_sumList_normSq2_le_len_sq ((List.finRange (5 ^ n)).filter S) (fun d => f5Char n r2 d)
  have hsum2 : ZSqrt5.sumList ((List.finRange (5 ^ n)).filter S) (fun d => Z5.normSq2 (f5Char n r2 d)) =
      ZSqrt5.ofInt (2 * (((List.finRange (5 ^ n)).filter S).length : Int)) := by
    have haux : ∀ l : List (Fin (5 ^ n)),
        ZSqrt5.sumList l (fun d => Z5.normSq2 (f5Char n r2 d)) = ZSqrt5.ofInt (2 * (l.length : Int)) := by
      intro l; induction l with
      | nil => rfl
      | cons d t ih =>
        have hu : Z5.normSq2 (f5Char n r2 d) = ZSqrt5.ofInt 2 := Z5.normSq2_zeta _
        simp only [ZSqrt5.sumList, hu, ih, List.length_cons, Int.natCast_add]
        unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; omega
    exact haux _
  rw [hsum2, ZSqrt5.mul_ofInt_ofInt] at hcs
  have hfac_nn : (0 : Int) ≤ ((5 ^ R : Nat) : Int) * ((5 ^ (2 * n) : Nat) : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hchain := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt hfac_nn) hcs
  rw [← ZSqrt5.mul_ofInt_assoc, ZSqrt5.mul_ofInt_ofInt] at hchain
  refine ZSqrt5.le_trans hchain (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
  -- Since len ≤ |ker(M)| and 5^R * |ker(M)| ≤ 5^n, we get 5^R * 5^{2n} * len² * 2 ≤ 2 * 5^{4n}!
  have hker := matKer_card_eq n M
  have h5R_ker : 5 ^ R * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) ≤ 5 ^ n := by
    calc 5 ^ R * sumFin (5 ^ n) (subspaceInd n (rowBasis n M))
        ≤ 5 ^ matRank n M * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hrk)
      _ = 5 ^ n := hker
  have hker_le_5n : sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) ≤ 5 ^ n := by
    have h1 : 1 ≤ 5 ^ R := Nat.pow_pos (by decide)
    calc sumFin (5 ^ n) (subspaceInd n (rowBasis n M))
        = 1 * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) := (Nat.one_mul _).symm
      _ ≤ 5 ^ R * sumFin (5 ^ n) (subspaceInd n (rowBasis n M)) := Nat.mul_le_mul_right _ h1
      _ ≤ 5 ^ n := h5R_ker
  have hlen_nat : 5 ^ R * ((List.finRange (5 ^ n)).filter S).length * ((List.finRange (5 ^ n)).filter S).length ≤
      5 ^ (2 * n) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_le_mul
      (Nat.le_trans (Nat.mul_le_mul_left _ hcnt_le) h5R_ker)
      (Nat.le_trans hcnt_le hker_le_5n)
  have htot_nat : 5 ^ R * 5 ^ (2 * n) * (((List.finRange (5 ^ n)).filter S).length *
      (2 * ((List.finRange (5 ^ n)).filter S).length)) ≤ 2 * 5 ^ (4 * n) := by
    have h4n : 5 ^ (4 * n) = 5 ^ (2 * n) * 5 ^ (2 * n) := by
      have : 4 * n = 2 * n + 2 * n := by omega
      rw [this, Nat.pow_add]
    rw [h4n]
    have hrew : 5 ^ R * 5 ^ (2 * n) * (((List.finRange (5 ^ n)).filter S).length *
        (2 * ((List.finRange (5 ^ n)).filter S).length)) =
        2 * (5 ^ (2 * n) * (5 ^ R * ((List.finRange (5 ^ n)).filter S).length *
          ((List.finRange (5 ^ n)).filter S).length)) := by
      -- pure Nat associativity/commutativity
      have h1 : ∀ a b c : Nat, a * b * (c * (2 * c)) = 2 * (b * (a * c * c)) := fun a b c => by grind
      exact h1 _ _ _
    rw [hrew]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlen_nat)
  have hcast := Int.ofNat_le.mpr htot_nat
  simp only [Int.natCast_mul] at hcast
  exact hcast

/-- Helper: 2-variable `(x, d)` quadratic sum bound for ANY `(v0, v1, v2) ≠ (0, 0, 0)` on a
    rank-`R` regular quadratic family `Qs`:
      `5^R * normSq2(∑_{x, d} ζ₅^{(v0·Q)(x) + (v1·Q)(x+d) + (v2·Q)(x+2d) + r₁·x + r₂·d}) ≤ 2 * 5^{4n}`! -/
private theorem quad_ap4_2var_gauss_bound (n R : Nat)
    (Qs : List (Fin n → Fin n → Fin 5)) (hsym : ∀ M ∈ Qs, IsSymMatrix n M)
    (hreg : IsRankRegular n Qs R)
    (v0 v1 v2 : List (Fin 5))
    (hv0 : v0 ∈ allTuples5 Qs.length) (hv1 : v1 ∈ allTuples5 Qs.length) (hv2 : v2 ∈ allTuples5 Qs.length)
    (hnotall0 : ¬ (v0 = List.replicate Qs.length ⟨0, by decide⟩ ∧
                   v1 = List.replicate Qs.length ⟨0, by decide⟩ ∧
                   v2 = List.replicate Qs.length ⟨0, by decide⟩))
    (r1 r2 : Fin (5 ^ n)) :
    ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
        (Z5.normSq2 (Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.sumList (List.finRange (5 ^ n)) (fun d =>
            Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
              evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
              evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
              f5Dot n r1 x + f5Dot n r2 d))))))
      (ZSqrt5.ofInt (2 * ((5 ^ (4 * n) : Nat) : Int))) := by
  let d2 := Qs.length
  let z0 := List.replicate d2 (⟨0, by decide⟩ : Fin 5)
  -- Define pointwise mod-5 linear combinations of coefficient lists:
  -- cA0 = v0 + v1 + v2, cA1 = v1 + 2 v2, cA2 = v1 + 4 v2!
  let comb3 : List (Fin 5) → List (Fin 5) → List (Fin 5) → (Nat → Nat → Nat → Nat) → List (Fin 5) :=
    fun u w y f =>
      (List.zip u (List.zip w y)).map (fun t => ⟨f t.1.val t.2.1.val t.2.2.val % 5, Nat.mod_lt _ (by decide)⟩)
  let cA0 := comb3 v0 v1 v2 (fun a b c => a + b + c)
  let cA1 := comb3 v0 v1 v2 (fun _ b c => b + 2 * c)
  let cA2 := comb3 v0 v1 v2 (fun _ b c => b + 4 * c)
  have hv0l := (allTuples5_mem_iff d2 v0).mp hv0
  have hv1l := (allTuples5_mem_iff d2 v1).mp hv1
  have hv2l := (allTuples5_mem_iff d2 v2).mp hv2
  have hcomb_len : ∀ f, (comb3 v0 v1 v2 f).length = d2 := fun f => by
    dsimp only [comb3]; simp only [List.length_map, List.length_zip, hv0l, hv1l, hv2l, Nat.min_self]
  have hcA0_mem : cA0 ∈ allTuples5 d2 := (allTuples5_mem_iff d2 cA0).mpr (hcomb_len (fun a b c => a + b + c))
  have hcA1_mem : cA1 ∈ allTuples5 d2 := (allTuples5_mem_iff d2 cA1).mpr (hcomb_len (fun _ b c => b + 2 * c))
  have hcA2_mem : cA2 ∈ allTuples5 d2 := (allTuples5_mem_iff d2 cA2).mpr (hcomb_len (fun _ b c => b + 4 * c))
  -- Nonsingular 3×3 determinant (= 2 ≠ 0 mod 5): at least one of cA0, cA1, cA2 is nonzero!
  have hnot_all_zero_A : ¬ (cA0 = z0 ∧ cA1 = z0 ∧ cA2 = z0) := by
    rintro ⟨h0, h1, h2⟩
    apply hnotall0
    have haux : ∀ (u w y : List (Fin 5)), u.length = w.length → w.length = y.length →
        comb3 u w y (fun a b c => a + b + c) = List.replicate u.length ⟨0, by decide⟩ →
        comb3 u w y (fun _ b c => b + 2 * c) = List.replicate u.length ⟨0, by decide⟩ →
        comb3 u w y (fun _ b c => b + 4 * c) = List.replicate u.length ⟨0, by decide⟩ →
        u = List.replicate u.length ⟨0, by decide⟩ ∧
        w = List.replicate w.length ⟨0, by decide⟩ ∧
        y = List.replicate y.length ⟨0, by decide⟩ := by
      intro u; induction u with
      | nil =>
        intro w y h1' h2' _ _ _
        cases w with
        | nil =>
          cases y with
          | nil => exact ⟨rfl, rfl, rfl⟩
          | cons _ _ => simp at h2'
        | cons _ _ => simp at h1'
      | cons a ut ih =>
        intro w y h1' h2' e0 e1 e2
        cases w with
        | nil => simp at h1'
        | cons b wt =>
          cases y with
          | nil => simp at h2'
          | cons c yt =>
            simp only [List.length_cons] at h1' h2'
            dsimp only [comb3] at e0 e1 e2
            simp only [List.zip_cons_cons, List.map_cons, List.length_cons, List.replicate_succ] at e0 e1 e2
            injection e0 with ha0 ht0; injection e1 with ha1 ht1; injection e2 with ha2 ht2
            have h0v := congrArg Fin.val ha0; have h1v := congrArg Fin.val ha1; have h2v := congrArg Fin.val ha2
            dsimp only at h0v h1v h2v
            have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
            have ha0' : a = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
            have hb0' : b = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
            have hc0' : c = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
            obtain ⟨hut, hwt, hyt⟩ := ih wt yt (by omega) (by omega) ht0 ht1 ht2
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.length_cons, List.replicate_succ]; rw [ha0']; conv => lhs; rw [hut]
            · simp only [List.length_cons, List.replicate_succ]; rw [hb0']; conv => lhs; rw [hwt]
            · simp only [List.length_cons, List.replicate_succ]; rw [hc0']; conv => lhs; rw [hyt]
    have hres := haux v0 v1 v2 (by omega) (by omega)
      (by rw [hv0l]; exact h0) (by rw [hv0l]; exact h1) (by rw [hv0l]; exact h2)
    rw [hv0l, hv1l, hv2l] at hres; exact hres
  -- Rewrite exponent identically mod 5 into Q_{cA0}(x) + 2 B_{cA1}(x, d) + Q_{cA2}(d)!
  have hexp_eq : ∀ x d : Fin (5 ^ n),
      (evalQuad n (matLinComb n Qs v0) x +
        evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
        evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d))) % 5 =
      (evalQuad n (matLinComb n Qs cA0) x +
        2 * evalBilin n (matLinComb n Qs cA1) x d +
        evalQuad n (matLinComb n Qs cA2) d) % 5 := by
    intro x d
    have hM1 := isSymMatrix_matLinComb n Qs v1 hsym
    have hM2 := isSymMatrix_matLinComb n Qs v2 hsym
    have hq1 := evalQuad_add n (matLinComb n Qs v1) hM1 x d
    have hq2 : evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5 =
        (evalQuad n (matLinComb n Qs v2) x + 4 * evalBilin n (matLinComb n Qs v2) x d +
          4 * evalQuad n (matLinComb n Qs v2) d) % 5 := by
      rw [evalQuad_add n _ hM2]
      have hb2 := evalBilin_smul_right n (matLinComb n Qs v2) ⟨2, by decide⟩ x d
      have hq2' := evalQuad_smul n (matLinComb n Qs v2) hM2 ⟨2, by decide⟩ d
      have hst : (evalQuad n (matLinComb n Qs v2) x +
          2 * evalBilin n (matLinComb n Qs v2) x (f5SMul n ⟨2, by decide⟩ d) +
          evalQuad n (matLinComb n Qs v2) (f5SMul n ⟨2, by decide⟩ d)) % 5 =
        (evalQuad n (matLinComb n Qs v2) x +
          2 * (evalBilin n (matLinComb n Qs v2) x (f5SMul n ⟨2, by decide⟩ d) % 5) +
          evalQuad n (matLinComb n Qs v2) (f5SMul n ⟨2, by decide⟩ d) % 5) % 5 := by omega
      rw [hst, hb2, hq2']; dsimp only; omega
    -- Match matrix entries of matLinComb!
    have hmat_entry : ∀ i j : Fin n,
        ((matLinComb n Qs cA0 i j).val = ((matLinComb n Qs v0 i j).val + (matLinComb n Qs v1 i j).val + (matLinComb n Qs v2 i j).val) % 5) ∧
        ((matLinComb n Qs cA1 i j).val = ((matLinComb n Qs v1 i j).val + 2 * (matLinComb n Qs v2 i j).val) % 5) ∧
        ((matLinComb n Qs cA2 i j).val = ((matLinComb n Qs v1 i j).val + 4 * (matLinComb n Qs v2 i j).val) % 5) := by
      intro i j
      have haux : ∀ (Ms : List (Fin n → Fin n → Fin 5)) (u w y : List (Fin 5)),
          u.length = Ms.length → w.length = Ms.length → y.length = Ms.length →
          ((matLinComb n Ms (comb3 u w y (fun a b c => a + b + c)) i j).val =
            ((matLinComb n Ms u i j).val + (matLinComb n Ms w i j).val + (matLinComb n Ms y i j).val) % 5) ∧
          ((matLinComb n Ms (comb3 u w y (fun _ b c => b + 2 * c)) i j).val =
            ((matLinComb n Ms w i j).val + 2 * (matLinComb n Ms y i j).val) % 5) ∧
          ((matLinComb n Ms (comb3 u w y (fun _ b c => b + 4 * c)) i j).val =
            ((matLinComb n Ms w i j).val + 4 * (matLinComb n Ms y i j).val) % 5) := by
        intro Ms; induction Ms with
        | nil =>
          intro u w y hu' hw' hy'
          cases u with
          | nil =>
            cases w with
            | nil =>
              cases y with
              | nil => exact ⟨rfl, rfl, rfl⟩
              | cons _ _ => simp at hy'
            | cons _ _ => simp at hw'
          | cons _ _ => simp at hu'
        | cons M Mt ih =>
          intro u w y hu' hw' hy'
          cases u with
          | nil => simp at hu'
          | cons a ut =>
            cases w with
            | nil => simp at hw'
            | cons b wt =>
              cases y with
              | nil => simp at hy'
              | cons c yt =>
                simp only [List.length_cons] at hu' hw' hy'
                obtain ⟨ih0, ih1, ih2⟩ := ih ut wt yt (by omega) (by omega) (by omega)
                simp only [comb3, List.zip_cons_cons, List.map_cons, matLinComb] at ih0 ih1 ih2 ⊢
                refine ⟨?_, ?_, ?_⟩
                · rw [ih0]
                  have h1 : (((a.val + b.val + c.val) % 5) * (M i j).val) % 5 =
                      ((a.val + b.val + c.val) * (M i j).val) % 5 := by
                    rw [Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod]
                  have h2 : (a.val + b.val + c.val) * (M i j).val =
                      a.val * (M i j).val + b.val * (M i j).val + c.val * (M i j).val := by
                    rw [Nat.add_mul, Nat.add_mul]
                  omega
                · rw [ih1]
                  have h1 : (((b.val + 2 * c.val) % 5) * (M i j).val) % 5 =
                      ((b.val + 2 * c.val) * (M i j).val) % 5 := by
                    rw [Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod]
                  have h2 : (b.val + 2 * c.val) * (M i j).val =
                      b.val * (M i j).val + 2 * (c.val * (M i j).val) := by
                    rw [Nat.add_mul, Nat.mul_assoc]
                  omega
                · rw [ih2]
                  have h1 : (((b.val + 4 * c.val) % 5) * (M i j).val) % 5 =
                      ((b.val + 4 * c.val) * (M i j).val) % 5 := by
                    rw [Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod]
                  have h2 : (b.val + 4 * c.val) * (M i j).val =
                      b.val * (M i j).val + 4 * (c.val * (M i j).val) := by
                    rw [Nat.add_mul, Nat.mul_assoc]
                  omega
      exact haux Qs v0 v1 v2 hv0l hv1l hv2l
    -- Sum entry identities to evalQuad/evalBilin identities!
    have hQA0 : evalQuad n (matLinComb n Qs cA0) x % 5 =
        (evalQuad n (matLinComb n Qs v0) x + evalQuad n (matLinComb n Qs v1) x + evalQuad n (matLinComb n Qs v2) x) % 5 := by
      unfold evalQuad evalBilin sumFin; rw [← sumNat_add, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
      rw [← sumNat_add, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
      rw [(hmat_entry i j).1, Nat.mul_assoc, Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod,
          Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hBA1 : evalBilin n (matLinComb n Qs cA1) x d % 5 =
        (evalBilin n (matLinComb n Qs v1) x d + 2 * evalBilin n (matLinComb n Qs v2) x d) % 5 := by
      unfold evalBilin sumFin; rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
      rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
      rw [(hmat_entry i j).2.1, Nat.mul_assoc, Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod,
          Nat.add_mul, ← Nat.mul_assoc]
      congr 1; congr 1; rw [Nat.mul_assoc, Nat.mul_assoc]
    have hQA2 : evalQuad n (matLinComb n Qs cA2) d % 5 =
        (evalQuad n (matLinComb n Qs v1) d + 4 * evalQuad n (matLinComb n Qs v2) d) % 5 := by
      unfold evalQuad evalBilin sumFin; rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun i _ => ?_)
      rw [← sumNat_mul_left, ← sumNat_add]
      refine sumNat_mod5_congr (List.finRange n) _ _ (fun j _ => ?_)
      rw [(hmat_entry i j).2.2, Nat.mul_assoc, Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod,
          Nat.add_mul, ← Nat.mul_assoc]
      congr 1; congr 1; rw [Nat.mul_assoc, Nat.mul_assoc]
    have hL : (evalQuad n (matLinComb n Qs v0) x + evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
        evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d))) % 5 =
      (evalQuad n (matLinComb n Qs v0) x + evalQuad n (matLinComb n Qs v1) (f5Add n x d) % 5 +
        evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5) % 5 := by omega
    have hR : (evalQuad n (matLinComb n Qs cA0) x + 2 * evalBilin n (matLinComb n Qs cA1) x d +
        evalQuad n (matLinComb n Qs cA2) d) % 5 =
      (evalQuad n (matLinComb n Qs cA0) x % 5 + 2 * (evalBilin n (matLinComb n Qs cA1) x d % 5) +
        evalQuad n (matLinComb n Qs cA2) d % 5) % 5 := by omega
    rw [hL, hR, hq1, hq2, hQA0, hBA1, hQA2]; omega
  -- Rewrite the 2-variable sum using hexp_eq!
  have hsum_rew :
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.sumList (List.finRange (5 ^ n)) (fun d =>
          Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
            evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n r1 x + f5Dot n r2 d))) =
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.sumList (List.finRange (5 ^ n)) (fun d =>
          Z5.zeta (evalQuad n (matLinComb n Qs cA0) x +
            2 * evalBilin n (matLinComb n Qs cA1) x d +
            evalQuad n (matLinComb n Qs cA2) d +
            f5Dot n r1 x + f5Dot n r2 d))) := by
    refine Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => ?_))
    rw [← Z5.zeta_mod]; conv => rhs; rw [← Z5.zeta_mod]
    congr 1; have he := hexp_eq x d; omega
  rw [hsum_rew]
  -- 3-Case Split on (cA0, cA2, cA1)!
  by_cases h0 : cA0 ≠ z0
  · -- Case 1: cA0 ≠ 0! Swap to outer d, inner x is quadGaussSum(cA0, r1 + 2 M_{cA1} d)!
    rw [Z5.sumList_swap]
    have hinner : ∀ d : Fin (5 ^ n),
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.zeta (evalQuad n (matLinComb n Qs cA0) x +
            2 * evalBilin n (matLinComb n Qs cA1) x d +
            evalQuad n (matLinComb n Qs cA2) d +
            f5Dot n r1 x + f5Dot n r2 d)) =
        Z5.zeta (evalQuad n (matLinComb n Qs cA2) d + f5Dot n r2 d) *
          quadGaussSum n (matLinComb n Qs cA0)
            (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d))) := by
      intro d; unfold quadGaussSum; rw [← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun x _ => ?_)
      rw [← Z5.zeta_add, ← Z5.zeta_mod]; conv => rhs; rw [← Z5.zeta_mod]
      congr 1
      have hda := f5Dot_add_left n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d)) x
      have hsm := f5Dot_smul_left n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d) x
      have hbm := evalBilin_mod5_eq_dot_matVec n (matLinComb n Qs cA1) x d
      rw [f5Dot_comm n (f5MatVec n (matLinComb n Qs cA1) d) x] at hsm; dsimp only at hsm
      omega
    rw [Z5.sumList_congr _ (fun d _ => hinner d)]
    have hcs := z5_sumList_normSq2_le_len_sq (List.finRange (5 ^ n)) (fun d =>
      Z5.zeta (evalQuad n (matLinComb n Qs cA2) d + f5Dot n r2 d) *
        quadGaussSum n (matLinComb n Qs cA0)
          (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d))))
    have h5R_nn : (0 : Int) ≤ ((5 ^ R : Nat) : Int) := Int.natCast_nonneg _
    have hm1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h5R_nn) hcs
    rw [List.length_finRange, ZSqrt5.mul_ofInt_assoc, Int.mul_comm ((5 ^ R : Nat) : Int),
        ← ZSqrt5.mul_ofInt_assoc, ← ZSqrt5.sumList_mul_left] at hm1
    have hpt : ∀ d ∈ List.finRange (5 ^ n),
        ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
          (Z5.normSq2 (Z5.zeta (evalQuad n (matLinComb n Qs cA2) d + f5Dot n r2 d) *
            quadGaussSum n (matLinComb n Qs cA0)
              (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d))))))
          (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
      intro d _
      have hu : Z5.normSq2 (Z5.zeta (evalQuad n (matLinComb n Qs cA2) d + f5Dot n r2 d) *
            quadGaussSum n (matLinComb n Qs cA0)
              (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d)))) =
          Z5.normSq2 (quadGaussSum n (matLinComb n Qs cA0)
              (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d)))) := by
        have h := Z5.normSq2_mul (Z5.zeta (evalQuad n (matLinComb n Qs cA2) d + f5Dot n r2 d))
          (quadGaussSum n (matLinComb n Qs cA0)
            (f5Add n r1 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) d))))
        rw [Z5.normSq2_zeta] at h; exact alg_zsqrt5_mul2_cancel h
      rw [hu]
      exact f5_quad_form_bias_of_rank_ge n (matLinComb n Qs cA0)
        (isSymMatrix_matLinComb n Qs cA0 hsym) _ R (hreg cA0 hcA0_mem h0)
    have hsum_le := ZSqrt5.sumList_le (List.finRange (5 ^ n)) hpt
    have hconst : ∀ (l : List (Fin (5 ^ n))) (c : Int),
        ZSqrt5.sumList l (fun _ => ZSqrt5.ofInt c) = ZSqrt5.ofInt ((l.length : Int) * c) := by
      intro l c; induction l with
      | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp
      | cons _ t ih =>
        simp only [ZSqrt5.sumList, ih, List.length_cons, Int.natCast_add]
        unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
    rw [hconst, List.length_finRange] at hsum_le
    have hm2 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg (5 ^ n))) hsum_le
    rw [ZSqrt5.mul_ofInt_ofInt] at hm2
    refine ZSqrt5.le_trans (ZSqrt5.le_trans hm1 hm2) (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
    have h4n : 5 ^ (4 * n) = 5 ^ n * (5 ^ n * 5 ^ (2 * n)) := by
      have : 4 * n = n + (n + 2 * n) := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
    have h1 := congrArg (fun k : Nat => (k : Int)) h4n
    simp only [Int.natCast_mul] at h1; rw [h1]; grind
  · by_cases h2 : cA2 ≠ z0
    · -- Case 2: cA2 ≠ 0! Outer x, inner d is quadGaussSum(cA2, r2 + 2 M_{cA1} x)!
      have hinner : ∀ x : Fin (5 ^ n),
          Z5.sumList (List.finRange (5 ^ n)) (fun d =>
            Z5.zeta (evalQuad n (matLinComb n Qs cA0) x +
              2 * evalBilin n (matLinComb n Qs cA1) x d +
              evalQuad n (matLinComb n Qs cA2) d +
              f5Dot n r1 x + f5Dot n r2 d)) =
          Z5.zeta (evalQuad n (matLinComb n Qs cA0) x + f5Dot n r1 x) *
            quadGaussSum n (matLinComb n Qs cA2)
              (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x))) := by
        intro x; unfold quadGaussSum; rw [← Z5.sumList_mul_left]
        refine Z5.sumList_congr _ (fun d _ => ?_)
        rw [← Z5.zeta_add, ← Z5.zeta_mod]; conv => rhs; rw [← Z5.zeta_mod]
        congr 1
        have hda := f5Dot_add_left n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x)) d
        have hsm := f5Dot_smul_left n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x) d
        have hbm := evalBilin_mod5_eq_dot_matVec n (matLinComb n Qs cA1) d x
        rw [evalBilin_symm n _ (isSymMatrix_matLinComb n Qs cA1 hsym) d x] at hbm
        rw [f5Dot_comm n (f5MatVec n (matLinComb n Qs cA1) x) d] at hsm; dsimp only at hsm
        omega
      rw [Z5.sumList_congr _ (fun x _ => hinner x)]
      have hcs := z5_sumList_normSq2_le_len_sq (List.finRange (5 ^ n)) (fun x =>
        Z5.zeta (evalQuad n (matLinComb n Qs cA0) x + f5Dot n r1 x) *
          quadGaussSum n (matLinComb n Qs cA2)
            (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x))))
      have h5R_nn : (0 : Int) ≤ ((5 ^ R : Nat) : Int) := Int.natCast_nonneg _
      have hm1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h5R_nn) hcs
      rw [List.length_finRange, ZSqrt5.mul_ofInt_assoc, Int.mul_comm ((5 ^ R : Nat) : Int),
          ← ZSqrt5.mul_ofInt_assoc, ← ZSqrt5.sumList_mul_left] at hm1
      have hpt : ∀ x ∈ List.finRange (5 ^ n),
          ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
            (Z5.normSq2 (Z5.zeta (evalQuad n (matLinComb n Qs cA0) x + f5Dot n r1 x) *
              quadGaussSum n (matLinComb n Qs cA2)
                (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x))))))
            (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
        intro x _
        have hu : Z5.normSq2 (Z5.zeta (evalQuad n (matLinComb n Qs cA0) x + f5Dot n r1 x) *
              quadGaussSum n (matLinComb n Qs cA2)
                (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x)))) =
            Z5.normSq2 (quadGaussSum n (matLinComb n Qs cA2)
                (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x)))) := by
          have h := Z5.normSq2_mul (Z5.zeta (evalQuad n (matLinComb n Qs cA0) x + f5Dot n r1 x))
            (quadGaussSum n (matLinComb n Qs cA2)
              (f5Add n r2 (f5SMul n ⟨2, by decide⟩ (f5MatVec n (matLinComb n Qs cA1) x))))
          rw [Z5.normSq2_zeta] at h; exact alg_zsqrt5_mul2_cancel h
        rw [hu]
        exact f5_quad_form_bias_of_rank_ge n (matLinComb n Qs cA2)
          (isSymMatrix_matLinComb n Qs cA2 hsym) _ R (hreg cA2 hcA2_mem h2)
      have hsum_le := ZSqrt5.sumList_le (List.finRange (5 ^ n)) hpt
      have hconst : ∀ (l : List (Fin (5 ^ n))) (c : Int),
          ZSqrt5.sumList l (fun _ => ZSqrt5.ofInt c) = ZSqrt5.ofInt ((l.length : Int) * c) := by
        intro l c; induction l with
        | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp
        | cons _ t ih =>
          simp only [ZSqrt5.sumList, ih, List.length_cons, Int.natCast_add]
          unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
      rw [hconst, List.length_finRange] at hsum_le
      have hm2 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg (5 ^ n))) hsum_le
      rw [ZSqrt5.mul_ofInt_ofInt] at hm2
      refine ZSqrt5.le_trans (ZSqrt5.le_trans hm1 hm2) (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
      have h4n : 5 ^ (4 * n) = 5 ^ n * (5 ^ n * 5 ^ (2 * n)) := by
        have : 4 * n = n + (n + 2 * n) := by omega
        rw [this, Nat.pow_add, Nat.pow_add]
      have h1 := congrArg (fun k : Nat => (k : Int)) h4n
      simp only [Int.natCast_mul] at h1; rw [h1]; grind
    · -- Case 3: cA0 = 0 AND cA2 = 0, so cA1 ≠ 0! Pure bilinear form → bilin_2var_sum_bias!
      have hc0 : cA0 = z0 := Classical.byContradiction h0
      have hc2 : cA2 = z0 := Classical.byContradiction h2
      have hc1 : cA1 ≠ z0 := fun h1 => hnot_all_zero_A ⟨hc0, h1, hc2⟩
      have hqz : ∀ x : Fin (5 ^ n), evalQuad n (matLinComb n Qs z0) x % 5 = 0 := by
        intro x; rw [evalQuad_matLinComb]
        have haux : ∀ (M : List (Fin n → Fin n → Fin 5)),
            sumNat (List.zip (List.replicate M.length (⟨0, by decide⟩ : Fin 5)) M) (fun p => p.1.val * evalQuad n p.2 x) = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons Q Qt ih =>
            simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, sumNat, Nat.zero_mul, Nat.zero_add, ih]
        rw [haux Qs]
      have hclean :
          Z5.sumList (List.finRange (5 ^ n)) (fun x =>
            Z5.sumList (List.finRange (5 ^ n)) (fun d =>
              Z5.zeta (evalQuad n (matLinComb n Qs cA0) x +
                2 * evalBilin n (matLinComb n Qs cA1) x d +
                evalQuad n (matLinComb n Qs cA2) d +
                f5Dot n r1 x + f5Dot n r2 d))) =
          Z5.sumList (List.finRange (5 ^ n)) (fun x =>
            Z5.sumList (List.finRange (5 ^ n)) (fun d =>
              Z5.zeta (2 * evalBilin n (matLinComb n Qs cA1) x d + f5Dot n r1 x + f5Dot n r2 d))) := by
        refine Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => ?_))
        rw [hc0, hc2, ← Z5.zeta_mod]; conv => rhs; rw [← Z5.zeta_mod]
        congr 1; have hx0 := hqz x; have hd0 := hqz d; omega
      rw [hclean]
      exact bilin_2var_sum_bias n R (matLinComb n Qs cA1)
        (isSymMatrix_matLinComb n Qs cA1 hsym) (hreg cA1 hcA1_mem hc1) r1 r2

/-- **Theorem 2C — 4-AP Nil-Bohr Counting Lemma with Exact `5^{+d₂}` Quadratic Manifold Enhancement
    (`quad_factor_ap4_counting_f5`)**:
    For EVERY rank-`R` regular quadratic factor `(L, Qs)` (`L` linearly independent of length `d₁`,
    `Qs` symmetric of length `d₂`) and EVERY atom `(a, b)`:
      `5^R * (5^{2 d₁ + 3 d₂} * AP₄(atom(a, b)) - 5^{2n})^2 ≤ 5^{4n + 4 d₁ + 6 d₂}`!
    In particular, a rank-regular atom has `≈ 5^{2n - 2d₁ - 3d₂}` 4-APs — an EXACT `5^{2d₁ + d₂}`
    enhancement over random subsets of density `5^{-(d₁+d₂)}` (the `5^{+d₂}` factor comes directly
    from `Δ_d^3 Q ≡ 0 mod 5`)! -/
theorem quad_factor_ap4_counting_f5 (n R : Nat)
    (L : List (Fin (5 ^ n))) (hli : f5LinIndep n L)
    (Qs : List (Fin n → Fin n → Fin 5)) (hsym : ∀ M ∈ Qs, IsSymMatrix n M)
    (hreg : IsRankRegular n Qs R)
    (a b : List (Fin 5)) (ha : a.length = L.length) (hb : b.length = Qs.length) :
    ((5 ^ R : Nat) : Int) *
      (((5 ^ (2 * L.length + 3 * Qs.length) : Nat) : Int) * (quadAtomAP4Count n L Qs a b : Int) -
        ((5 ^ (2 * n) : Nat) : Int)) ^ 2 ≤
    ((5 ^ (4 * n + 4 * L.length + 6 * Qs.length) : Nat) : Int) := by
  let d1 := L.length
  let d2 := Qs.length
  let z1 := List.replicate d1 (⟨0, by decide⟩ : Fin 5)
  let z2 := List.replicate d2 (⟨0, by decide⟩ : Fin 5)
  -- Index set of all 5-tuples (u1, u2, v0, v1, v2) ∈ 𝔽₅^{2 d1 + 3 d2}
  let uPairs := (allTuples5 d1).flatMap (fun u1 => (allTuples5 d1).map (fun u2 => (u1, u2)))
  let vPairs := (allTuples5 d2).flatMap (fun v1 => (allTuples5 d2).map (fun v2 => (v1, v2)))
  let vTriples := (allTuples5 d2).flatMap (fun v0 => vPairs.map (fun vp => (v0, vp)))
  let allIdx := uPairs.flatMap (fun up => vTriples.map (fun vt => (up, vt)))
  let zAll : (List (Fin 5) × List (Fin 5)) × (List (Fin 5) × (List (Fin 5) × List (Fin 5))) :=
    ((z1, z1), (z2, (z2, z2)))
  let term : ((List (Fin 5) × List (Fin 5)) × (List (Fin 5) × (List (Fin 5) × List (Fin 5)))) → Z5 :=
    fun idx =>
      let u1 := idx.1.1; let u2 := idx.1.2
      let v0 := idx.2.1; let v1 := idx.2.2.1; let v2 := idx.2.2.2
      Z5.conj (Z5.zeta (dotList5 u1 a + dotList5 v0 b + dotList5 v1 b + dotList5 v2 b)) *
      Z5.sumList (List.finRange (5 ^ n)) (fun x =>
        Z5.sumList (List.finRange (5 ^ n)) (fun d =>
          Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
            evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d)))
  -- Step 1: Exact Fourier expansion of 5^{2d1+3d2} * quadAtomAP4Count!
  have hexpand :
      Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) * quadAtomAP4Count n L Qs a b : Nat) : Int)) =
      Z5.sumList allIdx term := by
    -- Pointwise product of the 5 orthogonality factors equals 5^{2d1+3d2} * 1_{4AP in atom(a,b)}(x,d)!
    have hpt : ∀ x d : Fin (5 ^ n),
        Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) *
          (quadAtomInd n L Qs a b x *
           quadAtomInd n L Qs a b (f5Add n x d) *
           quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) *
           quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨3, by decide⟩ d))) : Nat) : Int)) =
        (Z5.sumList (allTuples5 d1) (fun u1 => Z5.conj (Z5.zeta (dotList5 u1 a)) * f5Char n (f5LinComb n L u1) x) *
         Z5.sumList (allTuples5 d1) (fun u2 => Z5.conj (Z5.zeta (dotList5 u2 z1)) * f5Char n (f5LinComb n L u2) d)) *
        (Z5.sumList (allTuples5 d2) (fun v0 => Z5.conj (Z5.zeta (dotList5 v0 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v0) x)) *
         (Z5.sumList (allTuples5 d2) (fun v1 => Z5.conj (Z5.zeta (dotList5 v1 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v1) (f5Add n x d))) *
          Z5.sumList (allTuples5 d2) (fun v2 => Z5.conj (Z5.zeta (dotList5 v2 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)))))) := by
      intro x d
      rw [quadAtomInd_ap4_collapse n L Qs hsym a b x d]
      rw [← prodFiberOrthog_expand n L a ha x, prodFiberOrthog_eq_ind n L a ha x,
          ← prodFiberOrthog_expand n L z1 List.length_replicate d, prodFiberOrthog_eq_ind n L z1 List.length_replicate d,
          sumTuples_quad_orthog n Qs b hb x,
          sumTuples_quad_orthog n Qs b hb (f5Add n x d),
          sumTuples_quad_orthog n Qs b hb (f5Add n x (f5SMul n ⟨2, by decide⟩ d))]
      -- Convert inFiber to map equality
      have hfib : ∀ (w : List (Fin 5)) (hw : w.length = d1) (y : Fin (5 ^ n)),
          inFiber n L w y = decide (L.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = w) := by
        intro w hw y
        have haux : ∀ (M : List (Fin (5 ^ n))) (v : List (Fin 5)), v.length = M.length →
            inFiber n M v y = decide (M.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = v) := by
          intro M; induction M with
          | nil => intro v hv; cases v with | nil => rfl | cons _ _ => simp at hv
          | cons r rs ih =>
            intro v hv; cases v with
            | nil => simp at hv
            | cons t ts =>
              simp only [List.length_cons] at hv; simp only [inFiber, List.map_cons, ih ts (by omega)]
              by_cases h1 : f5Dot n r y % 5 = t.val
              · have hfin : (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = t := Fin.ext h1
                by_cases h2 : rs.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = ts
                · have heq : (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                      rs.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = t :: ts := by rw [hfin, h2]
                  rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true heq]; rfl
                · have hne : (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                      rs.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ t :: ts := by
                    intro h; injection h with _ h'; exact h2 h'
                  rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hne]; rfl
              · have hne : (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ::
                    rs.map (fun r => (⟨f5Dot n r y % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ t :: ts := by
                  intro h; injection h with h' _; exact h1 (congrArg Fin.val h')
                rw [decide_eq_false h1, decide_eq_false hne]; rfl
        exact haux L w hw
      rw [hfib a ha x, hfib z1 List.length_replicate d]
      by_cases h1 : L.map (fun r => (⟨f5Dot n r x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = a
      · by_cases h2 : L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = List.replicate L.length ⟨0, by decide⟩
        · by_cases h3 : Qs.map (fun M => (⟨evalQuad n M x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
          · by_cases h4 : Qs.map (fun M => (⟨evalQuad n M (f5Add n x d) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
            · by_cases h5 : Qs.map (fun M => (⟨evalQuad n M (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = b
              · rw [decide_eq_true h1, decide_eq_true (show L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = z1 from h2)]
                simp only [h1, h2, h3, h4, h5, and_self, ↓reduceIte, Nat.mul_one, Z5.ofInt_mul]
                congr 1
                have hp : 5 ^ (2 * d1 + 3 * d2) = (5 ^ d1 * 5 ^ d1) * (5 ^ d2 * (5 ^ d2 * 5 ^ d2)) := by
                  have e1 : 2 * d1 = d1 + d1 := by omega
                  have e2 : 3 * d2 = d2 + (d2 + d2) := by omega
                  rw [Nat.pow_add, e1, e2, Nat.pow_add, Nat.pow_add, Nat.pow_add]
                have hcast := congrArg (fun k : Nat => (k : Int)) hp
                simp only [Int.natCast_mul] at hcast; exact hcast
              · rw [decide_eq_true h1, decide_eq_true (show L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = z1 from h2)]
                simp only [h1, h2, h3, h4, h5, and_false, ↓reduceIte, Nat.mul_zero, Z5.mul_z5zero]; rfl
            · rw [decide_eq_true h1, decide_eq_true (show L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = z1 from h2)]
              simp only [h1, h2, h3, h4, false_and, and_false, ↓reduceIte, Nat.mul_zero, Z5.z5zero_mul, Z5.mul_z5zero]; rfl
          · rw [decide_eq_true h1, decide_eq_true (show L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = z1 from h2)]
            simp only [h1, h2, h3, false_and, and_false, ↓reduceIte, Nat.mul_zero, Z5.z5zero_mul, Z5.mul_z5zero]; rfl
        · have h2z : L.map (fun r => (⟨f5Dot n r d % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) ≠ z1 := h2
          rw [decide_eq_false h2z]
          simp only [h1, h2, Bool.false_eq_true, false_and, and_false, ↓reduceIte, Nat.mul_zero,
            Z5.mul_z5zero, Z5.z5zero_mul]; rfl
      · rw [decide_eq_false h1]
        simp only [h1, Bool.false_eq_true, false_and, ↓reduceIte, Nat.mul_zero, Z5.z5zero_mul]; rfl
    -- Sum hpt over (x, d) and distribute the 5-fold product into allIdx!
    have hsumL :
        Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) * quadAtomAP4Count n L Qs a b : Nat) : Int)) =
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.sumList (List.finRange (5 ^ n)) (fun d =>
            Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) *
              (quadAtomInd n L Qs a b x *
               quadAtomInd n L Qs a b (f5Add n x d) *
               quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) *
               quadAtomInd n L Qs a b (f5Add n x (f5SMul n ⟨3, by decide⟩ d))) : Nat) : Int)))) := by
      unfold quadAtomAP4Count sumFin
      rw [← sumNat_mul_left, sumInt_ofNat, ← Z5.sumList_ofInt]
      refine Z5.sumList_congr _ (fun x _ => ?_)
      rw [← sumNat_mul_left, sumInt_ofNat, ← Z5.sumList_ofInt]
    rw [hsumL, Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => hpt x d))]
    -- Expand 5-fold product on RHS into nested sum over allIdx, then swap (x, d) inside!
    have hexpand_pt : ∀ x d : Fin (5 ^ n),
        (Z5.sumList (allTuples5 d1) (fun u1 => Z5.conj (Z5.zeta (dotList5 u1 a)) * f5Char n (f5LinComb n L u1) x) *
         Z5.sumList (allTuples5 d1) (fun u2 => Z5.conj (Z5.zeta (dotList5 u2 z1)) * f5Char n (f5LinComb n L u2) d)) *
        (Z5.sumList (allTuples5 d2) (fun v0 => Z5.conj (Z5.zeta (dotList5 v0 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v0) x)) *
         (Z5.sumList (allTuples5 d2) (fun v1 => Z5.conj (Z5.zeta (dotList5 v1 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v1) (f5Add n x d))) *
          Z5.sumList (allTuples5 d2) (fun v2 => Z5.conj (Z5.zeta (dotList5 v2 b)) * Z5.zeta (evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)))))) =
        Z5.sumList allIdx (fun idx =>
          let u1 := idx.1.1; let u2 := idx.1.2
          let v0 := idx.2.1; let v1 := idx.2.2.1; let v2 := idx.2.2.2
          Z5.conj (Z5.zeta (dotList5 u1 a + dotList5 v0 b + dotList5 v1 b + dotList5 v2 b)) *
          Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
            evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d)) := by
      intro x d
      conv =>
        rhs
        dsimp only [allIdx, uPairs, vTriples, vPairs]
      rw [prod_pairs_flatMap_sumList uPairs vTriples (fun up vt =>
          Z5.conj (Z5.zeta (dotList5 up.1 a + dotList5 vt.1 b + dotList5 vt.2.1 b + dotList5 vt.2.2 b)) *
          Z5.zeta (evalQuad n (matLinComb n Qs vt.1) x +
            evalQuad n (matLinComb n Qs vt.2.1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs vt.2.2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n (f5LinComb n L up.1) x + f5Dot n (f5LinComb n L up.2) d))]
      rw [prod_pairs_flatMap_sumList (allTuples5 d1) (allTuples5 d1) (fun u1 u2 =>
          Z5.sumList vTriples (fun vt =>
            Z5.conj (Z5.zeta (dotList5 u1 a + dotList5 vt.1 b + dotList5 vt.2.1 b + dotList5 vt.2.2 b)) *
            Z5.zeta (evalQuad n (matLinComb n Qs vt.1) x +
              evalQuad n (matLinComb n Qs vt.2.1) (f5Add n x d) +
              evalQuad n (matLinComb n Qs vt.2.2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
              f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d)))]
      have hdot_z1 : ∀ u2 : List (Fin 5), dotList5 u2 z1 = 0 := by
        intro u2
        have haux : ∀ (u : List (Fin 5)) (k : Nat), dotList5 u (List.replicate k ⟨0, by decide⟩) = 0 := by
          intro u; induction u with
          | nil => intro _; rfl
          | cons _ t ih =>
            intro k; cases k with
            | zero => rfl
            | succ k => simp only [List.replicate_succ, dotList5, Nat.mul_zero, Nat.zero_add, ih]
        exact haux u2 d1
      have hprod2 : ∀ {α β : Type} (l1 : List α) (l2 : List β) (f1 : α → Z5) (f2 : β → Z5),
          Z5.sumList l1 f1 * Z5.sumList l2 f2 =
          Z5.sumList l1 (fun a => Z5.sumList l2 (fun b => f1 a * f2 b)) := by
        intro _ _ l1 l2 f1 f2
        rw [← Z5.sumList_mul_right]
        exact Z5.sumList_congr _ (fun a _ => (Z5.sumList_mul_left _ _ _).symm)
      rw [hprod2, ← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun u1 _ => ?_)
      rw [← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun u2 _ => ?_)
      dsimp only [vTriples]
      rw [prod_pairs_flatMap_sumList (allTuples5 d2) vPairs (fun v0 vp =>
          Z5.conj (Z5.zeta (dotList5 u1 a + dotList5 v0 b + dotList5 vp.1 b + dotList5 vp.2 b)) *
          Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
            evalQuad n (matLinComb n Qs vp.1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs vp.2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d)),
          ← Z5.sumList_mul_right, ← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun v0 _ => ?_)
      dsimp only [vPairs]
      rw [prod_pairs_flatMap_sumList (allTuples5 d2) (allTuples5 d2) (fun v1 v2 =>
          Z5.conj (Z5.zeta (dotList5 u1 a + dotList5 v0 b + dotList5 v1 b + dotList5 v2 b)) *
          Z5.zeta (evalQuad n (matLinComb n Qs v0) x +
            evalQuad n (matLinComb n Qs v1) (f5Add n x d) +
            evalQuad n (matLinComb n Qs v2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
            f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d)),
          hprod2, ← Z5.sumList_mul_left, ← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun v1 _ => ?_)
      rw [← Z5.sumList_mul_left, ← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun v2 _ => ?_)
      rw [hdot_z1 u2]
      have hcz0 : Z5.conj (Z5.zeta 0) = Z5.one := rfl
      rw [hcz0, Z5.z5one_mul]
      unfold f5Char
      have hcombine : ∀ (c1 c2 c3 c4 z1' z2' z3' z4' z5' : Nat),
          (Z5.conj (Z5.zeta c1) * Z5.zeta z1' * Z5.zeta z2') *
          (Z5.conj (Z5.zeta c2) * Z5.zeta z3' *
            (Z5.conj (Z5.zeta c3) * Z5.zeta z4' * (Z5.conj (Z5.zeta c4) * Z5.zeta z5'))) =
          Z5.conj (Z5.zeta (c1 + c2 + c3 + c4)) * Z5.zeta (z3' + z4' + z5' + z1' + z2') := by
        intro c1 c2 c3 c4 z1' z2' z3' z4' z5'
        rw [Z5.zeta_add, Z5.zeta_add, Z5.zeta_add, Z5.conj_mul, Z5.conj_mul, Z5.conj_mul,
            Z5.zeta_add, Z5.zeta_add, Z5.zeta_add, Z5.zeta_add]
        have hperm : ∀ (a b c d e f g h i : Z5),
            (a * e * f) * (b * g * (c * h * (d * i))) = (((a * b) * c) * d) * ((((g * h) * i) * e) * f) := by
          intro a b c d e f g h i
          calc (a * e * f) * (b * g * (c * h * (d * i)))
              = (a * (e * f)) * ((b * (c * d)) * (g * (h * i))) := by
                rw [Z5.mul_assoc a e f]
                congr 1
                rw [z5_mul_swap4 c h d i, z5_mul_swap4 b g (c * d) (h * i)]
            _ = (a * (b * (c * d))) * ((e * f) * (g * (h * i))) := z5_mul_swap4 _ _ _ _
            _ = (((a * b) * c) * d) * ((((g * h) * i) * e) * f) := by
                congr 1
                · rw [← Z5.mul_assoc a b, ← Z5.mul_assoc (a * b) c d]
                · rw [Z5.mul_comm (e * f), ← Z5.mul_assoc g h i, ← Z5.mul_assoc ((g * h) * i) e f]
        exact hperm _ _ _ _ _ _ _ _ _
      exact hcombine _ _ _ _ _ _ _ _ _
    rw [Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => hexpand_pt x d))]
    -- Swap (x, d) inside allIdx!
    rw [Z5.sumList_congr _ (fun x _ => Z5.sumList_swap (List.finRange (5 ^ n)) allIdx _),
        Z5.sumList_swap (List.finRange (5 ^ n)) allIdx _]
    refine Z5.sumList_congr _ (fun idx _ => ?_)
    dsimp only [term]
    rw [← Z5.sumList_mul_left]
    exact Z5.sumList_congr _ (fun x _ => Z5.sumList_mul_left _ _ _)
  -- Step 2: Main term at zAll = 5^{2n}, error terms bounded by 5^R * normSq2 ≤ 2 * 5^{4n}!
  have hmain : term zAll = Z5.ofInt ((5 ^ (2 * n) : Nat) : Int) := by
    dsimp only [term, zAll]
    have hdz : ∀ (k : Nat) (w : List (Fin 5)), dotList5 (List.replicate k ⟨0, by decide⟩) w = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro w; cases w with
        | nil => rfl
        | cons _ t => simp only [List.replicate_succ, dotList5, Nat.zero_mul, Nat.zero_add, ih]
    have hlz : f5LinComb n L z1 = f5Zero n := by
      have haux : ∀ M : List (Fin (5 ^ n)), f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
        intro M; induction M with
        | nil => rfl
        | cons r rs ih =>
          simp only [List.length_cons, List.replicate_succ, f5LinComb, ih]
          have h0 : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
          rw [h0]; exact (f5Group n).zero_add _
      exact haux L
    have hqz : ∀ y : Fin (5 ^ n), evalQuad n (matLinComb n Qs z2) y % 5 = 0 := by
      intro y; rw [evalQuad_matLinComb]
      have haux : ∀ (M : List (Fin n → Fin n → Fin 5)),
          sumNat (List.zip (List.replicate M.length (⟨0, by decide⟩ : Fin 5)) M) (fun p => p.1.val * evalQuad n p.2 y) = 0 := by
        intro M; induction M with
        | nil => rfl
        | cons Q Qt ih =>
          simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, sumNat, Nat.zero_mul, Nat.zero_add, ih]
      rw [haux Qs]
    rw [hdz d1 a, hdz d2 b, hlz]
    have h1 : Z5.conj (Z5.zeta (0 + 0 + 0 + 0)) = Z5.one := rfl
    rw [h1, Z5.z5one_mul]
    have hsum1 :
        Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.sumList (List.finRange (5 ^ n)) (fun d =>
            Z5.zeta (evalQuad n (matLinComb n Qs z2) x +
              evalQuad n (matLinComb n Qs z2) (f5Add n x d) +
              evalQuad n (matLinComb n Qs z2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
              f5Dot n (f5Zero n) x + f5Dot n (f5Zero n) d))) =
        Z5.sumList (List.finRange (5 ^ n)) (fun _ =>
          Z5.sumList (List.finRange (5 ^ n)) (fun _ => Z5.ofInt 1)) := by
      refine Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => ?_))
      rw [f5Dot_zero_left, f5Dot_zero_left, Nat.add_zero, ← Z5.zeta_mod]
      have h0x := hqz x; have h0xd := hqz (f5Add n x d); have h0x2d := hqz (f5Add n x (f5SMul n ⟨2, by decide⟩ d))
      have hz0 : (evalQuad n (matLinComb n Qs z2) x + evalQuad n (matLinComb n Qs z2) (f5Add n x d) +
          evalQuad n (matLinComb n Qs z2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d))) % 5 = 0 := by omega
      rw [hz0]; rfl
    rw [hsum1]
    have hinner : Z5.sumList (List.finRange (5 ^ n)) (fun _ => Z5.ofInt 1) = Z5.ofInt ((5 ^ n : Nat) : Int) := by
      rw [Z5.sumList_ofInt, sumInt_const, Int.mul_one, List.length_finRange]
    rw [Z5.sumList_congr _ (fun _ _ => hinner), Z5.sumList_ofInt, sumInt_const, List.length_finRange]
    congr 1
    have h2n : 5 ^ (2 * n) = 5 ^ n * 5 ^ n := by rw [Nat.two_mul, Nat.pow_add]
    have hcast := congrArg (fun k : Nat => (k : Int)) h2n
    simp only [Int.natCast_mul] at hcast; exact hcast.symm
  let err := fun idx => if idx = zAll then Z5.zero else term idx
  -- Nodup and membership of zAll in allIdx
  have hprod_nd : ∀ {α β : Type} (l1 : List α) (l2 : List β), l1.Nodup → l2.Nodup →
      (l1.flatMap (fun a => l2.map (fun b => (a, b)))).Nodup := by
    intro _ _ l1 l2 h1 h2; induction l1 with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      rw [List.nodup_cons] at h1; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj_gt (fun _ _ h => by injection h) h2, ih h1.2, ?_⟩
      intro x hx1 y hx2 hxy; subst hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨a2, ha2, hx2'⟩ := List.mem_flatMap.mp hx2
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hx2'
      injection heq with haeq _; exact h1.1 (haeq ▸ ha2)
  have hall_nd : allIdx.Nodup :=
    hprod_nd uPairs vTriples
      (hprod_nd _ _ (allTuples5_nodup d1) (allTuples5_nodup d1))
      (hprod_nd _ vPairs (allTuples5_nodup d2) (hprod_nd _ _ (allTuples5_nodup d2) (allTuples5_nodup d2)))
  have hz_mem : zAll ∈ allIdx := by
    have hz1 : z1 ∈ allTuples5 d1 := (allTuples5_mem_iff d1 z1).mpr List.length_replicate
    have hz2 : z2 ∈ allTuples5 d2 := (allTuples5_mem_iff d2 z2).mpr List.length_replicate
    exact List.mem_flatMap.mpr ⟨(z1, z1), List.mem_flatMap.mpr ⟨z1, hz1, List.mem_map.mpr ⟨z1, hz1, rfl⟩⟩,
      List.mem_map.mpr ⟨(z2, (z2, z2)), List.mem_flatMap.mpr ⟨z2, hz2,
        List.mem_map.mpr ⟨(z2, z2), List.mem_flatMap.mpr ⟨z2, hz2, List.mem_map.mpr ⟨z2, hz2, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩
  have hdiff_eq :
      Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) : Nat) : Int) * (quadAtomAP4Count n L Qs a b : Int) -
        ((5 ^ (2 * n) : Nat) : Int)) =
      Z5.sumList allIdx err := by
    have hsplit : Z5.sumList allIdx term = Z5.ofInt ((5 ^ (2 * n) : Nat) : Int) + Z5.sumList allIdx err := by
      have haux : ∀ l : List _, l.Nodup → zAll ∈ l → Z5.sumList l term = term zAll + Z5.sumList l err := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons p t ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd
          show term p + Z5.sumList t term = term zAll + (err p + Z5.sumList t err)
          by_cases hp : p = zAll
          · subst hp
            have he0 : err zAll = Z5.zero := by dsimp only [err]; simp only [↓reduceIte]
            have htail : Z5.sumList t term = Z5.sumList t err :=
              Z5.sumList_congr t (fun q hq => by
                have hne : q ≠ zAll := fun h => hnd.1 (h ▸ hq)
                dsimp only [err]; simp only [hne, ↓reduceIte])
            rw [he0, Z5.z5zero_add, htail]
          · have hep : err p = term p := by dsimp only [err]; simp only [hp, ↓reduceIte]
            cases hm with
            | head => exact absurd rfl hp
            | tail _ hm' =>
              rw [ih hnd.2 hm', hep, ← Z5.add_assoc, Z5.add_comm (term p) (term zAll), Z5.add_assoc]
      rw [haux allIdx hall_nd hz_mem, hmain]
    have hadd : Z5.ofInt ((5 ^ (2 * n) : Nat) : Int) +
          Z5.ofInt (((5 ^ (2 * d1 + 3 * d2) : Nat) : Int) * (quadAtomAP4Count n L Qs a b : Int) -
            ((5 ^ (2 * n) : Nat) : Int)) =
        Z5.ofInt ((5 ^ (2 * n) : Nat) : Int) + Z5.sumList allIdx err := by
      rw [Z5.ofInt_add]
      have h1 : ((5 ^ (2 * n) : Nat) : Int) +
          (((5 ^ (2 * d1 + 3 * d2) : Nat) : Int) * (quadAtomAP4Count n L Qs a b : Int) -
            ((5 ^ (2 * n) : Nat) : Int)) =
          (((5 ^ (2 * d1 + 3 * d2) * quadAtomAP4Count n L Qs a b : Nat) : Int)) := by
        rw [Int.natCast_mul]; omega
      rw [h1, hexpand, hsplit]
    generalize he : Z5.sumList allIdx err = e at hadd ⊢
    rcases e with ⟨e0, e1, e2, e3⟩
    change Z5.add (Z5.ofInt _) (Z5.ofInt _) = Z5.add (Z5.ofInt _) ⟨e0, e1, e2, e3⟩ at hadd
    show Z5.ofInt _ = ⟨e0, e1, e2, e3⟩
    unfold Z5.ofInt Z5.add at hadd; unfold Z5.ofInt; dsimp only at hadd ⊢
    injection hadd with h0 h1 h2 h3; congr 1 <;> omega
  -- Step 3: Bound every err(idx) via quad_ap4_2var_gauss_bound (if v ≠ 0) or f5_char_orthog (if v = 0, u ≠ 0)!
  have herr_bd : ∀ idx ∈ allIdx,
      ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) (Z5.normSq2 (err idx)))
        (ZSqrt5.ofInt (2 * ((5 ^ (4 * n) : Nat) : Int))) := by
    intro idx hidx
    obtain ⟨up, hup, hidx'⟩ := List.mem_flatMap.mp hidx
    obtain ⟨vt, hvt, rfl⟩ := List.mem_map.mp hidx'
    obtain ⟨u1, hu1, hup'⟩ := List.mem_flatMap.mp hup
    obtain ⟨u2, hu2, rfl⟩ := List.mem_map.mp hup'
    obtain ⟨v0, hv0, hvt1⟩ := List.mem_flatMap.mp hvt
    obtain ⟨vp, hvp, rfl⟩ := List.mem_map.mp hvt1
    obtain ⟨v1, hv1, hvp'⟩ := List.mem_flatMap.mp hvp
    obtain ⟨v2, hv2, rfl⟩ := List.mem_map.mp hvp'
    by_cases h0 : ((u1, u2), (v0, (v1, v2))) = zAll
    · dsimp only [err]; simp only [h0, ↓reduceIte]
      rw [Z5.normSq2_zero]
      have hz : ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) ZSqrt5.zero = ZSqrt5.ofInt 0 := by
        unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [hz]; exact ZSqrt5.ofInt_le_ofInt_iff.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
    · dsimp only [err]; simp only [h0, ↓reduceIte]
      dsimp only [term]; rw [normSq2_mul_unit_zeta]
      by_cases hvall : v0 = z2 ∧ v1 = z2 ∧ v2 = z2
      · -- All quadratic coords are 0, so (u1, u2) ≠ (0, 0), so the linear character sum vanishes identically!
        obtain ⟨rfl, rfl, rfl⟩ := hvall
        have hqz : ∀ y : Fin (5 ^ n), evalQuad n (matLinComb n Qs z2) y % 5 = 0 := by
          intro y; rw [evalQuad_matLinComb]
          have haux : ∀ (M : List (Fin n → Fin n → Fin 5)),
              sumNat (List.zip (List.replicate M.length (⟨0, by decide⟩ : Fin 5)) M) (fun p => p.1.val * evalQuad n p.2 y) = 0 := by
            intro M; induction M with
            | nil => rfl
            | cons Q Qt ih =>
              simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, sumNat, Nat.zero_mul, Nat.zero_add, ih]
          rw [haux Qs]
        have hlin_zero : ∀ u ∈ allTuples5 d1, u ≠ z1 → f5LinComb n L u ≠ f5Zero n := by
          intro u hu hune hz; apply hune
          have hulen := (allTuples5_mem_iff d1 u).mp hu
          have hall0 := hli u hulen hz
          have hrep : ∀ w : List (Fin 5), (∀ c ∈ w, c.val = 0) → w = List.replicate w.length ⟨0, by decide⟩ := by
            intro w; induction w with
            | nil => intro _; rfl
            | cons a t ih =>
              intro hall; simp only [List.length_cons, List.replicate_succ]
              have ha0 : a = ⟨0, by decide⟩ := Fin.ext (hall a (List.mem_cons_self ..))
              have ht := ih (fun c hc => hall c (List.mem_cons_of_mem a hc))
              rw [ha0]; conv => lhs; rw [ht]
          have hr := hrep u hall0; rw [hulen] at hr; exact hr
        have hsum_split :
            Z5.sumList (List.finRange (5 ^ n)) (fun x =>
              Z5.sumList (List.finRange (5 ^ n)) (fun d =>
                Z5.zeta (evalQuad n (matLinComb n Qs z2) x +
                  evalQuad n (matLinComb n Qs z2) (f5Add n x d) +
                  evalQuad n (matLinComb n Qs z2) (f5Add n x (f5SMul n ⟨2, by decide⟩ d)) +
                  f5Dot n (f5LinComb n L u1) x + f5Dot n (f5LinComb n L u2) d))) =
            Z5.sumList (List.finRange (5 ^ n)) (fun x => f5Char n (f5LinComb n L u1) x) *
            Z5.sumList (List.finRange (5 ^ n)) (fun d => f5Char n (f5LinComb n L u2) d) := by
          rw [← Z5.sumList_mul_right]
          refine Z5.sumList_congr _ (fun x _ => ?_)
          rw [← Z5.sumList_mul_left]
          refine Z5.sumList_congr _ (fun d _ => ?_)
          unfold f5Char; rw [← Z5.zeta_add, ← Z5.zeta_mod (_ + f5Dot n (f5LinComb n L u2) d), ← Z5.zeta_mod (_ + _)]
          congr 1; have hx0 := hqz x; have hd0 := hqz (f5Add n x d); have h2d := hqz (f5Add n x (f5SMul n ⟨2, by decide⟩ d)); omega
        rw [hsum_split, f5_char_orthog, f5_char_orthog]
        have hvan : (if f5LinComb n L u1 = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) *
            (if f5LinComb n L u2 = f5Zero n then Z5.ofInt ((5 ^ n : Nat) : Int) else Z5.zero) = Z5.zero := by
          by_cases hu1z : u1 = z1
          · have hu2nz : u2 ≠ z1 := fun h => h0 (by rw [hu1z, h])
            have hne := hlin_zero u2 hu2 hu2nz
            simp only [hne, ↓reduceIte, Z5.mul_z5zero]
          · have hne := hlin_zero u1 hu1 hu1z
            simp only [hne, ↓reduceIte, Z5.z5zero_mul]
        rw [hvan, Z5.normSq2_zero]
        have hz : ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) ZSqrt5.zero = ZSqrt5.ofInt 0 := by
          unfold ZSqrt5.mul ZSqrt5.ofInt ZSqrt5.zero; dsimp only; congr 1 <;> omega
        rw [hz]; exact ZSqrt5.ofInt_le_ofInt_iff.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      · exact quad_ap4_2var_gauss_bound n R Qs hsym hreg v0 v1 v2 hv0 hv1 hv2 hvall
          (f5LinComb n L u1) (f5LinComb n L u2)
  -- Step 4: Apply z5_sumList_normSq2_le_len_sq to allIdx (length = 5^{2d1+3d2})!
  have hcs := z5_sumList_normSq2_le_len_sq allIdx err
  have h5R_nn : (0 : Int) ≤ ((5 ^ R : Nat) : Int) := Int.natCast_nonneg _
  have hm1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt h5R_nn) hcs
  rw [← hdiff_eq, Z5.normSq2_ofInt, ZSqrt5.mul_ofInt_ofInt] at hm1
  have hsum_bd : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int)) (ZSqrt5.sumList allIdx (fun p => Z5.normSq2 (err p))))
      (ZSqrt5.ofInt ((allIdx.length : Int) * (2 * ((5 ^ (4 * n) : Nat) : Int)))) := by
    rw [← ZSqrt5.sumList_mul_left]
    have hle_sum := ZSqrt5.sumList_le allIdx herr_bd
    have hconst : ∀ {α : Type} (l : List α) (c : Int),
        ZSqrt5.sumList l (fun _ => ZSqrt5.ofInt c) = ZSqrt5.ofInt ((l.length : Int) * c) := by
      intro _ l c; induction l with
      | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp
      | cons _ t ih =>
        simp only [ZSqrt5.sumList, ih, List.length_cons, Int.natCast_add]
        unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
    rw [hconst] at hle_sum; exact hle_sum
  have hall_len : allIdx.length = 5 ^ (2 * d1 + 3 * d2) := by
    dsimp only [allIdx, uPairs, vTriples, vPairs]
    rw [prod_pairs_length, prod_pairs_length, prod_pairs_length, prod_pairs_length,
        allTuples5_length, allTuples5_length]
    have e1 : 2 * d1 = d1 + d1 := by omega
    have e2 : 3 * d2 = d2 + (d2 + d2) := by omega
    rw [Nat.pow_add, e1, e2, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have hm2 : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.ofInt ((5 ^ R : Nat) : Int))
        (ZSqrt5.mul (ZSqrt5.ofInt (allIdx.length : Int)) (ZSqrt5.sumList allIdx (fun p => Z5.normSq2 (err p)))))
      (ZSqrt5.ofInt ((allIdx.length : Int) * ((allIdx.length : Int) * (2 * ((5 ^ (4 * n) : Nat) : Int))))) := by
    rw [ZSqrt5.mul_ofInt_assoc, Int.mul_comm ((5 ^ R : Nat) : Int), ← ZSqrt5.mul_ofInt_assoc]
    have h := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg allIdx.length)) hsum_bd
    rw [ZSqrt5.mul_ofInt_ofInt] at h; exact h
  have hfinal := ZSqrt5.ofInt_le_ofInt_iff.mp (ZSqrt5.le_trans hm1 hm2)
  rw [hall_len] at hfinal
  have hpow_eq : ((5 ^ (4 * n + 4 * d1 + 6 * d2) : Nat) : Int) =
      ((5 ^ (2 * d1 + 3 * d2) : Nat) : Int) * (((5 ^ (2 * d1 + 3 * d2) : Nat) : Int) * ((5 ^ (4 * n) : Nat) : Int)) := by
    have h1 : 5 ^ (4 * n + 4 * d1 + 6 * d2) =
        5 ^ (2 * d1 + 3 * d2) * (5 ^ (2 * d1 + 3 * d2) * 5 ^ (4 * n)) := by
      have e : 4 * n + 4 * d1 + 6 * d2 = (2 * d1 + 3 * d2) + ((2 * d1 + 3 * d2) + 4 * n) := by omega
      rw [e, Nat.pow_add 5 (2 * d1 + 3 * d2) ((2 * d1 + 3 * d2) + 4 * n),
          Nat.pow_add 5 (2 * d1 + 3 * d2) (4 * n)]
    have h2 := congrArg (fun k : Nat => (k : Int)) h1
    simp only [Int.natCast_mul] at h2; exact h2
  have hsq : ∀ (c x : Int), c * (2 * x * x) = 2 * (c * x ^ 2) := fun c x => by grind
  have hR2 : ∀ (p q : Int), p * (p * (2 * q)) = 2 * (p * (p * q)) := fun p q => by grind
  rw [hsq, hR2, ← hpow_eq] at hfinal
  dsimp only [d1, d2] at hfinal; omega

/-! ### Section 5: Exact `U³(𝔽₅ⁿ)` Derivative-Fourier, Gowers Phase-Energy,
    Ruzsa Finite-Field Freiman, Sanders Popular-Difference Subspace Bridge,
    and Quadratic-Phase Density Increment -/

/-- Multiplicative derivative `Δ_h f(x) = f(x) · f(x + h)` on `𝔽₅ⁿ`. -/
def multDerivF5 (n : Nat) (f : Fin (5 ^ n) → Int) (h x : Fin (5 ^ n)) : Int :=
  f x * f (f5Add n x h)

/-- Exact unnormalized Gowers `U²` fourth-power sum on `𝔽₅ⁿ`:
    `U²(f) = ∑_{x, h₁, h₂} f(x) f(x+h₁) f(x+h₂) f(x+h₁+h₂)`. -/
def gowersU2F5 (n : Nat) (f : Fin (5 ^ n) → Int) : Int :=
  sumFinInt (5 ^ n) (fun x =>
    sumFinInt (5 ^ n) (fun h1 =>
      sumFinInt (5 ^ n) (fun h2 =>
        f x * f (f5Add n x h1) * f (f5Add n x h2) * f (f5Add n (f5Add n x h1) h2))))

/-- Exact unnormalized Gowers `U³` eighth-power sum on `𝔽₅ⁿ`:
    `U³(f) = ∑_h U²(Δ_h f)`. -/
def gowersU3F5 (n : Nat) (f : Fin (5 ^ n) → Int) : Int :=
  sumFinInt (5 ^ n) (fun h => gowersU2F5 n (multDerivF5 n f h))

/-- Exact Fourier identity for `U²` on `𝔽₅ⁿ`:
    `∑_r |f̂(r)|⁴ = 5^n * U²(f)` (in exact `ZSqrt5` via `normSq2`!). -/
theorem gowersU2F5_eq_fourier4 (n : Nat) (f : Fin (5 ^ n) → Int) :
    ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
      ZSqrt5.mul (Z5.normSq2 (fourierF5 n f r)) (Z5.normSq2 (fourierF5 n f r))) =
    ZSqrt5.ofInt (4 * ((5 ^ n : Nat) : Int) * gowersU2F5 n f) := by
  -- Use Plancherel on g = corrInt (f5Group n) f f:
  -- ∑_r |ĝ(r)|² = 5^n ∑_d (f ∘ f)(d)² = 5^n * U²(f)!
  have hcorr_sq : sumFinInt (5 ^ n) (fun d => corrInt (f5Group n) f f d * corrInt (f5Group n) f f d) =
      gowersU2F5 n f := by
    unfold gowersU2F5 corrInt sumFinInt
    -- Expand (∑_x f(x) f(x+d))² = ∑_{x, y} f(x) f(x+d) f(y) f(y+d) and substitute y = x + h1!
    have hexp : ∀ d : Fin (5 ^ n),
        sumInt (List.finRange (5 ^ n)) (fun x => f x * f (f5Add n x d)) *
        sumInt (List.finRange (5 ^ n)) (fun y => f y * f (f5Add n y d)) =
        sumInt (List.finRange (5 ^ n)) (fun x =>
          sumInt (List.finRange (5 ^ n)) (fun h1 =>
            f x * f (f5Add n x h1) * f (f5Add n x d) * f (f5Add n (f5Add n x h1) d))) := by
      intro d
      rw [← sumInt_mul_right]
      refine sumInt_congr _ (fun x _ => ?_)
      have htr := (f5Group n).sumFinInt_translate x (fun y => f y * f (f5Add n y d))
      unfold sumFinInt at htr
      rw [← htr, ← sumInt_mul_left]
      refine sumInt_congr _ (fun h1 _ => ?_)
      have hcomm : (f5Group n).add h1 x = f5Add n x h1 := (f5Group n).add_comm h1 x
      rw [hcomm]
      have halg : ∀ a b c e : Int, a * c * (b * e) = a * b * c * e := fun a b c e => by grind
      exact halg _ _ _ _
    change sumInt (List.finRange (5 ^ n)) (fun d =>
        sumInt (List.finRange (5 ^ n)) (fun x => f x * f (f5Add n x d)) *
        sumInt (List.finRange (5 ^ n)) (fun y => f y * f (f5Add n y d))) = _
    rw [sumInt_congr _ (fun d _ => hexp d), sumInt_swap]
    refine sumInt_congr _ (fun x _ => ?_)
    rw [sumInt_swap]
  have hpar := parseval_f5 n (corrInt (f5Group n) f f)
  rw [hcorr_sq] at hpar
  have hmul2 := congrArg (ZSqrt5.mul (ZSqrt5.ofInt 2)) hpar
  rw [← ZSqrt5.sumList_mul_left, ZSqrt5.mul_ofInt_ofInt] at hmul2
  have hlhs : ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
        ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.normSq2 (fourierF5 n (corrInt (f5Group n) f f) r))) =
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
        ZSqrt5.mul (Z5.normSq2 (fourierF5 n f r)) (Z5.normSq2 (fourierF5 n f r))) := by
    refine congrArg (ZSqrt5.sumList (List.finRange (5 ^ n))) (funext fun r => ?_)
    rw [fourierF5_corr, Z5.normSq2_mul, Z5.normSq2_conj]
  rw [hlhs] at hmul2
  rw [hmul2]; congr 1; grind

/-- **Exact `U³(𝔽₅ⁿ)` Derivative-Fourier Identity (`gowersU3F5_eq_deriv_fourier`)**:
    `∑_{h, r} (normSq2 (Δ_h f^(r)))² = 4 * 5^n * U³(f)`! -/
theorem gowersU3F5_eq_deriv_fourier (n : Nat) (f : Fin (5 ^ n) → Int) :
    ZSqrt5.sumList (List.finRange (5 ^ n)) (fun h =>
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
        ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
          (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))) =
    ZSqrt5.ofInt (4 * ((5 ^ n : Nat) : Int) * gowersU3F5 n f) := by
  have hcongr : ZSqrt5.sumList (List.finRange (5 ^ n)) (fun h =>
        ZSqrt5.sumList (List.finRange (5 ^ n)) (fun r =>
          ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
            (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))) =
      ZSqrt5.sumList (List.finRange (5 ^ n)) (fun h =>
        ZSqrt5.ofInt (4 * ((5 ^ n : Nat) : Int) * gowersU2F5 n (multDerivF5 n f h))) :=
    congrArg (ZSqrt5.sumList (List.finRange (5 ^ n))) (funext fun h => gowersU2F5_eq_fourier4 n (multDerivF5 n f h))
  rw [hcongr]
  have hsum_ofInt : ∀ (l : List (Fin (5 ^ n))) (g : Fin (5 ^ n) → Int),
      ZSqrt5.sumList l (fun x => ZSqrt5.ofInt (g x)) = ZSqrt5.ofInt (sumInt l g) := by
    intro l g; induction l with
    | nil => rfl
    | cons a t ih => simp only [ZSqrt5.sumList, sumInt, ih]; rfl
  rw [hsum_ofInt, sumInt_mul_left]; rfl

/-- Exact additive quadruple energy of a phase graph `Γ = {(h, ξ(h)) : h ∈ H} ⊆ 𝔽₅^{2n}`. -/
def phaseGraphEnergyF5 (n : Nat) (H : Fin (5 ^ n) → Nat) (ξ : Fin (5 ^ n) → Fin (5 ^ n)) : Nat :=
  sumFin (5 ^ n) (fun h1 => sumFin (5 ^ n) (fun h2 => sumFin (5 ^ n) (fun h3 =>
    let h4 := (f5Group n).sub (f5Add n h1 h2) h3
    H h1 * H h2 * H h3 * H h4 *
      if f5Add n (ξ h1) (ξ h2) = f5Add n (ξ h3) (ξ h4) then 1 else 0)))

/-- **Theorem 2D — Exact Gowers (1998) `U³` Phase-Energy Lemma on `𝔽₅ⁿ` (`u3_phase_energy_f5`)**:
    For EVERY bounded `f : 𝔽₅ⁿ → Int` (`|f(x)| ≤ 1`), EVERY `0/1` subset `H ⊆ 𝔽₅ⁿ`, and EVERY
    phase map `ξ : 𝔽₅ⁿ → 𝔽₅ⁿ`, letting `S = ∑_{h ∈ H} normSq2 (Δ_h f^(ξ(h)))` (which equals `2 * ∑ |Δ_h f^(ξ(h))|²`):
      `S^4 ≤ 16 * 5^{9n} * E(Γ)`!
    (In exact `ZSqrt5` without a single floating-point number!) -/
theorem u3_phase_energy_f5 (n : Nat) (f : Fin (5 ^ n) → Int)
    (hf : ∀ x, -(1 : Int) ≤ f x ∧ f x ≤ 1)
    (H : Fin (5 ^ n) → Nat) (hH01 : ∀ h, H h = 0 ∨ H h = 1)
    (ξ : Fin (5 ^ n) → Fin (5 ^ n)) :
    let S := ZSqrt5.sumList (List.finRange (5 ^ n)) (fun h =>
      ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h))))
    ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.mul S S) (ZSqrt5.mul S S))
      (ZSqrt5.ofInt (16 * ((5 ^ (9 * n) : Nat) : Int) * (phaseGraphEnergyF5 n H ξ : Int))) := by
  have _ := hH01
  -- Express S/2 in Z5 as S_Z5 = ∑_{x, d, y} f(x) f(x+d) f(y) f(y+d) H(y-x) ζ₅^{ξ(y-x) · d}!
  let N := 5 ^ n
  let SZ : Z5 := Z5.sumList (List.finRange N) (fun h =>
    Z5.ofInt (H h : Int) * (fourierF5 n (multDerivF5 n f h) (ξ h) * Z5.conj (fourierF5 n (multDerivF5 n f h) (ξ h))))
  have hSZ_real : Z5.IsReal SZ := by
    have haux : ∀ l : List (Fin N), Z5.IsReal (Z5.sumList l (fun h =>
        Z5.ofInt (H h : Int) * (fourierF5 n (multDerivF5 n f h) (ξ h) * Z5.conj (fourierF5 n (multDerivF5 n f h) (ξ h))))) := by
      intro l; induction l with
      | nil => exact ⟨rfl, rfl⟩
      | cons a t ih =>
        exact Z5.isReal_add (Z5.isReal_mul (⟨rfl, rfl⟩ : Z5.IsReal (Z5.ofInt _)) (Z5.isReal_mul_conj _)) ih
    exact haux _
  have hS_eq : ZSqrt5.sumList (List.finRange N) (fun h =>
        ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h)))) =
      Z5.realPart2 SZ := by
    dsimp only [SZ]; rw [Z5.realPart2_sumList]
    refine congrArg (ZSqrt5.sumList (List.finRange N)) (funext fun h => ?_)
    rw [Z5.realPart2_ofInt_mul]; rfl
  -- Step 1: Rewrite SZ as ∑_{x, d} f(x) f(x+d) * B(x, d), where B(x, d) = ∑_y f(y) f(y+d) H(y-x) χ_{ξ(y-x)}(d)!
  let B : Fin N → Fin N → Z5 := fun x d =>
    Z5.sumList (List.finRange N) (fun y =>
      Z5.ofInt (f y * f (f5Add n y d) * (H ((f5Group n).sub y x) : Int)) *
        f5Char n (ξ ((f5Group n).sub y x)) d)
  have hSZ_eq_B : SZ = Z5.sumList (List.finRange N) (fun x =>
      Z5.sumList (List.finRange N) (fun d => Z5.ofInt (f x * f (f5Add n x d)) * B x d)) := by
    have hterm : ∀ h : Fin N,
        Z5.ofInt (H h : Int) * (fourierF5 n (multDerivF5 n f h) (ξ h) * Z5.conj (fourierF5 n (multDerivF5 n f h) (ξ h))) =
        Z5.sumList (List.finRange N) (fun x =>
          Z5.sumList (List.finRange N) (fun d =>
            Z5.ofInt (f x * f (f5Add n x d)) *
              (Z5.ofInt (f (f5Add n x h) * f (f5Add n (f5Add n x h) d) * (H h : Int)) *
                f5Char n (ξ h) d))) := by
      intro h; unfold fourierF5
      rw [Z5.sumList_conj, ← Z5.sumList_mul_right, ← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun x _ => ?_)
      rw [← Z5.sumList_mul_left, ← Z5.sumList_mul_left]
      -- Substitute z = x + d in inner sum!
      have hbij := Z5.sumList_eq_of_bijection
        (fun d : Fin N => f5Add n x d)
        (fun z : Fin N => (f5Group n).sub z x)
        (fun d => by
          show (f5Group n).sub ((f5Group n).add x d) x = d
          rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right d x)
        (fun z => by
          show (f5Group n).add x ((f5Group n).sub z x) = z
          rw [(f5Group n).add_comm]; exact (f5Group n).neg_add_cancel_right z x)
        (fun z => Z5.ofInt (H h : Int) *
          ((Z5.ofInt (multDerivF5 n f h x) * Z5.conj (f5Char n (ξ h) x)) *
            Z5.conj (Z5.ofInt (multDerivF5 n f h z) * Z5.conj (f5Char n (ξ h) z))))
      rw [← hbij]
      refine Z5.sumList_congr _ (fun d _ => ?_)
      rw [Z5.conj_mul, Z5.conj_ofInt, Z5.conj_conj, f5Char_add_right]
      -- Cancel conj(χ(x)) * χ(x) = 1!
      have hunit : Z5.conj (f5Char n (ξ h) x) * f5Char n (ξ h) x = Z5.one := by
        rw [Z5.mul_comm]; exact Z5.zeta_mul_conj _
      have hcomm_add : f5Add n (f5Add n x d) h = f5Add n (f5Add n x h) d := by
        show (f5Group n).add ((f5Group n).add x d) h = (f5Group n).add ((f5Group n).add x h) d
        rw [(f5Group n).add_assoc, (f5Group n).add_comm d h, ← (f5Group n).add_assoc]
      unfold multDerivF5; rw [hcomm_add]
      -- Rearrange scalar Int products and Z5 characters!
      have hch_eq :
          (Z5.ofInt (f x * f (f5Add n x h)) * Z5.conj (f5Char n (ξ h) x)) *
          (Z5.ofInt (f (f5Add n x d) * f (f5Add n (f5Add n x h) d)) *
            (f5Char n (ξ h) x * f5Char n (ξ h) d)) =
          (Z5.ofInt (f x * f (f5Add n x h)) * Z5.ofInt (f (f5Add n x d) * f (f5Add n (f5Add n x h) d))) *
            f5Char n (ξ h) d := by
        rw [z5_mul_swap4, ← Z5.mul_assoc (Z5.conj (f5Char n (ξ h) x)), hunit, Z5.z5one_mul]
      rw [hch_eq, ← Z5.mul_assoc, Z5.ofInt_mul, Z5.ofInt_mul, ← Z5.mul_assoc, Z5.ofInt_mul]
      congr 1; congr 1; grind
    dsimp only [SZ]
    rw [Z5.sumList_congr _ (fun h _ => hterm h), Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    rw [Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun d _ => ?_)
    rw [Z5.sumList_mul_left]
    congr 1
    -- Substitute y = x + h (so h = y - x)!
    have hbij := Z5.sumList_eq_of_bijection
      (fun h : Fin N => f5Add n x h)
      (fun y : Fin N => (f5Group n).sub y x)
      (fun h => by
        show (f5Group n).sub ((f5Group n).add x h) x = h
        rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right h x)
      (fun y => by
        show (f5Group n).add x ((f5Group n).sub y x) = y
        rw [(f5Group n).add_comm]; exact (f5Group n).neg_add_cancel_right y x)
      (fun y => Z5.ofInt (f y * f (f5Add n y d) * (H ((f5Group n).sub y x) : Int)) *
        f5Char n (ξ ((f5Group n).sub y x)) d)
    dsimp only [B]; rw [← hbij]
    refine Z5.sumList_congr _ (fun a _ => ?_)
    have hc : (f5Group n).sub (f5Add n x a) x = a := by
      show (f5Group n).sub ((f5Group n).add x a) x = a
      rw [(f5Group n).add_comm]; exact (f5Group n).add_neg_cancel_right a x
    rw [hc]
  -- Helper: |f(x)| ≤ 1 ⇒ for any bounded c ∈ {-1, 0, 1}, normSq2(ofInt c * z) ≤ normSq2(z)!
  have hnorm_scale_le : ∀ (c : Int) (z : Z5), -(1 : Int) ≤ c → c ≤ 1 →
      ZSqrt5.le (Z5.normSq2 (Z5.ofInt c * z)) (Z5.normSq2 z) := by
    intro c z hc1 hc2
    have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · have heq : Z5.normSq2 (Z5.ofInt (-1) * z) = Z5.normSq2 z := by
        apply alg_zsqrt5_mul2_cancel
        rw [Z5.normSq2_mul, Z5.normSq2_ofInt]; rfl
      rw [heq]; exact ZSqrt5.le_refl _
    · have h0z : Z5.ofInt 0 = Z5.zero := rfl
      rw [h0z, Z5.z5zero_mul, Z5.normSq2_zero]; unfold ZSqrt5.le
      have hsub : ZSqrt5.sub (Z5.normSq2 z) ZSqrt5.zero = Z5.normSq2 z := by
        rcases Z5.normSq2 z with ⟨_, _⟩; unfold ZSqrt5.sub ZSqrt5.zero; dsimp only; congr 1 <;> omega
      rw [hsub]; exact Z5.normSq2_nonneg z
    · have h1z : Z5.ofInt 1 = Z5.one := rfl
      rw [h1z, Z5.z5one_mul]; exact ZSqrt5.le_refl _
  -- Helper: realPart2(z)² = 2 * normSq2(z) for any real z : Z5!
  have hreal_sq : ∀ z : Z5, Z5.IsReal z →
      ZSqrt5.mul (Z5.realPart2 z) (Z5.realPart2 z) = ZSqrt5.mul (ZSqrt5.ofInt 2) (Z5.normSq2 z) := by
    intro z hz
    rw [← Z5.realPart2_mul_of_isReal hz hz]
    congr 1; rw [Z5.normSq2_eq_rp, z5_conj_of_isReal hz]
  -- Step 2: Apply z5_sumList_normSq2_le_len_sq over (x, d) to SZ!
  let xdPairs := (List.finRange N).flatMap (fun x => (List.finRange N).map (fun d => (x, d)))
  have hSZ_flat : SZ = Z5.sumList xdPairs (fun p => Z5.ofInt (f p.1 * f (f5Add n p.1 p.2)) * B p.1 p.2) := by
    rw [hSZ_eq_B]; dsimp only [xdPairs]
    exact (prod_pairs_flatMap_sumList (List.finRange N) (List.finRange N)
      (fun x d => Z5.ofInt (f x * f (f5Add n x d)) * B x d)).symm
  have hSZ_norm_le : ZSqrt5.le (Z5.normSq2 SZ)
      (ZSqrt5.mul (ZSqrt5.ofInt ((N * N : Nat) : Int))
        (ZSqrt5.sumList xdPairs (fun p => Z5.normSq2 (B p.1 p.2)))) := by
    rw [hSZ_flat]
    have hcs := z5_sumList_normSq2_le_len_sq xdPairs (fun p => Z5.ofInt (f p.1 * f (f5Add n p.1 p.2)) * B p.1 p.2)
    have hlen : xdPairs.length = N * N := by
      dsimp only [xdPairs]; rw [prod_pairs_length, List.length_finRange]
    rw [hlen] at hcs
    have hpt : ∀ p ∈ xdPairs, ZSqrt5.le (Z5.normSq2 (Z5.ofInt (f p.1 * f (f5Add n p.1 p.2)) * B p.1 p.2))
        (Z5.normSq2 (B p.1 p.2)) := by
      intro p _
      have hf1 := hf p.1; have hf2 := hf (f5Add n p.1 p.2)
      have hb1 : -(1 : Int) ≤ f p.1 * f (f5Add n p.1 p.2) := by
        have h1 : f p.1 = -1 ∨ f p.1 = 0 ∨ f p.1 = 1 := by omega
        have h2 : f (f5Add n p.1 p.2) = -1 ∨ f (f5Add n p.1 p.2) = 0 ∨ f (f5Add n p.1 p.2) = 1 := by omega
        rcases h1 with h | h | h <;> rcases h2 with g | g | g <;> simp [h, g]
      have hb2 : f p.1 * f (f5Add n p.1 p.2) ≤ 1 := by
        have h1 : f p.1 = -1 ∨ f p.1 = 0 ∨ f p.1 = 1 := by omega
        have h2 : f (f5Add n p.1 p.2) = -1 ∨ f (f5Add n p.1 p.2) = 0 ∨ f (f5Add n p.1 p.2) = 1 := by omega
        rcases h1 with h | h | h <;> rcases h2 with g | g | g <;> simp [h, g]
      exact hnorm_scale_le _ _ hb1 hb2
    exact ZSqrt5.le_trans hcs
      (ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg _)) (ZSqrt5.sumList_le _ hpt))
  -- Step 3: Rewrite W = ∑_{x, d} B(x, d) * conj(B(x, d)) = ∑_{y1, y2, d} f(y1)f(y1+d)f(y2)f(y2+d) * C(y1, y2, d)!
  let C : Fin N → Fin N → Fin N → Z5 := fun y1 y2 d =>
    Z5.sumList (List.finRange N) (fun x =>
      Z5.ofInt ((H ((f5Group n).sub y1 x) : Int) * (H ((f5Group n).sub y2 x) : Int)) *
        (f5Char n (ξ ((f5Group n).sub y1 x)) d * Z5.conj (f5Char n (ξ ((f5Group n).sub y2 x)) d)))
  let W : Z5 := Z5.sumList xdPairs (fun p => B p.1 p.2 * Z5.conj (B p.1 p.2))
  have hW_real : Z5.IsReal W := by
    have haux : ∀ l : List (Fin N × Fin N), Z5.IsReal (Z5.sumList l (fun p => B p.1 p.2 * Z5.conj (B p.1 p.2))) := by
      intro l; induction l with
      | nil => exact ⟨rfl, rfl⟩
      | cons a t ih => exact Z5.isReal_add (Z5.isReal_mul_conj _) ih
    exact haux _
  have hW_rp : Z5.realPart2 W = ZSqrt5.sumList xdPairs (fun p => Z5.normSq2 (B p.1 p.2)) := by
    dsimp only [W]; rw [Z5.realPart2_sumList]; rfl
  let ydPairs := (List.finRange N).flatMap (fun y2 => (List.finRange N).map (fun d => (y2, d)))
  let yydTriples := (List.finRange N).flatMap (fun y1 => ydPairs.map (fun p => (y1, p)))
  have hW_eq_C : W = Z5.sumList yydTriples (fun t =>
      Z5.ofInt (f t.1 * f (f5Add n t.1 t.2.2) * (f t.2.1 * f (f5Add n t.2.1 t.2.2))) * C t.1 t.2.1 t.2.2) := by
    dsimp only [W, xdPairs, yydTriples]
    rw [prod_pairs_flatMap_sumList (List.finRange N) (List.finRange N) (fun x d => B x d * Z5.conj (B x d)),
        prod_pairs_flatMap_sumList (List.finRange N) ydPairs (fun y1 p =>
          Z5.ofInt (f y1 * f (f5Add n y1 p.2) * (f p.1 * f (f5Add n p.1 p.2))) * C y1 p.1 p.2)]
    have hexp_B : ∀ x d : Fin N,
        B x d * Z5.conj (B x d) =
        Z5.sumList (List.finRange N) (fun y1 =>
          Z5.sumList (List.finRange N) (fun y2 =>
            Z5.ofInt (f y1 * f (f5Add n y1 d) * (f y2 * f (f5Add n y2 d))) *
              (Z5.ofInt ((H ((f5Group n).sub y1 x) : Int) * (H ((f5Group n).sub y2 x) : Int)) *
                (f5Char n (ξ ((f5Group n).sub y1 x)) d * Z5.conj (f5Char n (ξ ((f5Group n).sub y2 x)) d))))) := by
      intro x d; dsimp only [B]
      rw [Z5.sumList_conj, ← Z5.sumList_mul_right]
      refine Z5.sumList_congr _ (fun y1 _ => ?_)
      rw [← Z5.sumList_mul_left]
      refine Z5.sumList_congr _ (fun y2 _ => ?_)
      rw [Z5.conj_mul, Z5.conj_ofInt, z5_mul_swap4, Z5.ofInt_mul]
      conv => rhs; rw [← Z5.mul_assoc, Z5.ofInt_mul]
      congr 1; congr 1; grind
    rw [Z5.sumList_congr _ (fun x _ => Z5.sumList_congr _ (fun d _ => hexp_B x d))]
    rw [Z5.sumList_swap (List.finRange N) (List.finRange N)]
    rw [Z5.sumList_congr _ (fun d _ => Z5.sumList_swap (List.finRange N) (List.finRange N) _),
        Z5.sumList_swap (List.finRange N) (List.finRange N)]
    refine Z5.sumList_congr _ (fun y1 _ => ?_)
    dsimp only [ydPairs]
    rw [prod_pairs_flatMap_sumList (List.finRange N) (List.finRange N) (fun y2 d =>
      Z5.ofInt (f y1 * f (f5Add n y1 d) * (f y2 * f (f5Add n y2 d))) * C y1 y2 d)]
    rw [Z5.sumList_congr _ (fun d _ => Z5.sumList_swap (List.finRange N) (List.finRange N) _),
        Z5.sumList_swap (List.finRange N) (List.finRange N)]
    refine Z5.sumList_congr _ (fun y2 _ => Z5.sumList_congr _ (fun d _ => ?_))
    rw [Z5.sumList_mul_left]
  -- Step 4: Apply z5_sumList_normSq2_le_len_sq over (y1, y2, d) to W!
  have hW_norm_le : ZSqrt5.le (Z5.normSq2 W)
      (ZSqrt5.mul (ZSqrt5.ofInt ((N * (N * N) : Nat) : Int))
        (ZSqrt5.sumList yydTriples (fun t => Z5.normSq2 (C t.1 t.2.1 t.2.2)))) := by
    rw [hW_eq_C]
    have hcs := z5_sumList_normSq2_le_len_sq yydTriples (fun t =>
      Z5.ofInt (f t.1 * f (f5Add n t.1 t.2.2) * (f t.2.1 * f (f5Add n t.2.1 t.2.2))) * C t.1 t.2.1 t.2.2)
    have hlen : yydTriples.length = N * (N * N) := by
      dsimp only [yydTriples, ydPairs]
      rw [prod_pairs_length, prod_pairs_length, List.length_finRange]
    rw [hlen] at hcs
    have hpt : ∀ t ∈ yydTriples,
        ZSqrt5.le (Z5.normSq2 (Z5.ofInt (f t.1 * f (f5Add n t.1 t.2.2) * (f t.2.1 * f (f5Add n t.2.1 t.2.2))) *
          C t.1 t.2.1 t.2.2)) (Z5.normSq2 (C t.1 t.2.1 t.2.2)) := by
      intro t _
      have hf1 := hf t.1; have hf2 := hf (f5Add n t.1 t.2.2)
      have hf3 := hf t.2.1; have hf4 := hf (f5Add n t.2.1 t.2.2)
      have hmul_bd : ∀ a b : Int, -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → -1 ≤ a * b ∧ a * b ≤ 1 := by
        intro a b ha1 ha2 hb1 hb2
        have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
        have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
      have h12 := hmul_bd _ _ hf1.1 hf1.2 hf2.1 hf2.2
      have h34 := hmul_bd _ _ hf3.1 hf3.2 hf4.1 hf4.2
      have hall := hmul_bd _ _ h12.1 h12.2 h34.1 h34.2
      exact hnorm_scale_le _ _ hall.1 hall.2
    exact ZSqrt5.le_trans hcs
      (ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg _)) (ZSqrt5.sumList_le _ hpt))
  -- Step 5: Exact evaluation of ∑_{y1, y2, d} normSq2(C(y1, y2, d)) = 2 * N^2 * E(Γ)!
  have hC_sum : ZSqrt5.sumList yydTriples (fun t => Z5.normSq2 (C t.1 t.2.1 t.2.2)) =
      ZSqrt5.ofInt (2 * ((N * N : Nat) : Int) * (phaseGraphEnergyF5 n H ξ : Int)) := by
    have hZ5 : Z5.sumList yydTriples (fun t => C t.1 t.2.1 t.2.2 * Z5.conj (C t.1 t.2.1 t.2.2)) =
        Z5.ofInt (((N * N * phaseGraphEnergyF5 n H ξ : Nat) : Int)) := by
      dsimp only [yydTriples]
      rw [prod_pairs_flatMap_sumList (List.finRange N) ydPairs (fun y1 p => C y1 p.1 p.2 * Z5.conj (C y1 p.1 p.2))]
      have hrew_y1 : ∀ y1 : Fin N,
          Z5.sumList ydPairs (fun p => C y1 p.1 p.2 * Z5.conj (C y1 p.1 p.2)) =
          Z5.sumList (List.finRange N) (fun y2 =>
            Z5.sumList (List.finRange N) (fun x1 =>
              Z5.sumList (List.finRange N) (fun x2 =>
                Z5.ofInt (((H ((f5Group n).sub y1 x1) * H ((f5Group n).sub y2 x2) *
                  H ((f5Group n).sub y2 x1) * H ((f5Group n).sub y1 x2) : Nat) : Int)) *
                Z5.sumList (List.finRange N) (fun d =>
                  f5Char n ((f5Group n).sub
                    (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
                    (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))) d)))) := by
        intro y1; dsimp only [ydPairs]
        rw [prod_pairs_flatMap_sumList (List.finRange N) (List.finRange N) (fun y2 d => C y1 y2 d * Z5.conj (C y1 y2 d))]
        refine Z5.sumList_congr _ (fun y2 _ => ?_)
        have hexpC : ∀ d : Fin N,
            C y1 y2 d * Z5.conj (C y1 y2 d) =
            Z5.sumList (List.finRange N) (fun x1 =>
              Z5.sumList (List.finRange N) (fun x2 =>
                Z5.ofInt (((H ((f5Group n).sub y1 x1) * H ((f5Group n).sub y2 x2) *
                  H ((f5Group n).sub y2 x1) * H ((f5Group n).sub y1 x2) : Nat) : Int)) *
                f5Char n ((f5Group n).sub
                  (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
                  (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))) d)) := by
          intro d; dsimp only [C]
          rw [Z5.sumList_conj, ← Z5.sumList_mul_right]
          refine Z5.sumList_congr _ (fun x1 _ => ?_)
          rw [← Z5.sumList_mul_left]
          refine Z5.sumList_congr _ (fun x2 _ => ?_)
          rw [Z5.conj_mul, Z5.conj_ofInt, Z5.conj_mul, Z5.conj_conj, z5_mul_swap4, Z5.ofInt_mul]
          congr 1
          · congr 1; simp only [Int.natCast_mul]; grind
          · conv =>
              rhs
              rw [f5Char_comm n _ d, f5Char_sub_right, f5Char_add_right, f5Char_add_right, Z5.conj_mul,
                  f5Char_comm n d, f5Char_comm n d, f5Char_comm n d, f5Char_comm n d]
            rw [Z5.mul_comm (Z5.conj (f5Char n (ξ ((f5Group n).sub y1 x2)) d)), z5_mul_swap4]
        rw [Z5.sumList_congr _ (fun d _ => hexpC d), Z5.sumList_swap]
        refine Z5.sumList_congr _ (fun x1 _ => ?_)
        rw [Z5.sumList_swap]
        refine Z5.sumList_congr _ (fun x2 _ => Z5.sumList_mul_left _ _ _)
      rw [Z5.sumList_congr _ (fun y1 _ => hrew_y1 y1)]
      -- Evaluate inner d-sum via f5_char_orthog!
      have hd_orth : ∀ y1 y2 x1 x2 : Fin N,
          Z5.sumList (List.finRange N) (fun d =>
            f5Char n ((f5Group n).sub
              (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
              (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))) d) =
          if f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)) =
             f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2))
          then Z5.ofInt ((N : Nat) : Int) else Z5.zero := by
        intro y1 y2 x1 x2; rw [f5_char_orthog]
        have hiff : (f5Group n).sub (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
              (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2))) = f5Zero n ↔
            f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)) =
            f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)) := by
          constructor
          · intro hz
            have h1 := (f5Group n).neg_add_cancel_right
              (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
              (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))
            change (f5Group n).add
              (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
              ((f5Group n).neg (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))) = f5Zero n at hz
            rw [hz] at h1
            have h2 := (f5Group n).zero_add (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))
            exact h1.symm.trans h2
          · intro heq; rw [heq]; exact (f5Group n).add_neg _
        by_cases h : f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)) =
            f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2))
        · have hL := hiff.mpr h; simp only [hL, ↓reduceIte]; simp only [h, ↓reduceIte]; rfl
        · have hL := mt hiff.mp h; simp only [hL, ↓reduceIte]; simp only [h, ↓reduceIte]
      have hterm_ofInt : ∀ y1 y2 x1 x2 : Fin N,
          Z5.ofInt (((H ((f5Group n).sub y1 x1) * H ((f5Group n).sub y2 x2) *
            H ((f5Group n).sub y2 x1) * H ((f5Group n).sub y1 x2) : Nat) : Int)) *
          Z5.sumList (List.finRange N) (fun d =>
            f5Char n ((f5Group n).sub
              (f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)))
              (f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)))) d) =
          Z5.ofInt (((N * (H ((f5Group n).sub y1 x1) * H ((f5Group n).sub y2 x2) *
            H ((f5Group n).sub y2 x1) * H ((f5Group n).sub y1 x2) *
            if f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)) =
               f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2)) then 1 else 0) : Nat) : Int)) := by
        intro y1 y2 x1 x2; rw [hd_orth]
        by_cases h : f5Add n (ξ ((f5Group n).sub y1 x1)) (ξ ((f5Group n).sub y2 x2)) =
            f5Add n (ξ ((f5Group n).sub y2 x1)) (ξ ((f5Group n).sub y1 x2))
        · simp only [h, ↓reduceIte, Nat.mul_one, Z5.ofInt_mul]
          congr 1; rw [← Int.natCast_mul, Nat.mul_comm]
        · simp only [h, ↓reduceIte, Nat.mul_zero, Z5.mul_z5zero]; rfl
      rw [Z5.sumList_congr _ (fun y1 _ => Z5.sumList_congr _ (fun y2 _ =>
            Z5.sumList_congr _ (fun x1 _ => Z5.sumList_congr _ (fun x2 _ => hterm_ofInt y1 y2 x1 x2))))]
      have hpull : ∀ (f4 : Fin N → Fin N → Fin N → Fin N → Nat),
          Z5.sumList (List.finRange N) (fun a => Z5.sumList (List.finRange N) (fun b =>
            Z5.sumList (List.finRange N) (fun c => Z5.sumList (List.finRange N) (fun d => Z5.ofInt ((f4 a b c d : Nat) : Int))))) =
          Z5.ofInt (((sumFin N (fun a => sumFin N (fun b => sumFin N (fun c => sumFin N (fun d => f4 a b c d)))) : Nat) : Int)) := by
        intro f4; unfold sumFin
        rw [sumInt_ofNat, ← Z5.sumList_ofInt]; refine Z5.sumList_congr _ (fun a _ => ?_)
        rw [sumInt_ofNat, ← Z5.sumList_ofInt]; refine Z5.sumList_congr _ (fun b _ => ?_)
        rw [sumInt_ofNat, ← Z5.sumList_ofInt]; refine Z5.sumList_congr _ (fun c _ => ?_)
        rw [sumInt_ofNat, ← Z5.sumList_ofInt]
      rw [hpull]; congr 1; congr 1
      let G := f5Group n
      let qVal : Fin N → Fin N → Fin N → Nat := fun h1 h2 h3 =>
        let h4 := G.sub (f5Add n h1 h2) h3
        H h1 * H h2 * H h3 * H h4 * if f5Add n (ξ h1) (ξ h2) = f5Add n (ξ h3) (ξ h4) then 1 else 0
      have hh4_eq : ∀ y1 y2 x1 x2 : Fin N,
          G.sub (f5Add n (G.sub y1 x1) (G.sub y2 x2)) (G.sub y2 x1) = G.sub y1 x2 := by
        intro y1 y2 x1 x2
        show G.add (G.add (G.add y1 (G.neg x1)) (G.add y2 (G.neg x2))) (G.neg (G.add y2 (G.neg x1))) =
          G.add y1 (G.neg x2)
        rw [G.neg_add_distrib, G.neg_neg,
            G.add_assoc (G.add y1 (G.neg x1)) (G.add y2 (G.neg x2)) (G.add (G.neg y2) x1),
            G.add_comm y2 (G.neg x2), G.add_assoc (G.neg x2) y2 (G.add (G.neg y2) x1),
            ← G.add_assoc y2 (G.neg y2) x1, G.add_neg, G.zero_add,
            G.add_comm (G.neg x2) x1, ← G.add_assoc (G.add y1 (G.neg x1)) x1 (G.neg x2),
            G.add_assoc y1 (G.neg x1) x1, G.add_comm (G.neg x1) x1, G.add_neg,
            G.add_comm y1 G.zero, G.zero_add]
      have hinner_eq : ∀ y1 y2 x1 x2 : Fin N,
          N * (H (G.sub y1 x1) * H (G.sub y2 x2) * H (G.sub y2 x1) * H (G.sub y1 x2) *
            if f5Add n (ξ (G.sub y1 x1)) (ξ (G.sub y2 x2)) = f5Add n (ξ (G.sub y2 x1)) (ξ (G.sub y1 x2)) then 1 else 0) =
          N * qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1) := by
        intro y1 y2 x1 x2; dsimp only [qVal]; rw [hh4_eq]
      have h1 : sumFin N (fun y1 => sumFin N (fun y2 => sumFin N (fun x1 => sumFin N (fun x2 =>
            N * (H (G.sub y1 x1) * H (G.sub y2 x2) * H (G.sub y2 x1) * H (G.sub y1 x2) *
              if f5Add n (ξ (G.sub y1 x1)) (ξ (G.sub y2 x2)) = f5Add n (ξ (G.sub y2 x1)) (ξ (G.sub y1 x2)) then 1 else 0))))) =
          N * sumFin N (fun x1 => sumFin N (fun y1 => sumFin N (fun y2 => sumFin N (fun x2 =>
            qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1))))) := by
        unfold sumFin
        rw [sumNat_congr _ (fun y1 _ => sumNat_congr _ (fun y2 _ => sumNat_congr _ (fun x1 _ =>
          sumNat_congr _ (fun x2 _ => hinner_eq y1 y2 x1 x2))))]
        rw [sumNat_congr _ (fun y1 _ => sumNat_congr _ (fun y2 _ => sumNat_congr _ (fun x1 _ => sumNat_mul_left _ _ _)))]
        rw [sumNat_congr _ (fun y1 _ => sumNat_congr _ (fun y2 _ => sumNat_mul_left _ _ _))]
        rw [sumNat_congr _ (fun y1 _ => sumNat_mul_left _ _ _), sumNat_mul_left]
        congr 1
        rw [sumNat_congr _ (fun y1 _ => sumNat_swap (List.finRange N) (List.finRange N) _), sumNat_swap]
      rw [h1]
      -- For each fixed x1, reindex y1 ↦ h1 = y1 - x1, y2 ↦ h3 = y2 - x1, x2 ↦ h2 = y2 - x2!
      have hper_x1 : ∀ x1 : Fin N,
          sumFin N (fun y1 => sumFin N (fun y2 => sumFin N (fun x2 => qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1)))) =
          phaseGraphEnergyF5 n H ξ := by
        intro x1
        have hstep_x2 : ∀ y1 y2 : Fin N,
            sumFin N (fun x2 => qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1)) =
            sumFin N (fun h2 => qVal (G.sub y1 x1) h2 (G.sub y2 x1)) := by
          intro y1 y2
          exact sumFin_eq_of_bijection (fun x2 => G.sub y2 x2) (fun h2 => G.sub y2 h2)
            (fun x2 => by
              unfold FinAbGroup.sub
              rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg y2), ← G.add_assoc,
                  G.add_comm y2 x2, G.add_assoc x2 y2, G.add_neg, G.add_comm x2 G.zero, G.zero_add])
            (fun h2 => by
              unfold FinAbGroup.sub
              rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg y2), ← G.add_assoc,
                  G.add_comm y2 h2, G.add_assoc h2 y2, G.add_neg, G.add_comm h2 G.zero, G.zero_add])
            (fun h2 => qVal (G.sub y1 x1) h2 (G.sub y2 x1))
        have hstep_y2 : ∀ y1 : Fin N,
            sumFin N (fun y2 => sumFin N (fun x2 => qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1))) =
            sumFin N (fun h3 => sumFin N (fun h2 => qVal (G.sub y1 x1) h2 h3)) := by
          intro y1
          have ha : sumFin N (fun y2 => sumFin N (fun x2 => qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1))) =
              sumFin N (fun y2 => sumFin N (fun h2 => qVal (G.sub y1 x1) h2 (G.sub y2 x1))) :=
            sumNat_congr _ (fun y2 _ => hstep_x2 y1 y2)
          rw [ha]
          exact sumFin_eq_of_bijection (fun y2 => G.sub y2 x1) (fun h3 => G.add h3 x1)
            (fun y2 => G.neg_add_cancel_right y2 x1) (fun h3 => G.add_neg_cancel_right h3 x1)
            (fun h3 => sumFin N (fun h2 => qVal (G.sub y1 x1) h2 h3))
        have hb : sumFin N (fun y1 => sumFin N (fun y2 => sumFin N (fun x2 => qVal (G.sub y1 x1) (G.sub y2 x2) (G.sub y2 x1)))) =
            sumFin N (fun y1 => sumFin N (fun h3 => sumFin N (fun h2 => qVal (G.sub y1 x1) h2 h3))) :=
          sumNat_congr _ (fun y1 _ => hstep_y2 y1)
        rw [hb]
        have hc := sumFin_eq_of_bijection (fun y1 => G.sub y1 x1) (fun h1 => G.add h1 x1)
          (fun y1 => G.neg_add_cancel_right y1 x1) (fun h1 => G.add_neg_cancel_right h1 x1)
          (fun h1 => sumFin N (fun h3 => sumFin N (fun h2 => qVal h1 h2 h3)))
        rw [hc]; unfold phaseGraphEnergyF5 sumFin
        exact sumNat_congr _ (fun h1 _ => sumNat_swap (List.finRange N) (List.finRange N) _)
      unfold sumFin at hper_x1 ⊢
      rw [sumNat_congr _ (fun x1 _ => hper_x1 x1), sumNat_const, List.length_finRange, ← Nat.mul_assoc]
    have hrp := congrArg Z5.realPart2 hZ5
    rw [Z5.realPart2_sumList, Z5.realPart2_ofInt, Int.natCast_mul, ← Int.mul_assoc] at hrp
    exact hrp
  -- Step 6: Chain S² = 2 * normSq2(SZ) ≤ 2 * N² * realPart2(W) and (realPart2 W)² = 2 * normSq2(W) ≤ 4 * N⁵ * E(Γ)!
  rw [hS_eq]
  have hS_nn : ZSqrt5.nonneg (Z5.realPart2 SZ) := by
    rw [← hS_eq]
    have haux : ∀ l : List (Fin N), ZSqrt5.nonneg (ZSqrt5.sumList l (fun h =>
        ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h))))) := by
      intro l; induction l with
      | nil => exact ZSqrt5.nonneg_ofInt (Int.le_refl 0)
      | cons a t ih =>
        exact ZSqrt5.nonneg_add (ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg _)) (Z5.normSq2_nonneg _)) ih
    exact haux _
  have hS2_le : ZSqrt5.le (ZSqrt5.mul (Z5.realPart2 SZ) (Z5.realPart2 SZ))
      (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((N * N : Nat) : Int))) (Z5.realPart2 W)) := by
    rw [hreal_sq SZ hSZ_real, hW_rp]
    have hm := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by decide : (0 : Int) ≤ 2)) hSZ_norm_le
    rw [ZSqrt5.mul_ofInt_assoc] at hm; exact hm
  have hS2_nn : ZSqrt5.nonneg (ZSqrt5.mul (Z5.realPart2 SZ) (Z5.realPart2 SZ)) :=
    ZSqrt5.nonneg_mul hS_nn hS_nn
  have hW_rp_nn : ZSqrt5.nonneg (Z5.realPart2 W) := by
    rw [hW_rp]
    have haux : ∀ l : List (Fin N × Fin N), ZSqrt5.nonneg (ZSqrt5.sumList l (fun p => Z5.normSq2 (B p.1 p.2))) := by
      intro l; induction l with
      | nil => exact ZSqrt5.nonneg_ofInt (Int.le_refl 0)
      | cons a t ih => exact ZSqrt5.nonneg_add (Z5.normSq2_nonneg _) ih
    exact haux _
  have hS4_le1 : ZSqrt5.le
      (ZSqrt5.mul (ZSqrt5.mul (Z5.realPart2 SZ) (Z5.realPart2 SZ)) (ZSqrt5.mul (Z5.realPart2 SZ) (Z5.realPart2 SZ)))
      (ZSqrt5.mul (ZSqrt5.ofInt ((2 * ((N * N : Nat) : Int)) * (2 * ((N * N : Nat) : Int))))
        (ZSqrt5.mul (Z5.realPart2 W) (Z5.realPart2 W))) := by
    have hrhs_nn : ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((N * N : Nat) : Int))) (Z5.realPart2 W)) :=
      ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))) hW_rp_nn
    have h1 := ZSqrt5.mul_le_mul_of_nonneg_left hS2_nn hS2_le
    have h2 := ZSqrt5.mul_le_mul_of_nonneg_left hrhs_nn hS2_le
    rw [ZSqrt5.mul_comm (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((N * N : Nat) : Int))) (Z5.realPart2 W))
        (ZSqrt5.mul (Z5.realPart2 SZ) (Z5.realPart2 SZ))] at h2
    have h3 := ZSqrt5.le_trans h1 h2
    have hrew : ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((N * N : Nat) : Int))) (Z5.realPart2 W))
          (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((N * N : Nat) : Int))) (Z5.realPart2 W)) =
        ZSqrt5.mul (ZSqrt5.ofInt ((2 * ((N * N : Nat) : Int)) * (2 * ((N * N : Nat) : Int))))
          (ZSqrt5.mul (Z5.realPart2 W) (Z5.realPart2 W)) :=
      gt_alg_u3_sq _ _
    rw [hrew] at h3; exact h3
  have hW2_le : ZSqrt5.le (ZSqrt5.mul (Z5.realPart2 W) (Z5.realPart2 W))
      (ZSqrt5.ofInt (4 * ((N * (N * N) : Nat) : Int) * ((N * N : Nat) : Int) * (phaseGraphEnergyF5 n H ξ : Int))) := by
    rw [hreal_sq W hW_real]
    rw [hC_sum, ZSqrt5.mul_ofInt_ofInt] at hW_norm_le
    have hm := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (by decide : (0 : Int) ≤ 2)) hW_norm_le
    rw [ZSqrt5.mul_ofInt_ofInt] at hm
    refine ZSqrt5.le_trans hm (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
    have halg : ∀ a b e : Int, 2 * (a * (2 * b * e)) = 4 * a * b * e := fun a b e => by grind
    rw [halg]; exact Int.le_refl _
  have hS4_le2 := ZSqrt5.mul_le_mul_of_nonneg_left
    (ZSqrt5.nonneg_ofInt (int_mul_self_nonneg (2 * ((N * N : Nat) : Int)))) hW2_le
  rw [ZSqrt5.mul_ofInt_ofInt] at hS4_le2
  refine ZSqrt5.le_trans (ZSqrt5.le_trans hS4_le1 hS4_le2) (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
  have h9n : 5 ^ (9 * n) = (N * N) * (N * N) * (N * (N * N)) * (N * N) := by
    dsimp only [N]
    have e : 9 * n = ((n + n) + (n + n)) + (n + (n + n)) + (n + n) := by omega
    rw [e]; simp only [Nat.pow_add]
  have h9cast := congrArg (fun k : Nat => (k : Int)) h9n
  simp only [Int.natCast_mul] at h9cast
  rw [h9cast]
  have halg : ∀ a b c : Int, (2 * a) * (2 * a) * (4 * b * a * c) = 16 * (a * a * b * a) * c := fun a b c => by grind
  rw [halg]; exact Int.le_refl _

/-! #### Ruzsa (1999) Finite-Field Freiman Theorem over `𝔽₅ⁿ` -/

/-- Decidable `k`-fold sumset/difference predicates on `𝔽₅ⁿ`. -/
def inDiffF5 (n : Nat) (A : Fin (5 ^ n) → Nat) (z : Fin (5 ^ n)) : Bool :=
  (List.finRange (5 ^ n)).any (fun a => decide (A a = 1) && decide (A ((f5Group n).sub a z) = 1))

def in2AminusAF5 (n : Nat) (A : Fin (5 ^ n) → Nat) (z : Fin (5 ^ n)) : Bool :=
  (List.finRange (5 ^ n)).any (fun a => decide (A a = 1) && inDiffF5 n A ((f5Group n).sub z a))

def in3AminusAF5 (n : Nat) (A : Fin (5 ^ n) → Nat) (z : Fin (5 ^ n)) : Bool :=
  (List.finRange (5 ^ n)).any (fun a => decide (A a = 1) && in2AminusAF5 n A ((f5Group n).sub z a))

/-- Greedy maximal `A`-separated subset `X ⊆ 2A - A`:
    `∀ x ∈ X, x ∈ 2A - A`, pairwise disjoint `(x + A)`, and every `z ∈ 2A - A` intersects `X + A`. -/
def greedyRuzsaCoverF5 (n : Nat) (A : Fin (5 ^ n) → Nat) : List (Fin (5 ^ n)) → List (Fin (5 ^ n))
  | [] => []
  | z :: zs =>
    let rest := greedyRuzsaCoverF5 n A zs
    if in2AminusAF5 n A z &&
       rest.all (fun x => !inDiffF5 n A ((f5Group n).sub z x))
    then z :: rest else rest

/-- **Theorem 2E — Ruzsa (1999) Finite-Field Freiman Theorem over `𝔽₅ⁿ` (`ruzsa_freiman_f5`)**:
    For EVERY nonempty `0/1` subset `A ⊆ 𝔽₅ⁿ` (`|A| > 0`), there exists an explicit subset `X ⊆ 2A - A`
    such that:
    1. **Disjoint-translate packing bound**: `X.length * |A| ≤ |3A - A|`,
    2. **Exact subgroup containment**: every `v ∈ span_{𝔽₅}(A)` decomposes as `v = w + d` with
       `w ∈ span_{𝔽₅}(X)` and `d ∈ A - A`,
    3. **Exponential-in-`K` span bound**:
       `|span_{𝔽₅}(A)| ≤ 5 ^ X.length * |A - A|`! -/
theorem ruzsa_freiman_f5 (n : Nat) (A : Fin (5 ^ n) → Nat)
    (hA01 : ∀ x, A x = 0 ∨ A x = 1) (hApos : 0 < sumFin (5 ^ n) A) :
    let X := greedyRuzsaCoverF5 n A (List.finRange (5 ^ n))
    let B_A := greedyBasisF5 n (fun x => decide (A x = 1)) (List.finRange (5 ^ n))
    X.length * sumFin (5 ^ n) A ≤ sumFin (5 ^ n) (fun z => if in3AminusAF5 n A z then 1 else 0) ∧
    (∀ v : Fin (5 ^ n), inSpanF5 n B_A v = true →
      ∃ cs : List (Fin 5), cs.length = X.length ∧
        inDiffF5 n A ((f5Group n).sub v (f5LinComb n X cs)) = true) ∧
    sumFin (5 ^ n) (fun v => if inSpanF5 n B_A v then 1 else 0) ≤
      5 ^ X.length * sumFin (5 ^ n) (fun d => if inDiffF5 n A d then 1 else 0) := by
  let N := 5 ^ n
  let G := f5Group n
  let X := greedyRuzsaCoverF5 n A (List.finRange N)
  let B_A := greedyBasisF5 n (fun x => decide (A x = 1)) (List.finRange N)
  have hDiff_iff : ∀ z : Fin N, inDiffF5 n A z = true ↔ ∃ a1 a2 : Fin N, A a1 = 1 ∧ A a2 = 1 ∧ z = G.sub a1 a2 := by
    intro z; unfold inDiffF5; rw [List.any_eq_true]
    constructor
    · rintro ⟨a1, _, h⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨a1, G.sub a1 z, h.1, h.2, ?_⟩
      unfold FinAbGroup.sub
      rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg a1), ← G.add_assoc,
          G.add_comm a1 z, G.add_assoc z a1, G.add_neg, G.add_comm z G.zero, G.zero_add]
    · rintro ⟨a1, a2, h1, h2, rfl⟩
      refine ⟨a1, List.mem_finRange a1, ?_⟩
      have hs : G.sub a1 (G.sub a1 a2) = a2 := by
        unfold FinAbGroup.sub
        rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg a1), ← G.add_assoc,
            G.add_comm a1 a2, G.add_assoc a2 a1, G.add_neg, G.add_comm a2 G.zero, G.zero_add]
      rw [hs, h1, h2]; decide
  have h2A_iff : ∀ z : Fin N, in2AminusAF5 n A z = true ↔
      ∃ a1 a2 a3 : Fin N, A a1 = 1 ∧ A a2 = 1 ∧ A a3 = 1 ∧ z = G.add a1 (G.sub a2 a3) := by
    intro z; unfold in2AminusAF5; rw [List.any_eq_true]
    constructor
    · rintro ⟨a1, _, h⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨a2, a3, h2, h3, hd⟩ := (hDiff_iff _).mp h.2
      refine ⟨a1, a2, a3, h.1, h2, h3, ?_⟩
      rw [← hd, G.add_comm]; exact (G.neg_add_cancel_right z a1).symm
    · rintro ⟨a1, a2, a3, h1, h2, h3, rfl⟩
      refine ⟨a1, List.mem_finRange a1, ?_⟩
      have hs : G.sub (G.add a1 (G.sub a2 a3)) a1 = G.sub a2 a3 := by
        rw [G.add_comm a1]; exact G.add_neg_cancel_right _ a1
      rw [hs, h1, (hDiff_iff _).mpr ⟨a2, a3, h2, h3, rfl⟩]; decide
  -- Greedy cover invariants on any list zs!
  have hgreedy : ∀ zs : List (Fin N),
      (∀ x ∈ greedyRuzsaCoverF5 n A zs, in2AminusAF5 n A x = true) ∧
      (∀ x ∈ greedyRuzsaCoverF5 n A zs, ∀ y ∈ greedyRuzsaCoverF5 n A zs,
        x ≠ y → inDiffF5 n A (G.sub x y) = false) ∧
      (greedyRuzsaCoverF5 n A zs).Nodup ∧
      (∀ z ∈ zs, in2AminusAF5 n A z = true →
        ∃ x ∈ greedyRuzsaCoverF5 n A zs, inDiffF5 n A (G.sub z x) = true) := by
    have hdiff_sym : ∀ u : Fin N, inDiffF5 n A (G.neg u) = inDiffF5 n A u := by
      intro u
      have himp : ∀ v : Fin N, inDiffF5 n A v = true → inDiffF5 n A (G.neg v) = true := by
        intro v hv; obtain ⟨a1, a2, h1, h2, rfl⟩ := (hDiff_iff v).mp hv
        refine (hDiff_iff _).mpr ⟨a2, a1, h2, h1, ?_⟩
        unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.neg_neg, G.add_comm]
      cases hv : inDiffF5 n A u with
      | true => exact himp u hv
      | false =>
        cases hnv : inDiffF5 n A (G.neg u) with
        | false => rfl
        | true =>
          have h := himp (G.neg u) hnv; rw [G.neg_neg, hv] at h; cases h
    have hdiff_zero : inDiffF5 n A G.zero = true := by
      -- Since |A| > 0, pick any a with A a = 1!
      have hex : ∃ a ∈ List.finRange N, 0 < A a := by
        have haux : ∀ l : List (Fin N), 0 < sumNat l A → ∃ a ∈ l, 0 < A a := by
          intro l; induction l with
          | nil => intro h; simp [sumNat] at h
          | cons a t ih =>
            intro h; simp only [sumNat] at h
            by_cases ha : 0 < A a
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨b, hb, hAb⟩ := ih (by omega); exact ⟨b, List.mem_cons_of_mem a hb, hAb⟩
        exact haux (List.finRange N) hApos
      obtain ⟨a, _, hAa⟩ := hex
      have hAa1 : A a = 1 := by
        rcases hA01 a with h | h
        · omega
        · exact h
      exact (hDiff_iff G.zero).mpr ⟨a, a, hAa1, hAa1, (G.add_neg a).symm⟩
    intro zs; induction zs with
    | nil =>
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil, (fun _ h _ => nomatch h)⟩
    | cons z t ih =>
      obtain ⟨h2A, hsep, hnd, hcov⟩ := ih
      dsimp only [greedyRuzsaCoverF5]
      by_cases hcond : (in2AminusAF5 n A z &&
          (greedyRuzsaCoverF5 n A t).all (fun x => !inDiffF5 n A ((f5Group n).sub z x))) = true
      · simp only [hcond, ↓reduceIte]
        have hcond' := (Bool.and_eq_true _ _).mp hcond
        have hz2A : in2AminusAF5 n A z = true := hcond'.1
        have hzsep : ∀ x ∈ greedyRuzsaCoverF5 n A t, inDiffF5 n A (G.sub z x) = false := by
          intro x hx
          have h1 := List.all_eq_true.mp hcond'.2 x hx
          change !inDiffF5 n A (G.sub z x) = true at h1
          cases hd : inDiffF5 n A (G.sub z x) with
          | false => rfl
          | true => rw [hd] at h1; cases h1
        have hz_not_mem : z ∉ greedyRuzsaCoverF5 n A t := by
          intro hm; have hf := hzsep z hm
          have h0 : G.sub z z = G.zero := G.add_neg z
          rw [h0, hdiff_zero] at hf; cases hf
        refine ⟨?_, ?_, List.nodup_cons.mpr ⟨hz_not_mem, hnd⟩, ?_⟩
        · intro x hx; cases hx with | head => exact hz2A | tail _ h' => exact h2A x h'
        · intro x hx y hy hxy
          cases hx with
          | head =>
            cases hy with
            | head => exact absurd rfl hxy
            | tail _ hy' => exact hzsep y hy'
          | tail _ hx' =>
            cases hy with
            | head =>
              have hneg : G.sub x z = G.neg (G.sub z x) := by
                unfold FinAbGroup.sub; rw [G.neg_add_distrib, G.neg_neg, G.add_comm]
              rw [hneg, hdiff_sym]; exact hzsep x hx'
            | tail _ hy' => exact hsep x hx' y hy' hxy
        · intro w hw hw2A
          cases hw with
          | head => exact ⟨z, List.mem_cons_self .., by unfold FinAbGroup.sub; rw [G.add_neg]; exact hdiff_zero⟩
          | tail _ hw' =>
            obtain ⟨x, hx, hdx⟩ := hcov w hw' hw2A
            exact ⟨x, List.mem_cons_of_mem z hx, hdx⟩
      · have hf : (in2AminusAF5 n A z &&
            (greedyRuzsaCoverF5 n A t).all (fun x => !inDiffF5 n A ((f5Group n).sub z x))) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h2A, hsep, hnd, ?_⟩
        intro w hw hw2A
        cases hw with
        | head =>
          -- Since in2AminusAF5 n A z = true and hcond = false, some x ∈ rest has inDiffF5 (z - x) = true!
          have hall_f : (greedyRuzsaCoverF5 n A t).all (fun x => !inDiffF5 n A (G.sub z x)) = false := by
            cases ha : (greedyRuzsaCoverF5 n A t).all (fun x => !inDiffF5 n A (G.sub z x))
            · rfl
            · exfalso; apply hcond; rw [hw2A, ha]; rfl
          have hex : ∃ x ∈ greedyRuzsaCoverF5 n A t, inDiffF5 n A (G.sub z x) = true := by
            have haux : ∀ l : List (Fin N), l.all (fun x => !inDiffF5 n A (G.sub z x)) = false →
                ∃ x ∈ l, inDiffF5 n A (G.sub z x) = true := by
              intro l; induction l with
              | nil => intro h; cases h
              | cons a tl iht =>
                intro h; simp only [List.all_cons] at h
                cases hd : inDiffF5 n A (G.sub z a) with
                | true => exact ⟨a, List.mem_cons_self .., hd⟩
                | false =>
                  rw [hd] at h; simp only [Bool.not_false, Bool.true_and] at h
                  obtain ⟨x, hx, hdx⟩ := iht h
                  exact ⟨x, List.mem_cons_of_mem a hx, hdx⟩
            exact haux _ hall_f
          exact hex
        | tail _ hw' => exact hcov w hw' hw2A
  obtain ⟨hX_2A, hX_sep, hX_nd, hX_cov⟩ := hgreedy (List.finRange N)
  -- Part 1: |X| * |A| ≤ |3A - A| via disjoint translates {x + A : x ∈ X} ⊆ 3A - A!
  have hPart1 : X.length * sumFin N A ≤ sumFin N (fun z => if in3AminusAF5 n A z then 1 else 0) := by
    have hsum_X : X.length * sumFin N A =
        sumNat (List.finRange N) (fun z => sumNat X (fun x => A (G.sub z x))) := by
      rw [sumNat_swap]
      have hper : ∀ x : Fin N, sumNat (List.finRange N) (fun z => A (G.sub z x)) = sumFin N A := fun x =>
        sumFin_eq_of_bijection (fun z => G.sub z x) (fun y => G.add y x)
          (fun z => G.neg_add_cancel_right z x) (fun y => G.add_neg_cancel_right y x) A
      rw [sumNat_congr X (fun x _ => hper x), sumNat_const]
    rw [hsum_X]
    refine sumNat_le (List.finRange N) (fun z _ => ?_)
    -- At most ONE x ∈ X has A(z - x) = 1, and if so, z ∈ 3A - A!
    by_cases hex : ∃ x ∈ X, A (G.sub z x) = 1
    · obtain ⟨x0, hx0, hAz⟩ := hex
      have h3A : in3AminusAF5 n A z = true := by
        unfold in3AminusAF5
        refine List.any_eq_true.mpr ⟨G.sub z x0, List.mem_finRange _, ?_⟩
        have hs : G.sub z (G.sub z x0) = x0 := by
          unfold FinAbGroup.sub
          rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg z), ← G.add_assoc,
              G.add_comm z x0, G.add_assoc x0 z, G.add_neg, G.add_comm x0 G.zero, G.zero_add]
        rw [hs, hAz, hX_2A x0 hx0]; decide
      simp only [h3A, ↓reduceIte]
      -- Uniqueness: any x ∈ X with A(z - x) = 1 must equal x0!
      have huniq : ∀ x ∈ X, x ≠ x0 → A (G.sub z x) = 0 := by
        intro x hx hne
        rcases hA01 (G.sub z x) with h0 | h1
        · exact h0
        · exfalso
          have hdiff : inDiffF5 n A (G.sub x0 x) = true := by
            refine (hDiff_iff _).mpr ⟨G.sub z x, G.sub z x0, h1, hAz, ?_⟩
            unfold FinAbGroup.sub
            rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg z), ← G.add_assoc,
                G.add_comm z (G.neg x), G.add_assoc (G.neg x) z, G.add_comm z x0,
                ← G.add_assoc (G.neg x) x0 z, G.add_assoc (G.add (G.neg x) x0) z (G.neg z),
                G.add_neg, G.add_comm _ G.zero, G.zero_add, G.add_comm]
          have hf := hX_sep x0 hx0 x hx hne.symm
          rw [hdiff] at hf; cases hf
      have hle1 : ∀ l : List (Fin N), l.Nodup → (∀ x ∈ l, x ≠ x0 → A (G.sub z x) = 0) →
          sumNat l (fun x => A (G.sub z x)) ≤ 1 := by
        intro l; induction l with
        | nil => intro _ _; exact Nat.zero_le 1
        | cons a t ih =>
          intro hnd h0; rw [List.nodup_cons] at hnd; simp only [sumNat]
          by_cases ha : a = x0
          · subst ha
            have ht0 : sumNat t (fun x => A (G.sub z x)) = 0 := by
              rw [sumNat_congr t (fun x hx => h0 x (List.mem_cons_of_mem a hx) (fun h => hnd.1 (h ▸ hx))),
                  sumNat_const, Nat.mul_zero]
            rw [ht0, hAz]; exact Nat.le_refl 1
          · rw [h0 a (List.mem_cons_self ..) ha, Nat.zero_add]
            exact ih hnd.2 (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      exact hle1 X hX_nd huniq
    · have h0 : sumNat X (fun x => A (G.sub z x)) = 0 := by
        rw [sumNat_congr X (fun x hx => by
          rcases hA01 (G.sub z x) with h | h
          · exact h
          · exact absurd ⟨x, hx, h⟩ hex), sumNat_const, Nat.mul_zero]
      rw [h0]; exact Nat.zero_le _
  -- Part 2: Every v ∈ span(B_A) lies in span(X) + (A - A)!
  have hPart2 : ∀ v : Fin N, inSpanF5 n B_A v = true →
      ∃ cs : List (Fin 5), cs.length = X.length ∧ inDiffF5 n A (G.sub v (f5LinComb n X cs)) = true := by
    -- Helper: closure of `span(X) + (A - A)` under adding any a ∈ A!
    have hadd_A : ∀ (v a : Fin N), A a = 1 →
        (∃ cs : List (Fin 5), cs.length = X.length ∧ inDiffF5 n A (G.sub v (f5LinComb n X cs)) = true) →
        ∃ cs' : List (Fin 5), cs'.length = X.length ∧ inDiffF5 n A (G.sub (f5Add n v a) (f5LinComb n X cs')) = true := by
      intro v a hAa ⟨cs, hcslen, hdv⟩
      obtain ⟨a1, a2, hA1, hA2, hdeq⟩ := (hDiff_iff _).mp hdv
      -- a + (a1 - a2) ∈ 2A - A, so covered by some x ∈ X + (A - A)!
      let z := G.add a (G.sub a1 a2)
      have hz2A : in2AminusAF5 n A z = true := (h2A_iff z).mpr ⟨a, a1, a2, hAa, hA1, hA2, rfl⟩
      obtain ⟨x, hx, hzx⟩ := hX_cov z (List.mem_finRange z) hz2A
      -- Write x = f5LinComb n X e_x and add e_x to cs!
      have hex_basis : ∃ es : List (Fin 5), es.length = X.length ∧ f5LinComb n X es = x := by
        have haux : ∀ (l : List (Fin N)) (y : Fin N), y ∈ l →
            ∃ es : List (Fin 5), es.length = l.length ∧ f5LinComb n l es = y := by
          intro l y; induction l with
          | nil => intro hm; cases hm
          | cons r rs ih =>
            intro hm; cases hm with
            | head =>
              refine ⟨⟨1, by decide⟩ :: List.replicate rs.length ⟨0, by decide⟩, by simp, ?_⟩
              simp only [f5LinComb]
              have hlc0 : ∀ M : List (Fin N), f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
                intro M; induction M with
                | nil => rfl
                | cons u ut ihM =>
                  simp only [List.length_cons, List.replicate_succ, f5LinComb, ihM]
                  have h0 : f5SMul n ⟨0, by decide⟩ u = f5Zero n := f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
                  rw [h0]; exact G.zero_add _
              rw [hlc0]
              have h1 : f5SMul n ⟨1, by decide⟩ y = y := f5_ext fun i => Fin.ext (by
                rw [f5Decode_smul, Nat.one_mul, Nat.mod_eq_of_lt (f5Decode n y i).isLt])
              rw [h1]; show G.add y G.zero = y; rw [G.add_comm]; exact G.zero_add y
            | tail _ hm' =>
              obtain ⟨es, hel, heq⟩ := ih hm'
              refine ⟨⟨0, by decide⟩ :: es, by simp [hel], ?_⟩
              simp only [f5LinComb]
              have h0 : f5SMul n ⟨0, by decide⟩ r = f5Zero n := f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
              rw [h0, heq]; exact G.zero_add y
        exact haux X x hx
      obtain ⟨es, heslen, heseq⟩ := hex_basis
      let cs' : List (Fin 5) := (List.zip cs es).map (fun p => ⟨(p.1.val + p.2.val) % 5, Nat.mod_lt _ (by decide)⟩)
      have hcs'_len : cs'.length = X.length := by dsimp only [cs']; simp [hcslen, heslen]
      have hcs'_lc : f5LinComb n X cs' = f5Add n (f5LinComb n X cs) x := by
        rw [← heseq]
        have haux : ∀ (M : List (Fin N)) (u w : List (Fin 5)), u.length = M.length → w.length = M.length →
            f5LinComb n M ((List.zip u w).map (fun p => ⟨(p.1.val + p.2.val) % 5, Nat.mod_lt _ (by decide)⟩)) =
            f5Add n (f5LinComb n M u) (f5LinComb n M w) := by
          intro M; induction M with
          | nil =>
            intro u w hu hw
            cases u with
            | nil =>
              cases w with
              | nil => exact (G.zero_add _).symm
              | cons _ _ => simp at hw
            | cons _ _ => simp at hu
          | cons r rs ih =>
            intro u w hu hw
            cases u with
            | nil => simp at hu
            | cons a ut =>
              cases w with
              | nil => simp at hw
              | cons b wt =>
                simp only [List.length_cons] at hu hw
                simp only [List.zip_cons_cons, List.map_cons, f5LinComb]
                rw [ih ut wt (by omega) (by omega)]
                apply f5_ext; intro i; apply Fin.ext
                simp only [f5Decode_add, f5Decode_smul]
                have h1 : (((a.val + b.val) % 5) * (f5Decode n r i).val) % 5 =
                    (a.val * (f5Decode n r i).val + b.val * (f5Decode n r i).val) % 5 := by
                  rw [Nat.mul_mod (_ % 5), Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
                omega
        exact haux X cs es hcslen heslen
      refine ⟨cs', hcs'_len, ?_⟩
      rw [hcs'_lc]
      have hsub_eq : G.sub (f5Add n v a) (f5Add n (f5LinComb n X cs) x) = G.sub z x := by
        have hv_eq : v = G.add (f5LinComb n X cs) (G.sub a1 a2) := by
          rw [← hdeq, G.add_comm]; exact (G.neg_add_cancel_right v _).symm
        dsimp only [z]; rw [hv_eq]
        show G.add (G.add (G.add (f5LinComb n X cs) (G.sub a1 a2)) a) (G.neg (G.add (f5LinComb n X cs) x)) =
          G.add (G.add a (G.sub a1 a2)) (G.neg x)
        rw [G.neg_add_distrib, G.add_assoc (f5LinComb n X cs),
            G.add_comm (G.sub a1 a2) a,
            ← G.add_assoc (G.add (f5LinComb n X cs) (G.add a (G.sub a1 a2))),
            G.add_comm (f5LinComb n X cs) (G.add a (G.sub a1 a2)),
            G.add_assoc (G.add a (G.sub a1 a2)) (f5LinComb n X cs),
            G.add_neg, G.add_comm _ G.zero, G.zero_add]
      rw [hsub_eq]; exact hzx
    -- Adding k • a (for any k : Nat, A a = 1) also preserves span(X) + (A - A)!
    have hadd_kA : ∀ (k : Nat) (v a : Fin N), A a = 1 →
        (∃ cs : List (Fin 5), cs.length = X.length ∧ inDiffF5 n A (G.sub v (f5LinComb n X cs)) = true) →
        ∃ cs' : List (Fin 5), cs'.length = X.length ∧
          inDiffF5 n A (G.sub (f5Add n v (f5SMul n ⟨k % 5, Nat.mod_lt _ (by decide)⟩ a)) (f5LinComb n X cs')) = true := by
      intro k; induction k with
      | zero =>
        intro v a _ hv
        have h0 : f5SMul n ⟨0 % 5, Nat.mod_lt _ (by decide)⟩ a = f5Zero n :=
          f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
        rw [h0]; show ∃ cs', cs'.length = X.length ∧ inDiffF5 n A (G.sub (G.add v G.zero) (f5LinComb n X cs')) = true
        rw [G.add_comm v G.zero, G.zero_add]; exact hv
      | succ k ih =>
        intro v a hAa hv
        have hstep := hadd_A (f5Add n v (f5SMul n ⟨k % 5, Nat.mod_lt _ (by decide)⟩ a)) a hAa (ih v a hAa hv)
        have hsm : f5Add n (f5Add n v (f5SMul n ⟨k % 5, Nat.mod_lt _ (by decide)⟩ a)) a =
            f5Add n v (f5SMul n ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩ a) := by
          apply f5_ext; intro i; apply Fin.ext
          simp only [f5Decode_add, f5Decode_smul]
          have h1 : ((k + 1) % 5 * (f5Decode n a i).val) % 5 =
              ((k % 5 * (f5Decode n a i).val) % 5 + (f5Decode n a i).val) % 5 := by
            have hL : ((k + 1) % 5 * (f5Decode n a i).val) % 5 = ((k + 1) * (f5Decode n a i).val) % 5 := by
              rw [Nat.mul_mod ((k + 1) % 5), Nat.mod_mod, ← Nat.mul_mod]
            have hM : (k % 5 * (f5Decode n a i).val) % 5 = (k * (f5Decode n a i).val) % 5 := by
              rw [Nat.mul_mod (k % 5), Nat.mod_mod, ← Nat.mul_mod]
            rw [hL, hM, Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.mod_eq_of_lt (f5Decode n a i).isLt]
          omega
        rw [hsm] at hstep; exact hstep
    -- Base: 0 ∈ span(X) + (A - A)!
    have hzero_in : ∃ cs : List (Fin 5), cs.length = X.length ∧ inDiffF5 n A (G.sub G.zero (f5LinComb n X cs)) = true := by
      refine ⟨List.replicate X.length ⟨0, by decide⟩, List.length_replicate, ?_⟩
      have hlc0 : ∀ M : List (Fin N), f5LinComb n M (List.replicate M.length ⟨0, by decide⟩) = f5Zero n := by
        intro M; induction M with
        | nil => rfl
        | cons u ut ihM =>
          simp only [List.length_cons, List.replicate_succ, f5LinComb, ihM]
          have h0 : f5SMul n ⟨0, by decide⟩ u = f5Zero n := f5_ext fun i => Fin.ext (by rw [f5Decode_smul, f5Decode_zero]; simp)
          rw [h0]; exact G.zero_add _
      rw [hlc0]
      have h00 : G.sub G.zero (f5Zero n) = G.zero := G.add_neg G.zero
      rw [h00]
      have hex : ∃ a ∈ List.finRange N, 0 < A a := by
        have haux : ∀ l : List (Fin N), 0 < sumNat l A → ∃ a ∈ l, 0 < A a := by
          intro l; induction l with
          | nil => intro h; simp [sumNat] at h
          | cons a t ih =>
            intro h; simp only [sumNat] at h
            by_cases ha : 0 < A a
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨b, hb, hAb⟩ := ih (by omega); exact ⟨b, List.mem_cons_of_mem a hb, hAb⟩
        exact haux (List.finRange N) hApos
      obtain ⟨a, _, hAa⟩ := hex
      have hAa1 : A a = 1 := by
        rcases hA01 a with h | h
        · omega
        · exact h
      exact (hDiff_iff G.zero).mpr ⟨a, a, hAa1, hAa1, (G.add_neg a).symm⟩
    -- Induction on B_A!
    have hBA_in_A : ∀ r ∈ B_A, A r = 1 := fun r hr =>
      of_decide_eq_true ((greedyBasisF5_props n (fun x => decide (A x = 1)) (List.finRange N)).2.1 r hr)
    intro v hv
    obtain ⟨ds, hdslen, hveq⟩ := (inSpanF5_iff n B_A v).mp hv
    rw [← hveq]
    have haux : ∀ (M : List (Fin N)) (ds : List (Fin 5)), ds.length = M.length → (∀ r ∈ M, A r = 1) →
        ∃ cs : List (Fin 5), cs.length = X.length ∧ inDiffF5 n A (G.sub (f5LinComb n M ds) (f5LinComb n X cs)) = true := by
      intro M; induction M with
      | nil =>
        intro ds hdl _
        cases ds with | nil => exact hzero_in | cons _ _ => simp at hdl
      | cons r rs ih =>
        intro ds hdl hM
        cases ds with
        | nil => simp at hdl
        | cons c ct =>
          simp only [List.length_cons] at hdl
          simp only [f5LinComb]
          have htail := ih ct (by omega) (fun s hs => hM s (List.mem_cons_of_mem r hs))
          have hstep := hadd_kA c.val (f5LinComb n rs ct) r (hM r (List.mem_cons_self ..)) htail
          have hc_eq : (⟨c.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
          rw [hc_eq] at hstep
          have hcomm : f5Add n (f5LinComb n rs ct) (f5SMul n c r) = f5Add n (f5SMul n c r) (f5LinComb n rs ct) :=
            G.add_comm _ _
          rw [hcomm] at hstep; exact hstep
    exact haux B_A ds hdslen hBA_in_A
  -- Part 3: |span(B_A)| ≤ 5^{|X|} * |A - A| by union bound over allTuples5 X.length!
  have hPart3 : sumFin N (fun v => if inSpanF5 n B_A v then 1 else 0) ≤
      5 ^ X.length * sumFin N (fun d => if inDiffF5 n A d then 1 else 0) := by
    have hpt : ∀ v : Fin N, (if inSpanF5 n B_A v then 1 else 0) ≤
        sumNat (allTuples5 X.length) (fun cs => if inDiffF5 n A (G.sub v (f5LinComb n X cs)) then 1 else 0) := by
      intro v
      cases hv : inSpanF5 n B_A v with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
      | true =>
        simp only [↓reduceIte]
        obtain ⟨cs, hcslen, hcs_in⟩ := hPart2 v hv
        have hmem : cs ∈ allTuples5 X.length := (allTuples5_mem_iff X.length cs).mpr hcslen
        have haux : ∀ l : List (List (Fin 5)), cs ∈ l →
            1 ≤ sumNat l (fun c => if inDiffF5 n A (G.sub v (f5LinComb n X c)) then 1 else 0) := by
          intro l; induction l with
          | nil => intro hm; cases hm
          | cons a t ih =>
            intro hm; simp only [sumNat]
            cases hm with
            | head => rw [hcs_in]; simp
            | tail _ hm' => have := ih hm'; omega
        exact haux (allTuples5 X.length) hmem
    calc sumFin N (fun v => if inSpanF5 n B_A v then 1 else 0)
        ≤ sumNat (List.finRange N) (fun v =>
            sumNat (allTuples5 X.length) (fun cs => if inDiffF5 n A (G.sub v (f5LinComb n X cs)) then 1 else 0)) :=
          sumNat_le _ (fun v _ => hpt v)
      _ = sumNat (allTuples5 X.length) (fun cs =>
            sumNat (List.finRange N) (fun v => if inDiffF5 n A (G.sub v (f5LinComb n X cs)) then 1 else 0)) :=
          sumNat_swap _ _ _
      _ = sumNat (allTuples5 X.length) (fun _ => sumFin N (fun d => if inDiffF5 n A d then 1 else 0)) := by
          refine sumNat_congr _ (fun cs _ => ?_)
          exact sumFin_eq_of_bijection
            (fun v => G.sub v (f5LinComb n X cs)) (fun d => G.add d (f5LinComb n X cs))
            (fun v => G.neg_add_cancel_right v _) (fun d => G.add_neg_cancel_right d _)
            (fun d => if inDiffF5 n A d then 1 else 0)
      _ = 5 ^ X.length * sumFin N (fun d => if inDiffF5 n A d then 1 else 0) := by
          rw [sumNat_const, allTuples5_length]
  exact ⟨hPart1, hPart2, hPart3⟩

/-! #### Quasipolynomial `U³` Popular-Difference Bogolyubov–Ruzsa Bridge (Invoking Pillar 1!) -/

/-- Decidable popular-difference predicate: `∃ r, den * normSq2(Δ_h f^(r)) ≥ num * 5^{2n}`. -/
def hasLargeDerivFourierF5 (n num den : Nat) (f : Fin (5 ^ n) → Int) (h : Fin (5 ^ n)) : Bool :=
  (List.finRange (5 ^ n)).any (fun r =>
    ZSqrt5.decLe (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
      (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))))

/-- Explicit witness phase `ξ(h)` realizing the large derivative Fourier coefficient on `H`. -/
def extractDerivPhaseF5 (n num den : Nat) (f : Fin (5 ^ n) → Int) (h : Fin (5 ^ n)) : Fin (5 ^ n) :=
  match (List.finRange (5 ^ n)).find? (fun r =>
    ZSqrt5.decLe (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
      (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))) with
  | some r => r
  | none => f5Zero n

/-- **Theorem 2F — Quasipolynomial `U³(𝔽₅ⁿ)` Popular-Difference Sanders Subspace & Phase-Energy Theorem
    (`u3_popular_diff_sanders_subspace_f5`)**:
    For EVERY `n`, EVERY bounded `f : 𝔽₅ⁿ → Int` (`|f| ≤ 1`), EVERY `num, den ≥ 1`, and `R ≥ 1`
    with `2 * den ≤ 2^R * num`, if `U³(f) ≥ (num / den) · 5^{4n}`:
    1. The popular-difference set `H` satisfies `2 * den * |H| ≥ num * 5^n` (so `5^n ≤ 2^R * |H|`),
    2. The extracted phase graph `Γ = {(h, ξ(h)) : h ∈ H}` has exact Gowers additive energy
       `num^8 * 5^{3n} ≤ 256 * den^8 * E(Γ)`,
    3. **Direct Pillar-1 Sanders Bridge**: there exists an `𝔽₅`-linearly independent list `L` defining
       `V = ker(L) ≤ 𝔽₅ⁿ` of **quasipolynomial `O(R⁴)` codimension**
       `25 * L.length ≤ 4096 * (128 * R * (R + 1)^3 + 1)`, exact size `5^{|L|} |V| = 5^n`,
       and Bogolyubov–Ruzsa containment `∀ v ∈ V, v ∈ 3H - 3H`! -/
theorem u3_popular_diff_sanders_subspace_f5 (n : Nat) (f : Fin (5 ^ n) → Int)
    (hf : ∀ x, -(1 : Int) ≤ f x ∧ f x ≤ 1)
    (num den R : Nat) (hnum : 1 ≤ num) (hden : 1 ≤ den) (hR : 1 ≤ R)
    (hScale : 2 * den ≤ 2 ^ R * num)
    (hU3 : (num : Int) * ((5 ^ (4 * n) : Nat) : Int) ≤ (den : Int) * gowersU3F5 n f) :
    let H : Fin (5 ^ n) → Nat := fun h => if hasLargeDerivFourierF5 n num den f h then 1 else 0
    let ξ := extractDerivPhaseF5 n num den f
    num * 5 ^ n ≤ 2 * den * sumFin (5 ^ n) H ∧
    num ^ 8 * 5 ^ (3 * n) ≤ 256 * den ^ 8 * phaseGraphEnergyF5 n H ξ ∧
    ∃ L : List (Fin (5 ^ n)),
      f5LinIndep n L ∧
      25 * L.length ≤ 4096 * (128 * R * (R + 1) ^ 3 + 1) ∧
      5 ^ L.length * sumFin (5 ^ n) (subspaceInd n L) = 5 ^ n ∧
      ∀ v : Fin (5 ^ n), inSubspace n L v = true → In3Aminus3A n H v := by
  have _ := hden
  let N := 5 ^ n
  let H : Fin N → Nat := fun h => if hasLargeDerivFourierF5 n num den f h then 1 else 0
  let ξ := extractDerivPhaseF5 n num den f
  have hH01 : ∀ h, H h = 0 ∨ H h = 1 := by
    intro h; dsimp only [H]; cases hasLargeDerivFourierF5 n num den f h <;> simp
  -- Step 1: Parseval upper bound on ∑_r normSq2(Δ_h f^(r)) ≤ 2 * 5^{2n} for every h!
  have hderiv_par : ∀ h : Fin N,
      ZSqrt5.le (ZSqrt5.sumList (List.finRange N) (fun r => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))
        (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
    intro h; rw [parseval_f5]
    apply ZSqrt5.ofInt_le_ofInt_iff.mpr
    have hle : sumFinInt N (fun x => multDerivF5 n f h x * multDerivF5 n f h x) ≤ (N : Int) := by
      unfold sumFinInt
      calc sumInt (List.finRange N) (fun x => multDerivF5 n f h x * multDerivF5 n f h x)
          ≤ sumInt (List.finRange N) (fun _ => (1 : Int)) := by
            refine sumInt_le _ (fun x _ => ?_)
            unfold multDerivF5
            have h1 := hf x; have h2 := hf (f5Add n x h)
            have hx : f x = -1 ∨ f x = 0 ∨ f x = 1 := by omega
            have hy : f (f5Add n x h) = -1 ∨ f (f5Add n x h) = 0 ∨ f (f5Add n x h) = 1 := by omega
            rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 <;> simp [h1, h2]
        _ = (N : Int) := by rw [sumInt_const, Int.mul_one, List.length_finRange]
    have h2n : ((5 ^ (2 * n) : Nat) : Int) = (N : Int) * (N : Int) := by
      dsimp only [N]; rw [Nat.two_mul, Nat.pow_add, Int.natCast_mul]
    rw [h2n, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg _)) (by decide)
  -- Step 2: Bound U²(Δ_h f) per h:
  -- if H h = 1 then 4 * 5^n * U²(Δ_h f) ≤ 4 * 5^{4n} (from Parseval²);
  -- if H h = 0 then den * (4 * 5^n * U²(Δ_h f)) ≤ 2 * num * 5^{4n}!
  have hper_h : ∀ h : Fin N,
      ZSqrt5.le
        (ZSqrt5.mul (ZSqrt5.ofInt (den : Int))
          (ZSqrt5.sumList (List.finRange N) (fun r =>
            ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
              (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))))
        (ZSqrt5.ofInt ((2 * (num : Int) + 4 * (den : Int) * (H h : Int)) * ((5 ^ (4 * n) : Nat) : Int))) := by
    intro h
    have hpar := hderiv_par h
    cases hHh : hasLargeDerivFourierF5 n num den f h with
    | true =>
      -- Every term has normSq2 ≤ 2 * 5^{2n}, so ∑ normSq2² ≤ (2 * 5^{2n}) * (2 * 5^{2n}) = 4 * 5^{4n}!
      have hterm_le : ∀ r ∈ List.finRange N,
          ZSqrt5.le (ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
              (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))
            (ZSqrt5.mul (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int)))
              (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))) := by
        intro r _
        have h1 : ZSqrt5.le (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
            (ZSqrt5.ofInt (2 * ((5 ^ (2 * n) : Nat) : Int))) := by
          have hle_sum : ∀ l : List (Fin N), r ∈ l →
              ZSqrt5.le (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
                (ZSqrt5.sumList l (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s))) := by
            intro l; induction l with
            | nil => intro hm; cases hm
            | cons a t ih =>
              intro hm; simp only [ZSqrt5.sumList]
              have hnn_sum : ∀ l' : List (Fin N),
                  ZSqrt5.nonneg (ZSqrt5.sumList l' (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s))) := by
                intro l'; induction l' with
                | nil => exact ZSqrt5.nonneg_ofInt (Int.le_refl 0)
                | cons _ tl iht => exact ZSqrt5.nonneg_add (Z5.normSq2_nonneg _) iht
              cases hm with
              | head =>
                unfold ZSqrt5.le
                have hs : ZSqrt5.sub (ZSqrt5.add (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
                      (ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s))))
                    (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)) =
                    ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s)) := by
                  rcases Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r) with ⟨_, _⟩
                  rcases ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s)) with ⟨_, _⟩
                  unfold ZSqrt5.sub ZSqrt5.add; dsimp only; congr 1 <;> omega
                rw [hs]; exact hnn_sum t
              | tail _ hm' =>
                have hrec := ih hm'
                have hadd : ZSqrt5.le (ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s)))
                    (ZSqrt5.add (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) a))
                      (ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s)))) := by
                  unfold ZSqrt5.le
                  have hs : ZSqrt5.sub (ZSqrt5.add (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) a))
                        (ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s))))
                      (ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s))) =
                      Z5.normSq2 (fourierF5 n (multDerivF5 n f h) a) := by
                    rcases Z5.normSq2 (fourierF5 n (multDerivF5 n f h) a) with ⟨_, _⟩
                    rcases ZSqrt5.sumList t (fun s => Z5.normSq2 (fourierF5 n (multDerivF5 n f h) s)) with ⟨_, _⟩
                    unfold ZSqrt5.sub ZSqrt5.add; dsimp only; congr 1 <;> omega
                  rw [hs]; exact Z5.normSq2_nonneg _
                exact ZSqrt5.le_trans hrec hadd
          exact ZSqrt5.le_trans (hle_sum _ (List.mem_finRange r)) hpar
        rw [ZSqrt5.mul_comm (ZSqrt5.ofInt _)]
        exact ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg _) h1
      have hsum := ZSqrt5.sumList_le (List.finRange N) hterm_le
      rw [ZSqrt5.sumList_mul_left] at hsum
      have h2 := ZSqrt5.le_trans hsum
        (ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))) hpar)
      rw [ZSqrt5.mul_ofInt_ofInt] at h2
      have h3 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg den)) h2
      rw [ZSqrt5.mul_ofInt_ofInt] at h3
      refine ZSqrt5.le_trans h3 (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
      have hH1 : H h = 1 := by dsimp only [H]; rw [hHh]; rfl
      rw [hH1, Int.ofNat_one]
      have h4n : ((5 ^ (4 * n) : Nat) : Int) = ((5 ^ (2 * n) : Nat) : Int) * ((5 ^ (2 * n) : Nat) : Int) := by
        have e : 4 * n = 2 * n + 2 * n := by omega
        rw [e, Nat.pow_add, Int.natCast_mul]
      rw [h4n]
      have hpos : 0 ≤ 2 * (num : Int) * (((5 ^ (2 * n) : Nat) : Int) * ((5 ^ (2 * n) : Nat) : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (int_mul_self_nonneg _)
      rw [gt_alg_u3_1]; omega
    | false =>
      -- Every r has den * normSq2(Δ_h f^(r)) ≤ num * 5^{2n}!
      have hnot_any : ∀ r : Fin N,
          ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))
            (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int))) := by
        intro r
        have hfalse : ZSqrt5.decLe (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
            (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))) = false := by
          cases hc : ZSqrt5.decLe (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
              (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))
          · rfl
          · exfalso
            have ht : hasLargeDerivFourierF5 n num den f h = true :=
              List.any_eq_true.mpr ⟨r, List.mem_finRange r, hc⟩
            rw [hHh] at ht; cases ht
        have hnot := mt (ZSqrt5.decLe_iff _ _).mpr (by rw [hfalse]; decide)
        rcases ZSqrt5.le_total (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
          (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))) with h1 | h2
        · exact absurd h1 hnot
        · exact h2
      have hterm_le : ∀ r ∈ List.finRange N,
          ZSqrt5.le (ZSqrt5.mul (ZSqrt5.ofInt (den : Int))
              (ZSqrt5.mul (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))
                (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))))
            (ZSqrt5.mul (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
              (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r))) := by
        intro r _
        rw [zsqrt5_ofInt_mul_assoc,
            ZSqrt5.mul_comm (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))]
        exact ZSqrt5.mul_le_mul_of_nonneg_left (Z5.normSq2_nonneg _) (hnot_any r)
      have hsum := ZSqrt5.sumList_le (List.finRange N) hterm_le
      rw [ZSqrt5.sumList_mul_left, ZSqrt5.sumList_mul_left] at hsum
      have h2 := ZSqrt5.le_trans hsum
        (ZSqrt5.mul_le_mul_of_nonneg_left
          (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) hpar)
      rw [ZSqrt5.mul_ofInt_ofInt] at h2
      refine ZSqrt5.le_trans h2 (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_)
      have hH0 : H h = 0 := by dsimp only [H]; rw [hHh]; rfl
      rw [hH0, Int.ofNat_zero]
      have h4n : ((5 ^ (4 * n) : Nat) : Int) = ((5 ^ (2 * n) : Nat) : Int) * ((5 ^ (2 * n) : Nat) : Int) := by
        have e : 4 * n = 2 * n + 2 * n := by omega
        rw [e, Nat.pow_add, Int.natCast_mul]
      rw [h4n, gt_alg_u3_0]; exact Int.le_refl _
  -- Step 3: Sum hper_h over h ∈ 𝔽₅ⁿ to get 2 * den * |H| ≥ num * 5^n!
  have hH_dens : num * 5 ^ n ≤ 2 * den * sumFin N H := by
    have hsum_all := ZSqrt5.sumList_le (List.finRange N) (fun h _ => hper_h h)
    rw [ZSqrt5.sumList_mul_left, gowersU3F5_eq_deriv_fourier, ZSqrt5.mul_ofInt_ofInt] at hsum_all
    have hrhs : ZSqrt5.sumList (List.finRange N) (fun h =>
          ZSqrt5.ofInt ((2 * (num : Int) + 4 * (den : Int) * (H h : Int)) * ((5 ^ (4 * n) : Nat) : Int))) =
        ZSqrt5.ofInt ((2 * (num : Int) * (N : Int) + 4 * (den : Int) * (sumFin N H : Int)) *
          ((5 ^ (4 * n) : Nat) : Int)) := by
      have haux : ∀ l : List (Fin N),
          ZSqrt5.sumList l (fun h => ZSqrt5.ofInt ((2 * (num : Int) + 4 * (den : Int) * (H h : Int)) *
            ((5 ^ (4 * n) : Nat) : Int))) =
          ZSqrt5.ofInt ((2 * (num : Int) * (l.length : Int) + 4 * (den : Int) * (sumNat l H : Int)) *
            ((5 ^ (4 * n) : Nat) : Int)) := by
        intro l; induction l with
        | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp [sumNat]
        | cons a t ih =>
          simp only [ZSqrt5.sumList, ih, List.length_cons, sumNat, Int.natCast_add]
          unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
      rw [haux, List.length_finRange]; rfl
    rw [hrhs] at hsum_all
    have hint := ZSqrt5.ofInt_le_ofInt_iff.mp hsum_all
    have hlow : 4 * (num : Int) * (N : Int) * ((5 ^ (4 * n) : Nat) : Int) ≤
        (den : Int) * (4 * (N : Int) * gowersU3F5 n f) := by
      have hm := Int.mul_le_mul_of_nonneg_left hU3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) (Int.natCast_nonneg N))
      rw [gt_alg_u3_lowL, gt_alg_u3_lowR] at hm; exact hm
    have hcomb := Int.le_trans hlow hint
    have hpos4n : (0 : Int) < ((5 ^ (4 * n) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hdiff_nn : 0 ≤ (4 * (den : Int) * (sumFin N H : Int) - 2 * (num : Int) * (N : Int)) *
        ((5 ^ (4 * n) : Nat) : Int) := by
      rw [gt_alg_u3_diff]; omega
    have hlin : 2 * (num : Int) * (N : Int) ≤ 4 * (den : Int) * (sumFin N H : Int) := by
      by_cases h : 2 * (num : Int) * (N : Int) ≤ 4 * (den : Int) * (sumFin N H : Int)
      · exact h
      · exfalso
        have hpos_opp := Int.mul_pos (by omega : 0 < 2 * (num : Int) * (N : Int) - 4 * (den : Int) * (sumFin N H : Int)) hpos4n
        rw [Int.sub_mul] at hpos_opp hdiff_nn; omega
    have hlin2 : (num : Int) * (N : Int) ≤ 2 * (den : Int) * (sumFin N H : Int) := by
      have e2 : 2 * (num : Int) * (N : Int) = 2 * ((num : Int) * (N : Int)) := Int.mul_assoc _ _ _
      have e4 : 4 * (den : Int) * (sumFin N H : Int) = 2 * (2 * (den : Int) * (sumFin N H : Int)) := by grind
      rw [e2, e4] at hlin; omega
    have hL : ((num * 5 ^ n : Nat) : Int) = (num : Int) * (N : Int) := Int.natCast_mul _ _
    have hR : ((2 * den * sumFin N H : Nat) : Int) = 2 * (den : Int) * (sumFin N H : Int) := by
      simp only [Int.natCast_mul]; rfl
    rw [← hL, ← hR] at hlin2; exact Int.ofNat_le.mp hlin2
  -- Step 4: Phase-energy lower bound via u3_phase_energy_f5!
  have hEnergy : num ^ 8 * 5 ^ (3 * n) ≤ 256 * den ^ 8 * phaseGraphEnergyF5 n H ξ := by
    have hxi_ok : ∀ h : Fin N, H h = 1 →
        ZSqrt5.le (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
          (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h)))) := by
      intro h hHh
      have htrue : hasLargeDerivFourierF5 n num den f h = true := by
        dsimp only [H] at hHh; cases hc : hasLargeDerivFourierF5 n num den f h
        · rw [hc] at hHh; simp at hHh
        · rfl
      obtain ⟨r0, hr0_mem, hr0_p⟩ := List.any_eq_true.mp htrue
      let pred := fun r : Fin N =>
        ZSqrt5.decLe (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int)))
          (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) r)))
      cases hfind : (List.finRange N).find? pred with
      | none =>
        have hnone := List.find?_eq_none.mp hfind r0 hr0_mem
        dsimp only [pred] at hnone; exact absurd hr0_p hnone
      | some r =>
        have hpred : pred r = true := List.find?_some hfind
        have hxi_eq : ξ h = r := by dsimp only [ξ, extractDerivPhaseF5]; rw [hfind]
        rw [hxi_eq]; exact (ZSqrt5.decLe_iff _ _).mp hpred
    let S := ZSqrt5.sumList (List.finRange N) (fun h =>
      ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h))))
    have hdenS_ge : ZSqrt5.le
        (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (sumFin N H : Int)))
        (ZSqrt5.mul (ZSqrt5.ofInt (den : Int)) S) := by
      dsimp only [S]; rw [← ZSqrt5.sumList_mul_left]
      have hpt : ∀ h ∈ List.finRange N,
          ZSqrt5.le (ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (H h : Int)))
            (ZSqrt5.mul (ZSqrt5.ofInt (den : Int))
              (ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h))))) := by
        intro h _
        rcases hH01 h with h0 | h1
        · rw [h0, Int.ofNat_zero, Int.mul_zero, zsqrt5_mul_zero_ofInt]; exact ZSqrt5.le_refl _
        · rw [h1, Int.ofNat_one, Int.mul_one, ZSqrt5.one_mul]; exact hxi_ok h h1
      have hsum := ZSqrt5.sumList_le (List.finRange N) hpt
      have hL : ZSqrt5.sumList (List.finRange N) (fun h => ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (H h : Int))) =
          ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (sumFin N H : Int)) := by
        have haux : ∀ l : List (Fin N),
            ZSqrt5.sumList l (fun h => ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (H h : Int))) =
            ZSqrt5.ofInt ((num : Int) * ((5 ^ (2 * n) : Nat) : Int) * (sumNat l H : Int)) := by
          intro l; induction l with
          | nil => unfold ZSqrt5.sumList ZSqrt5.ofInt ZSqrt5.zero; simp [sumNat]
          | cons a t ih =>
            simp only [ZSqrt5.sumList, ih, sumNat, Int.natCast_add]
            unfold ZSqrt5.add ZSqrt5.ofInt; dsimp only; congr 1; grind
        exact haux _
      rw [hL] at hsum; exact hsum
    -- Multiply by 2 * den so LHS ≥ num² * 5^{3n} and RHS = 2 * den² * S!
    have h2den2S : ZSqrt5.le
        (ZSqrt5.ofInt ((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int)))
        (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S) := by
      have h1 := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (Int.natCast_nonneg den))) hdenS_ge
      rw [ZSqrt5.mul_ofInt_ofInt, ZSqrt5.mul_ofInt_assoc, gt_alg_u3_2d2] at h1
      refine ZSqrt5.le_trans (ZSqrt5.ofInt_le_ofInt_iff.mpr ?_) h1
      have hcast := Int.ofNat_le.mpr hH_dens
      simp only [Int.natCast_mul] at hcast
      have h3n : ((5 ^ (3 * n) : Nat) : Int) = ((5 ^ (2 * n) : Nat) : Int) * ((5 ^ n : Nat) : Int) := by
        have e : 3 * n = 2 * n + n := by omega
        rw [e, Nat.pow_add, Int.natCast_mul]
      rw [h3n]
      have hm := Int.mul_le_mul_of_nonneg_left hcast (Int.mul_nonneg (Int.natCast_nonneg num) (Int.natCast_nonneg (5 ^ (2 * n))))
      have e2 : ((2 : Nat) : Int) = 2 := rfl
      rw [e2, gt_alg_u3_L2, gt_alg_u3_R2] at hm; exact hm
    -- Raise h2den2S to the 4th power and combine with u3_phase_energy_f5!
    have hL_nn : ZSqrt5.nonneg (ZSqrt5.ofInt ((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int))) :=
      ZSqrt5.nonneg_ofInt (Int.mul_nonneg (int_sq_nonneg _) (Int.natCast_nonneg _))
    have hS_nn : ZSqrt5.nonneg S := by
      have haux : ∀ l : List (Fin N), ZSqrt5.nonneg (ZSqrt5.sumList l (fun h =>
          ZSqrt5.mul (ZSqrt5.ofInt (H h : Int)) (Z5.normSq2 (fourierF5 n (multDerivF5 n f h) (ξ h))))) := by
        intro l; induction l with
        | nil => exact ZSqrt5.nonneg_ofInt (Int.le_refl 0)
        | cons a t ih =>
          exact ZSqrt5.nonneg_add (ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (Int.natCast_nonneg _)) (Z5.normSq2_nonneg _)) ih
      exact haux _
    have hR_nn : ZSqrt5.nonneg (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S) :=
      ZSqrt5.nonneg_mul (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide) (int_sq_nonneg _))) hS_nn
    have hsq_le : ∀ {x y : ZSqrt5}, ZSqrt5.nonneg x → ZSqrt5.nonneg y → ZSqrt5.le x y →
        ZSqrt5.le (ZSqrt5.mul x x) (ZSqrt5.mul y y) := by
      intro x y hx hy hxy
      have h1 := ZSqrt5.mul_le_mul_of_nonneg_left hx hxy
      have h2 := ZSqrt5.mul_le_mul_of_nonneg_left hy hxy
      rw [ZSqrt5.mul_comm y x] at h2
      exact ZSqrt5.le_trans h1 h2
    have hpow2 := hsq_le hL_nn hR_nn h2den2S
    have hpow4 := hsq_le (ZSqrt5.nonneg_mul hL_nn hL_nn) (ZSqrt5.nonneg_mul hR_nn hR_nn) hpow2
    have hR4_eq : ZSqrt5.mul
          (ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S)
            (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S))
          (ZSqrt5.mul (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S)
            (ZSqrt5.mul (ZSqrt5.ofInt (2 * (den : Int) ^ 2)) S)) =
        ZSqrt5.mul (ZSqrt5.ofInt (16 * (den : Int) ^ 8)) (ZSqrt5.mul (ZSqrt5.mul S S) (ZSqrt5.mul S S)) := by
      rw [gt_alg_u3_sq, gt_alg_u3_sq, gt_alg_u3_16]
    rw [hR4_eq] at hpow4
    have hE_u3 := u3_phase_energy_f5 n f hf H hH01 ξ
    have hE_mul := ZSqrt5.mul_le_mul_of_nonneg_left
      (ZSqrt5.nonneg_ofInt (Int.mul_nonneg (by decide : (0 : Int) ≤ 16) (@Int.pow_nonneg (den : Int) 8 (Int.natCast_nonneg den)))) hE_u3
    rw [ZSqrt5.mul_ofInt_ofInt] at hE_mul
    have hboth := ZSqrt5.le_trans hpow4 hE_mul
    rw [ZSqrt5.mul_ofInt_ofInt, ZSqrt5.mul_ofInt_ofInt] at hboth
    have hint := ZSqrt5.ofInt_le_ofInt_iff.mp hboth
    have hLcast : (((num ^ 8 * 5 ^ (3 * n)) * 5 ^ (9 * n) : Nat) : Int) =
        ((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int)) * ((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int)) *
        (((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int)) * ((num : Int) ^ 2 * ((5 ^ (3 * n) : Nat) : Int))) := by
      have h12n : 5 ^ (3 * n) * 5 ^ (9 * n) = (5 ^ (3 * n) * 5 ^ (3 * n)) * (5 ^ (3 * n) * 5 ^ (3 * n)) := by
        have e : 3 * n + 9 * n = (3 * n + 3 * n) + (3 * n + 3 * n) := by omega
        rw [← Nat.pow_add, e]; simp only [Nat.pow_add]
      have h1 := congrArg (fun k : Nat => (k : Int)) h12n
      simp only [Int.natCast_mul, Int.natCast_pow] at h1 ⊢
      exact gt_alg_u3_l12 (num : Int) ((5 ^ (3 * n) : Nat) : Int) ((5 ^ (9 * n) : Nat) : Int) h1
    have hRcast : (((256 * den ^ 8 * phaseGraphEnergyF5 n H ξ) * 5 ^ (9 * n) : Nat) : Int) =
        16 * (den : Int) ^ 8 * (16 * ((5 ^ (9 * n) : Nat) : Int) * (phaseGraphEnergyF5 n H ξ : Int)) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      exact gt_alg_u3_r12 (den : Int) (phaseGraphEnergyF5 n H ξ : Int) ((5 ^ (9 * n) : Nat) : Int)
    rw [← hLcast, ← hRcast] at hint
    exact Nat.le_of_mul_le_mul_right (Int.ofNat_le.mp hint) (Nat.pow_pos (by decide))
  -- Step 5: Direct invocation of Pillar 1's sanders_quasipolynomial_bogolyubov_ruzsa_f5 on H!
  have hH_2R : 5 ^ n ≤ 2 ^ R * sumFin N H := by
    have h1 : num * 5 ^ n ≤ num * (2 ^ R * sumFin N H) := by
      calc num * 5 ^ n ≤ 2 * den * sumFin N H := hH_dens
        _ ≤ (2 ^ R * num) * sumFin N H := Nat.mul_le_mul_right _ hScale
        _ = num * (2 ^ R * sumFin N H) := by rw [Nat.mul_comm (2 ^ R) num, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hH_pos : 0 < sumFin N H := by
    by_cases h0 : sumFin N H = 0
    · exfalso; rw [h0, Nat.mul_zero] at hH_2R
      have := Nat.pow_pos (a := 5) (n := n) (by decide); omega
    · omega
  exact ⟨hH_dens, hEnergy, sanders_quasipolynomial_bogolyubov_ruzsa_f5 n H hH01 hH_pos R hR hH_2R⟩

/-! #### Unconditional Quadratic-Phase-to-Factor Density Increment Dichotomy -/

/-- **Theorem 2G — Unconditional Quadratic-Phase Density Increment Dichotomy (`quad_phase_density_increment_f5`)**:
    Given ANY `0/1` subset `A ⊆ 𝔽₅ⁿ` (`|A| > 0`), ANY symmetric matrix `M` over `𝔽₅ⁿ`, ANY linear shift `r`,
    and ANY rank threshold `R`, suppose the balanced function `f_A(x) = 5^n A(x) - |A|` correlates with the
    quadratic phase `ζ₅^{Q_M(x) + r·x}`:
      `den² * normSq2(∑_x f_A(x) ζ₅^{Q_M(x) + r·x}) ≥ 2 * num² * (5^n * |A|)²`.
    Then BOTH of the following hold unconditionally:
    1. **Quadric level-set bias**: there exists `t : Fin 5` such that `S_t = {x : (Q_M(x) + r·x) % 5 = t}` satisfies
         `num * 5^n * |A| ≤ 10 * den * (5^n * |A ∩ S_t| - |A| * |S_t|)`
       (in particular, `|A ∩ S_t| / |S_t| > |A| / 5^n`), AND
    2. **Rank Dichotomy**:
       - EITHER `R ≤ matRank n M` (high-rank quadric level set, equidistributed with
         `5^R * (5 * |S_t| - 5^n)² ≤ 25 * 5^{2n}`),
       - OR `matRank n M < R` and there exist an `𝔽₅`-linearly independent basis `L'` of codimension
         `L'.length ≤ R` (`5^{|L'|} |ker(L')| = 5^n`) and a coset shift `x0 ∈ 𝔽₅ⁿ` realizing a
         **strict linear subspace density increment**:
           `(10 * den + num) * |A| * |ker(L')| ≤ 10 * den * 5^n * |A ∩ (x0 + ker(L'))|`! -/
theorem quad_phase_density_increment_f5 (n R : Nat) (A : Fin (5 ^ n) → Nat)
    (hA01 : ∀ x, A x = 0 ∨ A x = 1) (hApos : 0 < sumFin (5 ^ n) A)
    (M : Fin n → Fin n → Fin 5) (hM : IsSymMatrix n M) (r : Fin (5 ^ n))
    (num den : Nat) (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (hCorr : ZSqrt5.le
      (ZSqrt5.ofInt (2 * (num : Int) ^ 2 * (((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) A : Int)) ^ 2))
      (ZSqrt5.mul (ZSqrt5.ofInt ((den : Int) ^ 2))
        (Z5.normSq2 (Z5.sumList (List.finRange (5 ^ n)) (fun x =>
          Z5.ofInt (((5 ^ n : Nat) : Int) * (A x : Int) - (sumFin (5 ^ n) A : Int)) *
            Z5.zeta (evalQuad n M x + f5Dot n r x)))))) :
    let cardA := sumFin (5 ^ n) A
    let levelInd : Fin 5 → Fin (5 ^ n) → Nat := fun t x =>
      if (evalQuad n M x + f5Dot n r x) % 5 = t.val then 1 else 0
    (∃ t : Fin 5,
      ((num * 5 ^ n * cardA : Nat) : Int) ≤
      10 * (den : Int) * (((5 ^ n : Nat) : Int) * (sumFin (5 ^ n) (fun x => A x * levelInd t x) : Int) -
        (cardA : Int) * (sumFin (5 ^ n) (levelInd t) : Int))) ∧
    (R ≤ matRank n M ∨
      ∃ (L' : List (Fin (5 ^ n))) (x0 : Fin (5 ^ n)),
        f5LinIndep n L' ∧
        L'.length ≤ R ∧
        5 ^ L'.length * sumFin (5 ^ n) (subspaceInd n L') = 5 ^ n ∧
        (10 * den + num) * cardA * sumFin (5 ^ n) (subspaceInd n L') ≤
        10 * den * 5 ^ n * sumFin (5 ^ n) (fun y => A (f5Add n x0 y) * subspaceInd n L' y)) := by
  have _ := hden
  let N := 5 ^ n
  let cardA := sumFin N A
  let fA : Fin N → Int := fun x => (N : Int) * (A x : Int) - (cardA : Int)
  let levelInd : Fin 5 → Fin N → Nat := fun t x =>
    if (evalQuad n M x + f5Dot n r x) % 5 = t.val then 1 else 0
  let cVec : Fin 5 → Int := fun t =>
    sumFinInt N (fun x => if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0)
  -- Helper: cVec t = N * |A ∩ S_t| - |A| * |S_t|
  have hcVec_eq : ∀ t : Fin 5,
      cVec t = (N : Int) * (sumFin N (fun x => A x * levelInd t x) : Int) -
        (cardA : Int) * (sumFin N (levelInd t) : Int) := by
    intro t; dsimp only [cVec, fA, levelInd, sumFinInt, sumFin]
    rw [sumInt_ofNat, sumInt_ofNat, ← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub]
    refine sumInt_congr _ (fun x _ => ?_)
    by_cases h : (evalQuad n M x + f5Dot n r x) % 5 = t.val
    · simp only [h, ↓reduceIte, Nat.mul_one, Int.ofNat_one, Int.mul_one]
    · simp only [h, ↓reduceIte, Nat.mul_zero, Int.ofNat_zero, Int.mul_zero, Int.sub_self]
  -- Helper: ∑_{t<5} cVec t = ∑_x fA x = 0!
  have hcVec_sum0 : sumFinInt 5 cVec = 0 := by
    dsimp only [cVec, sumFinInt]; rw [sumInt_swap]
    have hpt : ∀ x : Fin N,
        sumInt (List.finRange 5) (fun t => if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) = fA x := by
      intro x
      let tx : Fin 5 := ⟨(evalQuad n M x + f5Dot n r x) % 5, Nat.mod_lt _ (by decide)⟩
      have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
          sumInt l (fun t => if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) = fA x := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a tl ih =>
          intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumInt]
          by_cases ha : a = tx
          · subst ha
            have heq : (evalQuad n M x + f5Dot n r x) % 5 = tx.val := rfl
            simp only [heq, ↓reduceIte]
            have h0 : sumInt tl (fun t => if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) = 0 := by
              have h0' : sumInt tl (fun t => if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) =
                  sumInt tl (fun _ => (0 : Int)) :=
                sumInt_congr tl (fun t ht => by
                  have hne : (evalQuad n M x + f5Dot n r x) % 5 ≠ t.val := fun h => hnd.1 (by
                    have : t = tx := Fin.ext h.symm; exact this ▸ ht)
                  simp only [hne, ↓reduceIte])
              rw [h0', sumInt_const, Int.mul_zero]
            rw [h0, Int.add_zero]
          · have hne : (evalQuad n M x + f5Dot n r x) % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
            simp only [hne, ↓reduceIte, Int.zero_add]
            cases hm with
            | head => exact absurd rfl ha
            | tail _ hm' => exact ih hnd.2 hm'
      exact haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)
    rw [sumInt_congr _ (fun x _ => hpt x)]
    dsimp only [fA]; rw [sumInt_sub, sumInt_mul_left, sumInt_const, List.length_finRange]
    have hAcast : sumInt (List.finRange N) (fun x => (A x : Int)) = (cardA : Int) := (sumInt_ofNat _ _).symm
    rw [hAcast, Int.mul_comm]; omega
  -- Group ∑_x fA(x) ζ₅^{Q(x)+r·x} = ∑_{t<5} cVec(t) ζ₅^t = conj(∑_{t<5} cVec(t) conj(ζ₅^t))!
  have hgroupZ5 :
      Z5.sumList (List.finRange N) (fun x => Z5.ofInt (fA x) * Z5.zeta (evalQuad n M x + f5Dot n r x)) =
      Z5.conj (Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cVec t) * Z5.conj (Z5.zeta t.val))) := by
    rw [Z5.sumList_conj]
    have h1 : ∀ t : Fin 5,
        Z5.conj (Z5.ofInt (cVec t) * Z5.conj (Z5.zeta t.val)) =
        Z5.sumList (List.finRange N) (fun x =>
          Z5.ofInt (if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) * Z5.zeta t.val) := by
      intro t; rw [Z5.conj_mul, Z5.conj_ofInt, Z5.conj_conj]
      dsimp only [cVec, sumFinInt]; rw [← Z5.sumList_ofInt, Z5.sumList_mul_right]
    rw [Z5.sumList_congr _ (fun t _ => h1 t), Z5.sumList_swap]
    refine Z5.sumList_congr _ (fun x _ => ?_)
    let tx : Fin 5 := ⟨(evalQuad n M x + f5Dot n r x) % 5, Nat.mod_lt _ (by decide)⟩
    have haux : ∀ l : List (Fin 5), l.Nodup → tx ∈ l →
        Z5.sumList l (fun t => Z5.ofInt (if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) * Z5.zeta t.val) =
        Z5.ofInt (fA x) * Z5.zeta (evalQuad n M x + f5Dot n r x) := by
      intro l; induction l with
      | nil => intro _ hm; cases hm
      | cons a tl ih =>
        intro hnd hm; rw [List.nodup_cons] at hnd
        show Z5.ofInt _ * _ + _ = _
        by_cases ha : a = tx
        · subst ha
          have heq : (evalQuad n M x + f5Dot n r x) % 5 = tx.val := rfl
          simp only [heq, ↓reduceIte]
          have h0 : Z5.sumList tl (fun t => Z5.ofInt (if (evalQuad n M x + f5Dot n r x) % 5 = t.val then fA x else 0) * Z5.zeta t.val) = Z5.zero := by
            rw [Z5.sumList_congr tl (fun t ht => by
              have hne : (evalQuad n M x + f5Dot n r x) % 5 ≠ t.val := fun h => hnd.1 (by
                have : t = tx := Fin.ext h.symm; exact this ▸ ht)
              simp only [hne, ↓reduceIte]; exact Z5.z5zero_mul _), Z5.sumList_zero]
          rw [h0, Z5.add_z5zero, ← Z5.zeta_mod (evalQuad n M x + f5Dot n r x)]
        · have hne : (evalQuad n M x + f5Dot n r x) % 5 ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp only [hne, ↓reduceIte]
          have h0z : Z5.ofInt 0 = Z5.zero := rfl
          rw [h0z, Z5.z5zero_mul, Z5.z5zero_add]
          cases hm with | head => exact absurd rfl ha | tail _ hm' => exact ih hnd.2 hm'
    exact (haux (List.finRange 5) (List.nodup_finRange 5) (List.mem_finRange tx)).symm
  -- Apply Z5.normSq2_five_sum_le to get ∑_{t<5} |cVec t| ≥ (num / den) * N * |A|!
  have hL1 : (num : Int) * (N : Int) * (cardA : Int) ≤
      (den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int)) := by
    have htri := Z5.normSq2_five_sum_le cVec
    have hconj_ns : Z5.normSq2 (Z5.conj (Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cVec t) * Z5.conj (Z5.zeta t.val)))) =
        Z5.normSq2 (Z5.sumList (List.finRange 5) (fun t => Z5.ofInt (cVec t) * Z5.conj (Z5.zeta t.val))) :=
      Z5.normSq2_conj _
    rw [hgroupZ5, hconj_ns] at hCorr
    have hmul := ZSqrt5.mul_le_mul_of_nonneg_left (ZSqrt5.nonneg_ofInt (int_sq_nonneg (den : Int))) htri
    rw [ZSqrt5.mul_ofInt_ofInt] at hmul
    have hboth := ZSqrt5.ofInt_le_ofInt_iff.mp (ZSqrt5.le_trans hCorr hmul)
    have hsq_le : ((num : Int) * (N : Int) * (cardA : Int)) ^ 2 ≤
        ((den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int))) ^ 2 := by
      have eL : 2 * (num : Int) ^ 2 * ((N : Int) * (cardA : Int)) ^ 2 =
          2 * ((num : Int) * (N : Int) * (cardA : Int)) ^ 2 := by grind
      have eR : (den : Int) ^ 2 * (2 * sumFinInt 5 (fun t => ((cVec t).natAbs : Int)) ^ 2) =
          2 * ((den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int))) ^ 2 := by grind
      rw [eL, eR] at hboth; omega
    have hnnL : 0 ≤ (num : Int) * (N : Int) * (cardA : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    have hnnR : 0 ≤ (den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int)) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (sumInt_nonneg _ (fun _ _ => Int.natCast_nonneg _))
    by_cases hle : (num : Int) * (N : Int) * (cardA : Int) ≤
        (den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int))
    · exact hle
    · exfalso
      have hdiff : ∀ a b : Int, a ^ 2 - b ^ 2 = (a - b) * (a + b) := fun a b => by grind
      have hpos : 0 < ((num : Int) * (N : Int) * (cardA : Int)) ^ 2 -
          ((den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int))) ^ 2 := by
        rw [hdiff]; exact Int.mul_pos (by omega) (by omega)
      omega
  -- Since ∑_{t<5} cVec t = 0, ∑_{t<5} (|cVec t| + cVec t) = ∑_{t<5} |cVec t| ≥ (num/den) N |A|,
  -- so some t : Fin 5 has 5 * (|cVec t| + cVec t) ≥ (num/den) N |A| ⇒ 10 * den * cVec t ≥ num * N * |A|!
  have hex_t : ∃ t : Fin 5, ((num * N * cardA : Nat) : Int) ≤ 10 * (den : Int) * cVec t := by
    have hsum_pos : (num : Int) * (N : Int) * (cardA : Int) ≤
        (den : Int) * sumFinInt 5 (fun t => ((cVec t).natAbs : Int) + cVec t) := by
      unfold sumFinInt; rw [sumInt_add]
      have hz := hcVec_sum0; unfold sumFinInt at hz; rw [hz, Int.add_zero]; exact hL1
    -- Pigeonhole over 5 elements of Fin 5!
    have hpig : ∃ t ∈ List.finRange 5,
        sumFinInt 5 (fun u => ((cVec u).natAbs : Int) + cVec u) ≤ 5 * (((cVec t).natAbs : Int) + cVec t) := by
      have haux : ∀ (l : List (Fin 5)) (g : Fin 5 → Int), l ≠ [] →
          ∃ t ∈ l, sumInt l g ≤ (l.length : Int) * g t := by
        intro l g; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a tl ih =>
          intro _
          cases tl with
          | nil => exact ⟨a, List.mem_cons_self .., by simp [sumInt]⟩
          | cons b tl' =>
            obtain ⟨t, ht, hgt⟩ := ih (by simp)
            by_cases hcmp : g t ≤ g a
            · refine ⟨a, List.mem_cons_self .., ?_⟩
              have hlen : ((a :: b :: tl').length : Int) = ((b :: tl').length : Int) + 1 := by
                show (((b :: tl').length + 1 : Nat) : Int) = _; rw [Int.natCast_add]; rfl
              show g a + sumInt (b :: tl') g ≤ ((a :: b :: tl').length : Int) * g a
              rw [hlen, gt_alg_pig_step]
              have hm := Int.mul_le_mul_of_nonneg_left hcmp (Int.natCast_nonneg (b :: tl').length)
              omega
            · refine ⟨t, List.mem_cons_of_mem a ht, ?_⟩
              have hlen : ((a :: b :: tl').length : Int) = ((b :: tl').length : Int) + 1 := by
                show (((b :: tl').length + 1 : Nat) : Int) = _; rw [Int.natCast_add]; rfl
              show g a + sumInt (b :: tl') g ≤ ((a :: b :: tl').length : Int) * g t
              rw [hlen, gt_alg_pig_step]; omega
      exact haux (List.finRange 5) _ (by decide)
    obtain ⟨t, _, ht⟩ := hpig
    have h1 : (num : Int) * (N : Int) * (cardA : Int) ≤
        5 * (den : Int) * (((cVec t).natAbs : Int) + cVec t) := by
      have hm := Int.mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg den)
      have e : (den : Int) * (5 * (((cVec t).natAbs : Int) + cVec t)) =
          5 * (den : Int) * (((cVec t).natAbs : Int) + cVec t) := by grind
      rw [e] at hm; exact Int.le_trans hsum_pos hm
    have hpos_L : 0 < (num : Int) * (N : Int) * (cardA : Int) :=
      Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr hnum) (Int.natCast_pos.mpr (Nat.pow_pos (by decide))))
        (Int.natCast_pos.mpr hApos)
    have hc_pos : 0 ≤ cVec t := by
      by_cases hc : 0 ≤ cVec t
      · exact hc
      · exfalso
        have h0 : ((cVec t).natAbs : Int) + cVec t = 0 := by omega
        rw [h0, Int.mul_zero] at h1; omega
    have h2 : ((cVec t).natAbs : Int) + cVec t = 2 * cVec t := by omega
    rw [h2] at h1
    refine ⟨t, ?_⟩
    simp only [Int.natCast_mul]
    have e : 5 * (den : Int) * (2 * cVec t) = 10 * (den : Int) * cVec t := by grind
    rw [e] at h1; exact h1
  obtain ⟨t0, ht0⟩ := hex_t
  refine ⟨⟨t0, by rw [← hcVec_eq t0]; exact ht0⟩, ?_⟩
  -- Part 2: Rank dichotomy!
  by_cases hrk : R ≤ matRank n M
  · exact Or.inl hrk
  · right
    -- Since matRank n M < R, let L' := greedyBasisF5 n (fun _ => true) (r :: rowBasis n M)!
    -- Then L'.length ≤ matRank n M + 1 ≤ R, f5LinIndep n L', and Q_M(x) + r·x is CONSTANT on every coset of ker(L')!
    let L' := greedyBasisF5 n (fun _ => true) (r :: rowBasis n M)
    obtain ⟨hli', _, hspan'⟩ := greedyBasisF5_props n (fun _ => true) (r :: rowBasis n M)
    have hL'_len : L'.length ≤ R := by
      have hle_list : ∀ xs : List (Fin N), (greedyBasisF5 n (fun _ => true) xs).length ≤ xs.length := by
        intro xs; induction xs with
        | nil => exact Nat.le_refl 0
        | cons a t ih =>
          simp only [greedyBasisF5, List.length_cons]
          cases (true && !inSpanF5 n (greedyBasisF5 n (fun _ => true) t) a) <;> simp <;> omega
      have h1 := hle_list (r :: rowBasis n M)
      simp only [List.length_cons] at h1
      dsimp only [L']; have : matRank n M = (rowBasis n M).length := rfl
      omega
    have hVcard : 5 ^ L'.length * sumFin N (subspaceInd n L') = N :=
      subspace_card_eq_of_linIndep n L' hli'
    let cardV := sumFin N (subspaceInd n L')
    -- Every coset x + ker(L') has constant (Q_M(x + y) + r·(x + y)) % 5 = (Q_M(x) + r·x) % 5!
    have hcoset_const : ∀ x y : Fin N, inSubspace n L' y = true →
        (evalQuad n M (f5Add n x y) + f5Dot n r (f5Add n x y)) % 5 =
        (evalQuad n M x + f5Dot n r x) % 5 := by
      intro x y hy
      have hdot_span : ∀ u : Fin N, inSpanF5 n L' u = true → f5Dot n u y % 5 = 0 := by
        intro u hu
        obtain ⟨cs, hcsl, rfl⟩ := (inSpanF5_iff n L' u).mp hu
        have haux : ∀ (B : List (Fin N)) (ds : List (Fin 5)), ds.length = B.length →
            inSubspace n B y = true → f5Dot n (f5LinComb n B ds) y % 5 = 0 := by
          intro B; induction B with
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
        exact haux L' cs hcsl hy
      have hkerM : inSubspace n (rowBasis n M) y = true := by
        unfold inSubspace
        refine List.all_eq_true.mpr (fun u hu => decide_eq_true ?_)
        exact hdot_span u (hspan' u (List.mem_cons_of_mem r hu) rfl)
      have hry : f5Dot n r y % 5 = 0 := hdot_span r (hspan' r (List.mem_cons_self ..) rfl)
      have hqa := evalQuad_add n M hM x y
      have hbm := evalBilin_zero_of_inKer n M x y hkerM
      have hqm := evalQuad_zero_of_inKer n M y hkerM
      have hda := f5Dot_add_right n r x y
      omega
    -- Therefore ∑_{x ∈ S_{t0}} |A ∩ (x + V)| = |V| * |A ∩ S_{t0}|!
    let St0List := (List.finRange N).filter (fun x => decide (levelInd t0 x = 1))
    have hSt0_len : St0List.length = sumFin N (levelInd t0) := by
      have haux : ∀ l : List (Fin N), (l.filter (fun x => decide (levelInd t0 x = 1))).length = sumNat l (levelInd t0) := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.filter_cons, sumNat]
          by_cases h : (evalQuad n M a + f5Dot n r a) % 5 = t0.val
          · have h1 : levelInd t0 a = 1 := by dsimp only [levelInd]; simp [h]
            rw [h1]; simp only [decide_true, ↓reduceIte, List.length_cons, ih]; omega
          · have h0 : levelInd t0 a = 0 := by dsimp only [levelInd]; simp [h]
            rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      exact haux (List.finRange N)
    have hSt0_ne : St0List ≠ [] := by
      intro hnil
      have hlen0 : sumFin N (levelInd t0) = 0 := by rw [← hSt0_len, hnil]; rfl
      have hA_inter0 : sumFin N (fun x => A x * levelInd t0 x) = 0 := by
        have hle : sumFin N (fun x => A x * levelInd t0 x) ≤ sumFin N (levelInd t0) := by
          refine sumNat_le _ (fun x _ => ?_)
          rcases hA01 x with h0 | h1
          · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
          · rw [h1, Nat.one_mul]; exact Nat.le_refl _
        omega
      rw [hcVec_eq t0, hlen0, hA_inter0] at ht0
      simp only [Int.ofNat_zero, Int.mul_zero, Int.sub_zero] at ht0
      have hpos : 0 < num * N * cardA := Nat.mul_pos (Nat.mul_pos hnum (Nat.pow_pos (by decide))) hApos
      have hpos_int : (0 : Int) < ((num * N * cardA : Nat) : Int) := Int.natCast_pos.mpr hpos
      omega
    have hsum_cosets :
        sumNat St0List (fun x => sumFin N (fun y => A (f5Add n x y) * subspaceInd n L' y)) =
        cardV * sumFin N (fun x => A x * levelInd t0 x) := by
      -- First rewrite sumNat St0List f = sumFin N (fun x => levelInd t0 x * f x)
      have hfil_sum : ∀ g : Fin N → Nat, sumNat St0List g = sumFin N (fun x => levelInd t0 x * g x) := by
        intro g
        have haux : ∀ l : List (Fin N), sumNat (l.filter (fun x => decide (levelInd t0 x = 1))) g =
            sumNat l (fun x => levelInd t0 x * g x) := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            simp only [List.filter_cons, sumNat]
            by_cases h : (evalQuad n M a + f5Dot n r a) % 5 = t0.val
            · have h1 : levelInd t0 a = 1 := by dsimp only [levelInd]; simp [h]
              rw [h1]; simp only [decide_true, ↓reduceIte, sumNat, Nat.one_mul, ih]
            · have h0 : levelInd t0 a = 0 := by dsimp only [levelInd]; simp [h]
              rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, ih]
        exact haux (List.finRange N)
      rw [hfil_sum]
      unfold sumFin; rw [sumNat_congr _ (fun x _ => (sumNat_mul_left _ _ _).symm), sumNat_swap]
      have hper_y : ∀ y : Fin N,
          sumNat (List.finRange N) (fun x => levelInd t0 x * (A (f5Add n x y) * subspaceInd n L' y)) =
          subspaceInd n L' y * sumFin N (fun x => A x * levelInd t0 x) := by
        intro y
        cases hy : inSubspace n L' y with
        | false =>
          have h0 : subspaceInd n L' y = 0 := by unfold subspaceInd; rw [hy]; rfl
          rw [h0, Nat.zero_mul]
          have hz : sumNat (List.finRange N) (fun x => levelInd t0 x * (A (f5Add n x y) * 0)) =
              sumNat (List.finRange N) (fun _ => 0) :=
            sumNat_congr _ (fun x _ => by simp)
          rw [hz, sumNat_const, Nat.mul_zero]
        | true =>
          have h1 : subspaceInd n L' y = 1 := by unfold subspaceInd; rw [hy]; rfl
          rw [h1, Nat.one_mul]
          have hrew : ∀ x : Fin N, levelInd t0 x * (A (f5Add n x y) * 1) =
              A (f5Add n x y) * levelInd t0 (f5Add n x y) := by
            intro x; rw [Nat.mul_one, Nat.mul_comm]
            congr 1; dsimp only [levelInd]; rw [hcoset_const x y hy]
          rw [sumNat_congr _ (fun x _ => hrew x)]
          exact sumFin_eq_of_bijection (fun x => f5Add n x y) (fun z => (f5Group n).sub z y)
            (fun x => (f5Group n).add_neg_cancel_right x y) (fun z => (f5Group n).neg_add_cancel_right z y)
            (fun z => A z * levelInd t0 z)
      rw [sumNat_congr _ (fun y _ => hper_y y)]
      rw [sumNat_congr _ (fun y _ => Nat.mul_comm (subspaceInd n L' y) _), sumNat_mul_left, Nat.mul_comm]; rfl
    -- Apply pigeonhole over x0 ∈ St0List!
    obtain ⟨x0, _, hx0⟩ := exists_ge_avg_nat St0List hSt0_ne
      (fun x => 10 * den * N * sumFin N (fun y => A (f5Add n x y) * subspaceInd n L' y))
    rw [sumNat_mul_left, hsum_cosets, hSt0_len] at hx0
    -- From ht0: num * N * cardA + 10 * den * cardA * |S_{t0}| ≤ 10 * den * N * |A ∩ S_{t0}|!
    have hnat_t0 : num * N * cardA + 10 * den * cardA * sumFin N (levelInd t0) ≤
        10 * den * N * sumFin N (fun x => A x * levelInd t0 x) := by
      rw [hcVec_eq t0] at ht0
      have e10 : ((10 : Nat) : Int) = 10 := rfl
      simp only [Int.natCast_mul] at ht0
      have hL : ((num * N * cardA + 10 * den * cardA * sumFin N (levelInd t0) : Nat) : Int) ≤
          ((10 * den * N * sumFin N (fun x => A x * levelInd t0 x) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, e10]
        have e : 10 * (den : Int) * ((N : Int) * (sumFin N (fun x => A x * levelInd t0 x) : Int) -
            (cardA : Int) * (sumFin N (levelInd t0) : Int)) =
            10 * (den : Int) * (N : Int) * (sumFin N (fun x => A x * levelInd t0 x) : Int) -
            10 * (den : Int) * (cardA : Int) * (sumFin N (levelInd t0) : Int) := by grind
        rw [e] at ht0; omega
      exact Int.ofNat_le.mp hL
    have hSt0_le_N : sumFin N (levelInd t0) ≤ N := by
      calc sumFin N (levelInd t0) ≤ sumNat (List.finRange N) (fun _ => 1) := by
            refine sumNat_le _ (fun x _ => ?_); dsimp only [levelInd]; split <;> omega
        _ = N := by rw [sumNat_const, Nat.mul_one, List.length_finRange]
    have hSt0_pos : 0 < sumFin N (levelInd t0) := by
      rw [← hSt0_len]
      cases h : St0List with
      | nil => exact absurd h hSt0_ne
      | cons _ _ => simp
    -- Since |S_{t0}| ≤ N: (10 * den + num) * cardA * |S_{t0}| ≤ 10 * den * N * |A ∩ S_{t0}|!
    have hstep1 : (10 * den + num) * cardA * sumFin N (levelInd t0) ≤
        10 * den * N * sumFin N (fun x => A x * levelInd t0 x) := by
      have h1 : num * cardA * sumFin N (levelInd t0) ≤ num * N * cardA := by
        calc num * cardA * sumFin N (levelInd t0)
            ≤ num * cardA * N := Nat.mul_le_mul_left _ hSt0_le_N
          _ = num * N * cardA := by rw [Nat.mul_assoc, Nat.mul_comm cardA N, ← Nat.mul_assoc]
      have h2 : (10 * den + num) * cardA * sumFin N (levelInd t0) =
          num * cardA * sumFin N (levelInd t0) + 10 * den * cardA * sumFin N (levelInd t0) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_comm]
      omega
    -- Multiply by cardV and chain with hx0, then cancel |S_{t0}| > 0!
    have hstep2 : sumFin N (levelInd t0) * ((10 * den + num) * cardA * cardV) ≤
        sumFin N (levelInd t0) * (10 * den * N * sumFin N (fun y => A (f5Add n x0 y) * subspaceInd n L' y)) := by
      have hL : sumFin N (levelInd t0) * ((10 * den + num) * cardA * cardV) =
          cardV * ((10 * den + num) * cardA * sumFin N (levelInd t0)) := by
        have halg : ∀ a b c : Nat, a * (b * c) = c * (b * a) := fun a b c => by grind
        exact halg _ _ _
      have hR : cardV * (10 * den * N * sumFin N (fun x => A x * levelInd t0 x)) =
          10 * den * N * (cardV * sumFin N (fun x => A x * levelInd t0 x)) := by
        have halg : ∀ a b c : Nat, a * (b * c) = b * (a * c) := fun a b c => by grind
        exact halg _ _ _
      rw [hL]
      calc cardV * ((10 * den + num) * cardA * sumFin N (levelInd t0))
          ≤ cardV * (10 * den * N * sumFin N (fun x => A x * levelInd t0 x)) :=
            Nat.mul_le_mul_left _ hstep1
        _ = 10 * den * N * (cardV * sumFin N (fun x => A x * levelInd t0 x)) := hR
        _ ≤ sumFin N (levelInd t0) * (10 * den * N * sumFin N (fun y => A (f5Add n x0 y) * subspaceInd n L' y)) := hx0
    exact ⟨L', x0, hli', hL'_len, hVcard, Nat.le_of_mul_le_mul_left hstep2 hSt0_pos⟩

end Wave8Apex
