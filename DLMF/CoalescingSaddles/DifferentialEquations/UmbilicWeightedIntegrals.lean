/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.CoalescingSaddles.DifferentialEquations.HyperbolicUmbilic
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Polynomially weighted elliptic umbilic integrals

The elliptic umbilic integral with polynomial weights and its differentiation.

## Main definitions

* `HasPolynomialGrowth`: jointly continuous, polynomially bounded weights `W(a, b)`.
* `ellipticUmbilicWeightedIntegral`: the moment `(i/2) ∑ ε_{jk} ∫_{ρ_j × ρ_k} W exp(iΦ^{(E)}) da db`
  of `Ψ^{(E)}` with a polynomially bounded weight `W(a, b)` (`HasPolynomialGrowth`).

## Main results

* `ellipticUmbilicWeightedIntegral_one`: with weight `1` the moment is `Ψ^{(E)}`.
* `integrableOn_ellipticUmbilicWeightedIntegrand`: integrability of the weighted integrand.
* `ellipticUmbilicWeightedIntegral_add`, `ellipticUmbilicWeightedIntegral_const_mul`:
  linearity in the weight.

-/

public noncomputable section

open Complex MeasureTheory Set Filter Function

open scoped Real Topology

namespace DLMF.CoalescingSaddles

/-! ### Helpers: the elliptic umbilic integral with polynomial weights

The elliptic umbilic integral is an integral over the 2-cycle `∑ ε_{jk} ρ_j × ρ_k` in the
coordinates `a = s + it`, `b = s - it` (`ellipticUmbilicIntegral`). For a continuous,
polynomially bounded weight `W(a, b)`, `ellipticUmbilicWeightedIntegral W` is the corresponding
moment. On `ρ_j × ρ_k` the integrand is bounded by `A e^{-r} e^{-q}` uniformly for bounded
parameters, so the moments may be differentiated under the integral sign
(`hasDerivAt_ellipticUmbilicWeightedIntegral_line`), and integration by parts along a ray in `a` (or
`b`) leaves a boundary term at `a = 0` (or `b = 0`) independent of `j` (or `k`); these cancel
because the columns (rows) of `ε` sum to zero (`ellipticUmbilicWeightedIntegral_derivA`,
`ellipticUmbilicWeightedIntegral_derivB`). -/

/-- A weight `W(a, b)` on `ℂ²` that is jointly continuous and polynomially bounded:
`‖W(a, b)‖ ≤ C (1 + ‖a‖ + ‖b‖)^N` for some `C ≥ 0` and `N : ℕ`. -/
@[expose]
def HasPolynomialGrowth (W : ℂ → ℂ → ℂ) : Prop :=
  Continuous (fun p : ℂ × ℂ => W p.1 p.2) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a b, ‖W a b‖ ≤ C * (1 + ‖a‖ + ‖b‖) ^ N

/-- Defining property of `HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_iff {W : ℂ → ℂ → ℂ} :
    HasPolynomialGrowth W ↔ Continuous (fun p : ℂ × ℂ => W p.1 p.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a b, ‖W a b‖ ≤ C * (1 + ‖a‖ + ‖b‖) ^ N :=
  Iff.rfl

/-- Constant weights are polynomially bounded. -/
lemma hasPolynomialGrowth_const (c : ℂ) : HasPolynomialGrowth fun _ _ => c :=
  ⟨continuous_const, ‖c‖, norm_nonneg _, 0, fun a b => by simp⟩

/-- The weight `(a, b) ↦ a` is polynomially bounded. -/
lemma hasPolynomialGrowth_fst : HasPolynomialGrowth fun a _ => a :=
  ⟨continuous_fst, 1, zero_le_one, 1, fun a b => by
    simp only [pow_one, one_mul]; linarith [norm_nonneg b]⟩

/-- The weight `(a, b) ↦ b` is polynomially bounded. -/
lemma hasPolynomialGrowth_snd : HasPolynomialGrowth fun _ b => b :=
  ⟨continuous_snd, 1, zero_le_one, 1, fun a b => by
    simp only [pow_one, one_mul]; linarith [norm_nonneg a]⟩

/-- `1 ≤ 1 + ‖a‖ + ‖b‖`. -/
private lemma one_le_one_add_norm_add_norm (a b : ℂ) : 1 ≤ 1 + ‖a‖ + ‖b‖ := by
  linarith [norm_nonneg a, norm_nonneg b]

/-- Sums of polynomially bounded weights are polynomially bounded. -/
lemma hasPolynomialGrowth_add {W₁ W₂ : ℂ → ℂ → ℂ} (h₁ : HasPolynomialGrowth W₁)
    (h₂ : HasPolynomialGrowth W₂) :
    HasPolynomialGrowth fun a b => W₁ a b + W₂ a b := by
  obtain ⟨c₁, C₁, hC₁, N₁, hb₁⟩ := h₁
  obtain ⟨c₂, C₂, hC₂, N₂, hb₂⟩ := h₂
  refine ⟨c₁.add c₂, C₁ + C₂, by positivity, N₁ + N₂, fun a b => ?_⟩
  have h1 := one_le_one_add_norm_add_norm a b
  have e1 : (1 + ‖a‖ + ‖b‖) ^ N₁ ≤ (1 + ‖a‖ + ‖b‖) ^ (N₁ + N₂) :=
    pow_le_pow_right₀ h1 (by omega)
  have e2 : (1 + ‖a‖ + ‖b‖) ^ N₂ ≤ (1 + ‖a‖ + ‖b‖) ^ (N₁ + N₂) :=
    pow_le_pow_right₀ h1 (by omega)
  calc ‖W₁ a b + W₂ a b‖ ≤ ‖W₁ a b‖ + ‖W₂ a b‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖a‖ + ‖b‖) ^ N₁ + C₂ * (1 + ‖a‖ + ‖b‖) ^ N₂ := add_le_add (hb₁ a b) (hb₂ a b)
    _ ≤ C₁ * (1 + ‖a‖ + ‖b‖) ^ (N₁ + N₂) + C₂ * (1 + ‖a‖ + ‖b‖) ^ (N₁ + N₂) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hC₁) (mul_le_mul_of_nonneg_left e2 hC₂)
    _ = (C₁ + C₂) * (1 + ‖a‖ + ‖b‖) ^ (N₁ + N₂) := by ring

/-- Products of polynomially bounded weights are polynomially bounded. -/
lemma hasPolynomialGrowth_mul {W₁ W₂ : ℂ → ℂ → ℂ} (h₁ : HasPolynomialGrowth W₁)
    (h₂ : HasPolynomialGrowth W₂) :
    HasPolynomialGrowth fun a b => W₁ a b * W₂ a b := by
  obtain ⟨c₁, C₁, hC₁, N₁, hb₁⟩ := h₁
  obtain ⟨c₂, C₂, hC₂, N₂, hb₂⟩ := h₂
  refine ⟨c₁.mul c₂, C₁ * C₂, by positivity, N₁ + N₂, fun a b => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖W₁ a b‖ * ‖W₂ a b‖ ≤ (C₁ * (1 + ‖a‖ + ‖b‖) ^ N₁) * (C₂ * (1 + ‖a‖ + ‖b‖) ^ N₂) :=
        mul_le_mul (hb₁ a b) (hb₂ a b) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The elliptic umbilic ray directions have modulus `1`. -/
lemma norm_ellipticUmbilicRayDir (j : Fin 3) : ‖ellipticUmbilicRayDir j‖ = 1 := by
  rw [ellipticUmbilicRayDir]; exact norm_exp_ofReal_mul_I _

/-- The elliptic umbilic ray directions are nonzero. -/
lemma ellipticUmbilicRayDir_ne_zero (j : Fin 3) : ellipticUmbilicRayDir j ≠ 0 := by
  intro h; have := norm_ellipticUmbilicRayDir j; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The phase of the elliptic umbilic integrand on a product of rays. -/
private lemma re_I_mul_ellipticUmbilicPotentialAB_rays_le (x y z : ℝ) {C : ℝ}
    (hC : |x| + |y| + |z| ≤ C) (j k : Fin 3)
    {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (I * ellipticUmbilicPotentialAB ((r : ℂ) * ellipticUmbilicRayDir j)
      ((q : ℂ) * ellipticUmbilicRayDir k) x y z).re ≤
      -(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q) := by
  set ej := ellipticUmbilicRayDir j
  set ek := ellipticUmbilicRayDir k
  have hej : ‖ej‖ = 1 := norm_ellipticUmbilicRayDir j
  have hek : ‖ek‖ = 1 := norm_ellipticUmbilicRayDir k
  rw [ellipticUmbilicPotentialAB_eq]
  have hc : ((r : ℂ) * ej) ^ 3 = (r : ℂ) ^ 3 * I := by rw [mul_pow, ellipticUmbilicRayDir_pow_three]
  have hd : ((q : ℂ) * ek) ^ 3 = (q : ℂ) ^ 3 * I := by rw [mul_pow, ellipticUmbilicRayDir_pow_three]
  set R := (z : ℂ) * ((r : ℂ) * ej) * ((q : ℂ) * ek) + (x - I * y) / 2 * ((r : ℂ) * ej) +
    (x + I * y) / 2 * ((q : ℂ) * ek) with hR
  have hsplit : I * ((((r : ℂ) * ej) ^ 3 + ((q : ℂ) * ek) ^ 3) / 2 + (z : ℂ) * ((r : ℂ) * ej) *
      ((q : ℂ) * ek) + (x - I * y) / 2 * ((r : ℂ) * ej) + (x + I * y) / 2 * ((q : ℂ) * ek)) =
      (((-(r ^ 3 + q ^ 3) / 2 : ℝ)) : ℂ) + I * R := by
    rw [hc, hd, hR]; push_cast; linear_combination (((r : ℂ) ^ 3 + (q : ℂ) ^ 3) / 2) * I_sq
  rw [hsplit, add_re, ofReal_re]
  have hxy1 : ‖((x : ℂ) - I * y) / 2‖ ≤ (|x| + |y|) / 2 := by
    rw [norm_div, Complex.norm_two]
    have := norm_sub_le (x : ℂ) (I * y)
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hxy2 : ‖((x : ℂ) + I * y) / 2‖ ≤ (|x| + |y|) / 2 := by
    rw [norm_div, Complex.norm_two]
    have := norm_add_le (x : ℂ) (I * y)
    simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hRn : ‖R‖ ≤ |z| * (r * q) + (|x| + |y|) / 2 * r + (|x| + |y|) / 2 * q := by
    rw [hR]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hej, hek, abs_of_nonneg hr,
        abs_of_nonneg hq]; nlinarith
    · rw [norm_mul]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hej,
        abs_of_nonneg hr]
      nlinarith
    · rw [norm_mul]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hek,
        abs_of_nonneg hq]
      nlinarith
  have hIR : (I * R).re ≤ ‖R‖ := by
    calc (I * R).re ≤ ‖I * R‖ := re_le_norm _
      _ = ‖R‖ := by rw [norm_mul, norm_I, one_mul]
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg z
  have hrq := mul_nonneg hr hq
  nlinarith

/-- The cubic decay of the integrand beats any polynomial and the quadratic phase terms. -/
private lemma cubic_decay_add_linear_le {C : ℝ} (hC : 0 ≤ C) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    -(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q) + 2 * (r + q) + 1 ≤
      256 * (C + 2) ^ 3 + 16 * (C + 2) ^ 2 + 1 := by
  set u := r + q with hu
  set D := C + 2 with hD
  have hu0 : 0 ≤ u := by positivity
  have hD2 : 2 ≤ D := by linarith
  have h3 : u ^ 3 / 4 ≤ r ^ 3 + q ^ 3 := by
    have : r ^ 3 + q ^ 3 - u ^ 3 / 4 = 3 / 4 * u * (r - q) ^ 2 := by rw [hu]; ring
    nlinarith [mul_nonneg hu0 (sq_nonneg (r - q))]
  have h2 : r * q ≤ u ^ 2 / 4 := by rw [hu]; nlinarith [sq_nonneg (r - q)]
  have hle : -(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q) + 2 * (r + q) + 1 ≤
      -u ^ 3 / 8 + D * u ^ 2 + D * u + 1 := by
    have : C * (r * q) ≤ D * u ^ 2 := by
      calc C * (r * q) ≤ C * (u ^ 2 / 4) := mul_le_mul_of_nonneg_left h2 hC
        _ ≤ D * u ^ 2 := by nlinarith [sq_nonneg u]
    have e : C * (r * q + r + q) + 2 * (r + q) = C * (r * q) + D * u := by rw [hu, hD]; ring
    nlinarith
  refine hle.trans ?_
  rcases le_or_gt u (16 * D) with h | h
  · have hu2 : D * u ^ 2 ≤ 256 * D ^ 3 := by
      have : u ^ 2 ≤ (16 * D) ^ 2 := pow_le_pow_left₀ hu0 h 2
      nlinarith
    have hu1 : D * u ≤ 16 * D ^ 2 := by nlinarith
    nlinarith [pow_nonneg hu0 3]
  · have hu1 : 1 ≤ u := by linarith
    have e1 : D * u ^ 2 ≤ u ^ 3 / 16 := by nlinarith [sq_nonneg u]
    have e2 : D * u ≤ u ^ 3 / 16 := by nlinarith [sq_nonneg u]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < D) 3, sq_nonneg D]

/-- Polynomial weights times the elliptic umbilic decay are bounded by `A e^{-r} e^{-q}`. -/
private lemma pow_mul_exp_ellipticUmbilic_decay_le {C : ℝ} (hC : 0 ≤ C) (N : ℕ) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (1 + r + q) ^ N * Real.exp (-(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q)) ≤
      (N.factorial * Real.exp (256 * (C + 2) ^ 3 + 16 * (C + 2) ^ 2 + 1)) *
        Real.exp (-r) * Real.exp (-q) := by
  have h1 : (1 + r + q) ^ N ≤ N.factorial * Real.exp (1 + r + q) := by
    have := Real.pow_div_factorial_le_exp (1 + r + q) (by positivity) N
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hpoly := cubic_decay_add_linear_le hC hr hq
  calc (1 + r + q) ^ N * Real.exp (-(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q))
      ≤ (N.factorial * Real.exp (1 + r + q)) *
          Real.exp (-(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = N.factorial * Real.exp ((-(r ^ 3 + q ^ 3) / 2 + C * (r * q + r + q) + 2 * (r + q) + 1)
          + (-r) + (-q)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ N.factorial * Real.exp ((256 * (C + 2) ^ 3 + 16 * (C + 2) ^ 2 + 1) + (-r) + (-q)) := by
        gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- The weighted integrand `e_j e_k W(a, b) exp(iΦ^{(E)})` on the product of rays `ρ_j × ρ_k`,
`a = r e_j`, `b = q e_k`. -/
@[expose]
def ellipticUmbilicWeightedIntegrand (W : ℂ → ℂ → ℂ) (x y z : ℝ) (j k : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ellipticUmbilicRayDir j * ellipticUmbilicRayDir k *
    W ((p.1 : ℂ) * ellipticUmbilicRayDir j) ((p.2 : ℂ) * ellipticUmbilicRayDir k) *
    exp (I * ellipticUmbilicPotentialAB ((p.1 : ℂ) * ellipticUmbilicRayDir j)
      ((p.2 : ℂ) * ellipticUmbilicRayDir k) x y z)

/-- Defining equation of `ellipticUmbilicWeightedIntegrand`. -/
theorem ellipticUmbilicWeightedIntegrand_def (W : ℂ → ℂ → ℂ) (x y z : ℝ) (j k : Fin 3) (p : ℝ × ℝ) :
    ellipticUmbilicWeightedIntegrand W x y z j k p =
      ellipticUmbilicRayDir j * ellipticUmbilicRayDir k *
        W ((p.1 : ℂ) * ellipticUmbilicRayDir j) ((p.2 : ℂ) * ellipticUmbilicRayDir k) *
        exp (I * ellipticUmbilicPotentialAB ((p.1 : ℂ) * ellipticUmbilicRayDir j)
          ((p.2 : ℂ) * ellipticUmbilicRayDir k) x y z) :=
  rfl

/-- The weighted quadrant integral `∫_{ρ_j × ρ_k} W exp(iΦ^{(E)}) da db`. -/
@[expose]
def ellipticUmbilicWeightedQuadrant (W : ℂ → ℂ → ℂ) (x y z : ℝ) (j k : Fin 3) : ℂ :=
  ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0, ellipticUmbilicWeightedIntegrand W x y z j k p

/-- Defining equation of `ellipticUmbilicWeightedQuadrant`. -/
theorem ellipticUmbilicWeightedQuadrant_def (W : ℂ → ℂ → ℂ) (x y z : ℝ) (j k : Fin 3) :
    ellipticUmbilicWeightedQuadrant W x y z j k =
      ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0, ellipticUmbilicWeightedIntegrand W x y z j k p :=
  rfl

/-- The weighted elliptic umbilic integral `(i/2) ∑ ε_{jk} ∫_{ρ_j × ρ_k} W exp(iΦ^{(E)}) da db`,
the moment of `Ψ^{(E)}` with weight `W(a, b)`. -/
@[expose]
def ellipticUmbilicWeightedIntegral (W : ℂ → ℂ → ℂ) (x y z : ℝ) : ℂ :=
  I / 2 * ∑ j : Fin 3, ∑ k : Fin 3, (ellipticUmbilicCycle j k : ℂ) *
      ellipticUmbilicWeightedQuadrant W x y z j k

/-- Defining equation of `ellipticUmbilicWeightedIntegral`. -/
theorem ellipticUmbilicWeightedIntegral_def (W : ℂ → ℂ → ℂ) (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral W x y z =
      I / 2 * ∑ j : Fin 3, ∑ k : Fin 3, (ellipticUmbilicCycle j k : ℂ) *
          ellipticUmbilicWeightedQuadrant W x y z j k :=
  rfl

/-- With weight `1` the weighted elliptic umbilic integral is `Ψ^{(E)}`. -/
lemma ellipticUmbilicWeightedIntegral_one (x y z : ℝ) : ellipticUmbilicWeightedIntegral
    (fun _ _ => 1) x y z = ellipticUmbilicIntegral x y z := by
  simp [ellipticUmbilicWeightedIntegral, ellipticUmbilicWeightedQuadrant,
      ellipticUmbilicWeightedIntegrand, ellipticUmbilicIntegral, ellipticUmbilicQuadrant]

/-- The elliptic umbilic potential on the product of rays `ρ_j × ρ_k` is continuous. -/
private lemma continuous_ellipticUmbilicPotentialAB_rays (x y z : ℝ) (j k : Fin 3) :
    Continuous fun p : ℝ × ℝ => ellipticUmbilicPotentialAB ((p.1 : ℂ) * ellipticUmbilicRayDir j)
      ((p.2 : ℂ) * ellipticUmbilicRayDir k) x y z := by
  simp only [ellipticUmbilicPotentialAB_eq]; fun_prop

/-- The weighted integrand on `ρ_j × ρ_k` is continuous. -/
lemma continuous_ellipticUmbilicWeightedIntegrand {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) (j k : Fin 3) :
    Continuous (ellipticUmbilicWeightedIntegrand W x y z j k) := by
  have h1 : Continuous fun p : ℝ × ℝ =>
      W ((p.1 : ℂ) * ellipticUmbilicRayDir j) ((p.2 : ℂ) * ellipticUmbilicRayDir k) :=
    hW.1.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      ((p.1 : ℂ) * ellipticUmbilicRayDir j, (p.2 : ℂ) * ellipticUmbilicRayDir k))
  have h2 := continuous_ellipticUmbilicPotentialAB_rays x y z j k
  unfold ellipticUmbilicWeightedIntegrand
  exact (continuous_const.mul h1).mul (continuous_exp.comp (continuous_const.mul h2))

/-- Uniform bound `A e^{-r} e^{-q}` for the weighted integrand, for `|x| + |y| + |z| ≤ C`. -/
lemma norm_ellipticUmbilicWeightedIntegrand_le {W : ℂ → ℂ → ℂ} (hW : HasPolynomialGrowth W)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, ∀ x y z : ℝ, |x| + |y| + |z| ≤ C → ∀ (j k : Fin 3) (p : ℝ × ℝ), 0 ≤ p.1 → 0 ≤ p.2 →
      ‖ellipticUmbilicWeightedIntegrand W x y z j k p‖ ≤ A * Real.exp (-p.1) * Real.exp (-p.2) := by
  obtain ⟨-, CW, hCW, N, hb⟩ := hW
  refine ⟨CW * (N.factorial * Real.exp (256 * (C + 2) ^ 3 + 16 * (C + 2) ^ 2 + 1)),
    fun x y z hxyz j k p hr hq => ?_⟩
  have hn1 : ‖(p.1 : ℂ) * ellipticUmbilicRayDir j‖ = p.1 := by
    rw [norm_mul, norm_ellipticUmbilicRayDir, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr, mul_one]
  have hn2 : ‖(p.2 : ℂ) * ellipticUmbilicRayDir k‖ = p.2 := by
    rw [norm_mul, norm_ellipticUmbilicRayDir, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hq, mul_one]
  have hWb := hb ((p.1 : ℂ) * ellipticUmbilicRayDir j) ((p.2 : ℂ) * ellipticUmbilicRayDir k)
  rw [hn1, hn2] at hWb
  have hE : ‖exp (I * ellipticUmbilicPotentialAB ((p.1 : ℂ) * ellipticUmbilicRayDir j)
      ((p.2 : ℂ) * ellipticUmbilicRayDir k) x y z)‖ ≤
      Real.exp (-(p.1 ^ 3 + p.2 ^ 3) / 2 + C * (p.1 * p.2 + p.1 + p.2)) := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr
        (re_I_mul_ellipticUmbilicPotentialAB_rays_le x y z hxyz j k hr hq)
  have hP := pow_mul_exp_ellipticUmbilic_decay_le hC N hr hq
  unfold ellipticUmbilicWeightedIntegrand
  rw [norm_mul, norm_mul, norm_mul, norm_ellipticUmbilicRayDir, norm_ellipticUmbilicRayDir,
      one_mul, one_mul]
  calc _ ≤ (CW * (1 + p.1 + p.2) ^ N) *
        Real.exp (-(p.1 ^ 3 + p.2 ^ 3) / 2 + C * (p.1 * p.2 + p.1 + p.2)) :=
        mul_le_mul hWb hE (norm_nonneg _) (by positivity)
    _ = CW * ((1 + p.1 + p.2) ^ N *
        Real.exp (-(p.1 ^ 3 + p.2 ^ 3) / 2 + C * (p.1 * p.2 + p.1 + p.2))) := by ring
    _ ≤ CW * ((N.factorial * Real.exp (256 * (C + 2) ^ 3 + 16 * (C + 2) ^ 2 + 1)) *
        Real.exp (-p.1) * Real.exp (-p.2)) := mul_le_mul_of_nonneg_left hP hCW
    _ = _ := by ring

/-- `A e^{-p₁} e^{-p₂}` is integrable on the open positive quadrant. -/
lemma integrableOn_mul_exp_neg_mul_exp_neg_quadrant (A : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => A * Real.exp (-p.1) * Real.exp (-p.2)) (Ioi 0 ×ˢ Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (h1.const_mul A).mul_prod h1

/-- The weighted integrand is integrable on the positive quadrant. -/
lemma integrableOn_ellipticUmbilicWeightedIntegrand {W : ℂ → ℂ → ℂ}
    (hW : HasPolynomialGrowth W) (x y z : ℝ) (j k : Fin 3) :
    IntegrableOn (ellipticUmbilicWeightedIntegrand W x y z j k) (Ioi 0 ×ˢ Ioi 0) := by
  obtain ⟨A, hA⟩ := norm_ellipticUmbilicWeightedIntegrand_le hW (C := |x| + |y| + |z|)
      (by positivity)
  refine (integrableOn_mul_exp_neg_mul_exp_neg_quadrant A).mono'
    (continuous_ellipticUmbilicWeightedIntegrand hW x y z j k).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_
  exact hA x y z le_rfl j k p (le_of_lt hp.1) (le_of_lt hp.2)

/-- The quadrant integral is additive in the weight. -/
private lemma ellipticUmbilicWeightedQuadrant_add {W₁ W₂ : ℂ → ℂ → ℂ} (h₁ : HasPolynomialGrowth W₁)
    (h₂ : HasPolynomialGrowth W₂)
    (x y z : ℝ) (j k : Fin 3) :
    ellipticUmbilicWeightedQuadrant (fun a b => W₁ a b + W₂ a b) x y z j k =
      ellipticUmbilicWeightedQuadrant W₁ x y z j k +
          ellipticUmbilicWeightedQuadrant W₂ x y z j k := by
  unfold ellipticUmbilicWeightedQuadrant
  rw [← integral_add (integrableOn_ellipticUmbilicWeightedIntegrand h₁ x y z j k)
      (integrableOn_ellipticUmbilicWeightedIntegrand h₂ x y z j k)]
  congr 1; funext p; unfold ellipticUmbilicWeightedIntegrand; ring

/-- The quadrant integral is homogeneous in the weight. -/
private lemma ellipticUmbilicWeightedQuadrant_const_mul (c : ℂ) (W : ℂ → ℂ → ℂ) (x y z : ℝ)
    (j k : Fin 3) :
    ellipticUmbilicWeightedQuadrant (fun a b => c * W a b) x y z j k = c *
        ellipticUmbilicWeightedQuadrant W x y z j k := by
  unfold ellipticUmbilicWeightedQuadrant
  rw [← integral_const_mul]
  congr 1; funext p; unfold ellipticUmbilicWeightedIntegrand; ring

/-- The weighted elliptic umbilic integral is additive in the weight. -/
lemma ellipticUmbilicWeightedIntegral_add {W₁ W₂ : ℂ → ℂ → ℂ} (h₁ : HasPolynomialGrowth W₁)
    (h₂ : HasPolynomialGrowth W₂) (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral (fun a b => W₁ a b + W₂ a b) x y z =
        ellipticUmbilicWeightedIntegral W₁ x y z + ellipticUmbilicWeightedIntegral W₂ x y z := by
  simp only [ellipticUmbilicWeightedIntegral, ellipticUmbilicWeightedQuadrant_add h₁ h₂, mul_add,
      Finset.sum_add_distrib]

/-- The weighted elliptic umbilic integral is homogeneous in the weight. -/
lemma ellipticUmbilicWeightedIntegral_const_mul (c : ℂ) (W : ℂ → ℂ → ℂ) (x y z : ℝ) :
    ellipticUmbilicWeightedIntegral (fun a b => c * W a b) x y z = c *
        ellipticUmbilicWeightedIntegral W x y z := by
  simp only [ellipticUmbilicWeightedIntegral, ellipticUmbilicWeightedQuadrant_const_mul,
      Finset.mul_sum]
  congr 1; ext j; congr 1; ext k; ring

/-- The `w`-derivative of the elliptic umbilic potential along `x = x₀ + w dx`, etc. -/
@[expose]
def ellipticUmbilicPotentialSlope (dx dy dz : ℝ) (a b : ℂ) : ℂ :=
  dz * a * b + (dx - I * dy) / 2 * a + (dx + I * dy) / 2 * b

/-- Defining equation of `ellipticUmbilicPotentialSlope`. -/
theorem ellipticUmbilicPotentialSlope_def (dx dy dz : ℝ) (a b : ℂ) :
    ellipticUmbilicPotentialSlope dx dy dz a b =
      dz * a * b + (dx - I * dy) / 2 * a + (dx + I * dy) / 2 * b :=
  rfl

end DLMF.CoalescingSaddles

end
