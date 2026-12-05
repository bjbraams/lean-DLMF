/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.Airy.Basic.Definitions
import DLMF.CoalescingSaddles.CanonicalIntegrals.CubicAiryRotation
import DLMF.CoalescingSaddles.CanonicalIntegrals.PearceyBessel
import DLMF.CoalescingSaddles.CanonicalIntegrals.HyperbolicUmbilicGaussianReduction
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.Airy.IntegralRepresentations.Oscillatory
import Mathlib.Analysis.Complex.HasPrimitives
import DLMF.CoalescingSaddles.Basic.ContoursAndSymmetries
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Finiteness.Prod
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMF.Bessel.RegularizedSeries
import DLMF.Confluent.Basic.KummerProperties
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Oscillatory representations of canonical saddle integrals

The Pearcey integral as an oscillatory improper integral, and the Bessel- and Airy-function
special cases of the canonical integrals of DLMF §36.2. The contour rotations identifying the
absolutely convergent definitions with the oscillatory integrals, and the one-dimensional umbilic
representations, live in `DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation`.

## Main results

* `hasIntegralWholeLine_pearcey`: the Pearcey integral as an improper integral (DLMF 36.2.14).
* `cuspoidIntegral_two_zero_left`: `Ψ₂(0, y)` in terms of `J_{±1/4}` (DLMF 36.2.19).
* `ellipticUmbilicIntegral_z_zero`: `Ψ^{(E)}(x, y, 0)` in terms of `Ai` and `Bi` (DLMF 36.2.20).
* `ellipticUmbilicIntegral_axis`, `hyperbolicUmbilicIntegral_axis`: the umbilic integrals on
  the `z`-axis (DLMF 36.2.28, 36.2.29).

-/

public noncomputable section

open Complex MeasureTheory Set Filter

open scoped Real Topology ComplexConjugate

open DLMF.Core

namespace DLMF.CoalescingSaddles

/-! ### Agreement with the oscillatory integrals of DLMF (§36.2(i)) -/

/-! ### Further special cases -/

/-- The cusp potential: `Φ₂(t; x₁, x₂) = t⁴ + x₂t² + x₁t`. -/
theorem cuspoidPotential_two (t : ℂ) (x₁ x₂ : ℝ) :
    cuspoidPotential 2 t ![x₁, x₂] = t ^ 4 + x₂ * t ^ 2 + x₁ * t := by
  simp [cuspoidPotential, Fin.sum_univ_two]; ring

/-- The Pearcey integral `P(x₂, x₁) = ∫ exp(i(t⁴ + x₂t² + x₁t)) dt` as an improper integral
(DLMF 36.2.14; from 36.2.4). -/
@[dlmf 36.2.E14]
theorem hasIntegralWholeLine_pearcey (x₂ x₁ : ℝ) :
    HasIntegralWholeLine (fun t : ℝ => exp (I * (t ^ 4 + x₂ * t ^ 2 + x₁ * t)))
      (pearcey x₂ x₁) := by
  have h := hasIntegralWholeLine_cuspoidIntegral 2 ![x₁, x₂]
  simp only [cuspoidPotential_two] at h
  exact h

/-- The moments of `exp(iΦ_K(t; 0)) = exp(i t^{K+2})` over the rotated contour:
`∫ d(r) t(r)^p exp(i t(r)^{K+2}) dr = (e^{iθ(p+1)} + (-1)^p d(-1)^{p+1}) Γ((p+1)/(K+2))/(K+2)`. -/
theorem integral_cuspoidContour_moment_zero (K p : ℕ) :
    ∫ r : ℝ, cuspoidContourDir K r * cuspoidContour K r ^ p *
        exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      (exp ((cuspoidAngle K : ℂ) * I) ^ (p + 1) + (-1) ^ p * cuspoidContourDir K (-1) ^ (p + 1)) *
        ((1 / ((K : ℝ) + 2) * Real.Gamma ((p + 1) / ((K : ℝ) + 2)) : ℝ) : ℂ) := by
  set G : ℂ := ((1 / ((K : ℝ) + 2) * Real.Gamma ((p + 1) / ((K : ℝ) + 2)) : ℝ) : ℂ) with hG
  have hGi : ∫ r in Ioi (0 : ℝ), ((r ^ p * Real.exp (-r ^ (K + 2)) : ℝ) : ℂ) = G := by
    rw [integral_complex_ofReal, hG]
    congr 1
    have h := integral_rpow_mul_exp_neg_rpow (p := ((K + 2 : ℕ) : ℝ)) (q := (p : ℝ))
      (by positivity) (by have := p.cast_nonneg (α := ℝ); linarith)
    push_cast at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (_ : 0 < r) => ?_
    rw [← Real.rpow_natCast r p]
    congr 2
    rw [show ((K : ℝ) + 2) = ((K + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hf : ∀ r, cuspoidContourDir K r * cuspoidContour K r ^ p *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      cuspoidContourDir K r * cuspoidContour K r ^ p * ((Real.exp (-|r| ^ (K + 2)) : ℝ) : ℂ) := by
    intro r; congr 1
    simp only [cuspoidPotential, Pi.zero_apply, ofReal_zero, zero_mul, Finset.sum_const_zero,
      add_zero, cuspoidContour_pow]
    rw [ofReal_exp, ← mul_assoc, I_mul_I]; push_cast; ring_nf
  have hint : Integrable fun r : ℝ => cuspoidContourDir K r * cuspoidContour K r ^ p *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) := by
    have hg : Integrable fun r : ℝ => Real.exp 1 * (|r| ^ p * Real.exp (-1 * r ^ 2)) := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (p : ℝ))
        (by have := p.cast_nonneg (α := ℝ); linarith)
      refine (h.norm.congr (ae_of_all _ fun r => ?_)).const_mul _
      simp only [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow,
        abs_of_pos (Real.exp_pos _)]
    refine hg.mono' ?_ (ae_of_all _ fun r => ?_)
    · simp_rw [hf]
      exact (((measurable_cuspoidContourDir K).mul
        ((measurable_cuspoidContour K).pow_const p)).mul
        (measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
    · rw [hf, norm_mul, norm_mul, norm_pow, norm_cuspoidContourDir, norm_cuspoidContour,
        norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      rw [show Real.exp 1 * (|r| ^ p * Real.exp (-1 * r ^ 2)) =
        |r| ^ p * Real.exp (1 + -1 * r ^ 2) by rw [Real.exp_add]; ring]
      gcongr
      have := sq_sub_one_le_pow_add_two K (abs_nonneg r)
      rw [sq_abs] at this
      linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 0)]
  have hR : ∫ r in Ioi (0 : ℝ), cuspoidContourDir K r * cuspoidContour K r ^ p *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      exp ((cuspoidAngle K : ℂ) * I) ^ (p + 1) * G := by
    rw [← hGi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [hf, cuspoidContour, cuspoidContourDir_of_nonneg K hr.le, abs_of_pos hr]
    push_cast; ring
  have hL : ∫ r in Iic (0 : ℝ), cuspoidContourDir K r * cuspoidContour K r ^ p *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0) =
      (-1) ^ p * cuspoidContourDir K (-1) ^ (p + 1) * G := by
    have := integral_comp_neg_Ioi 0 (fun r => cuspoidContourDir K r * cuspoidContour K r ^ p *
      exp (I * cuspoidPotential K (cuspoidContour K r) 0))
    rw [neg_zero] at this
    rw [← this, ← hGi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [hf, cuspoidContour, cuspoidContourDir_of_neg (neg_neg_of_pos hr), abs_neg, abs_of_pos hr]
    push_cast; ring
  rw [hL, hR]; ring

/-- `I^p` as an exponential. -/
theorem I_pow_eq_exp_mul_pi_div_two (p : ℕ) : I ^ p = exp (((p * (π / 2) : ℝ) : ℂ) * I) := by
  conv_lhs => rw [← exp_pi_div_two_mul_I]
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- `(-I)^p` as an exponential. -/
theorem neg_one_pow_mul_I_pow_eq_exp (p : ℕ) : (-1 : ℂ) ^ p * I ^ p =
    exp (-(((p * (π / 2) : ℝ) : ℂ) * I)) := by
  rw [← mul_pow, show (-1 : ℂ) * I = -I by ring]
  conv_lhs => rw [← exp_neg_pi_div_two_mul_I]
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- `(e^{±iθ})^{p+1}` with `θ = π/(2(K+2))`. -/
theorem exp_mul_cuspoidAngle_pow_succ (K p : ℕ) (σ : ℝ) : exp
    ((σ * cuspoidAngle K : ℝ) * I) ^ (p + 1) =
    exp ((σ * ((p + 1) * (π / (2 * ((K : ℝ) + 2)))) : ℝ) * I) := by
  rw [← exp_nat_mul]; congr 1; unfold cuspoidAngle; push_cast; ring

/-- DLMF 36.2.19: `Ψ₂(0, y) = (π/2)√(|y|/2) exp(-iy²/8) (e^{iπ/8} J_{-1/4}(y²/8)
- sign(y) e^{-iπ/8} J_{1/4}(y²/8))`. At `y = 0` the right side is a `0 · ∞` limit (it equals
`Ψ₂(0)`), so the statement is for `y ≠ 0`, where `sign y = ±1`. -/
@[dlmf 36.2.E19]
theorem cuspoidIntegral_two_zero_left {y : ℝ} (hy : y ≠ 0) :
    cuspoidIntegral 2 ![0, y] = π / 2 * (Real.sqrt (|y| / 2) : ℂ) * exp (-I * (y : ℂ) ^ 2 / 8) *
      (exp (I * π / 8) * Complex.besselJ (-1 / 4) ((y : ℂ) ^ 2 / 8) -
        (if 0 < y then 1 else -1 : ℂ) * exp (-I * π / 8) *
          Complex.besselJ (1 / 4) ((y : ℂ) ^ 2 / 8)) := by
  exact PearceySymmetryLine.value_bessel hy

/-- A ray integral of the elliptic umbilic integrand at `z = 0` as an Airy ray integral:
for `d = i e^{iθ}` and `β³ = 3/2`, `∫₀^∞ d exp(i((rd)³ + c rd)/2) dr = (i/β) P_θ(c/(2β))`. -/
private lemma integral_ellipticUmbilic_ray_eq_rayIntegral (θ : ℝ) {d : ℂ} (hd : d = I * exp (θ * I))
    (c : ℂ) {β : ℝ} (hβ : 0 < β)
    (hβ3 : (β : ℂ) ^ 3 = 3 / 2) :
    ∫ r in Ioi (0 : ℝ), d * exp (I * (((r : ℂ) * d) ^ 3 / 2 + c / 2 * ((r : ℂ) * d))) =
      I * (β⁻¹ : ℝ) * DLMF.Airy.rayIntegral
        (fun t => exp (t ^ 3 / 3 - c / (2 * β) * t)) θ 0 := by
  have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  set g : ℝ → ℂ := fun ρ : ℝ => exp (θ * I) *
    (fun t => exp (t ^ 3 / 3 - c / (2 * β) * t)) ((ρ : ℂ) * exp (θ * I)) with hg
  have h1 : ∀ r ∈ Ioi (0 : ℝ), d * exp (I * (((r : ℂ) * d) ^ 3 / 2 + c / 2 * ((r : ℂ) * d))) =
      I * g (β * r) := by
    intro r _
    simp only [hg, hd]
    push_cast
    set e := exp (θ * I)
    have : I * ((r * (I * e)) ^ 3 / 2 + c / 2 * (r * (I * e))) =
        ((β : ℂ) * r * e) ^ 3 / 3 - c / (2 * β) * ((β : ℂ) * r * e) := by
      have hc : c / (2 * β) * ((β : ℂ) * r * e) = c / 2 * (r * e) := by field_simp
      rw [hc]
      linear_combination ((r : ℂ) ^ 3 * e ^ 3 * (I ^ 2 - 1) / 2 + c * r * e / 2) * I_sq -
        ((r : ℂ) ^ 3 * e ^ 3 / 3) * hβ3
    rw [this]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 hβ, mul_zero, hg, DLMF.Airy.rayIntegral, Complex.real_smul]
  ring

/-- The three Airy ray integrals `P_θ(w) = ∫₀^∞ e^{iθ} exp((te^{iθ})³/3 - w t e^{iθ}) dt` at
`θ = -π/3, π/3, π` give `Ai` and `Bi` (DLMF 9.5.4, 9.5.5). -/
private lemma airyAi_airyBi_eq_rayIntegral (w : ℂ) :
    2 * π * I * DLMF.Airy.airyAi w =
        DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (π / 3) 0 -
          DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (-π / 3) 0 ∧
      2 * π * DLMF.Airy.airyBi w =
        DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (π / 3) 0 +
          DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) (-π / 3) 0 -
          2 * DLMF.Airy.rayIntegral (fun t => exp (t ^ 3 / 3 - w * t)) π 0 := by
  set Kf : ℂ → ℂ := fun t => exp (t ^ 3 / 3 - w * t) with hKf
  obtain ⟨G, hG⟩ := exists_hasDerivAt_primitive (f := Kf) (by rw [hKf]; fun_prop)
  have hKc : Continuous Kf := by rw [hKf]; fun_prop
  have i1 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul (-π / 3) (-1)
    (by push_cast; ring))
  have i2 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul (π / 3) 0
    (by push_cast; ring))
  have i3 := DLMF.Airy.IntegralRepresentation.integrableOn_ray w
      (DLMF.Airy.IntegralRepresentation.exp_three_mul π 1
    (by push_cast; ring))
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rw [DLMF.Airy.airyAi_contour_integral, ← hKf,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i1 i2]
    field_simp; ring
  · rw [DLMF.Airy.airyBi_contour_integral, ← hKf,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i3 i2,
      DLMF.Airy.IntegralRepresentation.contourIntegral_eq_rays hG hKc _ _ i3 i1]
    field_simp; ring

/-- The constant `β = 12^{1/3}/2` of 36.2.20: `β > 0`, `β³ = 3/2`, `12^{1/3} = 2β` and
`(2/3)^{2/3} = β⁻²`. -/
private lemma ellipticUmbilic_beta_props {β : ℝ} (hβdef : β = (12 : ℝ) ^ (1 / 3 : ℝ) / 2) :
    0 < β ∧ (β : ℂ) ^ 3 = 3 / 2 ∧ (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) = 2 * β ∧
      (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) = ((β⁻¹ : ℝ) : ℂ) ^ 2 := by
  have hβ : 0 < β := by rw [hβdef]; positivity
  have h12c : ((12 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hβr : β ^ 3 = 3 / 2 := by rw [hβdef, div_pow, h12c]; norm_num
  refine ⟨hβ, by rw [← ofReal_pow, hβr]; norm_num, by rw [hβdef]; push_cast; ring, ?_⟩
  have : (2 / 3 : ℝ) ^ (2 / 3 : ℝ) = (β⁻¹) ^ 2 := by
    have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hc1 : ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 / 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_two]
    have hc2 : (β⁻¹ ^ 2) ^ 3 = 4 / 9 := by
      rw [inv_pow, inv_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hβr]; norm_num
    exact (pow_left_inj₀ hpos (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp
      (hc1.trans hc2.symm)
  rw [this]; push_cast; ring

/-- The elliptic umbilic ray directions as `ρ_j = i e^{iθ_j}` with `θ = (-π/3, π/3, π)`. -/
private lemma ellipticUmbilicRayDir_eq_I_mul_exp (j : Fin 3) :
    ellipticUmbilicRayDir j = I * exp ((((![-π / 3, π / 3, π] : Fin 3 → ℝ) j : ℝ) : ℂ) * I) := by
  have hs3 : Real.sin (π / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  rw [ellipticUmbilicRayDir_eq, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, neg_div]
    rw [hs3]; push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 2) * I_sq
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_pi_div_three]
    rw [hs3]; push_cast; linear_combination (-(Real.sqrt 3 : ℂ) / 2) * I_sq
  · simp

/-- At `z = 0` each quadrant integral of `Ψ^{(E)}` factorizes into two Airy ray integrals
`P_θ(w) = ∫₀^∞ e^{iθ} exp((te^{iθ})³/3 - w t e^{iθ}) dt` at `w = (x ∓ iy)/(2β)`. -/
private lemma ellipticUmbilicQuadrant_z_zero (x y : ℝ) {β : ℝ} (hβ : 0 < β)
    (hβ3 : (β : ℂ) ^ 3 = 3 / 2)
    (j k : Fin 3) :
    ellipticUmbilicQuadrant 1 x y 0 j k =
      (I * (β⁻¹ : ℝ) * DLMF.Airy.rayIntegral
          (fun s => exp (s ^ 3 / 3 - ((x : ℂ) - I * y) / (2 * β) * s))
          ((![-π / 3, π / 3, π] : Fin 3 → ℝ) j) 0) *
        (I * (β⁻¹ : ℝ) * DLMF.Airy.rayIntegral
          (fun s => exp (s ^ 3 / 3 - ((x : ℂ) + I * y) / (2 * β) * s))
          ((![-π / 3, π / 3, π] : Fin 3 → ℝ) k) 0) := by
  set c : ℂ := (x : ℂ) - I * y with hc
  set c' : ℂ := (x : ℂ) + I * y with hc'
  unfold ellipticUmbilicQuadrant
  set f : ℝ → ℂ := fun r : ℝ => ellipticUmbilicRayDir j *
    exp (I * (((r : ℂ) * ellipticUmbilicRayDir j) ^ 3 / 2 +
      c / 2 * ((r : ℂ) * ellipticUmbilicRayDir j))) with hf
  set g : ℝ → ℂ := fun q : ℝ => ellipticUmbilicRayDir k *
    exp (I * (((q : ℂ) * ellipticUmbilicRayDir k) ^ 3 / 2 +
      c' / 2 * ((q : ℂ) * ellipticUmbilicRayDir k))) with hg
  have hfac : (fun p : ℝ × ℝ => ellipticUmbilicRayDir j * ellipticUmbilicRayDir k *
      exp (I * ((1 : ℝ) : ℂ) * ellipticUmbilicPotentialAB ((p.1 : ℂ) * ellipticUmbilicRayDir j)
        ((p.2 : ℂ) * ellipticUmbilicRayDir k) x y 0)) =
      fun p : ℝ × ℝ => f p.1 * g p.2 := by
    funext p
    simp only [hf, hg, ellipticUmbilicPotentialAB_eq, ofReal_zero, ofReal_one, zero_mul,
      add_zero, mul_one]
    rw [mul_mul_mul_comm (ellipticUmbilicRayDir j), ← exp_add]
    congr 2
    (simp only [hc, hc'])
    ring
  rw [hfac, Measure.volume_eq_prod, setIntegral_prod_mul f g, hf, hg,
    integral_ellipticUmbilic_ray_eq_rayIntegral _ (ellipticUmbilicRayDir_eq_I_mul_exp j) c hβ hβ3,
        integral_ellipticUmbilic_ray_eq_rayIntegral _
        (ellipticUmbilicRayDir_eq_I_mul_exp k) c' hβ hβ3]

/-- DLMF 36.2.20:
`Ψ^{(E)}(x, y, 0) = 2π²(2/3)^{2/3} Re(Ai((x + iy)/12^{1/3}) Bi((x - iy)/12^{1/3}))`. -/
@[dlmf 36.2.E20]
theorem ellipticUmbilicIntegral_z_zero (x y : ℝ) :
    ellipticUmbilicIntegral x y 0 = 2 * π ^ 2 * ((((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) : ℝ) : ℂ) *
      ((DLMF.Airy.airyAi ((x + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) *
        DLMF.Airy.airyBi ((x - I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ))).re : ℂ) := by
  set β : ℝ := (12 : ℝ) ^ (1 / 3 : ℝ) / 2 with hβdef
  obtain ⟨hβ, hβ3, h2β, hβ2⟩ := ellipticUmbilic_beta_props hβdef
  set θ : Fin 3 → ℝ := ![-π / 3, π / 3, π]
  set c : ℂ := (x : ℂ) - I * y with hc
  set c' : ℂ := (x : ℂ) + I * y with hc'
  set P : ℝ → ℂ → ℂ := fun t w =>
    DLMF.Airy.rayIntegral (fun s => exp (s ^ 3 / 3 - w * s)) t 0 with hP
  have hQ : ∀ j k, ellipticUmbilicQuadrant 1 x y 0 j k =
      (I * (β⁻¹ : ℝ) * P (θ j) (c / (2 * β))) * (I * (β⁻¹ : ℝ) * P (θ k) (c' / (2 * β))) :=
    ellipticUmbilicQuadrant_z_zero x y hβ hβ3
  have hw : conj ((x + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) =
      (x - I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    simp [map_div₀, conj_ofReal]
    ring
  have hw' : conj ((x - I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) =
      (x + I * y) / (((12 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
    simp [map_div₀, conj_ofReal, sub_eq_add_neg]
  have hre : ∀ X : ℂ, ((X.re : ℝ) : ℂ) = (X + conj X) / 2 := by
    intro X; rw [add_conj]; push_cast; ring
  rw [hre, map_mul, ← DLMF.Airy.airyAi_conj, ← DLMF.Airy.airyBi_conj, hw, hw', h2β, hβ2,
    ← hc, ← hc']
  have hA : 2 * π * I * DLMF.Airy.airyAi (c / (2 * β)) =
      P (π / 3) (c / (2 * β)) - P (-π / 3) (c / (2 * β)) := (airyAi_airyBi_eq_rayIntegral _).1
  have hB : 2 * π * DLMF.Airy.airyBi (c / (2 * β)) =
      P (π / 3) (c / (2 * β)) + P (-π / 3) (c / (2 * β)) - 2 * P π (c / (2 * β)) :=
    (airyAi_airyBi_eq_rayIntegral _).2
  have hA' : 2 * π * I * DLMF.Airy.airyAi (c' / (2 * β)) =
      P (π / 3) (c' / (2 * β)) - P (-π / 3) (c' / (2 * β)) := (airyAi_airyBi_eq_rayIntegral _).1
  have hB' : 2 * π * DLMF.Airy.airyBi (c' / (2 * β)) =
      P (π / 3) (c' / (2 * β)) + P (-π / 3) (c' / (2 * β)) - 2 * P π (c' / (2 * β)) :=
    (airyAi_airyBi_eq_rayIntegral _).2
  clear_value P
  have e00 : ellipticUmbilicCycle 0 0 = -1 := rfl
  have e01 : ellipticUmbilicCycle 0 1 = 0 := rfl
  have e02 : ellipticUmbilicCycle 0 2 = 1 := rfl
  have e10 : ellipticUmbilicCycle 1 0 = 0 := rfl
  have e11 : ellipticUmbilicCycle 1 1 = 1 := rfl
  have e12 : ellipticUmbilicCycle 1 2 = -1 := rfl
  have e20 : ellipticUmbilicCycle 2 0 = 1 := rfl
  have e21 : ellipticUmbilicCycle 2 1 = -1 := rfl
  have e22 : ellipticUmbilicCycle 2 2 = 0 := rfl
  have t0 : θ 0 = -π / 3 := rfl
  have t1 : θ 1 = π / 3 := rfl
  have t2 : θ 2 = π := rfl
  unfold ellipticUmbilicIntegral
  simp only [hQ, Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21, e22, t0, t1, t2]
  set A := DLMF.Airy.airyAi (c / (2 * β))
  set B := DLMF.Airy.airyBi (c / (2 * β))
  set A' := DLMF.Airy.airyAi (c' / (2 * β))
  set B' := DLMF.Airy.airyBi (c' / (2 * β))
  have hP1 : P (π / 3) (c / (2 * β)) = P (-π / 3) (c / (2 * β)) + 2 * π * I * A := by
    linear_combination -hA
  have hP2 : P π (c / (2 * β)) = P (-π / 3) (c / (2 * β)) + π * I * A - π * B := by
    linear_combination (1 / 2 : ℂ) * hB - (1 / 2 : ℂ) * hA
  have hP1' : P (π / 3) (c' / (2 * β)) = P (-π / 3) (c' / (2 * β)) + 2 * π * I * A' := by
    linear_combination -hA'
  have hP2' : P π (c' / (2 * β)) = P (-π / 3) (c' / (2 * β)) + π * I * A' - π * B' := by
    linear_combination (1 / 2 : ℂ) * hB' - (1 / 2 : ℂ) * hA'
  rw [hP1, hP2, hP1', hP2']
  push_cast
  linear_combination (I ^ 2 - 1) * π ^ 2 * (β : ℂ)⁻¹ ^ 2 * (A * B' + B * A') * I_sq

/-! ### The elliptic umbilic integral on the `z`-axis -/

section EllipticUmbilicAxis

open scoped Nat

/-- The moments `Gₙ = ∫₀^∞ rⁿ e^{-r³/2} dr` of the elliptic umbilic integrand on the `z`-axis. -/
private noncomputable def ellipticUmbilicAxisMoment (n : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r ^ 3 / 2)

/-- `Gₙ = 2^{(n+1)/3} Γ((n+1)/3)/3`. -/
private lemma ellipticUmbilicAxisMoment_eq (n : ℕ) :
    ellipticUmbilicAxisMoment n =
      (2 : ℝ) ^ (((n : ℝ) + 1) / 3) / 3 * Real.Gamma (((n : ℝ) + 1) / 3) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := n) (b := 1 / 2) (by norm_num)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
  rw [ellipticUmbilicAxisMoment]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (n : ℝ) *
    Real.exp (-(1 / 2) * x ^ (3 : ℝ))) fun x _ => by
      simp only [Real.rpow_natCast]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring_nf]
  rw [h, Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, neg_div,
    Real.rpow_neg zero_le_two]
  field_simp

/-- `G_{n+3} = 2(n + 1)/3 · Gₙ`. -/
private lemma ellipticUmbilicAxisMoment_add_three (n : ℕ) :
    ellipticUmbilicAxisMoment (n + 3) = 2 * ((n : ℝ) + 1) / 3 * ellipticUmbilicAxisMoment n := by
  rw [ellipticUmbilicAxisMoment_eq, ellipticUmbilicAxisMoment_eq]
  have e : (((n + 3 : ℕ) : ℝ) + 1) / 3 = ((n : ℝ) + 1) / 3 + 1 := by push_cast; ring
  rw [e, Real.Gamma_add_one (by positivity), Real.rpow_add (by norm_num), Real.rpow_one]
  ring

/-- Cubic absorption: `-r³/2 + Lr² ≤ B - r` for `r, L ≥ 0`, with `B = L(2L + 2)² + 2L + 2`. -/
private lemma neg_cube_half_add_sq_le {r L : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) :
    -r ^ 3 / 2 + L * r ^ 2 ≤ L * (2 * L + 2) ^ 2 + 2 * L + 2 - r := by
  rcases le_or_gt r (2 * L + 2) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 2) hL, pow_nonneg hr 3]
  · nlinarith [mul_le_mul_of_nonneg_left h.le (sq_nonneg r), sq_nonneg r]

/-- The majorant `exp(-r³/2 - q³/2 + K r q)` is integrable on the open positive quadrant. -/
private lemma integrableOn_exp_neg_cube_add_mul {K : ℝ} (hK : 0 ≤ K) :
    IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1 ^ 3 / 2) * Real.exp (-p.2 ^ 3 / 2) *
      Real.exp (K * p.1 * p.2)) (Ioi 0 ×ˢ Ioi 0) := by
  set B := K / 2 * (2 * (K / 2) + 2) ^ 2 + 2 * (K / 2) + 2
  have hi : IntegrableOn (fun r : ℝ => Real.exp B * Real.exp (-r)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hprod := hi.mul_prod hi
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
  refine hprod.mono' (by fun_prop)
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_)
  have hr : 0 ≤ p.1 := le_of_lt hp.1
  have hq : 0 ≤ p.2 := le_of_lt hp.2
  have h1 : -p.1 ^ 3 / 2 + K / 2 * p.1 ^ 2 ≤ B - p.1 :=
    neg_cube_half_add_sq_le hr (by positivity : 0 ≤ K / 2)
  have h2 : -p.2 ^ 3 / 2 + K / 2 * p.2 ^ 2 ≤ B - p.2 :=
    neg_cube_half_add_sq_le hq (by positivity : 0 ≤ K / 2)
  have h3 : K * p.1 * p.2 ≤ K / 2 * p.1 ^ 2 + K / 2 * p.2 ^ 2 := by
    nlinarith [mul_nonneg hK (sq_nonneg (p.1 - p.2))]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- On the `z`-axis the quadrant integrand of `Ψ^{(E)}` is
`exp(i Φ^{(E)}(rρ_j, qρ_k; 0, 0, z)) = exp(-r³/2) exp(-q³/2) exp(iz ρ_j ρ_k r q)`. -/
private lemma ellipticUmbilicPotentialAB_axis (z r q : ℝ) (j k : Fin 3) :
    I * ((1 : ℝ) : ℂ) * ellipticUmbilicPotentialAB ((r : ℂ) * ellipticUmbilicRayDir j)
      ((q : ℂ) * ellipticUmbilicRayDir k) 0 0 z =
      -(r : ℂ) ^ 3 / 2 + -(q : ℂ) ^ 3 / 2 +
        I * z * (ellipticUmbilicRayDir j * ellipticUmbilicRayDir k) * r * q := by
  rw [ellipticUmbilicPotentialAB_eq, mul_pow, mul_pow, ellipticUmbilicRayDir_pow_three,
    ellipticUmbilicRayDir_pow_three]
  push_cast
  linear_combination (((r : ℂ) ^ 3 + (q : ℂ) ^ 3) / 2) * I_sq

/-- Termwise integration on the `z`-axis: `∫∫_{ρ_j × ρ_k} exp(iΦ^{(E)}(·; 0, 0, z)) =
∑ₙ (iz)ⁿ/n! (ρ_j ρ_k)^{n+1} Gₙ²`. -/
private lemma hasSum_ellipticUmbilicQuadrant_axis (z : ℝ) (j k : Fin 3) :
    HasSum (fun n : ℕ => (I * z) ^ n / (n ! : ℂ) *
      ((ellipticUmbilicRayDir j * ellipticUmbilicRayDir k) ^ (n + 1) *
        (ellipticUmbilicAxisMoment n : ℂ) ^ 2))
      (ellipticUmbilicQuadrant 1 0 0 z j k) := by
  unfold ellipticUmbilicQuadrant
  set ω := ellipticUmbilicRayDir j * ellipticUmbilicRayDir k with hω
  have hω1 : ‖ω‖ = 1 := by
    rw [hω, norm_mul, ellipticUmbilicRayDir_def, ellipticUmbilicRayDir_def,
      norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul]
  set e : ℝ → ℂ := fun r => ((Real.exp (-r ^ 3 / 2) : ℝ) : ℂ) with he
  set F : ℕ → ℝ × ℝ → ℂ := fun n p => (I * z) ^ n / (n ! : ℂ) * ω ^ (n + 1) *
    (((p.1 ^ n : ℝ) : ℂ) * e p.1 * (((p.2 ^ n : ℝ) : ℂ) * e p.2)) with hF
  have hint : ∀ n, ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F n p = (I * z) ^ n / (n ! : ℂ) *
      (ω ^ (n + 1) * (ellipticUmbilicAxisMoment n : ℂ) ^ 2) := by
    intro n
    rw [hF, integral_const_mul, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun r : ℝ => ((r ^ n : ℝ) : ℂ) * e r)
        (fun q : ℝ => ((q ^ n : ℝ) : ℂ) * e q)]
    simp only [he, ← ofReal_mul, integral_complex_ofReal, ellipticUmbilicAxisMoment]
    push_cast
    ring
  simp only [← hint]
  have hnorm : ∀ n p, ‖F n p‖ = Real.exp (-p.1 ^ 3 / 2) * Real.exp (-p.2 ^ 3 / 2) *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)) := by
    intro n p
    rw [hF]
    simp only [he, norm_mul, norm_div, norm_pow, hω1, norm_I, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast, Real.abs_exp]
    ring
  refine hasSum_integral_of_dominated_convergence
    (fun n p => Real.exp (-p.1 ^ 3 / 2) * Real.exp (-p.2 ^ 3 / 2) *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)))
    (fun n => (by rw [hF]; fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun p => (hnorm n p).le)
    (ae_of_all _ fun p => (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ => ?_)
  · have htsum : (fun p : ℝ × ℝ => ∑' n, Real.exp (-p.1 ^ 3 / 2) * Real.exp (-p.2 ^ 3 / 2) *
        ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ))) = fun p => Real.exp (-p.1 ^ 3 / 2) *
          Real.exp (-p.2 ^ 3 / 2) * Real.exp (|z| * |p.1| * |p.2|) := by
      funext p; rw [tsum_mul_left, (Real.hasSum_pow_div_factorial _).tsum_eq]
    rw [htsum]
    refine (integrableOn_exp_neg_cube_add_mul (abs_nonneg z)).congr_fun (fun p hp => ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    simp only [abs_of_pos (show 0 < p.1 from hp.1), abs_of_pos (show 0 < p.2 from hp.2)]
  · have h := (Complex.hasSum_pow_div_factorial
      (I * z * ω * p.1 * p.2)).mul_left (ω * (e p.1 * e p.2))
    convert h using 1
    · funext n; rw [hF]; push_cast; ring
    · rw [ellipticUmbilicPotentialAB_axis, exp_add, exp_add, hω]
      simp only [he]
      push_cast
      ring

/-- Base value for the `z^{3m}` coefficients: `(3√3/2) G₀² Γ(5/6) = 2π√π/3`. -/
private lemma ellipticUmbilicAxisMoment_zero_sq :
    3 * Real.sqrt 3 / 2 * ellipticUmbilicAxisMoment 0 ^ 2 * Real.Gamma (5 / 6) =
      2 * π * Real.sqrt π / 3 := by
  have hd := Real.Gamma_mul_Gamma_add_half (1 / 3)
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) / 3 + 1 / 2 = 5 / 6 by norm_num, show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num,
    show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hd
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hr
  rw [ellipticUmbilicAxisMoment_eq]
  simp only [Nat.cast_zero, zero_add]
  have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp at hr
  linear_combination (Real.sqrt 3 / 6 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * Real.Gamma (1 / 3)) * hd +
    (Real.sqrt 3 / 6 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt π) * h2 +
    (Real.sqrt π / 3) * hr

/-- Base value for the `z^{3m+1}` coefficients: `(3√3/2) G₁² Γ(7/6) = 2π√π/9`. -/
private lemma ellipticUmbilicAxisMoment_one_sq :
    3 * Real.sqrt 3 / 2 * ellipticUmbilicAxisMoment 1 ^ 2 * Real.Gamma (7 / 6) =
      2 * π * Real.sqrt π / 9 := by
  have hd := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have hg := Real.Gamma_add_one (s := 1 / 6) (by norm_num)
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show 2 * ((1 : ℝ) / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hd
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hr
  rw [show (1 : ℝ) / 6 + 1 = 7 / 6 by norm_num] at hg
  rw [ellipticUmbilicAxisMoment_eq, hg]
  norm_num only [Nat.cast_one]
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp at hr
  linear_combination (Real.sqrt 3 / 36 * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * Real.Gamma (2 / 3)) * hd +
    (Real.sqrt 3 / 36 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt π) * h2 +
    (Real.sqrt π / 9) * hr

/-- `G_{n+3}²/(n+3)! = Gₙ²/n! · 4(n+1)/(9(n+2)(n+3))`. -/
private lemma ellipticUmbilicAxisMoment_sq_div_factorial_add_three (n : ℕ) :
    ellipticUmbilicAxisMoment (n + 3) ^ 2 / ((n + 3)! : ℝ) =
      ellipticUmbilicAxisMoment n ^ 2 / (n ! : ℝ) *
        (4 * ((n : ℝ) + 1) / (9 * ((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  rw [ellipticUmbilicAxisMoment_add_three, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- One step of Kummer's coefficients against the geometric factor `(4/27)^m`. -/
private lemma kummerMCoeff_succ_mul_pow {a c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m : ℕ) :
    DLMF.Confluent.kummerMCoeff a c (m + 1) * (4 / 27 : ℂ) ^ (m + 1) =
      DLMF.Confluent.kummerMCoeff a c m * (4 / 27 : ℂ) ^ m *
        ((a + m) / ((m + 1) * (c + m)) * (4 / 27)) := by
  have h := DLMF.Confluent.kummerMCoeff_recurrence (a := a) hc m
  have hcm : c + (m : ℂ) ≠ 0 := by simpa only [ne_eq, eq_neg_iff_add_eq_zero] using hc m
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  generalize DLMF.Confluent.kummerMCoeff a c (m + 1) = K₁ at h ⊢
  generalize DLMF.Confluent.kummerMCoeff a c m = K₀ at h ⊢
  have h' : K₁ = (a + m) * K₀ / ((m + 1) * (c + m)) := by
    rw [eq_div_iff (mul_ne_zero hm hcm)]; linear_combination h
  rw [h', pow_succ]
  ring

/-- The `z^{3m}` coefficients of `Ψ^{(E)}(0, 0, z)` against those of `M(1/3, 2/3, ·)`. -/
private lemma ellipticUmbilicAxis_coeff_three_mul (m : ℕ) :
    ((3 * Real.sqrt 3 / 2 * (ellipticUmbilicAxisMoment (3 * m) ^ 2 / ((3 * m)! : ℝ)) : ℝ) : ℂ) =
      ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) *
        (DLMF.Confluent.kummerMCoeff (1 / 3) (2 / 3) m * (4 / 27 : ℂ) ^ m) := by
  have hc : ∀ k : ℕ, (2 / 3 : ℂ) ≠ -k := fun k h => by
    have := congrArg Complex.re h
    norm_num at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  induction m with
  | zero =>
    have h := ellipticUmbilicAxisMoment_zero_sq
    have hg : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [show DLMF.Confluent.kummerMCoeff (1 / 3) (2 / 3) 0 = 1 by
      simp [DLMF.Confluent.kummerMCoeff, DLMF.Hypergeometric.pochhammer_zero]]
    rw [mul_one, ← h]
    have hg' : ((Real.Gamma (5 / 6) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg
    push_cast
    field_simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, ellipticUmbilicAxisMoment_sq_div_factorial_add_three,
      kummerMCoeff_succ_mul_pow hc, ← mul_assoc, ofReal_mul, ← mul_assoc, ih]
    generalize DLMF.Confluent.kummerMCoeff _ _ m = K
    have hg' : ((Real.Gamma (5 / 6) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (m : ℝ) + 1 ≠ 0)
    have h3 : (3 * m + 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (3 * m + 2 : ℝ) ≠ 0)
    push_cast
    rw [show (2 / 3 : ℂ) + m = (3 * m + 2) / 3 by ring]
    field_simp
    ring

/-- The `z^{3m+1}` coefficients of `Ψ^{(E)}(0, 0, z)` against those of `M(2/3, 4/3, ·)`. -/
private lemma ellipticUmbilicAxis_coeff_three_mul_add_one (m : ℕ) :
    ((3 * Real.sqrt 3 / 2 * (ellipticUmbilicAxisMoment (3 * m + 1) ^ 2 /
        ((3 * m + 1)! : ℝ)) : ℝ) : ℂ) =
      ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ) *
        (DLMF.Confluent.kummerMCoeff (2 / 3) (4 / 3) m * (4 / 27 : ℂ) ^ m) := by
  have hc : ∀ k : ℕ, (4 / 3 : ℂ) ≠ -k := fun k h => by
    have := congrArg Complex.re h
    norm_num at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  induction m with
  | zero =>
    have h := ellipticUmbilicAxisMoment_one_sq
    have hg : Real.Gamma (7 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [show DLMF.Confluent.kummerMCoeff (2 / 3) (4 / 3) 0 = 1 by
      simp [DLMF.Confluent.kummerMCoeff, DLMF.Hypergeometric.pochhammer_zero]]
    rw [mul_one, ← h]
    have hg' : ((Real.Gamma (7 / 6) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg
    push_cast
    field_simp
  | succ m ih =>
    rw [show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by ring,
      ellipticUmbilicAxisMoment_sq_div_factorial_add_three,
      kummerMCoeff_succ_mul_pow hc, ← mul_assoc, ofReal_mul, ← mul_assoc, ih]
    generalize DLMF.Confluent.kummerMCoeff _ _ m = K
    have hg' : ((Real.Gamma (7 / 6) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (m : ℝ) + 1 ≠ 0)
    have h5 : (3 * m + 4 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (3 * m + 4 : ℝ) ≠ 0)
    push_cast
    rw [show (4 / 3 : ℂ) + m = (3 * m + 4) / 3 by ring]
    have h6 : (3 * m + 1 + 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (3 * m + 1 + 2 : ℝ) ≠ 0)
    have h7 : (3 * m + 1 + 3 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (3 * m + 1 + 3 : ℝ) ≠ 0)
    field_simp
    ring

/-- On the `z`-axis, `Ψ^{(E)}(0, 0, z) = ∑ₙ (iz)ⁿ/n! Gₙ² (3i/2)(ω̄^{n+1} - ω^{n+1})` with
`ω = e^{iπ/3}`. -/
private lemma hasSum_ellipticUmbilicIntegral_axis (z : ℝ) :
    HasSum (fun n : ℕ => (I * z) ^ n / (n ! : ℂ) * ((ellipticUmbilicAxisMoment n : ℂ) ^ 2 *
      (3 * I / 2 * ((1 / 2 - I * Real.sqrt 3 / 2) ^ (n + 1) -
        (1 / 2 + I * Real.sqrt 3 / 2) ^ (n + 1)))))
      (ellipticUmbilicIntegral 0 0 z) := by
  have hS : HasSum (fun n : ℕ => I / 2 * ∑ j : Fin 3, ∑ k : Fin 3,
      (ellipticUmbilicCycle j k : ℂ) * ((I * z) ^ n / (n ! : ℂ) *
        ((ellipticUmbilicRayDir j * ellipticUmbilicRayDir k) ^ (n + 1) *
          (ellipticUmbilicAxisMoment n : ℂ) ^ 2)))
      (ellipticUmbilicIntegral 0 0 z) := by
    unfold ellipticUmbilicIntegral
    exact (hasSum_sum fun j _ => hasSum_sum fun k _ =>
      (hasSum_ellipticUmbilicQuadrant_axis z j k).mul_left _).mul_left _
  convert hS using 1
  funext n
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have r0 := ellipticUmbilicRayDir_eq 0
  have r1 := ellipticUmbilicRayDir_eq 1
  have r2 := ellipticUmbilicRayDir_eq 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at r0 r1 r2
  have e00 : ellipticUmbilicCycle 0 0 = -1 := rfl
  have e01 : ellipticUmbilicCycle 0 1 = 0 := rfl
  have e02 : ellipticUmbilicCycle 0 2 = 1 := rfl
  have e10 : ellipticUmbilicCycle 1 0 = 0 := rfl
  have e11 : ellipticUmbilicCycle 1 1 = 1 := rfl
  have e12 : ellipticUmbilicCycle 1 2 = -1 := rfl
  have e20 : ellipticUmbilicCycle 2 0 = 1 := rfl
  have e21 : ellipticUmbilicCycle 2 1 = -1 := rfl
  have e22 : ellipticUmbilicCycle 2 2 = 0 := rfl
  have p00 : ellipticUmbilicRayDir 0 * ellipticUmbilicRayDir 0 = 1 / 2 + I * Real.sqrt 3 / 2 := by
    rw [r0]; linear_combination (1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * I_sq
  have p02 : ellipticUmbilicRayDir 0 * ellipticUmbilicRayDir 2 = 1 / 2 - I * Real.sqrt 3 / 2 := by
    rw [r0, r2]; linear_combination (-1 / 2 : ℂ) * I_sq
  have p11 : ellipticUmbilicRayDir 1 * ellipticUmbilicRayDir 1 = 1 / 2 - I * Real.sqrt 3 / 2 := by
    rw [r1]; linear_combination (1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * I_sq
  have p12 : ellipticUmbilicRayDir 1 * ellipticUmbilicRayDir 2 = 1 / 2 + I * Real.sqrt 3 / 2 := by
    rw [r1, r2]; linear_combination (-1 / 2 : ℂ) * I_sq
  have p20 : ellipticUmbilicRayDir 2 * ellipticUmbilicRayDir 0 = 1 / 2 - I * Real.sqrt 3 / 2 := by
    rw [mul_comm, p02]
  have p21 : ellipticUmbilicRayDir 2 * ellipticUmbilicRayDir 1 = 1 / 2 + I * Real.sqrt 3 / 2 := by
    rw [mul_comm, p12]
  simp only [Fin.sum_univ_three, e00, e01, e02, e10, e11, e12, e20, e21, e22, p00, p02, p11, p12,
    p20, p21]
  push_cast
  ring

/-- A series over `ℕ` assembled from its terms of index `3m` and `3m + 1`, the terms of index
`3m + 2` vanishing. -/
private lemma hasSum_of_mod_three {f : ℕ → ℂ} {a b : ℂ} (h0 : HasSum (fun m => f (3 * m)) a)
    (h1 : HasSum (fun m => f (3 * m + 1)) b) (h2 : ∀ m, f (3 * m + 2) = 0) :
    HasSum f (a + b) := by
  set f₀ : ℕ → ℂ := fun n => if n % 3 = 0 then f n else 0 with hf₀
  set f₁ : ℕ → ℂ := fun n => if n % 3 = 1 then f n else 0 with hf₁
  have e : f = f₀ + f₁ := by
    funext n
    have hn := Nat.div_add_mod n 3
    have hlt := Nat.mod_lt n (by norm_num : 3 > 0)
    simp only [Pi.add_apply, hf₀, hf₁]
    interval_cases n % 3
    · simp
    · simp
    · rw [← hn, h2]; simp
  have hi₀ : Function.Injective fun m : ℕ => 3 * m := fun m m' h => by simpa using h
  have hi₁ : Function.Injective fun m : ℕ => 3 * m + 1 := fun m m' h => by simpa using h
  have H₀ : HasSum f₀ a := by
    refine (hi₀.hasSum_iff fun n hn => ?_).mp ?_
    · simp only [hf₀]
      split_ifs with h
      · exact absurd ⟨n / 3, by dsimp only; omega⟩ hn
      · rfl
    · convert h0 using 1
      funext m
      simp [hf₀]
  have H₁ : HasSum f₁ b := by
    refine (hi₁.hasSum_iff fun n hn => ?_).mp ?_
    · simp only [hf₁]
      split_ifs with h
      · exact absurd ⟨n / 3, by dsimp only; omega⟩ hn
      · rfl
    · convert h1 using 1
      funext m
      simp [hf₁, Nat.add_mod]
  rw [e]
  exact H₀.add H₁

/-- The right side of 36.2.28 through Kummer's function (DLMF 10.16.5): for `z > 0`,
`2π√(πz/27) e^{iw}(J_{-1/6}(w) + iJ_{1/6}(w))`, `w = 2z³/27`, equals
`(2π√π/(3Γ(5/6))) M(1/3, 2/3, 2iw) + iz (2π√π/(9Γ(7/6))) M(2/3, 4/3, 2iw)`. -/
private lemma ellipticUmbilicAxis_bessel_eq_kummerM {z : ℝ} (hz : 0 < z) :
    2 * π * (Real.sqrt (π * z / 27) : ℂ) * exp (2 / 27 * I * (z : ℂ) ^ 3) *
        (Complex.besselJ (-1 / 6) (2 / 27 * (z : ℂ) ^ 3) +
          I * Complex.besselJ (1 / 6) (2 / 27 * (z : ℂ) ^ 3)) =
      ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) *
          DLMF.Confluent.kummerM (1 / 3) (2 / 3) (2 * I * (2 / 27 * (z : ℂ) ^ 3)) +
        I * z * ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ) *
          DLMF.Confluent.kummerM (2 / 3) (4 / 3) (2 * I * (2 / 27 * (z : ℂ) ^ 3)) := by
  have hne : ∀ (c : ℝ), 0 < c → ∀ k : ℕ, (c : ℂ) ≠ -k := fun c hc k h => by
    have := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 := DLMF.Bessel.besselJ_eq_kummerM (ν := -1 / 6) (z := 2 / 27 * (z : ℂ) ^ 3)
    (fun k => by convert hne (5 / 6) (by norm_num) k using 1; push_cast; ring)
    (fun k => by convert hne (2 / 3) (by norm_num) k using 1; push_cast; ring)
  have h2 := DLMF.Bessel.besselJ_eq_kummerM (ν := 1 / 6) (z := 2 / 27 * (z : ℂ) ^ 3)
    (fun k => by convert hne (7 / 6) (by norm_num) k using 1; push_cast; ring)
    (fun k => by convert hne (4 / 3) (by norm_num) k using 1; push_cast; ring)
  have hw : 2 / 27 * (z : ℂ) ^ 3 / 2 = (((z / 3) ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have hz3 : (0 : ℝ) ≤ (z / 3) ^ 3 := by positivity
  have hr1 : (z / 3) ^ 3 = (z / 3) ^ (3 : ℝ) := by norm_cast
  have hq : Real.sqrt (π * z / 27) = Real.sqrt π / 3 * Real.sqrt (z / 3) := by
    rw [show π * z / 27 = π / 9 * (z / 3) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 9),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e1 : (2 / 27 * (z : ℂ) ^ 3 / 2) ^ (-1 / 6 : ℂ) = (((Real.sqrt (z / 3))⁻¹ : ℝ) : ℂ) := by
    rw [hw, show (-1 / 6 : ℂ) = ((-1 / 6 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hz3, hr1,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have e2 : (2 / 27 * (z : ℂ) ^ 3 / 2) ^ (1 / 6 : ℂ) = ((Real.sqrt (z / 3) : ℝ) : ℂ) := by
    rw [hw, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hz3, hr1,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [e1, show (-1 / 6 : ℂ) + 1 = ((5 / 6 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (-1 / 6 : ℂ) + 1 / 2 = 1 / 3 by ring, show 2 * (-1 / 6 : ℂ) + 1 = 2 / 3 by ring] at h1
  rw [e2, show (1 / 6 : ℂ) + 1 = ((7 / 6 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (1 / 6 : ℂ) + 1 / 2 = 2 / 3 by ring, show 2 * (1 / 6 : ℂ) + 1 = 4 / 3 by ring] at h2
  rw [h1, h2]
  have hsz : Real.sqrt (z / 3) ^ 2 = z / 3 := Real.sq_sqrt (by positivity)
  have hsz0 : Real.sqrt (z / 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have g1 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have g2 : Real.Gamma (7 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hE : exp (-I * (2 / 27 * (z : ℂ) ^ 3)) = (exp (2 / 27 * I * (z : ℂ) ^ 3))⁻¹ := by
    rw [← exp_neg]; ring_nf
  rw [hq, hE]
  have hsz' : ((Real.sqrt (z / 3) : ℝ) : ℂ) ^ 2 = z / 3 := by exact_mod_cast hsz
  have hsz0' : ((Real.sqrt (z / 3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsz0
  have g1' : ((Real.Gamma (5 / 6) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr g1
  have g2' : ((Real.Gamma (7 / 6) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr g2
  push_cast
  field_simp
  linear_combination (9 * I * ((Real.Gamma (5 / 6) : ℝ) : ℂ) *
    DLMF.Confluent.kummerM (2 / 3) (4 / 3) (2 ^ 2 * I * (z : ℂ) ^ 3 / 27)) * hsz'

/-- `ω = e^{iπ/3} = 1/2 + i√3/2` and `ω̄` satisfy `ω³ = ω̄³ = -1`, `ω̄ - ω = ω̄² - ω² = -i√3`. -/
private lemma ellipticUmbilicAxis_omega :
    (1 / 2 + I * Real.sqrt 3 / 2 : ℂ) ^ 3 = -1 ∧ (1 / 2 - I * Real.sqrt 3 / 2 : ℂ) ^ 3 = -1 ∧
      (1 / 2 - I * Real.sqrt 3 / 2 : ℂ) - (1 / 2 + I * Real.sqrt 3 / 2) = -(I * Real.sqrt 3) ∧
      (1 / 2 - I * Real.sqrt 3 / 2 : ℂ) ^ 2 - (1 / 2 + I * Real.sqrt 3 / 2) ^ 2 =
        -(I * Real.sqrt 3) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  refine ⟨?_, ?_, by ring, by ring⟩
  · linear_combination (3 / 8 * (Real.sqrt 3 : ℂ) ^ 2 + 1 / 8 * I * (Real.sqrt 3 : ℂ) ^ 3) * I_sq -
      (3 / 8 + 1 / 8 * I * (Real.sqrt 3 : ℂ)) * hs
  · linear_combination (3 / 8 * (Real.sqrt 3 : ℂ) ^ 2 - 1 / 8 * I * (Real.sqrt 3 : ℂ) ^ 3) * I_sq -
      (3 / 8 - 1 / 8 * I * (Real.sqrt 3 : ℂ)) * hs

/-- `(iz)^{3m} = (-1)^m (iz³)^m`. -/
private lemma I_mul_pow_three_mul (z : ℂ) (m : ℕ) :
    (I * z) ^ (3 * m) = (-1) ^ m * (I * z ^ 3) ^ m := by
  rw [pow_mul, ← neg_pow, show (I * z) ^ 3 = -(I * z ^ 3) by linear_combination (I * z ^ 3) * I_sq,
    neg_pow, neg_pow]

/-- The terms of index `3m` of `hasSum_ellipticUmbilicIntegral_axis` are those of
`(2π√π/(3Γ(5/6))) M(1/3, 2/3, 4iz³/27)`. -/
private lemma ellipticUmbilicAxis_term_three_mul (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m) / ((3 * m)! : ℂ) * ((ellipticUmbilicAxisMoment (3 * m) : ℂ) ^ 2 *
      (3 * I / 2 * ((1 / 2 - I * Real.sqrt 3 / 2) ^ (3 * m + 1) -
        (1 / 2 + I * Real.sqrt 3 / 2) ^ (3 * m + 1)))) =
      ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) *
        (DLMF.Confluent.kummerMCoeff (1 / 3) (2 / 3) m * (2 * I * (2 / 27 * (z : ℂ) ^ 3)) ^ m) := by
  obtain ⟨h1, h2, h3, -⟩ := ellipticUmbilicAxis_omega
  have hc := ellipticUmbilicAxis_coeff_three_mul m
  push_cast at hc
  have hm1 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ (1 / 2 - I * (Real.sqrt 3 : ℂ) / 2) (3 * m),
    pow_succ (1 / 2 + I * (Real.sqrt 3 : ℂ) / 2) (3 * m),
    pow_mul (1 / 2 - I * (Real.sqrt 3 : ℂ) / 2) 3 m,
    pow_mul (1 / 2 + I * (Real.sqrt 3 : ℂ) / 2) 3 m,
    h1, h2, I_mul_pow_three_mul,
    show 2 * I * (2 / 27 * (z : ℂ) ^ 3) = 4 / 27 * (I * (z : ℂ) ^ 3) by ring, mul_pow]
  set X := (I * (z : ℂ) ^ 3) ^ m
  set P := (-1 : ℂ) ^ m
  set g := (ellipticUmbilicAxisMoment (3 * m) : ℂ) ^ 2 / ((3 * m)! : ℂ)
  push_cast
  linear_combination P ^ 2 * X * g * (3 * I / 2) * h3 -
    P ^ 2 * X * g * (3 * Real.sqrt 3 / 2) * I_sq + X * g * (3 * Real.sqrt 3 / 2) * hm1 + X * hc

/-- The terms of index `3m + 1` of `hasSum_ellipticUmbilicIntegral_axis` are those of
`iz (2π√π/(9Γ(7/6))) M(2/3, 4/3, 4iz³/27)`. -/
private lemma ellipticUmbilicAxis_term_three_mul_add_one (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m + 1) / ((3 * m + 1)! : ℂ) *
      ((ellipticUmbilicAxisMoment (3 * m + 1) : ℂ) ^ 2 *
        (3 * I / 2 * ((1 / 2 - I * Real.sqrt 3 / 2) ^ (3 * m + 1 + 1) -
          (1 / 2 + I * Real.sqrt 3 / 2) ^ (3 * m + 1 + 1)))) =
      I * z * ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ) *
        (DLMF.Confluent.kummerMCoeff (2 / 3) (4 / 3) m * (2 * I * (2 / 27 * (z : ℂ) ^ 3)) ^ m) := by
  obtain ⟨h1, h2, -, h4⟩ := ellipticUmbilicAxis_omega
  have hc := ellipticUmbilicAxis_coeff_three_mul_add_one m
  push_cast at hc
  have hm1 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ (1 / 2 - I * (Real.sqrt 3 : ℂ) / 2) (3 * m + 1),
    pow_succ (1 / 2 + I * (Real.sqrt 3 : ℂ) / 2) (3 * m + 1),
    pow_succ (1 / 2 - I * (Real.sqrt 3 : ℂ) / 2) (3 * m),
    pow_succ (1 / 2 + I * (Real.sqrt 3 : ℂ) / 2) (3 * m),
    pow_mul (1 / 2 - I * (Real.sqrt 3 : ℂ) / 2) 3 m,
    pow_mul (1 / 2 + I * (Real.sqrt 3 : ℂ) / 2) 3 m,
    h1, h2, pow_succ (I * (z : ℂ)) (3 * m), I_mul_pow_three_mul,
    show 2 * I * (2 / 27 * (z : ℂ) ^ 3) = 4 / 27 * (I * (z : ℂ) ^ 3) by ring, mul_pow]
  set X := (I * (z : ℂ) ^ 3) ^ m
  set P := (-1 : ℂ) ^ m
  set g := (ellipticUmbilicAxisMoment (3 * m + 1) : ℂ) ^ 2 / ((3 * m + 1)! : ℂ)
  push_cast
  linear_combination P ^ 2 * X * (I * z) * g * (3 * I / 2) * h4 -
    P ^ 2 * X * (I * z) * g * (3 * Real.sqrt 3 / 2) * I_sq +
    X * (I * z) * g * (3 * Real.sqrt 3 / 2) * hm1 + X * (I * z) * hc

/-- The terms of index `3m + 2` of `hasSum_ellipticUmbilicIntegral_axis` vanish. -/
private lemma ellipticUmbilicAxis_term_three_mul_add_two (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m + 2) / ((3 * m + 2)! : ℂ) *
      ((ellipticUmbilicAxisMoment (3 * m + 2) : ℂ) ^ 2 *
        (3 * I / 2 * ((1 / 2 - I * Real.sqrt 3 / 2) ^ (3 * m + 2 + 1) -
          (1 / 2 + I * Real.sqrt 3 / 2) ^ (3 * m + 2 + 1)))) = 0 := by
  obtain ⟨h1, h2, -, -⟩ := ellipticUmbilicAxis_omega
  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, pow_mul, pow_mul, h1, h2, sub_self, mul_zero,
    mul_zero, mul_zero]


/-- On the `z`-axis, for every real `z`, `Ψ^{(E)}(0, 0, z) =
(2π√π/(3Γ(5/6))) M(1/3, 2/3, 4iz³/27) + iz (2π√π/(9Γ(7/6))) M(2/3, 4/3, 4iz³/27)`. -/
private lemma ellipticUmbilicIntegral_axis_eq_kummerM (z : ℝ) :
    ellipticUmbilicIntegral 0 0 z =
      ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) *
          DLMF.Confluent.kummerM (1 / 3) (2 / 3) (2 * I * (2 / 27 * (z : ℂ) ^ 3)) +
        I * z * ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ) *
          DLMF.Confluent.kummerM (2 / 3) (4 / 3) (2 * I * (2 / 27 * (z : ℂ) ^ 3)) := by
  have hne : ∀ (c : ℝ), 0 < c → ∀ k : ℕ, (c : ℂ) ≠ -k := fun c hc k h => by
    have := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hM₁ := (DLMF.Confluent.hasFPowerSeriesOnBall_kummerM (a := 1 / 3) (c := 2 / 3)
    fun k => by convert hne (2 / 3) (by norm_num) k using 1; push_cast; ring).hasSum_mul_pow
    (z := 2 * I * (2 / 27 * (z : ℂ) ^ 3)) (by simp)
  have hM₂ := (DLMF.Confluent.hasFPowerSeriesOnBall_kummerM (a := 2 / 3) (c := 4 / 3)
    fun k => by convert hne (4 / 3) (by norm_num) k using 1; push_cast; ring).hasSum_mul_pow
    (z := 2 * I * (2 / 27 * (z : ℂ) ^ 3)) (by simp)
  refine (hasSum_ellipticUmbilicIntegral_axis z).unique (hasSum_of_mod_three ?_ ?_ fun m =>
    ellipticUmbilicAxis_term_three_mul_add_two z m)
  · convert hM₁.mul_left ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) using 1
    funext m
    exact ellipticUmbilicAxis_term_three_mul z m
  · convert hM₂.mul_left (I * z * ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ))
      using 1
    funext m
    exact ellipticUmbilicAxis_term_three_mul_add_one z m

/-! The hyperbolic umbilic integral on the `z`-axis. -/

/-- On the cubic contour, `|exp(i t(r)³)| = exp(-|r|³)`, and `i t(r)³ = -|r|³`. -/
private lemma I_mul_cuspoidPotential_one_zero (r : ℝ) :
    I * cuspoidPotential 1 (cuspoidContour 1 r) 0 = ((-|r| ^ 3 : ℝ) : ℂ) := by
  have h := cuspoidContour_pow 1 r
  simp only [cuspoidPotential, Fin.sum_univ_one, Pi.zero_apply, ofReal_zero, zero_mul, add_zero]
  rw [h]
  push_cast
  linear_combination (((|r| : ℝ) : ℂ) ^ 3) * I_sq

/-- The majorant `exp(-|σ|³ - |τ|³ + K|σ||τ|)` is integrable on the plane. -/
private lemma integrable_exp_neg_abs_cube_add_mul {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-|p.1| ^ 3) * Real.exp (-|p.2| ^ 3) *
      Real.exp (K * |p.1| * |p.2|)) := by
  set L := K / 2 + 1
  set B := L * (2 * L + 2) ^ 2 + 2 * L + 2
  have hi : Integrable (fun r : ℝ => Real.exp B * Real.exp (-1 * r ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hprod := hi.mul_prod hi
  rw [← Measure.volume_eq_prod] at hprod
  refine hprod.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  have h1 : -|p.1| ^ 3 / 2 + L * |p.1| ^ 2 ≤ B - |p.1| :=
    neg_cube_half_add_sq_le (abs_nonneg _) (by positivity)
  have h2 : -|p.2| ^ 3 / 2 + L * |p.2| ^ 2 ≤ B - |p.2| :=
    neg_cube_half_add_sq_le (abs_nonneg _) (by positivity)
  have h3 : K * |p.1| * |p.2| ≤ K / 2 * |p.1| ^ 2 + K / 2 * |p.2| ^ 2 := by
    nlinarith [mul_nonneg hK (sq_nonneg (|p.1| - |p.2|))]
  have h4 := pow_nonneg (abs_nonneg p.1) 3
  have h5 := pow_nonneg (abs_nonneg p.2) 3
  have h6 := abs_nonneg p.1
  have h7 := abs_nonneg p.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  simp only [sq_abs] at h1 h2 h3
  have e1 : L * p.1 ^ 2 = K / 2 * p.1 ^ 2 + p.1 ^ 2 := by ring
  have e2 : L * p.2 ^ 2 = K / 2 * p.2 ^ 2 + p.2 ^ 2 := by ring
  linarith

/-- Termwise integration of `Ψ^{(H)}(0, 0, z) = ∑ₙ (iz)ⁿ/n! μₙ²`, with `μₙ` the moments of
`exp(it³)` over the cubic contour. -/
private lemma hasSum_hyperbolicUmbilicIntegral_axis (z : ℝ) :
    HasSum (fun n : ℕ => (I * z) ^ n / (n ! : ℂ) * (∫ r : ℝ, cuspoidContourDir 1 r *
      cuspoidContour 1 r ^ n * exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0)) ^ 2)
      (hyperbolicUmbilicIntegral 0 0 z) := by
  unfold hyperbolicUmbilicIntegral
  set e : ℝ → ℂ := fun r => exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0) with he
  set F : ℕ → ℝ × ℝ → ℂ := fun n p => (I * z) ^ n / (n ! : ℂ) *
    ((cuspoidContourDir 1 p.1 * cuspoidContour 1 p.1 ^ n * e p.1) *
      (cuspoidContourDir 1 p.2 * cuspoidContour 1 p.2 ^ n * e p.2)) with hF
  have hint : ∀ n, ∫ p : ℝ × ℝ, F n p = (I * z) ^ n / (n ! : ℂ) * (∫ r : ℝ,
      cuspoidContourDir 1 r * cuspoidContour 1 r ^ n *
        exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0)) ^ 2 := by
    intro n
    rw [hF, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun r : ℝ => cuspoidContourDir 1 r * cuspoidContour 1 r ^ n * e r)
        (fun q : ℝ => cuspoidContourDir 1 q * cuspoidContour 1 q ^ n * e q), sq]
  simp only [← hint]
  have hnorm : ∀ n p, ‖F n p‖ = Real.exp (-|p.1| ^ 3) * Real.exp (-|p.2| ^ 3) *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)) := by
    intro n p
    rw [hF]
    simp only [he, I_mul_cuspoidPotential_one_zero, norm_mul, norm_div, norm_pow, norm_I,
      norm_cuspoidContourDir, norm_cuspoidContour, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, norm_exp_ofReal]
    ring
  have hmeas : ∀ n, AEStronglyMeasurable (F n) := fun n => by
    rw [hF]
    have hd := measurable_cuspoidContourDir 1
    have hc := measurable_cuspoidContour 1
    refine Measurable.aestronglyMeasurable ?_
    simp only [he, cuspoidPotential, Fin.sum_univ_one, Pi.zero_apply, ofReal_zero, zero_mul,
      add_zero]
    fun_prop
  refine hasSum_integral_of_dominated_convergence
    (fun n p => Real.exp (-|p.1| ^ 3) * Real.exp (-|p.2| ^ 3) *
      ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ)))
    hmeas (fun n => ae_of_all _ fun p => (hnorm n p).le)
    (ae_of_all _ fun p => (Real.summable_pow_div_factorial _).mul_left _) ?_
    (ae_of_all _ fun p => ?_)
  · have htsum : (fun p : ℝ × ℝ => ∑' n, Real.exp (-|p.1| ^ 3) * Real.exp (-|p.2| ^ 3) *
        ((|z| * |p.1| * |p.2|) ^ n / (n ! : ℝ))) = fun p => Real.exp (-|p.1| ^ 3) *
          Real.exp (-|p.2| ^ 3) * Real.exp (|z| * |p.1| * |p.2|) := by
      funext p; rw [tsum_mul_left, (Real.hasSum_pow_div_factorial _).tsum_eq]
    rw [htsum]
    exact integrable_exp_neg_abs_cube_add_mul (abs_nonneg z)
  · have h := (Complex.hasSum_pow_div_factorial
      (I * z * cuspoidContour 1 p.1 * cuspoidContour 1 p.2)).mul_left
        (cuspoidContourDir 1 p.1 * cuspoidContourDir 1 p.2 * (e p.1 * e p.2))
    convert h using 1
    · funext n; rw [hF]; ring
    · simp only [he, ← exp_add, hyperbolicUmbilicPotential, cuspoidPotential, Fin.sum_univ_one,
        Pi.zero_apply, ofReal_zero, zero_mul, add_zero]
      rw [mul_assoc _ (exp _), ← exp_add]
      ring_nf

/-- The moments of `exp(it³)` over the cubic contour in terms of `Gₙ`:
`μₙ = (α^{n+1} + (-1)ⁿ ᾱ^{n+1}) Gₙ / 2^{(n+1)/3}` with `α = e^{iπ/6} = √3/2 + i/2`. -/
private lemma integral_cuspoidContour_one_moment (n : ℕ) :
    ∫ r : ℝ, cuspoidContourDir 1 r * cuspoidContour 1 r ^ n *
        exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0) =
      (((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ (n + 1) +
          (-1) ^ n * ((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ (n + 1)) *
        ((ellipticUmbilicAxisMoment n / (2 : ℝ) ^ (((n : ℝ) + 1) / 3) : ℝ) : ℂ) := by
  have hα : exp ((cuspoidAngle 1 : ℂ) * I) = (Real.sqrt 3 : ℂ) / 2 + I / 2 := by
    rw [cuspoidAngle, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    norm_num [Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hα' : exp (-(cuspoidAngle 1 : ℂ) * I) = (Real.sqrt 3 : ℂ) / 2 - I / 2 := by
    rw [← ofReal_neg, cuspoidAngle, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    norm_num [Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  rw [integral_cuspoidContour_moment_zero, cuspoidContourDir_neg_one, ite_eq_right (by decide),
    hα, hα',
    ellipticUmbilicAxisMoment_eq]
  congr 2
  have h2 : (2 : ℝ) ^ (((n : ℝ) + 1) / 3) ≠ 0 := by positivity
  push_cast
  field_simp
  norm_num
  ring

/-- `α = √3/2 + i/2` and `ᾱ` satisfy `α³ = i`, `ᾱ³ = -i`. -/
private lemma hyperbolicUmbilicAxis_alpha :
    ((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ 3 = I ∧ ((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ 3 = -I := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  constructor
  · linear_combination ((Real.sqrt 3 : ℂ) / 8 + 3 / 8 * I) * hs +
      (3 / 8 * (Real.sqrt 3 : ℂ) + 1 / 8 * I) * I_sq
  · linear_combination ((Real.sqrt 3 : ℂ) / 8 - 3 / 8 * I) * hs +
      (3 / 8 * (Real.sqrt 3 : ℂ) - 1 / 8 * I) * I_sq

/-- The terms of index `3m` of `hasSum_hyperbolicUmbilicIntegral_axis` are those of
`(2^{1/3}/√3)(2π√π/(3Γ(5/6))) M(1/3, 2/3, iz³/27)`. -/
private lemma hyperbolicUmbilicAxis_term_three_mul (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m) / ((3 * m)! : ℂ) * (∫ r : ℝ, cuspoidContourDir 1 r *
      cuspoidContour 1 r ^ (3 * m) * exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0)) ^ 2 =
      (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) *
        (((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ) *
          (DLMF.Confluent.kummerMCoeff (1 / 3) (2 / 3) m * (I * (z : ℂ) ^ 3 / 27) ^ m)) := by
  obtain ⟨h1, h2⟩ := hyperbolicUmbilicAxis_alpha
  have hc := ellipticUmbilicAxis_coeff_three_mul m
  have hr : (2 : ℝ) ^ ((((3 * m : ℕ) : ℝ) + 1) / 3) = 2 ^ m * 2 ^ (1 / 3 : ℝ) := by
    rw [show (((3 * m : ℕ) : ℝ) + 1) / 3 = (m : ℝ) + 1 / 3 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast]
  have hμ : ((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ (3 * m + 1) +
      (-1) ^ (3 * m) * ((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ (3 * m + 1) = I ^ m * Real.sqrt 3 := by
    rw [pow_succ, pow_succ, pow_mul, pow_mul, pow_mul, h1, h2, ← mul_assoc, ← mul_pow,
      show (-1 : ℂ) ^ 3 * -I = I by ring]
    ring
  have hz : (I * (z : ℂ) ^ 3 / 27) ^ m = (4 / 27) ^ m * ((I * (z : ℂ) ^ 3) ^ m / 4 ^ m) := by
    rw [div_pow, div_pow]; field_simp
  rw [integral_cuspoidContour_one_moment, hμ, hr, I_mul_pow_three_mul, hz, ← mul_assoc _ (_ ^ m),
    ← mul_assoc (((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ)), ← hc]
  have hP : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hQ : (I ^ m) ^ 2 = (-1 : ℂ) ^ m := by rw [← pow_mul, mul_comm, pow_mul, I_sq]
  have ha : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ^ 3 = 2 := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have ha0 : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hs0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h4 : ((2 : ℂ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  field_simp
  set W := (I * (z : ℂ) ^ 3) ^ m * (ellipticUmbilicAxisMoment (3 * m) : ℂ) ^ 2 / ((3 * m)! : ℂ)
  linear_combination (2 * 4 ^ m * W * (-1) ^ m * (Real.sqrt 3 : ℂ) ^ 2) * hQ +
    (2 * 4 ^ m * W * (Real.sqrt 3 : ℂ) ^ 2) * hP + (2 * 4 ^ m * W) * hs - 6 * W * h4 -
    3 * W * ((2 : ℂ) ^ m) ^ 2 * ha

/-- The terms of index `3m + 1` of `hasSum_hyperbolicUmbilicIntegral_axis` are those of
`(2^{1/3}/√3) iv (2π√π/(9Γ(7/6))) M(2/3, 4/3, iz³/27)` with `v = -z/2^{2/3}`. -/
private lemma hyperbolicUmbilicAxis_term_three_mul_add_one (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m + 1) / ((3 * m + 1)! : ℂ) * (∫ r : ℝ, cuspoidContourDir 1 r *
      cuspoidContour 1 r ^ (3 * m + 1) *
        exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0)) ^ 2 =
      (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) *
        (I * ((-z / (2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
          ((2 * π * Real.sqrt π / 9 / Real.Gamma (7 / 6) : ℝ) : ℂ)) *
        (DLMF.Confluent.kummerMCoeff (2 / 3) (4 / 3) m * (I * (z : ℂ) ^ 3 / 27) ^ m) := by
  obtain ⟨h1, h2⟩ := hyperbolicUmbilicAxis_alpha
  have hc := ellipticUmbilicAxis_coeff_three_mul_add_one m
  have hr : (2 : ℝ) ^ ((((3 * m + 1 : ℕ) : ℝ) + 1) / 3) = 2 ^ m * 2 ^ (2 / 3 : ℝ) := by
    rw [show (((3 * m + 1 : ℕ) : ℝ) + 1) / 3 = (m : ℝ) + 2 / 3 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast]
  have hμ : ((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ (3 * m + 1 + 1) +
      (-1) ^ (3 * m + 1) * ((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ (3 * m + 1 + 1) =
        I ^ m * (I * Real.sqrt 3) := by
    rw [pow_succ ((Real.sqrt 3 : ℂ) / 2 + I / 2) (3 * m + 1),
      pow_succ ((Real.sqrt 3 : ℂ) / 2 + I / 2) (3 * m),
      pow_succ ((Real.sqrt 3 : ℂ) / 2 - I / 2) (3 * m + 1),
      pow_succ ((Real.sqrt 3 : ℂ) / 2 - I / 2) (3 * m), pow_succ (-1 : ℂ) (3 * m),
      pow_mul ((Real.sqrt 3 : ℂ) / 2 + I / 2), pow_mul ((Real.sqrt 3 : ℂ) / 2 - I / 2),
      pow_mul (-1 : ℂ), h1, h2]
    have : (-1 : ℂ) ^ m * (-I) ^ m = I ^ m := by rw [← mul_pow]; ring
    linear_combination (-((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ 2) * this
  have hz : (I * (z : ℂ) ^ 3 / 27) ^ m = (4 / 27) ^ m * ((I * (z : ℂ) ^ 3) ^ m / 4 ^ m) := by
    rw [div_pow, div_pow]; field_simp
  rw [integral_cuspoidContour_one_moment, hμ, hr, pow_succ (I * (z : ℂ)), I_mul_pow_three_mul, hz]
  have hP : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hQ : (I ^ m) ^ 2 = (-1 : ℂ) ^ m := by rw [← pow_mul, mul_comm, pow_mul, I_sq]
  have hab : (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, ← Real.rpow_add two_pos]; norm_num
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h4 : ((2 : ℂ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hb0 : ((((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hs0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  generalize DLMF.Confluent.kummerMCoeff (2 / 3) (4 / 3) m = K at hc ⊢
  push_cast at hc ⊢
  generalize 2 * (π : ℂ) * (Real.sqrt π : ℂ) / 9 / (Real.Gamma (7 / 6) : ℂ) = B at hc ⊢
  field_simp
  set V := (z : ℂ) * (I * (z : ℂ) ^ 3) ^ m
  set g := (ellipticUmbilicAxisMoment (3 * m + 1) : ℂ) ^ 2 / ((3 * m + 1)! : ℂ)
  set a := (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)
  set b := (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)
  set r := (Real.sqrt 3 : ℂ)
  linear_combination ((-1) ^ m * I ^ 2 * V * r ^ 3 * g * 4 ^ m) * hQ +
    (I ^ 2 * V * r ^ 3 * g * 4 ^ m) * hP + (V * r ^ 3 * g * 4 ^ m) * I_sq -
    (V * r * g * 4 ^ m) * hs + (V * b * a * B * K * (4 / 27) ^ m) * h4 +
    (V * 4 ^ m * B * K * (4 / 27) ^ m) * hab - 2 * V * 4 ^ m * hc

/-- The terms of index `3m + 2` of `hasSum_hyperbolicUmbilicIntegral_axis` vanish. -/
private lemma hyperbolicUmbilicAxis_term_three_mul_add_two (z : ℝ) (m : ℕ) :
    (I * z) ^ (3 * m + 2) / ((3 * m + 2)! : ℂ) * (∫ r : ℝ, cuspoidContourDir 1 r *
      cuspoidContour 1 r ^ (3 * m + 2) *
        exp (I * cuspoidPotential 1 (cuspoidContour 1 r) 0)) ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := hyperbolicUmbilicAxis_alpha
  have hμ : ((Real.sqrt 3 : ℂ) / 2 + I / 2) ^ (3 * m + 2 + 1) +
      (-1) ^ (3 * m + 2) * ((Real.sqrt 3 : ℂ) / 2 - I / 2) ^ (3 * m + 2 + 1) = 0 := by
    have hP : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, pow_mul, pow_mul, h1, h2,
      pow_add (-1 : ℂ) (3 * m), pow_mul (-1 : ℂ), neg_pow I, pow_succ (-1 : ℂ) m]
    linear_combination (-I ^ (m + 1)) * hP
  rw [integral_cuspoidContour_one_moment, hμ, zero_mul, zero_pow two_ne_zero, mul_zero]

end EllipticUmbilicAxis

/-- DLMF 36.2.28 (§36.2(iv), Berry–Howls): for `z ≥ 0`,
`Ψ^{(E)}(0, 0, z) = conj Ψ^{(E)}(0, 0, -z) = 2π√(πz/27) exp(2iz³/27) (J_{-1/6}(2z³/27)
+ i J_{1/6}(2z³/27))`. The first equality is 36.2.24. At `z = 0` the right side is read as its
limit `Ψ^{(E)}(0)`, so the Bessel form is stated for `z > 0`. -/
@[dlmf 36.2.E28]
theorem ellipticUmbilicIntegral_axis {z : ℝ} (hz : 0 < z) :
    ellipticUmbilicIntegral 0 0 z = 2 * π * (Real.sqrt (π * z / 27) : ℂ) *
      exp (2 / 27 * I * (z : ℂ) ^ 3) * (Complex.besselJ (-1 / 6) (2 / 27 * (z : ℂ) ^ 3) +
        I * Complex.besselJ (1 / 6) (2 / 27 * (z : ℂ) ^ 3)) := by
  rw [ellipticUmbilicAxis_bessel_eq_kummerM hz, ellipticUmbilicIntegral_axis_eq_kummerM]

/-- DLMF 36.2.29 (§36.2(iv), Berry–Howls): for real `z`, `Ψ^{(H)}(0, 0, z)` equals
`conj Ψ^{(H)}(0, 0, -z) = (2^{1/3}/√3) exp(iz³/27) Ψ^{(E)}(0, 0, -z/2^{2/3})`. The first
equality is 36.2.24. -/
@[dlmf 36.2.E29]
theorem hyperbolicUmbilicIntegral_axis (z : ℝ) :
    hyperbolicUmbilicIntegral 0 0 z = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) *
      exp (I * (z : ℂ) ^ 3 / 27) * ellipticUmbilicIntegral 0 0 (-z / (2 : ℝ) ^ (2 / 3 : ℝ)) := by
  have hne : ∀ (c : ℝ), 0 < c → ∀ k : ℕ, (c : ℂ) ≠ -k := fun c hc k h => by
    have := congrArg Complex.re h
    simp only [ofReal_re, neg_re, natCast_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hc₁ : ∀ k : ℕ, (2 / 3 : ℂ) ≠ -k := fun k => by
    convert hne (2 / 3) (by norm_num) k using 1; push_cast; ring
  have hc₂ : ∀ k : ℕ, (4 / 3 : ℂ) ≠ -k := fun k => by
    convert hne (4 / 3) (by norm_num) k using 1; push_cast; ring
  have hM₁ := (DLMF.Confluent.hasFPowerSeriesOnBall_kummerM (a := 1 / 3) hc₁).hasSum_mul_pow
    (z := I * (z : ℂ) ^ 3 / 27) (by simp)
  have hM₂ := (DLMF.Confluent.hasFPowerSeriesOnBall_kummerM (a := 2 / 3) hc₂).hasSum_mul_pow
    (z := I * (z : ℂ) ^ 3 / 27) (by simp)
  rw [(hasSum_hyperbolicUmbilicIntegral_axis z).unique (hasSum_of_mod_three
    (((hM₁.mul_left ((2 * π * Real.sqrt π / 3 / Real.Gamma (5 / 6) : ℝ) : ℂ)).mul_left
      ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) / (Real.sqrt 3 : ℂ))).congr_fun
        fun m => hyperbolicUmbilicAxis_term_three_mul z m)
    ((hM₂.mul_left _).congr_fun fun m => hyperbolicUmbilicAxis_term_three_mul_add_one z m)
    fun m => hyperbolicUmbilicAxis_term_three_mul_add_two z m),
    ellipticUmbilicIntegral_axis_eq_kummerM]
  have hb : (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = 4 := by
    rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hb0 : (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hv : 2 * I * (2 / 27 * (((-z / (2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) : ℂ)) ^ 3) =
      -(I * (z : ℂ) ^ 3 / 27) := by
    push_cast
    field_simp
    linear_combination ((z : ℂ) ^ 3) * hb
  rw [hv, DLMF.Confluent.kummerM_kummer_transform (a := 1 / 3) hc₁,
    DLMF.Confluent.kummerM_kummer_transform (a := 2 / 3) hc₂,
    show (2 / 3 : ℂ) - 1 / 3 = 1 / 3 by ring, show (4 / 3 : ℂ) - 2 / 3 = 2 / 3 by ring]
  ring

end DLMF.CoalescingSaddles

end
