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
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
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
  set θ : Fin 3 → ℝ := ![-π / 3, π / 3, π] with hθ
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

/-- DLMF 36.2.28 (§36.2(iv), Berry–Howls): for `z ≥ 0`,
`Ψ^{(E)}(0, 0, z) = conj Ψ^{(E)}(0, 0, -z) = 2π√(πz/27) exp(2iz³/27) (J_{-1/6}(2z³/27)
+ i J_{1/6}(2z³/27))`. The first equality is 36.2.24. At `z = 0` the right side is read as its
limit `Ψ^{(E)}(0)`, so the Bessel form is stated for `z > 0`. -/
@[dlmf 36.2.E28]
theorem ellipticUmbilicIntegral_axis {z : ℝ} (hz : 0 < z) :
    ellipticUmbilicIntegral 0 0 z = 2 * π * (Real.sqrt (π * z / 27) : ℂ) *
      exp (2 / 27 * I * (z : ℂ) ^ 3) * (Complex.besselJ (-1 / 6) (2 / 27 * (z : ℂ) ^ 3) +
        I * Complex.besselJ (1 / 6) (2 / 27 * (z : ℂ) ^ 3)) := by
  sorry

/-- DLMF 36.2.29 (§36.2(iv), Berry–Howls): for real `z`, `Ψ^{(H)}(0, 0, z)` equals
`conj Ψ^{(H)}(0, 0, -z) = (2^{1/3}/√3) exp(iz³/27) Ψ^{(E)}(0, 0, -z/2^{2/3})`. The first
equality is 36.2.24. -/
@[dlmf 36.2.E29]
theorem hyperbolicUmbilicIntegral_axis (z : ℝ) :
    hyperbolicUmbilicIntegral 0 0 z = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) *
      exp (I * (z : ℂ) ^ 3 / 27) * ellipticUmbilicIntegral 0 0 (-z / (2 : ℝ) ^ (2 / 3 : ℝ)) := by
  sorry

end DLMF.CoalescingSaddles

end
