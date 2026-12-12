/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.Asymptotics.Basic
import DLMF.Legendre.Conical
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMF.Bessel.KIntegrals
import DLMFMathlib.Analysis.Asymptotics.ShiftedPowerLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import DLMFMathlib.MeasureTheory.Integral.WeightedTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Uniform large-degree asymptotics of the conical function of the second kind

Reflecting the Mehler–Dirichlet integral gives a truncated Laplace kernel with the same leading
weight as the modified Bessel function `K`. Bounding the missing tail, the second exponential,
and the cosine-kernel distortion by a first moment gives the uniform estimate in DLMF 14.20.16.
-/

public noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Legendre

open DLMF.Bessel

namespace ConicalSecondKind

/-- Normalization of the Mehler integral for conical P. -/
private def mehlerFactor (μ θ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin θ ^ (-μ) / (Real.sqrt π * Real.Gamma (μ + 1 / 2))

/-- Scale of the shifted-power Laplace comparison integral. -/
private def laplaceFactor (μ θ : ℝ) : ℝ :=
  (π / 2) * mehlerFactor μ θ * (Real.sin θ / (2 * θ)) ^ (μ - 1 / 2)

/-- Shifted-power weight times a decaying exponential. -/
private def laplaceKernel (μ τ θ r : ℝ) : ℝ :=
  Real.shiftedPowerWeight (μ - 1 / 2) (2 * θ) r * Real.exp (-(τ * r))

/-- Positivity of the Laplace kernel on the open ray. -/
private theorem laplaceKernel_pos (μ τ : ℝ) {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) :
    0 < laplaceKernel μ τ θ r :=
  mul_pos (Real.shiftedPowerWeight_pos _ (by positivity) hr) (Real.exp_pos _)

/-- Positivity of the comparison scale. -/
private theorem laplaceFactor_pos {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hθπ : θ < π) :
    0 < laplaceFactor μ θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hG : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  unfold laplaceFactor mehlerFactor
  positivity

/-- Real integral formula for the first-kind conical function. -/
private theorem conicalP_eq_real_integral {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ)
    (hθπ : θ < π) :
    conicalP τ μ (Real.cos θ) = Complex.ofReal (mehlerFactor μ θ * ∫ t in (0 : ℝ)..θ,
      Real.cosh (τ * t) * (Real.cos t - Real.cos θ) ^ (μ - 1 / 2)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hm : (-(μ : ℂ)).re < 1 / 2 := by rw [Complex.neg_re, Complex.ofReal_re]; linarith
  rw [conicalP_def, ferrersP_mehler_dirichlet hm _ hθ hθπ, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hs.le,
    show 1 / 2 - ((-μ : ℝ) : ℂ) = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, mehlerFactor, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_Ioo_of_le hθ.le fun t ht => ?_
  have hb : 0 ≤ Real.cos t - Real.cos θ := (sub_pos.mpr
    (Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le hθπ.le ht.2)).le
  rw [show ((-1 / 2 + Complex.I * τ : ℂ) + 1 / 2) * t = ((τ * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sub,
    show ((-μ : ℝ) : ℂ) + 1 / 2 = ((-μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hb, ← Complex.ofReal_div, Complex.ofReal_inj,
    div_eq_mul_inv, ← Real.rpow_neg hb, show -(-μ + 1 / 2) = μ - 1 / 2 by ring]

/-- Simplify the scale of the Laplace representation. -/
private theorem laplaceFactor_eq {μ θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) :
    (Real.sqrt π * (2 * θ) ^ (-μ) / Real.Gamma (μ + 1 / 2)) *
      Real.sqrt (θ / Real.sin θ) = laplaceFactor μ θ := by
  let k := 2 * θ
  let s := Real.sin θ
  have hk : 0 < k := by unfold k; positivity
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hA : (π / 2) * (Real.sqrt 2 / Real.sqrt π) = Real.sqrt π / Real.sqrt 2 := by
    have hπ2 := Real.sq_sqrt Real.pi_pos.le
    have h22 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hπ, h2]
    nlinarith only [hπ2, h22]
  have hS : s ^ (-μ) * s ^ (μ - 1 / 2) = (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_add hs, show -μ + (μ - 1 / 2) = -(1 / 2) by ring,
      Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have hk' : (k ^ (μ - 1 / 2))⁻¹ = k ^ (-μ) * (Real.sqrt 2 * Real.sqrt θ) := by
    rw [← Real.rpow_neg hk.le, show -(μ - 1 / 2) = -μ + 1 / 2 by ring,
      Real.rpow_add hk, ← Real.sqrt_eq_rpow, show k = 2 * θ from rfl, Real.sqrt_mul (by norm_num)]
  unfold laplaceFactor mehlerFactor
  change _ = (π / 2) * (Real.sqrt 2 * s ^ (-μ) / (Real.sqrt π * Real.Gamma (μ + 1 / 2))) *
    (s / k) ^ (μ - 1 / 2)
  rw [Real.div_rpow hs.le hk.le, Real.sqrt_div hθ.le]
  calc
    _ = _ := by
      symm
      calc
        _ = ((π / 2) * (Real.sqrt 2 / Real.sqrt π)) *
            (s ^ (-μ) * s ^ (μ - 1 / 2)) * (k ^ (μ - 1 / 2))⁻¹ /
              Real.Gamma (μ + 1 / 2) := by ring
        _ = _ := by
          rw [hA, hS, hk']
          change Real.sqrt π / Real.sqrt 2 * (Real.sqrt s)⁻¹ *
              (k ^ (-μ) * (Real.sqrt 2 * Real.sqrt θ)) / Real.Gamma (μ + 1 / 2) =
            (Real.sqrt π * k ^ (-μ) / Real.Gamma (μ + 1 / 2)) * (Real.sqrt θ / Real.sqrt s)
          field_simp [h2, (Real.sqrt_pos.mpr hs).ne']

/-- Bessel K as a scaled Laplace integral. -/
private theorem besselK_eq_laplaceFactor {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hθπ : θ < π) :
    (τ : ℂ) ^ (-(μ : ℂ)) * (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) *
      DLMF.Bessel.besselK μ (τ * θ) =
      Complex.ofReal (laplaceFactor μ θ * Real.exp (-(τ * θ)) *
        ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hφ : (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (θ / Real.sin θ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg hθ.le hs.le)]
  rw [← Complex.ofReal_mul,
    besselK_eq_shiftedPower_laplace_integral (by linarith : -1 / 2 < μ) hτ hθ,
    hφ, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hτ.le]
  simp only [← Complex.ofReal_mul, Complex.ofReal_inj]
  have he : τ ^ (-μ) * (τ / (2 * θ)) ^ μ = (2 * θ) ^ (-μ) := by
    have hb : 0 < 2 * θ := by positivity
    rw [Real.div_rpow hτ.le hb.le, Real.rpow_neg hτ.le, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ _).ne', one_mul, Real.rpow_neg hb.le]
  rw [← laplaceFactor_eq hθ hθπ, ← he]
  change _ = _ * (∫ r in Ioi (0 : ℝ), Real.shiftedPowerWeight (μ - 1 / 2) (2 * θ) r *
    Real.exp (-(τ * r)))
  ring

/-- Weight combining the two exponentials of a hyperbolic cosine. -/
private def foldedExponential (τ u r : ℝ) : ℝ :=
  1 + Real.exp (-(2 * τ * (u - r)))

/-- Separate the exponential decay from a shifted hyperbolic cosine. -/
private theorem exp_mul_cosh_sub_eq (τ b u r : ℝ) :
    Real.exp (-(τ * b)) * Real.cosh (τ * (u - r)) =
      (1 / 2) * Real.exp (-(τ * (b - u))) *
        (Real.exp (-(τ * r)) * foldedExponential τ u r) := by
  unfold foldedExponential
  rw [Real.cosh_eq]
  calc
    _ = (Real.exp (-(τ * b)) * Real.exp (τ * (u - r)) +
          Real.exp (-(τ * b)) * Real.exp (-(τ * (u - r)))) / 2 := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, mul_add, mul_one,
        show -(τ * b) + τ * (u - r) = -(τ * (b - u)) + -(τ * r) by ring,
        show -(τ * b) + -(τ * (u - r)) =
          -(τ * (b - u)) + -(τ * r) + -(2 * τ * (u - r)) by ring,
        Real.exp_add (-(τ * (b - u))) (-(τ * r)),
        Real.exp_add (-(τ * (b - u)) + -(τ * r)) (-(2 * τ * (u - r))),
        Real.exp_add (-(τ * (b - u))) (-(τ * r))]
      ring

/-- Real integral formula after exponential normalization of conical P. -/
private theorem scaled_conicalP_eq_real_integral {μ τ u b : ℝ} (hμ : 0 ≤ μ) (hu : 0 < u)
    (huπ : u < π) :
    (π : ℂ) * (Real.exp (-(τ * b)) : ℂ) * conicalP τ μ (Real.cos u) =
      Complex.ofReal (π / 2 * mehlerFactor μ u * Real.exp (-(τ * (b - u))) *
        ∫ r in (0 : ℝ)..u, (Real.cos (u - r) - Real.cos u) ^ (μ - 1 / 2) *
          Real.exp (-(τ * r)) * foldedExponential τ u r) := by
  let a := μ - 1 / 2
  let F (t : ℝ) := Real.cosh (τ * t) * (Real.cos t - Real.cos u) ^ a
  have h := conicalP_eq_real_integral (τ := τ) hμ hu huπ
  change conicalP τ μ (Real.cos u) = (↑(mehlerFactor μ u * ∫ t in (0 : ℝ)..u, F t) : ℂ) at h
  rw [h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  have he := intervalIntegral.integral_comp_sub_left F (a := (0 : ℝ)) (b := u) u
  rw [sub_self, sub_zero] at he
  rw [← he]
  calc
    _ = ∫ r in (0 : ℝ)..u, (π * Real.exp (-(τ * b)) * mehlerFactor μ u) * F (u - r) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_Ioo_of_le hu.le fun r _ => ?_
      unfold F
      calc
        _ = (π * mehlerFactor μ u) * (Real.cos (u - r) - Real.cos u) ^ a *
            (Real.exp (-(τ * b)) * Real.cosh (τ * (u - r))) := by ring
        _ = _ := by rw [exp_mul_cosh_sub_eq]; ring

/-- Corrected Laplace integrand for the reflected angle. -/
private def reflectedKernel (μ τ θ r : ℝ) : ℝ :=
  laplaceKernel μ τ θ r * Real.sincPowerRatio (μ - 1 / 2) θ r *
    foldedExponential τ (π - θ) r

/-- Corrected integrand on the interval for the original angle. -/
private def directKernel (μ τ θ r : ℝ) : ℝ :=
  (r * (2 * θ - r)) ^ (μ - 1 / 2) * Real.exp (-(τ * r)) *
    Real.sincPowerRatio (μ - 1 / 2) θ (-r) * foldedExponential τ θ r

/-- Integral representation at the reflected angle after scaling. -/
private theorem scaled_conicalP_reflected {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hθπ : θ < π) :
    (π : ℂ) * (Real.exp (-(τ * π)) : ℂ) * conicalP τ μ (-Real.cos θ) =
      Complex.ofReal (laplaceFactor μ θ * Real.exp (-(τ * θ)) *
        ∫ r in (0 : ℝ)..(π - θ), reflectedKernel μ τ θ r) := by
  let L := π - θ
  let a := μ - 1 / 2
  have hL : 0 < L := sub_pos.mpr hθπ
  have hLπ : L < π := by unfold L; linarith
  rw [← Real.cos_pi_sub, scaled_conicalP_eq_real_integral hμ hL hLπ,
    show π - L = θ by unfold L; ring, mehlerFactor,
    show Real.sin L = Real.sin θ from Real.sin_pi_sub θ,
    laplaceFactor, mehlerFactor, Complex.ofReal_inj]
  let C := (π / 2) * (Real.sqrt 2 * Real.sin θ ^ (-μ) / (Real.sqrt π * Real.Gamma (μ + 1 / 2)))
  change C * Real.exp (-(τ * θ)) * _ = C * (Real.sin θ / (2 * θ)) ^ a * Real.exp (-(τ * θ)) * _
  have hk : (∫ r in (0 : ℝ)..L, (Real.cos (L - r) - Real.cos L) ^ a *
      Real.exp (-(τ * r)) * foldedExponential τ L r) =
      (Real.sin θ / (2 * θ)) ^ a * ∫ r in (0 : ℝ)..L, reflectedKernel μ τ θ r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hL.le fun r hr => ?_
    have hc : Real.cos (L - r) - Real.cos L = Real.cos θ - Real.cos (θ + r) := by
      rw [show L - r = π - (θ + r) by unfold L; ring, Real.cos_pi_sub,
        show Real.cos L = -Real.cos θ from Real.cos_pi_sub θ]
      ring
    have hp : 0 < Real.cos θ - Real.cos (θ + r) := sub_pos.mpr
      (Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (by linarith [hr.2]) (by linarith [hr.1]))
    rw [hc, ← abs_of_pos hp,
      Real.abs_cos_sub_cos_rpow_eq a hθ hθπ (by linarith [hr.1]) hr.2 hr.1.ne',
      abs_of_pos hr.1, reflectedKernel, laplaceKernel, Real.shiftedPowerWeight]
    ring
  rw [hk]
  ring

/-- Integral representation at the original angle after scaling. -/
private theorem scaled_conicalP_direct {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hθπ : θ < π) :
    (π : ℂ) * ((Real.exp (-(τ * π))) ^ 2 : ℝ) * conicalP τ μ (Real.cos θ) =
      Complex.ofReal (laplaceFactor μ θ * Real.exp (-(τ * θ)) *
        (Real.exp (-(2 * τ * (π - θ))) * ∫ r in (0 : ℝ)..θ, directKernel μ τ θ r)) := by
  let a := μ - 1 / 2
  have he : Real.exp (-(τ * π)) ^ 2 = Real.exp (-(τ * (2 * π))) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, scaled_conicalP_eq_real_integral hμ hθ hθπ, laplaceFactor, Complex.ofReal_inj,
    show -(τ * (2 * π - θ)) = -(τ * θ) + -(2 * τ * (π - θ)) by ring, Real.exp_add]
  let C := (π / 2) * mehlerFactor μ θ
  let P := (Real.sin θ / (2 * θ)) ^ a
  let E := Real.exp (-(τ * θ))
  let Z := Real.exp (-(2 * τ * (π - θ)))
  change C * (E * Z) * _ = C * P * E * (Z * _)
  have hk : (∫ r in (0 : ℝ)..θ, (Real.cos (θ - r) - Real.cos θ) ^ a *
      Real.exp (-(τ * r)) * foldedExponential τ θ r) =
      P * ∫ r in (0 : ℝ)..θ, directKernel μ τ θ r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hθ.le fun r hr => ?_
    have hp : Real.cos (θ - r) - Real.cos θ > 0 := sub_pos.mpr
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hr.2]) hθπ.le (by linarith [hr.1]))
    have hK := Real.abs_cos_sub_cos_rpow_eq a hθ hθπ
      (show -θ < -r by linarith [hr.2]) (show -r < π - θ by linarith [hr.1])
      (neg_ne_zero.mpr hr.1.ne')
    rw [show θ + -r = θ - r by ring, abs_neg, abs_of_pos hr.1,
      show 2 * θ + -r = 2 * θ - r by ring, abs_sub_comm, abs_of_pos hp] at hK
    rw [hK, directKernel]
    ring
  rw [hk]
  ring

/-- Common denominator of the scaled connection coefficients. -/
private def connectionDenom (μ τ : ℝ) : ℝ :=
  1 + 2 * (1 - 2 * Real.sin (μ * π) ^ 2) * Real.exp (-(τ * π)) ^ 2 +
    Real.exp (-(τ * π)) ^ 4

/-- Coefficient of the reflected first-kind term. -/
private def reflectedCoefficient (μ τ : ℝ) : ℝ :=
  (1 + (1 - 2 * Real.sin (μ * π) ^ 2) * Real.exp (-(τ * π)) ^ 2) / connectionDenom μ τ

/-- Coefficient of the direct first-kind term. -/
private def directCoefficient (μ τ : ℝ) : ℝ :=
  Real.sin (μ * π) * (1 - Real.exp (-(τ * π)) ^ 2) / connectionDenom μ τ

/-- Rewrite the connection coefficients using decaying exponentials. -/
private theorem conical_connection_coefficients_eq (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let E := Real.exp (-(τ * π))
    let S := Real.sin (μ * π)
    let C := Real.cos (μ * π)
    let denom := 2 * (Real.cosh (τ * π)^2 - S^2)
    π * E * S * Real.sinh (τ * π) / denom = directCoefficient μ τ * (π * E^2) ∧
      π * (E * C^2 + Real.sinh (τ * π)) / denom = reflectedCoefficient μ τ * (π * E) := by
  let E := Real.exp (-(τ * π))
  let S := Real.sin (μ * π)
  let C := Real.cos (μ * π)
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have hEp : Real.exp (τ * π) = E⁻¹ := by unfold E; rw [Real.exp_neg, inv_inv]
  have hCosh : Real.cosh (τ * π) = (E⁻¹ + E) / 2 := by
    rw [Real.cosh_eq, hEp]
  have hSinh : Real.sinh (τ * π) = (E⁻¹ - E) / 2 := by
    rw [Real.sinh_eq, hEp]
  have hD : 2 * (Real.cosh (τ * π)^2 - S^2) = connectionDenom μ τ / (2 * E^2) := by
    rw [hCosh]
    change _ = (1 + 2 * (1 - 2 * S^2) * E^2 + E^4) / (2 * E^2)
    field_simp [hE]
    ring
  have h₁ : E * S * Real.sinh (τ * π) = S * (1 - E^2) / 2 := by
    rw [hSinh]
    field_simp [hE]
  have h₂ : E * C^2 + Real.sinh (τ * π) = (1 + (1 - 2 * S^2) * E^2) / (2 * E) := by
    rw [hSinh]
    have hp : C^2 + S^2 = 1 := Real.cos_sq_add_sin_sq _
    field_simp [hE]
    linear_combination 2 * E^2 * hp
  have hDpos : 0 < connectionDenom μ τ := by
    have hS : S ^ 2 ≤ (1 : ℝ)^2 := sq_le_sq.mpr (by
      simpa only [abs_one] using Real.abs_sin_le_one (μ * π))
    have hp := Real.cosh_sq_sub_sinh_sq (τ * π)
    have hSh := Real.sinh_pos_iff.mpr (mul_pos hτ Real.pi_pos)
    have hpos : 0 < 2 * (Real.cosh (τ * π)^2 - S^2) := by
      nlinarith [sq_pos_of_pos hSh]
    rw [hD] at hpos
    exact (div_pos_iff_of_pos_right (mul_pos two_pos (sq_pos_of_ne_zero hE))).mp hpos
  have hd : π * E * S * Real.sinh (τ * π) / (2 * (Real.cosh (τ * π)^2 - S^2)) =
      directCoefficient μ τ * (π * E^2) := by
    rw [show π * E * S * Real.sinh (τ * π) = π * (E * S * Real.sinh (τ * π)) by ring,
      h₁, hD, directCoefficient]
    change _ = (S * (1 - E^2) / connectionDenom μ τ) * (π * E^2)
    field_simp [hE, hDpos.ne']
  have hr : π * (E * C^2 + Real.sinh (τ * π)) / (2 * (Real.cosh (τ * π)^2 - S^2)) =
      reflectedCoefficient μ τ * (π * E) := by
    rw [h₂, hD, reflectedCoefficient]
    change _ = ((1 + (1 - 2 * S^2) * E^2) / connectionDenom μ τ) * (π * E)
    field_simp [hE, hDpos.ne']
  exact ⟨hd, hr⟩

/-- Scaled connection formula for the normalized second-kind conical function. -/
private theorem conicalQHat_connection_rescaled {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hθπ : θ < π) :
    conicalQHat τ μ (Real.cos θ) =
      (directCoefficient μ τ : ℂ) *
        ((π : ℂ) * ((Real.exp (-(τ * π))) ^ 2 : ℝ) * conicalP τ μ (Real.cos θ)) +
      (reflectedCoefficient μ τ : ℂ) *
        ((π : ℂ) * (Real.exp (-(τ * π)) : ℂ) * conicalP τ μ (-Real.cos θ)) := by
  obtain ⟨hd, hr⟩ := conical_connection_coefficients_eq μ hτ
  have hx : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le le_rfl hθπ
    · simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ
  rw [conicalQHat_connection hμ (Or.inl hτ.ne') hx]
  have hd' := congrArg Complex.ofReal hd
  have hr' := congrArg Complex.ofReal hr
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_ofNat] at hd' hr'
  simp only [neg_mul]
  rw [hd', hr', Complex.ofReal_pow]
  ring

/-- Bounds on the angular arguments of the sinc factors. -/
private theorem cos_sinc_arguments_le {θ δ r : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδπ : δ < π)
    (hθδ : θ ≤ π - δ) (hr : r ∈ Icc (-θ) (π - θ)) :
    |θ| ≤ π - δ / 2 ∧ |θ + r / 2| ≤ π - δ / 2 ∧ |r / 2| ≤ π - δ / 2 := by
  have hθ₁ : |θ| = θ := abs_of_pos hθ
  rw [hθ₁, abs_le, abs_le]
  constructor
  · linarith
  constructor <;> constructor <;> linarith [hr.1, hr.2, Real.pi_pos]

/-- Continuity of the correction on admissible subsets. -/
private theorem continuousOn_distortion_of_subset {a θ δ l r : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ)
    (hsub : Icc l r ⊆ Icc (-θ) (π - θ)) : ContinuousOn (Real.sincPowerRatio a θ) (Icc l r) :=
  Real.continuousOn_sincPowerRatio a θ (show π - δ / 2 < π by linarith)
    (fun t ht => abs_le.mp (cos_sinc_arguments_le hθ hδ hδπ hθδ (hsub ht)).2.1)
    (fun t ht => abs_le.mp (cos_sinc_arguments_le hθ hδ hδπ hθδ (hsub ht)).2.2)

/-- Bounds for the sinc correction and its error. -/
private theorem distortion_estimates {a B θ δ r : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ) (hB : 0 ≤ B)
    (h : ∀ {θ r : ℝ}, |θ| ≤ π - δ / 2 → |θ + r / 2| ≤ π - δ / 2 → |r / 2| ≤ π - δ / 2 →
      |Real.sincPowerRatio a θ r - 1| ≤ B * |r|) (hr : r ∈ Icc (-θ) (π - θ)) :
    0 ≤ Real.sincPowerRatio a θ r ∧ |Real.sincPowerRatio a θ r - 1| ≤ B * |r| ∧
      Real.sincPowerRatio a θ r ≤ 1 + B * π := by
  obtain ⟨h₁, h₂, h₃⟩ := cos_sinc_arguments_le hθ hδ hδπ hθδ hr
  have h₄ : |r| ≤ π := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have he := h h₁ h₂ h₃
  refine ⟨Real.sincPowerRatio_nonneg a (by linarith : π - δ / 2 < π) h₁ h₂ h₃, he, ?_⟩
  have h₅ := (le_abs_self (Real.sincPowerRatio a θ r - 1)).trans
    (he.trans (mul_le_mul_of_nonneg_left h₄ hB))
  linarith

/-- Integrability of the Laplace kernel and its first moment. -/
private theorem integrableOn_laplaceKernel_and_moment {μ τ θ : ℝ} (hμ : 0 ≤ μ)
    (hτ : 0 < τ) (hθ : 0 < θ) :
    IntegrableOn (laplaceKernel μ τ θ) (Ioi 0) ∧
      IntegrableOn (fun r => r * laplaceKernel μ τ θ r) (Ioi 0) := by
  let a := μ - 1 / 2
  have ha : -1 < a := by unfold a; linarith
  have hb : 0 < 2 * θ := by positivity
  constructor
  · change IntegrableOn (fun t => Real.shiftedPowerWeight a (2 * θ) t * Real.exp (-(τ * t))) (Ioi 0)
    simpa only [Real.rpow_zero, one_mul] using
      Real.integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (b := 2 * θ) (q := 0)
        (by rwa [add_zero] : -1 < a + 0) hb hτ
  · simpa only [laplaceKernel, Real.rpow_one, mul_assoc] using
      Real.integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (b := 2 * θ) (q := 1)
        (by linarith : -1 < a + 1) hb hτ

/-- Strict positivity of the Laplace comparison integral. -/
private theorem integral_laplaceKernel_pos {μ τ θ : ℝ} (hμ : 0 ≤ μ)
    (hτ : 0 < τ) (hθ : 0 < θ) : 0 < ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r := by
  have hI := (integrableOn_laplaceKernel_and_moment hμ hτ hθ).1
  have hI' : IntervalIntegrable (laplaceKernel μ τ θ) volume 0 1 :=
    intervalIntegrable_of_integrableOn_Ioi zero_le_one hI
  have hP := intervalIntegral.intervalIntegral_pos_of_pos_on hI'
    (fun r hr => laplaceKernel_pos μ τ hθ hr.1) zero_lt_one
  rw [intervalIntegral.integral_of_le zero_le_one] at hP
  refine hP.trans_le (setIntegral_mono_set hI ?_ (Eventually.of_forall Ioc_subset_Ioi_self))
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  exact (laplaceKernel_pos μ τ hθ hr).le

/-- First moment estimate relative to the Laplace integral. -/
private theorem laplaceKernel_first_moment_le {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) :
    (∫ r in Ioi (0 : ℝ), r * laplaceKernel μ τ θ r) ≤
      (4 * 4 ^ |μ - 1 / 2| / τ) * ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r := by
  simpa only [laplaceKernel, mul_assoc] using
    Real.integral_shiftedPowerWeight_first_moment_le (a := μ - 1 / 2) (b := 2 * θ)
      (by linarith) (by positivity) hτ

/-- Bound the error from replacing the combined exponential weight by one. -/
private theorem foldedExponential_sub_one_le {τ L r : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hr : r ∈ Ioo (0 : ℝ) L) :
    0 ≤ foldedExponential τ L r - 1 ∧
      foldedExponential τ L r - 1 ≤ Real.exp (-(τ * L)) + 2 * r / L := by
  rw [foldedExponential, add_sub_cancel_left]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rcases le_total r (L / 2) with h | h
  · have hh : -(2 * τ * (L - r)) ≤ -(τ * L) := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr h)]
    exact (Real.exp_le_exp.mpr hh).trans
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg two_pos.le hr.1.le) hL.le))
  · have hh : (1 : ℝ) ≤ 2 * r / L := (le_div_iff₀ hL).mpr (by linarith)
    have he : Real.exp (-(2 * τ * (L - r))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.2])
    exact he.trans (hh.trans (le_add_of_nonneg_left (Real.exp_pos _).le))

/-- Control the initial part of the reflected integral error. -/
private theorem reflected_initialSegment_error {μ τ θ δ B : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ) (hB : 0 ≤ B)
    (hb : ∀ {θ r : ℝ}, |θ| ≤ π - δ / 2 → |θ + r / 2| ≤ π - δ / 2 → |r / 2| ≤ π - δ / 2 →
      |Real.sincPowerRatio (μ - 1 / 2) θ r - 1| ≤ B * |r|) :
    let L := π - θ
    let A := 1 + B * π
    let Z := Real.exp (-(τ * L))
    let F := laplaceKernel μ τ θ
    |(∫ r in (0 : ℝ)..L, reflectedKernel μ τ θ r) - ∫ r in (0 : ℝ)..L, F r| ≤
      (B + 2 * A / L) * (∫ r in Ioi (0 : ℝ), r * F r) + A * Z * ∫ r in Ioi (0 : ℝ), F r := by
  let a := μ - 1 / 2
  let F := laplaceKernel μ τ θ
  let G := reflectedKernel μ τ θ
  let L := π - θ
  let A := 1 + B * π
  let Z := Real.exp (-(τ * L))
  have hL : 0 < L := hδ.trans_le (by unfold L; linarith)
  have hA : 0 ≤ A := by unfold A; positivity
  have hF (t : ℝ) (ht : 0 < t) : 0 ≤ F t := (laplaceKernel_pos μ τ hθ ht).le
  obtain ⟨hI, hJ⟩ := integrableOn_laplaceKernel_and_moment hμ hτ hθ
  have hI' := intervalIntegrable_of_integrableOn_Ioi hL.le hI
  have hJ' := intervalIntegrable_of_integrableOn_Ioi hL.le hJ
  have hR : ContinuousOn (Real.sincPowerRatio a θ) (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact continuousOn_distortion_of_subset hθ hδ hδπ hθδ (Icc_subset_Icc (by linarith) le_rfl)
  have hG : IntervalIntegrable G volume 0 L :=
    (hI'.mul_continuousOn hR).mul_continuousOn (by unfold foldedExponential; fun_prop)
  have hc : 0 ≤ B + 2 * A / L := add_nonneg hB (by positivity)
  have hZ : 0 ≤ A * Z := mul_nonneg hA (Real.exp_pos _).le
  change |(∫ t in (0 : ℝ)..L, G t) - ∫ t in (0 : ℝ)..L, F t| ≤ _
  rw [← intervalIntegral.integral_sub hG hI', ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hL.le).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..L, (B + 2 * A / L) * (t * F t) + (A * Z) * F t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hL.le (hG.sub hI').norm
        ((hJ'.const_mul _).add (hI'.const_mul _)) fun t ht => ?_
      obtain ⟨hR₀, hRe, hR₁⟩ := distortion_estimates hθ hδ hδπ hθδ hB hb
        ⟨by linarith [ht.1], ht.2.le⟩
      obtain ⟨hE₀, hE₁⟩ := foldedExponential_sub_one_le hτ hL ht
      let R := Real.sincPowerRatio a θ t
      let E := foldedExponential τ L t
      change |F t * R * E - F t| ≤ _
      rw [show F t * R * E - F t = F t * ((R - 1) + R * (E - 1)) by ring,
        abs_mul, abs_of_nonneg (hF t ht.1)]
      refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (hF t ht.1)).trans ?_
      rw [abs_of_pos ht.1] at hRe
      rw [abs_mul, abs_of_nonneg hR₀, abs_of_nonneg hE₀]
      have hterm : R * (E - 1) ≤ A * (Z + 2 * t / L) :=
        mul_le_mul hR₁ hE₁ hE₀ hA
      exact (mul_le_mul_of_nonneg_left (add_le_add hRe hterm) (hF t ht.1)).trans_eq (by ring)
    _ = (B + 2 * A / L) * (∫ t in (0 : ℝ)..L, t * F t) +
        A * Z * ∫ t in (0 : ℝ)..L, F t := by
      rw [intervalIntegral.integral_add (hJ'.const_mul _) (hI'.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (integral_zero_to_le_integral_Ioi hL.le hJ (fun t ht => mul_nonneg ht.le (hF t ht))) hc)
      (mul_le_mul_of_nonneg_left (integral_zero_to_le_integral_Ioi hL.le hI hF) hZ)

/-- Bound the full reflected integral error. -/
private theorem reflected_kernel_error_bound {μ τ θ δ B : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ) (hB : 0 ≤ B)
    (hb : ∀ {θ r : ℝ}, |θ| ≤ π - δ / 2 → |θ + r / 2| ≤ π - δ / 2 → |r / 2| ≤ π - δ / 2 →
      |Real.sincPowerRatio (μ - 1 / 2) θ r - 1| ≤ B * |r|) :
    let A := 1 + B * π
    let C := (B + (2 * A + 1) / δ) * (4 * 4 ^ |μ - 1 / 2|) + A / δ
    |(∫ r in (0 : ℝ)..(π - θ), reflectedKernel μ τ θ r) -
      ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r| ≤
      (C / τ) * ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r := by
  let F := laplaceKernel μ τ θ
  let G := reflectedKernel μ τ θ
  let L := π - θ
  let A := 1 + B * π
  let Z := Real.exp (-(τ * L))
  let M := 4 * (4 : ℝ) ^ |μ - 1 / 2|
  have hL : 0 < L := hδ.trans_le (by unfold L; linarith)
  have hδL : δ ≤ L := by unfold L; linarith
  have hA : 0 ≤ A := by unfold A; positivity
  have hF (t : ℝ) (ht : 0 < t) : 0 ≤ F t := (laplaceKernel_pos μ τ hθ ht).le
  obtain ⟨hI, hJ⟩ := integrableOn_laplaceKernel_and_moment hμ hτ hθ
  have hbnd := reflected_initialSegment_error hμ hτ hθ hδ hδπ hθδ hB hb
  have ht := integral_Ioi_le_inv_mul_integral_mul hL hI hJ hF
  have ht₀ : 0 ≤ ∫ t in Ioi L, F t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => hF t (hL.trans ht)
  have hJ₀ : 0 ≤ ∫ t in Ioi (0 : ℝ), t * F t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg ht.le (hF t ht)
  have hI₀ : 0 ≤ ∫ t in Ioi (0 : ℝ), F t := (integral_laplaceKernel_pos hμ hτ hθ).le
  have hC : B + 2 * A / L + L⁻¹ ≤ B + (2 * A + 1) / δ := by
    rw [add_assoc, show 2 * A / L + L⁻¹ = (2 * A + 1) / L by ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hδ hδL)
  have hZ' : Z ≤ (τ * δ)⁻¹ := (Real.exp_neg_le_inv (mul_pos hτ hL)).trans
    (inv_anti₀ (mul_pos hτ hδ) (mul_le_mul_of_nonneg_left hδL hτ.le))
  change |(∫ t in (0 : ℝ)..L, G t) - ∫ t in Ioi (0 : ℝ), F t| ≤ _
  have hsplit : (∫ t in Ioi (0 : ℝ), F t) - (∫ t in Ioi L, F t) = ∫ t in (0 : ℝ)..L, F t :=
    intervalIntegral.integral_Ioi_sub_Ioi hI hL.le
  calc
    _ = |((∫ t in (0 : ℝ)..L, G t) - ∫ t in (0 : ℝ)..L, F t) - ∫ t in Ioi L, F t| := by
      congr 1
      rw [← hsplit]
      ring
    _ ≤ |(∫ t in (0 : ℝ)..L, G t) - ∫ t in (0 : ℝ)..L, F t| + ∫ t in Ioi L, F t := by
      simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg ht₀] using
        abs_add_le ((∫ t in (0 : ℝ)..L, G t) - ∫ t in (0 : ℝ)..L, F t) (-(∫ t in Ioi L, F t))
    _ ≤ _ := add_le_add hbnd ht
    _ = (B + 2 * A / L + L⁻¹) * (∫ t in Ioi (0 : ℝ), t * F t) +
        A * Z * ∫ t in Ioi (0 : ℝ), F t := by ring
    _ ≤ (B + (2 * A + 1) / δ) * (M / τ * ∫ t in Ioi (0 : ℝ), F t) +
        A * (τ * δ)⁻¹ * ∫ t in Ioi (0 : ℝ), F t :=
      add_le_add (mul_le_mul hC (laplaceKernel_first_moment_le hμ hτ hθ) hJ₀ (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ' hA) hI₀)
    _ = _ := by dsimp only [A, M, F]; field_simp [hτ.ne', hδ.ne']

/-- Upper estimate for the direct power weight. -/
private theorem direct_weight_le (a : ℝ) {θ r : ℝ} (hθ : 0 < θ) (hr : r ∈ Ioo (0 : ℝ) θ) :
    (r * (2 * θ - r)) ^ a ≤ (3 : ℝ) ^ |a| * Real.shiftedPowerWeight a (2 * θ) r := by
  let x := r * (2 * θ - r)
  let y := r * (2 * θ + r)
  have hx : 0 < x := mul_pos hr.1 (by linarith [hr.2])
  have hy : 0 < y := mul_pos hr.1 (by linarith [hr.1])
  have hxy : x ≤ y := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hr.1.le
  have hyx : (1 / 3) * y ≤ x := by
    change (1 / 3) * (r * (2 * θ + r)) ≤ r * (2 * θ - r)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hr.1.le
  change x ^ a ≤ _ * y ^ a
  rcases le_total 0 a with ha | ha
  · exact (Real.rpow_le_rpow hx.le hxy ha).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hy.le _)
        (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  · have h := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 1 / 3) hy) hyx ha
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) hy.le,
      one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num),
      ← abs_of_nonpos ha] at h
    exact h

/-- Integrability of the direct kernel on its finite interval. -/
private theorem intervalIntegrable_directKernel {μ τ θ δ : ℝ} (hμ : 0 ≤ μ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ) :
    IntervalIntegrable (directKernel μ τ θ) volume 0 θ := by
  let a := μ - 1 / 2
  have hR : ContinuousOn (fun r => Real.sincPowerRatio a θ (-r)) (uIcc 0 θ) := by
    rw [uIcc_of_le hθ.le]
    refine (continuousOn_distortion_of_subset (a := a) hθ hδ hδπ hθδ
      (show Icc (-θ) 0 ⊆ Icc (-θ) (π - θ) from Icc_subset_Icc le_rfl (by linarith))).comp
      (by fun_prop) fun r hr => ⟨neg_le_neg hr.2, neg_nonpos.mpr hr.1⟩
  have hP : ContinuousOn (fun r : ℝ => (2 * θ - r) ^ a) (uIcc 0 θ) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun r hr => Or.inl ?_
    rw [uIcc_of_le hθ.le] at hr
    linarith [hr.2]
  have hleft : IntervalIntegrable (fun r : ℝ => r ^ a) volume 0 θ :=
    intervalIntegral.intervalIntegrable_rpow' (by unfold a; linarith)
  have hC : ContinuousOn (fun r => (2 * θ - r) ^ a * Real.exp (-(τ * r)) *
      Real.sincPowerRatio a θ (-r) * foldedExponential τ θ r) (uIcc 0 θ) := by
    exact ((hP.mul (show ContinuousOn (fun r : ℝ => Real.exp (-(τ * r))) (uIcc 0 θ) by
      fun_prop)).mul hR).mul (by unfold foldedExponential; fun_prop)
  refine (hleft.mul_continuousOn hC).congr_uIoo fun r hr => ?_
  rw [uIoo_of_lt hθ] at hr
  unfold directKernel
  rw [Real.mul_rpow hr.1.le (by linarith [hr.2])]
  change r ^ a * ((2 * θ - r) ^ a * Real.exp (-(τ * r)) * Real.sincPowerRatio a θ (-r) *
    foldedExponential τ θ r) = _
  ring

/-- Two-sided estimates for the direct integral. -/
private theorem integral_directKernel_bounds {μ τ θ δ B : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hδπ : δ < π) (hθδ : θ ≤ π - δ) (hB : 0 ≤ B)
    (hb : ∀ {θ r : ℝ}, |θ| ≤ π - δ / 2 → |θ + r / 2| ≤ π - δ / 2 → |r / 2| ≤ π - δ / 2 →
      |Real.sincPowerRatio (μ - 1 / 2) θ r - 1| ≤ B * |r|) :
    let A := 1 + B * π
    0 ≤ (∫ r in (0 : ℝ)..θ, directKernel μ τ θ r) ∧
      (∫ r in (0 : ℝ)..θ, directKernel μ τ θ r) ≤
        (2 * A * (3 : ℝ) ^ |μ - 1 / 2|) * ∫ r in Ioi (0 : ℝ), laplaceKernel μ τ θ r := by
  let a := μ - 1 / 2
  let A := 1 + B * π
  let F := laplaceKernel μ τ θ
  have hI := (integrableOn_laplaceKernel_and_moment hμ hτ hθ).1
  have hD := intervalIntegrable_directKernel (τ := τ) hμ hθ hδ hδπ hθδ
  have hsub {r : ℝ} (hr : r ∈ Icc 0 θ) : -r ∈ Icc (-θ) (π - θ) :=
    ⟨neg_le_neg hr.2, by linarith [hr.1]⟩
  refine ⟨intervalIntegral.integral_nonneg hθ.le fun r hr => ?_, ?_⟩
  · obtain ⟨hR₀, _, _⟩ := distortion_estimates hθ hδ hδπ hθδ hB hb (hsub hr)
    have he : 0 ≤ foldedExponential τ θ r := by unfold foldedExponential; positivity
    unfold directKernel
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hr.1 (by linarith [hr.2])) _) (Real.exp_pos _).le) hR₀) he
  · have hc : 0 ≤ 2 * A * (3 : ℝ) ^ |a| := by unfold A; positivity
    calc
      _ ≤ ∫ r in (0 : ℝ)..θ, (2 * A * (3 : ℝ) ^ |a|) * F r := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hθ.le hD
          ((intervalIntegrable_of_integrableOn_Ioi hθ.le hI).const_mul _) fun r hr => ?_
        obtain ⟨hR₀, _, hR₁⟩ := distortion_estimates hθ hδ hδπ hθδ hB hb
          (hsub (Ioo_subset_Icc_self hr))
        have hE : foldedExponential τ θ r ≤ 2 := by
          unfold foldedExponential
          have h := Real.exp_le_one_iff.mpr (show -(2 * τ * (θ - r)) ≤ 0 by nlinarith [hr.2])
          linarith
        have he : 0 ≤ foldedExponential τ θ r := by unfold foldedExponential; positivity
        have hA : 0 ≤ A := by unfold A; positivity
        have hw := mul_le_mul_of_nonneg_right (direct_weight_le a hθ hr)
          (Real.exp_pos (-(τ * r))).le
        have hF : 0 ≤ (3 : ℝ) ^ |a| * F r := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (laplaceKernel_pos μ τ hθ hr.1).le
        rw [mul_assoc] at hw
        exact (mul_le_mul (mul_le_mul hw hR₁ hR₀ hF) hE he (mul_nonneg hF hA)).trans_eq (by
          unfold F laplaceKernel A a
          ring)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_zero_to_le_integral_Ioi hθ.le hI
          (fun r hr => (laplaceKernel_pos μ τ hθ hr).le)) hc

/-- Control both scaled connection coefficients. -/
private theorem connection_coefficient_bounds (μ : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) :
    |directCoefficient μ τ| ≤ 2 ∧
      |reflectedCoefficient μ τ| ≤ 2 ∧
      |reflectedCoefficient μ τ - 1| ≤ 4 * Real.exp (-(τ * π)) ^ 2 := by
  let E := Real.exp (-(τ * π))
  let S := Real.sin (μ * π)
  let A := 1 - 2 * S^2
  let D := connectionDenom μ τ
  have hτ' : 0 < τ := one_pos.trans_le hτ
  have hE : 0 < E := Real.exp_pos _
  have he : E ≤ 1 / 2 := by
    have hπ : 1 < π := by linarith [Real.pi_gt_three]
    have h := Real.add_one_le_exp (τ * π)
    rw [show E = (Real.exp (τ * π))⁻¹ by unfold E; rw [Real.exp_neg], inv_le_iff_one_le_mul₀
      (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hτ Real.pi_pos.le]
  have hS : |S| ≤ 1 := Real.abs_sin_le_one _
  have hS2 : S ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq.mpr (by simpa only [abs_one] using hS) : S ^ 2 ≤ (1 : ℝ)^2)
  have hA : |A| ≤ 1 := by rw [abs_le]; unfold A; constructor <;> nlinarith
  have hE2 : E ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (by linarith : 0 ≤ 1 / 2 + E)]
  have hD : 1 / 2 ≤ D := by
    change 1 / 2 ≤ 1 + 2 * A * E^2 + E^4
    have ha := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 (sq_nonneg E)
    nlinarith [sq_nonneg (E^2)]
  have hDp : 0 < D := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hD
  have hDirect : |directCoefficient μ τ| ≤ 2 := by
    change |S * (1 - E^2) / D| ≤ _
    rw [abs_div, abs_of_pos hDp, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - E^2),
      div_le_iff₀ hDp]
    have h := mul_le_mul hS (show 1 - E^2 ≤ 1 by linarith [sq_nonneg E]) (by linarith) zero_le_one
    linarith
  have hError : |reflectedCoefficient μ τ - 1| ≤ 4 * E^2 := by
    change |(1 + A * E^2) / D - 1| ≤ _
    rw [div_sub_one hDp.ne', abs_div, abs_of_pos hDp, div_le_iff₀ hDp]
    have heq : 1 + A * E^2 - D = -(A * E^2) - E^4 := by
      change 1 + A * E^2 - (1 + 2 * A * E^2 + E^4) = _
      ring
    have hp : E^4 ≤ E^2 := by nlinarith [mul_nonneg (sq_nonneg E) (by linarith : 0 ≤ 1 - E^2)]
    rw [heq]
    have ht := abs_add_le (-(A * E^2)) (-(E^4))
    rw [← sub_eq_add_neg, abs_neg, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg E),
      abs_of_nonneg (by positivity : 0 ≤ E^4)] at ht
    have hprod := mul_le_mul_of_nonneg_right hA (sq_nonneg E)
    have hden := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4 * E^2)
    linarith only [ht, hp, hprod, hden]
  refine ⟨hDirect, ?_, hError⟩
  have h := abs_add_le (reflectedCoefficient μ τ - 1) 1
  rw [sub_add_cancel, abs_one] at h
  linarith only [h, hError, hE2]

/-- Express the normalized second-kind function through the two Laplace integrals. -/
private theorem conicalQHat_eq_laplace_combination {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hθπ : θ < π) :
    conicalQHat τ μ (Real.cos θ) = Complex.ofReal (laplaceFactor μ θ * Real.exp (-(τ * θ)) *
      (directCoefficient μ τ * (Real.exp (-(2 * τ * (π - θ))) *
        ∫ r in (0 : ℝ)..θ, directKernel μ τ θ r) +
        reflectedCoefficient μ τ * ∫ r in (0 : ℝ)..(π - θ), reflectedKernel μ τ θ r)) := by
  rw [conicalQHat_connection_rescaled hμ hτ hθ hθπ, scaled_conicalP_direct hμ hθ hθπ,
    scaled_conicalP_reflected hμ hθ hθπ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_inj]
  ring

/-- Estimate the error of the normalized integral combination. -/
private theorem normalized_integral_error {D H Z J₀ J₁ J C₀ C₁ Q : ℝ} (hD : |D| ≤ 2)
    (hH : |H| ≤ 2) (hH' : |H - 1| ≤ 4 * Q) (hZ : 0 ≤ Z) (hZ' : Z ≤ Q) (hJ : 0 < J)
    (h₀ : 0 ≤ J₀) (h₁ : J₀ ≤ C₀ * J) (h₂ : |J₁ - J| ≤ C₁ * J) :
    |(D * (Z * J₀) + H * J₁) / J - 1| ≤ 2 * Q * C₀ + 2 * C₁ + 4 * Q := by
  rw [div_sub_one hJ.ne', abs_div, abs_of_pos hJ]
  apply (div_le_iff₀ hJ).mpr
  have he : D * (Z * J₀) + H * J₁ - J = (D * (Z * J₀) + H * (J₁ - J)) + (H - 1) * J := by ring
  rw [he]
  have hD' : |D * (Z * J₀)| ≤ 2 * (Q * (C₀ * J)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hZ, abs_of_nonneg h₀]
    exact mul_le_mul hD (mul_le_mul hZ' h₁ h₀ (hZ.trans hZ')) (mul_nonneg hZ h₀) (by norm_num)
  have hH₁ : |H * (J₁ - J)| ≤ 2 * (C₁ * J) := by
    rw [abs_mul]
    exact mul_le_mul hH h₂ (abs_nonneg _) (by norm_num)
  have hH₂ : |(H - 1) * J| ≤ (4 * Q) * J := by
    rw [abs_mul, abs_of_pos hJ]
    exact mul_le_mul_of_nonneg_right hH' hJ.le
  refine (abs_add_le ..).trans ?_
  exact (add_le_add ((abs_add_le ..).trans (add_le_add hD' hH₁)) hH₂).trans_eq (by ring)

/-- Comparison bound for the normalized second-kind conical function. -/
private theorem conicalQHat_bound {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C : ℝ, ∀ {τ θ : ℝ}, 1 ≤ τ → 0 < θ → θ ≤ π - δ →
      ‖conicalQHat τ μ (Real.cos θ) / ((τ : ℂ) ^ (-(μ : ℂ)) *
        (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK μ (τ * θ)) - 1‖ ≤ C / τ := by
  let a := μ - 1 / 2
  have hT : 0 < π - δ / 2 := by linarith
  have hTπ : π - δ / 2 < π := by linarith
  obtain ⟨B, hB, hb⟩ := Real.exists_abs_sincPowerRatio_sub_one_le a hT.le hTπ
  let A := 1 + B * π
  let C₀ := 2 * A * (3 : ℝ) ^ |a|
  let C₁ := (B + (2 * A + 1) / δ) * (4 * 4 ^ |a|) + A / δ
  refine ⟨2 * C₀ / δ + 2 * C₁ + 4 / δ, fun {τ θ} hτ hθ hθδ => ?_⟩
  have hτ' := one_pos.trans_le hτ
  have hθπ : θ < π := by linarith
  have hL : 0 < π - θ := sub_pos.mpr hθπ
  have hCo : 0 < laplaceFactor μ θ * Real.exp (-(τ * θ)) :=
    mul_pos (laplaceFactor_pos hμ hθ hθπ) (Real.exp_pos _)
  have hCo' : ((laplaceFactor μ θ * Real.exp (-(τ * θ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hCo.ne'
  have hJ := integral_laplaceKernel_pos hμ hτ' hθ
  obtain ⟨hD, hH, hH'⟩ := connection_coefficient_bounds μ hτ
  obtain ⟨hJD, hJD'⟩ := integral_directKernel_bounds hμ hτ' hθ hδ hδπ hθδ hB.le hb
  have hJR := reflected_kernel_error_bound hμ hτ' hθ hδ hδπ hθδ hB.le hb
  have clone (s : ℝ) (hs : δ ≤ s) : Real.exp (-(τ * s)) ≤ (τ * δ)⁻¹ :=
    (Real.exp_neg_le_inv (mul_pos hτ' (hδ.trans_le hs))).trans
      (inv_anti₀ (mul_pos hτ' hδ) (mul_le_mul_of_nonneg_left hs hτ'.le))
  have hE : Real.exp (-(τ * π)) ^ 2 ≤ (τ * δ)⁻¹ := by
    rw [pow_two, ← Real.exp_add, show -(τ * π) + -(τ * π) = -(τ * (2 * π)) by ring]
    exact clone _ (by linarith [Real.pi_pos])
  have hZ : Real.exp (-(2 * τ * (π - θ))) ≤ (τ * δ)⁻¹ := by
    rw [show -(2 * τ * (π - θ)) = -(τ * (2 * (π - θ))) by ring]
    exact clone _ (by linarith)
  rw [conicalQHat_eq_laplace_combination hμ hτ' hθ hθπ, besselK_eq_laplaceFactor hμ hτ' hθ hθπ,
    Complex.ofReal_mul (laplaceFactor μ θ * Real.exp (-(τ * θ))),
    Complex.ofReal_mul (laplaceFactor μ θ * Real.exp (-(τ * θ))),
    mul_div_mul_left _ _ hCo', ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := normalized_integral_error hD hH (hH'.trans (mul_le_mul_of_nonneg_left hE (by norm_num)))
    (Real.exp_pos _).le hZ hJ hJD hJD' hJR
  refine h.trans_eq ?_
  change 2 * (τ * δ)⁻¹ * C₀ + 2 * (C₁ / τ) + 4 * (τ * δ)⁻¹ = _
  field_simp [hτ'.ne', hδ.ne']

end ConicalSecondKind

/-- DLMF 14.20.16: for fixed `μ ≥ 0` and `0 < δ < π`, `𝖰̂^{-μ}_{-1/2+iτ}(cos θ) = τ^{-μ} (θ/sin
θ)^{1/2} K_μ(τθ) (1 + O(1/τ))` as `τ → ∞`, uniformly for `θ ∈ (0, π-δ]`. -/
@[dlmf 14.20.E16]
theorem conicalQHat_large_tau_uniform {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    (fun p : ℝ × ℝ => conicalQHat p.1 μ
        (Real.cos p.2)/((p.1:ℂ)^(-(μ:ℂ))*(p.2/Real.sin p.2:ℂ)^(1/2:ℂ)*besselK μ (p.1*p.2))-1)
        =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ π-δ}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  obtain ⟨C, hC⟩ := ConicalSecondKind.conicalQHat_bound hμ hδ hδπ
  refine isBigO_iff.mpr ⟨C, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).comap (Prod.fst : ℝ × ℝ → ℝ)] with p hp hθ
  simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (one_pos.le.trans hp),
    div_eq_mul_inv]
    using hC hp hθ.1 hθ.2


end DLMF.Legendre
