/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.UniformCoordinates.InverseCoordinates
public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.ConicalSecondKind
import DLMFMathlib.Analysis.Calculus.DoubleZeroSqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMF.Bessel.PoissonIntegralReal
import DLMFMathlib.Analysis.Asymptotics.TruncatedLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Uniform conical asymptotics and coordinate maps

Uniform asymptotic expansions of the conical functions for large `τ` and for large `μ`
(DLMF 14.20.15–14.20.24), with the coordinates `η(α, x)` and `ρ(β, x)` and their mapping
properties (DLMF §14.20(viii)–(ix)).

## Main definitions

* `conicalAlpha`, `conicalSigma`: `α = μ/τ` and the normalizing factor `σ(μ, τ)` (DLMF 14.20.19,
  14.20.20).
* `ConicalEtaRelation`, `conicalEta`: the relation DLMF 14.20.21 and its positive solution
  `η(α, x)`.
* `conicalBeta`, `conicalRho`: `β = τ/μ` and the variable `ρ(β, x)` (DLMF 14.20.23, 14.20.24).

## Main results

* `conicalP_large_tau_uniform`, `conicalQHat_large_tau_uniform`: DLMF 14.20.15–14.20.16.
* `conicalEta_spec`, `conicalEta_mapping`: `η` solves 14.20.21, and maps `(-1, 1)` bijectively
  and decreasingly onto `(0, ∞)` (DLMF §14.20(viii)).
* `conicalP_two_large_tau_uniform`, `conicalQHat_two_large_tau_uniform`: DLMF 14.20.17–14.20.18.
* `conicalRho_mapping`: the mapping properties of `ρ` (DLMF §14.20(ix)).
* `conicalP_two_large_mu_uniform`: DLMF 14.20.22.

## Implementation notes

The fixed-order first-kind approximation compares the Mehler–Dirichlet integral with the
modified Bessel Poisson integral and bounds their relative difference by a first moment.

The mapping statement for `η` assumes `0 < α`: at `α = 0` the relation is `√η = arccos x`, so
`η → π²` as `x → -1`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

open DLMF.Bessel

namespace ConicalFirstKind

/-! A first-moment estimate for the modified Bessel Poisson kernel controls the relative error
uniformly, including the small-angle regime. -/

/-- Poisson kernel for the first-kind conical comparison. -/
private def poissonKernel (a z u : ℝ) : ℝ :=
  Real.cosh (z * u) * (1 - u ^ 2) ^ a

/-- Integrability of the Poisson kernel for exponents above minus one. -/
private theorem intervalIntegrable_poissonKernel {a z : ℝ} (ha : -1 < a) :
    IntervalIntegrable (poissonKernel a z) volume 0 1 :=
  Real.intervalIntegrable_mul_one_sub_sq_rpow ha (by fun_prop)

/-! Factoring the cosine difference through sinc isolates a distortion that equals one at the
upper endpoint and is uniformly Lipschitz there. -/

/-- Sinc correction in the angular integral. -/
private def distortion (a θ t : ℝ) : ℝ := Real.sincPowerRatio a θ (t - θ)

/-- Continuity of the sinc correction on the angular interval. -/
private theorem continuousOn_distortion (a : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) :
    ContinuousOn (distortion a θ) (Icc 0 θ) := by
  have hC := Real.continuousOn_sincPowerRatio a θ (l := -θ) (r := 0) hθπ
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hθ]⟩)
  exact hC.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Uniform estimate of the deviation of the correction from one. -/
private theorem exists_abs_distortion_sub_one_le (a : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hTπ : T < π) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ ∈ Icc 0 T, ∀ t ∈ Icc 0 θ,
      |distortion a θ t - 1| ≤ B * (θ - t) := by
  obtain ⟨B, hB, h⟩ := Real.exists_abs_sincPowerRatio_sub_one_le a hT hTπ
  refine ⟨B, hB, fun θ hθ t ht => ?_⟩
  have h₁ : |θ| ≤ T := by simpa only [abs_of_nonneg hθ.1] using hθ.2
  have h₂ : |θ + (t - θ) / 2| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2, ht.1, ht.2]
  have h₃ : |(t - θ) / 2| ≤ T := by rw [abs_le]; constructor <;> linarith [hθ.2, ht.1, ht.2]
  simpa only [distortion, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using h h₁ h₂ h₃

/-- Factor the real power of a cosine difference into the model weight and correction. -/
private theorem cos_sub_cos_rpow {a θ u : ℝ} (hθ : 0 < θ) (hθπ : θ < π)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (Real.cos (θ * u) - Real.cos θ) ^ a =
      (θ * Real.sin θ / 2) ^ a * ((1 - u ^ 2) ^ a * distortion a θ (θ * u)) := by
  let r := θ * u - θ
  have ht : 0 < θ * u := mul_pos hθ hu.1
  have htu : θ * u < θ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 hθ
  have hr : r < 0 := sub_neg.mpr htu
  have hc : 0 < Real.cos (θ * u) - Real.cos θ := (sub_pos.mpr
    (Real.cos_lt_cos_of_nonneg_of_le_pi ht.le hθπ.le htu))
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hw : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have he := Real.abs_cos_sub_cos_rpow_eq a hθ hθπ (r := r)
    (by unfold r; linarith) (by unfold r; linarith) hr.ne
  rw [show θ + r = θ * u by unfold r; ring, abs_sub_comm, abs_of_pos hc, abs_of_neg hr,
    show -r * (2 * θ + r) = θ ^ 2 * (1 - u ^ 2) by unfold r; ring,
    Real.mul_rpow (sq_nonneg θ) hw] at he
  rw [he, ← mul_assoc, ← mul_assoc, ← Real.mul_rpow (by positivity) (sq_nonneg θ),
    show Real.sin θ / (2 * θ) * θ ^ 2 = θ * Real.sin θ / 2 by field_simp [hθ.ne'],
    mul_assoc]
  rfl

/-! After scaling the integration variable, the Mehler–Dirichlet and modified Bessel Poisson
integrals have the same normalizing factor and differ by the distortion. -/

/-- Simplify the powers after angular rescaling. -/
private theorem angular_scale_eq (μ : ℝ) {θ : ℝ} (hθ : 0 < θ) (hs : 0 < Real.sin θ) :
    Real.sqrt 2 * Real.sin θ ^ (-μ) * θ * (θ * Real.sin θ / 2) ^ (μ - 1 / 2) =
      2 * (θ / 2) ^ μ * Real.sqrt (θ / Real.sin θ) := by
  have hsin : Real.sin θ ^ (-μ) * Real.sin θ ^ (μ - 1 / 2) =
      (Real.sqrt (Real.sin θ))⁻¹ := by
    rw [← Real.rpow_add hs, show -μ + (μ - 1 / 2) = -(1 / 2) by ring,
      Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have htheta : Real.sqrt 2 * θ * (θ / 2) ^ (μ - 1 / 2) =
      2 * (θ / 2) ^ μ * Real.sqrt θ := by
    rw [Real.rpow_sub (half_pos hθ), ← Real.sqrt_eq_rpow, Real.sqrt_div hθ.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hst : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
    field_simp [hs2, hst]
    nlinarith only [Real.sq_sqrt hθ.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show θ * Real.sin θ / 2 = (θ / 2) * Real.sin θ by ring,
    Real.mul_rpow (half_pos hθ).le hs.le, Real.sqrt_div hθ.le]
  calc
    _ = (Real.sqrt 2 * θ * (θ / 2) ^ (μ - 1 / 2)) *
        (Real.sin θ ^ (-μ) * Real.sin θ ^ (μ - 1 / 2)) := by ring
    _ = _ := by rw [htheta, hsin]; ring

/-- Scale common to conical P and its Bessel comparison. -/
private def commonFactor (μ θ : ℝ) : ℂ :=
  (↑(2 * (θ / 2) ^ μ * Real.sqrt (θ / Real.sin θ) : ℝ) : ℂ) /
    (Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2))

/-- The common scale does not vanish at interior angles and nonnegative order. -/
private theorem commonFactor_ne_zero {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hθπ : θ < π) :
    commonFactor μ θ ≠ 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hG : Complex.Gamma ((μ : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold commonFactor
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') hG)

/-- Write the comparison function using the common scale. -/
private theorem comparison_eq_commonFactor {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    (hθ : 0 < θ) (hθπ : θ < π) :
    (τ : ℂ) ^ (-(μ : ℂ)) * (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselI μ (τ * θ) =
      commonFactor μ θ * (↑(∫ u in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (τ * θ) u) : ℂ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hϕ : (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (θ / Real.sin θ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg hθ.le hs.le)]
  have hpow : τ ^ (-μ) * (τ * θ / 2) ^ μ = (θ / 2) ^ μ := by
    rw [show τ * θ / 2 = τ * (θ / 2) by ring, Real.mul_rpow hτ.le (half_pos hθ).le,
      Real.rpow_neg hτ.le, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hτ _).ne', one_mul]
  rw [← Complex.ofReal_mul,
    besselI_eq_cosh_poisson_integral (by linarith : -1 / 2 < μ) (mul_pos hτ hθ),
    hϕ, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hτ.le, commonFactor]
  calc
    _ = (↑(2 * (τ ^ (-μ) * (τ * θ / 2) ^ μ) * Real.sqrt (θ / Real.sin θ) : ℝ) : ℂ) /
        (Real.sqrt π * Complex.Gamma ((μ : ℂ) + 1 / 2)) *
        (↑(∫ u in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (τ * θ) u) : ℂ) := by
      unfold poissonKernel
      push_cast
      ring
    _ = _ := by rw [hpow]

/-- Rescale the conical integral to the unit interval. -/
private theorem conical_integral_scaled {μ τ θ : ℝ} (hθ : 0 < θ) (hθπ : θ < π) :
    (∫ t : ℝ in (0 : ℝ)..θ,
      Complex.cos (((-1 / 2 + Complex.I * τ : ℂ) + 1 / 2) * t) /
        (Real.cos t - Real.cos θ : ℂ) ^ (-(μ : ℂ) + 1 / 2)) =
      (θ : ℂ) * (↑((θ * Real.sin θ / 2) ^ (μ - 1 / 2)) : ℂ) *
        (↑(∫ u in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (τ * θ) u *
          distortion (μ - 1 / 2) θ (θ * u)) : ℂ) := by
  let F (t : ℝ) : ℂ :=
    Complex.cos (((-1 / 2 + Complex.I * τ : ℂ) + 1 / 2) * t) /
      (Real.cos t - Real.cos θ : ℂ) ^ (-(μ : ℂ) + 1 / 2)
  change (∫ t : ℝ in (0 : ℝ)..θ, F t) = _
  have hs := intervalIntegral.smul_integral_comp_mul_left F (a := (0 : ℝ)) (b := 1) θ
  rw [mul_zero, mul_one, Complex.real_smul] at hs
  rw [← hs, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun u hu => ?_
  have htu : θ * u < θ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 hθ
  have hbase : 0 < Real.cos (θ * u) - Real.cos θ := by
    exact sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hθ.le hu.1.le) hθπ.le htu)
  let t := θ * u
  change F t = _
  have he : (((-1 / 2 + Complex.I * τ : ℂ) + 1 / 2) * t) = ((τ * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold F
  rw [he, Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sub,
    show -(μ : ℂ) + 1 / 2 = ((-μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hbase.le, ← Complex.ofReal_div]
  have hpow : -( -μ + 1 / 2) = μ - 1 / 2 := by ring
  rw [div_eq_mul_inv, ← Real.rpow_neg hbase.le, hpow,
    show t = θ * u from rfl, cos_sub_cos_rpow hθ hθπ hu, ← Complex.ofReal_mul]
  congr 1
  unfold poissonKernel
  rw [show τ * (θ * u) = τ * θ * u by ring]
  ring

/-- Express conical P through the corrected Poisson integral. -/
private theorem conicalP_eq_commonFactor {μ τ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ) (hθπ : θ < π) :
    conicalP τ μ (Real.cos θ) =
      commonFactor μ θ *
        (↑(∫ u in (0 : ℝ)..1, poissonKernel (μ - 1 / 2) (τ * θ) u *
          distortion (μ - 1 / 2) θ (θ * u)) : ℂ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have horder : (-(μ : ℂ)).re < 1 / 2 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith
  rw [conicalP_def, ferrersP_mehler_dirichlet horder _ hθ hθπ, conical_integral_scaled hθ hθπ]
  rw [show (1 / 2 : ℂ) - -(μ : ℂ) = (μ : ℂ) + 1 / 2 by ring, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow hs.le, commonFactor]
  have hfactor := congrArg Complex.ofReal (angular_scale_eq μ hθ hs)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hfactor
  -- Extract the real scaling factors, leaving the gamma factor and integral untouched.
  rw [show ∀ a b c d e f : ℂ, a * b / c * (d * e * f) =
    (a * b * d * e) / c * f by intros; ring, hfactor]
  push_cast
  ring

/-- Relative error bound for the first-kind conical approximation. -/
private theorem first_kind_relative_error_bound {μ : ℝ} (hμ : 0 ≤ μ) {T : ℝ}
    (hT : 0 ≤ T) (hTπ : T < π) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ > (0 : ℝ), ∀ θ ∈ Ioc 0 T,
      ‖conicalP τ μ (Real.cos θ) /
        ((τ : ℂ) ^ (-(μ : ℂ)) * (θ / Real.sin θ : ℂ) ^ (1 / 2 : ℂ) *
          DLMF.Bessel.besselI μ (τ * θ)) - 1‖ ≤ B / τ := by
  let a := μ - 1 / 2
  have ha : -1 < a := by dsimp [a]; linarith
  obtain ⟨A, hA, hdist⟩ := exists_abs_distortion_sub_one_le a hT hTπ
  obtain ⟨C, hC, hmoment⟩ := Real.exists_integral_tilted_cosh_moment_le a ha
  refine ⟨A * C, mul_pos hA hC, fun τ hτ θ hθ => ?_⟩
  let z := τ * θ
  let K := poissonKernel a z
  let R (u : ℝ) := distortion a θ (θ * u)
  have hz : 0 < z := mul_pos hτ hθ.1
  have hθπ := hθ.2.trans_lt hTπ
  have hKi : IntervalIntegrable K volume 0 1 := intervalIntegrable_poissonKernel ha
  have hK : 0 < ∫ u in (0 : ℝ)..1, K u := Real.integral_cosh_mul_one_sub_sq_rpow_pos ha
  have hRi : ContinuousOn R (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_distortion a hθ.1 hθπ).comp (by fun_prop) fun u hu =>
      ⟨mul_nonneg hθ.1.le hu.1, by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hθ.1.le⟩
  have hRd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : |R u - 1| ≤ A * θ * (1 - u) := by
    have hu' : θ * u ∈ Icc 0 θ :=
      ⟨mul_nonneg hθ.1.le hu.1, by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hθ.1.le⟩
    have hh := hdist θ ⟨hθ.1.le, hθ.2⟩ (θ * u) hu'
    convert hh using 1
    ring
  have herror : |(∫ u in (0 : ℝ)..1, K u * R u) - ∫ u in (0 : ℝ)..1, K u| ≤
      (A * C / τ) * ∫ u in (0 : ℝ)..1, K u := by
    have hKi' := hKi.mul_continuousOn hRi
    have hint : IntervalIntegrable (fun u => (1 - u) * K u) volume 0 1 :=
      hKi.continuousOn_mul (by fun_prop)
    rw [← intervalIntegral.integral_sub hKi' hKi, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    calc
      _ ≤ ∫ u in (0 : ℝ)..1, A * θ * ((1 - u) * K u) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          (hKi'.sub hKi).norm (hint.const_mul _) fun u hu => ?_
        have hK0 : 0 ≤ K u := mul_nonneg (Real.cosh_pos _).le
          (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
        rw [show K u * R u - K u = K u * (R u - 1) by ring,
          norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hRd u (Ioo_subset_Icc_self hu)) hK0).trans_eq (by ring)
      _ ≤ A * θ * ((C / z) * ∫ u in (0 : ℝ)..1, K u) := by
        rw [intervalIntegral.integral_const_mul]
        have h := hmoment (η := 0) hz (half_pos hz).le
        simp only [zero_mul, Real.exp_zero, mul_one] at h
        exact mul_le_mul_of_nonneg_left h (mul_nonneg hA.le hθ.1.le)
      _ = _ := by unfold z; field_simp [hτ.ne', hθ.1.ne']
  rw [conicalP_eq_commonFactor hμ hθ.1 hθπ, comparison_eq_commonFactor hμ hτ hθ.1 hθπ]
  change ‖commonFactor μ θ * (↑(∫ u in (0 : ℝ)..1, K u * R u) : ℂ) /
      (commonFactor μ θ * (↑(∫ u in (0 : ℝ)..1, K u) : ℂ)) - 1‖ ≤ _
  rw [mul_div_mul_left _ _ (commonFactor_ne_zero hμ hθ.1 hθπ),
    ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, div_sub_one hK.ne', abs_div, abs_of_pos hK]
  exact (div_le_iff₀ hK).mpr herror

/-- Asymptotic relative error estimate in the frequency parameter. -/
private theorem isBigO_relative_error {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    (fun p : ℝ × ℝ => conicalP p.1 μ
        (Real.cos p.2)/((p.1:ℂ)^(-(μ:ℂ))*(p.2/Real.sin p.2:ℂ)^(1/2:ℂ)*
          DLMF.Bessel.besselI μ (p.1*p.2))-1)
        =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ π-δ}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  obtain ⟨B, hB, hbound⟩ := first_kind_relative_error_bound hμ (sub_nonneg.mpr hδπ.le)
    (sub_lt_self _ hδ)
  refine isBigO_iff.mpr ⟨B, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap (Prod.fst : ℝ × ℝ → ℝ)] with p hp hθ
  simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, div_eq_mul_inv] using
    hbound p.1 hp p.2 hθ

end ConicalFirstKind

/-- DLMF 14.20.15: for fixed `μ ≥ 0` and `0 < δ < π`, `𝖯^{-μ}_{-1/2+iτ}(cos θ) = τ^{-μ} (θ/sin
θ)^{1/2} I_μ(τθ) (1 + O(1/τ))` as `τ → ∞`, uniformly for `θ ∈ (0, π-δ]`. -/
@[dlmf 14.20.E15]
theorem conicalP_large_tau_uniform {μ : ℝ} (hμ : 0 ≤ μ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    (fun p : ℝ × ℝ => conicalP p.1 μ
        (Real.cos p.2)/((p.1:ℂ)^(-(μ:ℂ))*(p.2/Real.sin p.2:ℂ)^(1/2:ℂ)*besselI μ (p.1*p.2))-1)
        =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ π-δ}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  exact ConicalFirstKind.isBigO_relative_error hμ hδ hδπ

/-- DLMF 14.20.19: the ratio `α = μ/τ` used in the uniform large-`τ` asymptotics of conical
functions. -/
@[expose,
  dlmf 14.20.E19]
def conicalAlpha (μ τ : ℝ) : ℝ :=
  μ/τ

/-- The defining equation of `conicalAlpha`. -/
theorem conicalAlpha_def (μ τ : ℝ) :
    conicalAlpha μ τ = μ/τ := rfl

/-- DLMF 14.20.20: the normalizing factor `σ(μ, τ) = exp(μ - τ arctan(μ/τ))/(μ²+τ²)^{μ/2}` of the
uniform large-`τ` conical-function asymptotics. -/
@[expose,
  dlmf 14.20.E20]
def conicalSigma (μ τ : ℝ) : ℝ :=
  Real.exp (μ-τ*Real.arctan (conicalAlpha μ τ))/(μ^2+τ^2)^(μ/2)

/-- The defining equation of `conicalSigma`. -/
theorem conicalSigma_def (μ τ : ℝ) :
    conicalSigma μ τ = Real.exp (μ-τ*Real.arctan (conicalAlpha μ τ))/(μ^2+τ^2)^(μ/2) := rfl

/-- DLMF 14.20.21: the relation `√(α²+η) + (α/2) ln η - α ln(√(α²+η) + α) = arccos(x/√(1+α²)) +
(α/2) ln((1+α²+(α²-1)x² - 2αx√(1+α²-x²))/((1+α²)(1-x²)))` defining the variable `η` of the uniform
conical-function asymptotics. -/
@[expose,
  dlmf 14.20.E21]
def ConicalEtaRelation (α x η : ℝ) : Prop :=
  Real.sqrt (α^2+η)+α/2*Real.log η-α*Real.log (Real.sqrt (α^2+η)+α)=Real.arccos
      (x/Real.sqrt (1+α^2))+α/2*Real.log
      ((1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))/((1+α^2)*(1-x^2)))

/-- The defining property of `ConicalEtaRelation`. -/
theorem conicalEtaRelation_iff (α x η : ℝ) :
    ConicalEtaRelation α x η ↔
      Real.sqrt (α^2+η)+α/2*Real.log η-α*Real.log (Real.sqrt (α^2+η)+α)=Real.arccos
          (x/Real.sqrt (1+α^2))+α/2*Real.log
          ((1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))/((1+α^2)*(1-x^2))) := Iff.rfl

/-- DLMF 14.20.21: the variable `η(α, x)`, chosen as a positive solution of the relation
`ConicalEtaRelation α x η` (and characterized as the unique one by `conicalEta_spec`). -/
@[expose,
  dlmf 14.20.E21]
def conicalEta (α x : ℝ) : ℝ :=
  Classical.epsilon (fun η : ℝ => 0 < η ∧ ConicalEtaRelation α x η)

/-- The defining equation of `conicalEta`. -/
theorem conicalEta_def (α x : ℝ) :
    conicalEta α x = Classical.epsilon (fun η : ℝ => 0 < η ∧ ConicalEtaRelation α x η) := rfl

/-- The left side of DLMF 14.20.21 as a function of `η`. -/
@[expose]
noncomputable def ConicalEta.lhs (α η : ℝ) : ℝ :=
  Real.sqrt (α^2+η)+α/2*Real.log η-α*Real.log (Real.sqrt (α^2+η)+α)

/-- The defining equation of `lhs`. -/
theorem ConicalEta.lhs_def (α η : ℝ) :
    lhs α η = Real.sqrt (α^2+η)+α/2*Real.log η-α*Real.log (Real.sqrt (α^2+η)+α) := rfl

/-- `L'(η) = √(α²+η)/(2η)`. -/
theorem ConicalEta.hasDerivAt_lhs {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    HasDerivAt (ConicalEta.lhs α) (Real.sqrt (α^2+η)/(2*η)) η := by
  have hp : 0 < α^2+η := by positivity
  set s := Real.sqrt (α^2+η) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s^2 = α^2+η := Real.sq_sqrt hp.le
  have hsd : HasDerivAt (fun η => Real.sqrt (α^2+η)) (1/(2*s)) η := by
    have := ((hasDerivAt_id η).const_add (α^2)).sqrt hp.ne'
    simpa using this
  have hsa : 0 < s + α := by linarith
  have h := (hsd.add ((Real.hasDerivAt_log hη.ne').const_mul (α/2))).sub
    ((hsd.add_const α).log hsa.ne' |>.const_mul α)
  convert h using 1
  · funext y; simp only [ConicalEta.lhs, Pi.add_apply, Pi.sub_apply]
  · rw [← hs]
    field_simp
    linear_combination s * hs2

/-- `L` increases strictly on `(0, ∞)`. -/
theorem ConicalEta.lhs_strictMonoOn {α : ℝ} (hα : 0 ≤ α) : StrictMonoOn
    (ConicalEta.lhs α) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun η hη => (ConicalEta.hasDerivAt_lhs hα hη).continuousAt.continuousWithinAt) fun η hη => ?_
  rw [interior_Ioi] at hη
  have hη : (0:ℝ) < η := hη
  rw [(ConicalEta.hasDerivAt_lhs hα hη).deriv]
  have : 0 < Real.sqrt (α^2+η) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- `L → -∞` as `η → 0⁺` when `α > 0`. -/
theorem ConicalEta.lhs_tendsto_zero {α : ℝ} (hα : 0 < α) : Tendsto (ConicalEta.lhs α)
    (𝓝[>] 0) atBot := by
  have hg : ContinuousAt (fun η : ℝ => Real.sqrt (α^2+η) - α*Real.log (Real.sqrt (α^2+η)+α)) 0 := by
    have h : Real.sqrt (α^2+0)+α ≠ 0 := by positivity
    fun_prop (disch := exact h)
  have := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (show 0 < α/2 by positivity)).atBot_add
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  refine this.congr fun η => ?_
  simp only [ConicalEta.lhs]; ring

/-- `L → ∞` as `η → ∞`. -/
theorem ConicalEta.lhs_tendsto_atTop {α : ℝ} (hα : 0 ≤ α) : Tendsto (ConicalEta.lhs α)
    atTop atTop := by
  have hb : ∀ᶠ η in atTop, Real.sqrt η - α/2*Real.log 3 ≤ ConicalEta.lhs α η := by
    filter_upwards [eventually_ge_atTop (3*α^2+1)] with η hη
    have hη0 : 0 < η := by nlinarith [sq_nonneg α]
    have hp : 0 < α^2+η := by positivity
    set s := Real.sqrt (α^2+η) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hp
    have hs2 : s^2 = α^2+η := Real.sq_sqrt hp.le
    have hsη : Real.sqrt η ≤ s := Real.sqrt_le_sqrt (by nlinarith)
    have hs2a : 2*α ≤ s := by nlinarith
    have hsa : 0 < s + α := by linarith
    have hq : 1/3 ≤ η/(s+α)^2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hl : Real.log (1/3) ≤ Real.log η - 2*Real.log (s+α) := by
      rw [show (2:ℝ) * Real.log (s+α) = ((2:ℕ):ℝ) * Real.log (s+α) by norm_num, ← Real.log_pow,
        ← Real.log_div hη0.ne' (by positivity)]
      exact Real.log_le_log (by norm_num) hq
    rw [one_div, Real.log_inv] at hl
    simp only [ConicalEta.lhs]
    rw [← hs]
    nlinarith
  exact tendsto_atTop_mono' _ hb
    (tendsto_atTop_add_const_right _ _ Real.tendsto_sqrt_atTop)

/-- DLMF 14.20.21: for `α ≥ 0` and `-1 < x < 1`, `η = conicalEta α x` is positive, satisfies the
defining relation 14.20.21, and is the unique positive solution of that relation. -/
@[dlmf 14.20.E21]
theorem conicalEta_spec {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < conicalEta α x ∧ ConicalEtaRelation α x (conicalEta α x) ∧ ∀ η : ℝ, 0 < η →
        ConicalEtaRelation α x η → η=conicalEta α x := by
  have hrel : ∀ η, ConicalEtaRelation α x η ↔ ConicalEta.lhs α η =
      Real.arccos (x/Real.sqrt (1+α^2))+α/2*Real.log
      ((1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))/((1+α^2)*(1-x^2))) :=
    fun η => Iff.rfl
  have hex : ∃ η : ℝ, 0 < η ∧ ConicalEtaRelation α x η := by
    rcases hα.lt_or_eq with hα | hα
    · obtain ⟨η, hη, h⟩ := DoubleZeroSqrt.exists_eq_of_tendsto
        (fun η hη => (ConicalEta.hasDerivAt_lhs hα.le hη).continuousAt.continuousWithinAt)
        (ConicalEta.lhs_tendsto_zero hα) (ConicalEta.lhs_tendsto_atTop hα.le) _
      exact ⟨η, hη, (hrel η).2 h⟩
    · subst hα
      have hac : 0 < Real.arccos x := Real.arccos_pos.2 hx.2
      refine ⟨Real.arccos x ^ 2, by positivity, ?_⟩
      simp [ConicalEtaRelation, Real.sqrt_sq hac.le]
  have hs := Classical.epsilon_spec hex
  refine ⟨hs.1, hs.2, fun η hη h => ?_⟩
  exact (ConicalEta.lhs_strictMonoOn hα).injOn hη hs.1 (((hrel η).1 h).trans ((hrel _).1 hs.2).symm)

/-- The right side of DLMF 14.20.21 as a function of `x`. -/
@[expose]
noncomputable def ConicalEta.rhs (α x : ℝ) : ℝ :=
  Real.arccos (x/Real.sqrt (1+α^2))+α/2*Real.log
      ((1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))/((1+α^2)*(1-x^2)))

/-- The defining equation of `rhs`. -/
theorem ConicalEta.rhs_def (α x : ℝ) :
    rhs α x =
      Real.arccos (x/Real.sqrt (1+α^2))+α/2*Real.log
          ((1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))/((1+α^2)*(1-x^2))) := rfl

/-- The argument of the logarithm in DLMF 14.20.21 is positive. -/
theorem ConicalEta.logArg_pos {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < 1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2) := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hS : Real.sqrt (1+α^2-x^2) ^ 2 = 1+α^2-x^2 := Real.sq_sqrt (by nlinarith [sq_nonneg α])
  set S := Real.sqrt (1+α^2-x^2)
  have hNN : (1+α^2+(α^2-1)*x^2-2*α*x*S) * (1+α^2+(α^2-1)*x^2+2*α*x*S)
      = (1+α^2)^2*(1-x^2)^2 := by
    linear_combination (-4*α^2*x^2) * hS
  have hp : 0 < (1+α^2+(α^2-1)*x^2-2*α*x*S) * (1+α^2+(α^2-1)*x^2+2*α*x*S) := by
    rw [hNN]; positivity
  have hsum : 0 < (1+α^2+(α^2-1)*x^2-2*α*x*S) + (1+α^2+(α^2-1)*x^2+2*α*x*S) := by
    nlinarith [sq_nonneg x, sq_nonneg α, mul_nonneg (sq_nonneg α) (sq_nonneg x)]
  by_contra h
  push Not at h
  nlinarith

/-- `R'(x) = -√(1+α²-x²)/(1-x²)`. -/
theorem ConicalEta.hasDerivAt_rhs {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (ConicalEta.rhs α) (-(Real.sqrt (1+α^2-x^2)/(1-x^2))) x := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hA : 0 < 1 + α^2 := by positivity
  have hR : 0 < 1+α^2-x^2 := by nlinarith [sq_nonneg α]
  set S := Real.sqrt (1+α^2-x^2) with hSdef
  have hS0 : 0 < S := Real.sqrt_pos.2 hR
  have hS : S^2 = 1+α^2-x^2 := Real.sq_sqrt hR.le
  set r := Real.sqrt (1+α^2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hA
  have hr2 : r^2 = 1+α^2 := Real.sq_sqrt hA.le
  have hQ := ConicalEta.logArg_pos hα hx
  have hu1 : x / r < 1 := by
    rw [div_lt_one hr0]; nlinarith [sq_nonneg α]
  have hu2 : -1 < x / r := by
    rw [lt_div_iff₀ hr0]; nlinarith [sq_nonneg α]
  have hac := (Real.hasDerivAt_arccos hu2.ne' hu1.ne).comp x ((hasDerivAt_id x).div_const r)
  have hSd : HasDerivAt (fun x => Real.sqrt (1+α^2-x^2)) (-(2*x)/(2*S)) x := by
    have : HasDerivAt (fun x => 1+α^2-x^2) (-(2*x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1+α^2)
    exact this.sqrt hR.ne'
  have hQd : HasDerivAt (fun x => 1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))
      ((α^2-1)*(2*x) - (2*α*S + 2*α*x*(-(2*x)/(2*S)))) x := by
    have h1 : HasDerivAt (fun x => (α^2-1)*x^2) ((α^2-1)*(2*x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (α^2-1)
    have h2 := ((hasDerivAt_id x).const_mul (2*α)).mul hSd
    simp only [id, mul_one] at h2
    have := ((h1.const_add (1+α^2))).sub h2
    convert this using 1
  have hDd : HasDerivAt (fun x : ℝ => (1+α^2)*(1 - x^2)) ((1+α^2)*(-(2*x))) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1).const_mul (1+α^2)
  have hL := (hQd.div hDd (by positivity)).log (div_pos hQ (by positivity)).ne'
  have := hac.add (hL.const_mul (α/2))
  convert this using 1
  · funext y; simp [ConicalEta.rhs, Function.comp, ← hr]
  · simp only [Pi.div_apply]
    rw [← hSdef]
    have h1u : 1 - (x/r)^2 = S^2/r^2 := by
      rw [hS, hr2]; field_simp; linear_combination x^2 * hr2
    rw [h1u, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hS0.le, Real.sqrt_sq hr0.le]
    field_simp
    have hQ2 : 1 + α^2 + x^2*(α^2-1) - S*x*α*2 ≠ 0 := by
      have : 1 + α^2 + x^2*(α^2-1) - S*x*α*2 = 1+α^2+(α^2-1)*x^2-2*α*x*S := by ring
      rw [this]; exact hQ.ne'
    field_simp
    linear_combination (2*S*α*x + x^2 - 1) * hS

/-- `R(-x) = π - R(x)`. -/
theorem ConicalEta.rhs_symm {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo (-1:ℝ) 1) :
    ConicalEta.rhs α (-x) = π - ConicalEta.rhs α x := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hS : Real.sqrt (1+α^2-x^2) ^ 2 = 1+α^2-x^2 := Real.sq_sqrt (by nlinarith [sq_nonneg α])
  have hQ := ConicalEta.logArg_pos hα hx
  have hQ' := ConicalEta.logArg_pos hα (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [neg_sq, neg_mul, mul_neg, sub_neg_eq_add] at hQ'
  unfold ConicalEta.rhs
  simp only [neg_sq, neg_mul, mul_neg, sub_neg_eq_add, neg_div, Real.arccos_neg]
  set S := Real.sqrt (1+α^2-x^2)
  set Q := 1+α^2+(α^2-1)*x^2-2*α*x*S
  have hD : 0 < (1+α^2)*(1-x^2) := by positivity
  have hNN : (1+α^2+(α^2-1)*x^2+2*α*x*S) = ((1+α^2)*(1-x^2))^2 / Q := by
    rw [eq_div_iff hQ.ne']; linear_combination (-4*α^2*x^2) * hS
  rw [hNN, show ((1+α^2)*(1-x^2))^2 / Q / ((1+α^2)*(1-x^2)) = (Q / ((1+α^2)*(1-x^2)))⁻¹ by
    field_simp, Real.log_inv]
  ring

/-- `R → ∞` as `x → -1⁺`. -/
theorem ConicalEta.rhs_tendsto_neg_one {α : ℝ} (hα : 0 < α) :
    Tendsto (ConicalEta.rhs α) (𝓝[>] (-1:ℝ)) atTop := by
  have hQc : Tendsto (fun x : ℝ => 1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2))
      (𝓝[>] (-1:ℝ)) (𝓝 (4*α^2)) := by
    have hc : Continuous fun x : ℝ => 1+α^2+(α^2-1)*x^2-2*α*x*Real.sqrt (1+α^2-x^2) := by
      fun_prop
    have e : 1+α^2+(α^2-1)*(-1:ℝ)^2-2*α*(-1)*Real.sqrt (1+α^2-(-1)^2) = 4*α^2 := by
      rw [show 1+α^2-(-1:ℝ)^2 = α^2 by ring, Real.sqrt_sq hα.le]; ring
    have h := hc.tendsto (-1)
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun x : ℝ => ((1+α^2)*(1 - x^2))⁻¹) (𝓝[>] (-1:ℝ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => (1+α^2)*(1 - x^2) := by fun_prop
      have h := this.tendsto (-1)
      rw [show (1+α^2)*(1-(-1:ℝ)^2) = 0 by ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
      show 0 < (1+α^2)*(1 - x^2)
      have : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
      positivity
  have hq := hQc.pos_mul_atTop (by positivity) hD
  have hl := (Real.tendsto_log_atTop.comp hq).const_mul_atTop (show 0 < α/2 by positivity)
  have hac : Tendsto (fun x : ℝ => Real.arccos (x/Real.sqrt (1+α^2))) (𝓝[>] (-1:ℝ))
      (𝓝 (Real.arccos ((-1)/Real.sqrt (1+α^2)))) :=
    ((Real.continuous_arccos.comp (continuous_id.div_const _)).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine (hl.atTop_add hac).congr fun x => ?_
  simp only [ConicalEta.rhs, Function.comp, div_eq_mul_inv]
  ring

/-- `R → -∞` as `x → 1⁻`. -/
theorem ConicalEta.rhs_tendsto_one {α : ℝ} (hα : 0 < α) :
    Tendsto (ConicalEta.rhs α) (𝓝[<] (1:ℝ)) atBot := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] (1:ℝ)) (𝓝[>] (-1:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto 1
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show -1 < -x
      have : x < 1 := hx
      linarith
  have h := (tendsto_atBot_add_const_left _ π
    (tendsto_neg_atTop_atBot.comp ((ConicalEta.rhs_tendsto_neg_one hα).comp hneg)))
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  simp only [Function.comp]
  rw [ConicalEta.rhs_symm hα hx]; ring

/-- Mapping and endpoints in DLMF 14.20(viii). The hypothesis is `0 < α` : at `α = 0` the relation
is `sqrt η = arccos x`, so `η → π^2` as `x → -1`. -/
theorem conicalEta_mapping {α : ℝ} (hα : 0 < α) :
    Set.BijOn (conicalEta α) (Ioo (-1:ℝ) 1) (Ioi 0) ∧ StrictAntiOn (conicalEta α) (Ioo (-1:ℝ) 1) ∧
        Tendsto (conicalEta α) (𝓝[>] (-1:ℝ)) atTop ∧ Tendsto (conicalEta α) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hE : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < conicalEta α x ∧ ConicalEta.lhs α (conicalEta α x) =
      ConicalEta.rhs α x :=
    fun x hx => ⟨(conicalEta_spec hα.le hx).1, (conicalEta_spec hα.le hx).2.1⟩
  have hL := ConicalEta.lhs_strictMonoOn hα.le
  have hRc : ContinuousOn (ConicalEta.rhs α) (Ioo (-1:ℝ) 1) :=
    fun x hx => (ConicalEta.hasDerivAt_rhs hα hx).continuousAt.continuousWithinAt
  have hR : StrictAntiOn (ConicalEta.rhs α) (Ioo (-1:ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hRc fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(ConicalEta.hasDerivAt_rhs hα hx).deriv, neg_lt_zero]
    have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    have : 0 < Real.sqrt (1+α^2-x^2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg α])
    positivity
  have hanti : StrictAntiOn (conicalEta α) (Ioo (-1:ℝ) 1) := by
    intro x hx y hy hxy
    have h1 := hR hx hy hxy
    rw [← (hE x hx).2, ← (hE y hy).2] at h1
    exact (hL.lt_iff_lt (hE y hy).1 (hE x hx).1).1 h1
  have hIoo : ∀ᶠ x in 𝓝[>] (-1:ℝ), x ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hIoo' : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine ⟨⟨fun x hx => (hE x hx).1, hanti.injOn, fun e he => ?_⟩, hanti, ?_, ?_⟩
  · have he : (0:ℝ) < e := he
    obtain ⟨a, ha, haI⟩ := (((ConicalEta.rhs_tendsto_neg_one hα).eventually
      (eventually_gt_atTop (ConicalEta.lhs α e))).and hIoo).exists
    obtain ⟨b, hb, hbI⟩ := (((ConicalEta.rhs_tendsto_one hα).eventually
      (eventually_lt_atBot (ConicalEta.lhs α e))).and hIoo').exists
    have hab : a ≤ b := by
      by_contra h
      push Not at h
      have := hR hbI haI h
      linarith
    have hsub : Icc a b ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo haI.1 hbI.2
    obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hab (hRc.mono hsub) ⟨hb.le, ha.le⟩
    refine ⟨c, hsub hc, ?_⟩
    exact ((conicalEta_spec hα.le (hsub hc)).2.2 e he hcy.symm).symm
  · refine tendsto_atTop.2 fun M => ?_
    have hM : (0:ℝ) < max M 1 := lt_max_of_lt_right one_pos
    filter_upwards [(ConicalEta.rhs_tendsto_neg_one hα).eventually
      (eventually_gt_atTop (ConicalEta.lhs α (max M 1))), hIoo] with x hx hxI
    rw [← (hE x hxI).2] at hx
    exact (le_max_left _ _).trans ((hL.lt_iff_lt hM (hE x hxI).1).1 hx).le
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [hIoo'] with x hxI
      exact ha.trans (hE x hxI).1
    · filter_upwards [(ConicalEta.rhs_tendsto_one hα).eventually
          (eventually_lt_atBot (ConicalEta.lhs α b)),
        hIoo'] with x hx hxI
      rw [← (hE x hxI).2] at hx
      exact (hL.lt_iff_lt (hE x hxI).1 hb).1 hx

/-- DLMF 14.20.17: for `A > 0` and `0 < δ < 2`, with `α = μ/τ` and `η = η(α, x)`,
`𝖯^{-μ}_{-1/2+iτ}(x) = σ(μ,τ) ((α²+η)/(1+α²-x²))^{1/4} I_μ(τ√η) (1 + O(1/τ))` as `τ → ∞`, uniformly
for `x ∈ [-1+δ, 1)` and `0 ≤ μ ≤ Aτ`. -/
@[dlmf 14.20.E17]
theorem conicalP_two_large_tau_uniform {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hδ2 : δ < 2) :
    (fun p : ℝ × ℝ × ℝ => let τ:=p.1; let μ:=p.2.1; let x:=p.2.2; let α:=conicalAlpha μ τ;
        let η:=conicalEta α x;
        conicalP τ μ x/(conicalSigma μ τ*((α^2+η)/(1+α^2-x^2):ℂ)^(1/4:ℂ)*besselI μ
        (τ*Real.sqrt η))-1) =O[legendreUniformFilter
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ico (-1+δ) 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ A*p.1}]
        (fun p : ℝ × ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  sorry

/-- DLMF 14.20.18: for `A > 0` and `0 < δ < 2`, with `α = μ/τ` and `η = η(α, x)`,
`𝖰̂^{-μ}_{-1/2+iτ}(x) = σ(μ,τ) ((α²+η)/(1+α²-x²))^{1/4} K_μ(τ√η) (1 + O(1/τ))` as `τ → ∞`, uniformly
for `x ∈ [-1+δ, 1)` and `0 ≤ μ ≤ Aτ`. -/
@[dlmf 14.20.E18]
theorem conicalQHat_two_large_tau_uniform {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hδ2 : δ < 2) :
    (fun p : ℝ × ℝ × ℝ => let τ:=p.1; let μ:=p.2.1; let x:=p.2.2; let α:=conicalAlpha μ τ;
        let η:=conicalEta α x;
        conicalQHat τ μ x/(conicalSigma μ τ*((α^2+η)/(1+α^2-x^2):ℂ)^(1/4:ℂ)*besselK μ
        (τ*Real.sqrt η))-1) =O[legendreUniformFilter
        {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ico (-1+δ) 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ A*p.1}]
        (fun p : ℝ × ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  sorry

/-- DLMF 14.20.23: the ratio `β = τ/μ` used in the uniform large-`μ` asymptotics of conical
functions. -/
@[expose,
  dlmf 14.20.E23]
def conicalBeta (μ τ : ℝ) : ℝ :=
  τ/μ

/-- The defining equation of `conicalBeta`. -/
theorem conicalBeta_def (μ τ : ℝ) :
    conicalBeta μ τ = τ/μ := rfl

/-- DLMF 14.20.24: the variable `ρ(β, x) = (1/2) ln(((1-β²)x² + 1 + β² + 2x√(1+β²-β²x²))/(1-x²)) + β
arctan(βx/√(1+β²-β²x²)) - (1/2) ln(1+β²)` of the uniform conical-function asymptotics. -/
@[expose,
  dlmf 14.20.E24]
def conicalRho (β x : ℝ) : ℝ :=
  Real.log (((1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2))/(1-x^2))/2+β*Real.arctan
      (β*x/Real.sqrt (1+β^2-β^2*x^2))-Real.log (1+β^2)/2

/-- The defining equation of `conicalRho`. -/
theorem conicalRho_def (β x : ℝ) :
    conicalRho β x =
      Real.log (((1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2))/(1-x^2))/2+β*Real.arctan
          (β*x/Real.sqrt (1+β^2-β^2*x^2))-Real.log (1+β^2)/2 := rfl

/-- `ρ'(x) = √(1+β²-β²x²)/(1-x²)` on `(-1, 1)`. -/
theorem ConicalRho.hasDerivAt (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (conicalRho β) (Real.sqrt (1+β^2-β^2*x^2)/(1-x^2)) x := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hR : 1 ≤ 1+β^2-β^2*x^2 := by nlinarith [sq_nonneg β]
  set S := Real.sqrt (1+β^2-β^2*x^2) with hSdef
  have hS1 : 1 ≤ S := by rw [hSdef]; exact Real.one_le_sqrt.2 hR
  have hS : S^2 = 1+β^2-β^2*x^2 := Real.sq_sqrt (by linarith)
  have hS0 : S ≠ 0 := by linarith
  set N := (1-β^2)*x^2+1+β^2+2*x*S with hN
  have hNN : N * ((1-β^2)*x^2+1+β^2-2*x*S) = (1+β^2)^2*(1-x^2)^2 := by
    rw [hN]; linear_combination (-4*x^2) * hS
  have hN0 : 0 < N := by
    have hp : 0 < N * ((1-β^2)*x^2+1+β^2-2*x*S) := by rw [hNN]; positivity
    have hsum : 0 < N + ((1-β^2)*x^2+1+β^2-2*x*S) := by
      rw [hN]; nlinarith [sq_nonneg x, sq_nonneg β, mul_nonneg (sq_nonneg β) hx2.le]
    by_contra h
    push Not at h
    nlinarith
  have hSd : HasDerivAt (fun x => Real.sqrt (1+β^2-β^2*x^2)) (-(β^2*(2*x))/(2*S)) x := by
    have : HasDerivAt (fun x => 1+β^2-β^2*x^2) (-(β^2*(2*x))) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (β^2)).const_sub (1+β^2)
    exact this.sqrt (by linarith)
  have hNd : HasDerivAt (fun x => (1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2))
      ((1-β^2)*(2*x) + (2*S + 2*x*(-(β^2*(2*x))/(2*S)))) x := by
    have h1 : HasDerivAt (fun x => (1-β^2)*x^2) ((1-β^2)*(2*x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1-β^2)
    have h2 := ((hasDerivAt_id x).const_mul 2).mul hSd
    simp only [id, mul_one] at h2
    have := (h1.add_const (1+β^2)).add h2
    convert this using 1
    · funext y; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hDd : HasDerivAt (fun x : ℝ => 1 - x^2) (-(2*x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hL := (hNd.div hDd hx2.ne').log (div_pos hN0 hx2).ne'
  have hA := ((((hasDerivAt_id x).const_mul β).div hSd hS0).arctan).const_mul β
  have := ((hL.div_const 2).add hA).sub_const (Real.log (1+β^2)/2)
  convert this using 1
  · funext y; simp [conicalRho]
  · simp only [id, Pi.div_apply]
    rw [← hSdef, ← hN]
    have h1S : 1 + (β * x / S)^2 = (1+β^2)/S^2 := by
      field_simp; linear_combination hS
    rw [h1S]
    have hb : (0:ℝ) < 1 + β^2 := by positivity
    field_simp
    rw [hN]
    linear_combination (-x*(-2*S*β^2*x^2 - 2*S + β^4*x^3 - β^4*x - β^2*x^3 + β^2*x)) * hS

/-- The argument of the logarithm in `ρ` is positive on `(-1, 1)`. -/
theorem ConicalRho.logArg_pos (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < (1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2) := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hS : Real.sqrt (1+β^2-β^2*x^2) ^ 2 = 1+β^2-β^2*x^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) hx2.le])
  set S := Real.sqrt (1+β^2-β^2*x^2)
  have hNN : ((1-β^2)*x^2+1+β^2+2*x*S) * ((1-β^2)*x^2+1+β^2-2*x*S) = (1+β^2)^2*(1-x^2)^2 := by
    linear_combination (-4*x^2) * hS
  have hp : 0 < ((1-β^2)*x^2+1+β^2+2*x*S) * ((1-β^2)*x^2+1+β^2-2*x*S) := by
    rw [hNN]; positivity
  have hsum : 0 < ((1-β^2)*x^2+1+β^2+2*x*S) + ((1-β^2)*x^2+1+β^2-2*x*S) := by
    nlinarith [sq_nonneg x, sq_nonneg β, mul_nonneg (sq_nonneg β) hx2.le]
  by_contra h
  push Not at h
  nlinarith

/-- `ρ` is odd. -/
theorem ConicalRho.odd (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : conicalRho β (-x) =
    -conicalRho β x := by
  have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hS : Real.sqrt (1+β^2-β^2*x^2) ^ 2 = 1+β^2-β^2*x^2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) hx2.le])
  have hN := ConicalRho.logArg_pos β hx
  have hN' := ConicalRho.logArg_pos β (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [neg_sq, neg_mul, mul_neg] at hN' ⊢
  set S := Real.sqrt (1+β^2-β^2*x^2)
  set N := (1-β^2)*x^2+1+β^2+2*x*S
  have hNN : ((1-β^2)*x^2+1+β^2+-(2*x*S)) = (1+β^2)^2*(1-x^2)^2 / N := by
    rw [eq_div_iff hN.ne']; linear_combination (-4*x^2) * hS
  have hb : (0:ℝ) < 1 + β^2 := by positivity
  unfold conicalRho
  simp only [neg_sq, neg_mul, mul_neg]
  rw [hNN, show (1+β^2)^2*(1-x^2)^2 / N / (1-x^2) = (1+β^2)^2 / (N/(1-x^2)) by
    field_simp, Real.log_div (by positivity) (div_pos hN hx2).ne', Real.log_pow]
  push_cast
  simp only [mul_neg, neg_div, Real.arctan_neg]
  ring

/-- `ρ → ∞` as `x → 1⁻`. -/
theorem ConicalRho.tendsto_one (β : ℝ) : Tendsto (conicalRho β) (𝓝[<] (1:ℝ)) atTop := by
  have hcN : Tendsto (fun x : ℝ => (1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2))
      (𝓝[<] (1:ℝ)) (𝓝 4) := by
    have : Continuous fun x : ℝ => (1-β^2)*x^2+1+β^2+2*x*Real.sqrt (1+β^2-β^2*x^2) := by
      fun_prop
    have e : (1-β^2)*(1:ℝ)^2+1+β^2+2*1*Real.sqrt (1+β^2-β^2*1^2) = 4 := by
      rw [show 1+β^2-β^2*(1:ℝ)^2 = 1 by ring, Real.sqrt_one]; ring
    have h4 := this.tendsto 1
    rw [e] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun x : ℝ => (1 - x^2)⁻¹) (𝓝[<] (1:ℝ)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => 1 - x^2 := by fun_prop
      have h := this.tendsto 1
      rw [show (1:ℝ) - 1^2 = 0 by norm_num] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
      show 0 < 1 - x^2
      nlinarith [hx.1, hx.2]
  have hq := (hcN.pos_mul_atTop (by norm_num) hD)
  have hl := (Real.tendsto_log_atTop.comp hq).atTop_div_const (show (0:ℝ) < 2 by norm_num)
  have hA : Tendsto (fun x : ℝ => β*Real.arctan (β*x/Real.sqrt (1+β^2-β^2*x^2)))
      (𝓝[<] (1:ℝ)) (𝓝 (β*Real.arctan (β*1/Real.sqrt (1+β^2-β^2*1^2)))) := by
    have : ContinuousAt (fun x : ℝ => β*Real.arctan (β*x/Real.sqrt (1+β^2-β^2*x^2))) 1 := by
      have h1 : Real.sqrt (1+β^2-β^2*1^2) ≠ 0 := by norm_num
      fun_prop (disch := exact h1)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have := (hl.atTop_add hA).atTop_add (tendsto_const_nhds (x := -(Real.log (1+β^2)/2)))
  refine this.congr fun x => ?_
  simp only [conicalRho, Function.comp, div_eq_mul_inv]
  ring

/-- `ρ → -∞` as `x → -1⁺`. -/
theorem ConicalRho.tendsto_neg_one (β : ℝ) : Tendsto (conicalRho β) (𝓝[>] (-1:ℝ)) atBot := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] (-1:ℝ)) (𝓝[<] (1:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto (-1)
      rw [neg_neg] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show -x < 1
      have : (-1:ℝ) < x := hx
      linarith
  have h := tendsto_neg_atTop_atBot.comp ((ConicalRho.tendsto_one β).comp hneg)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
  simp only [Function.comp]
  rw [ConicalRho.odd β hx, neg_neg]

/-- Mapping and endpoints in DLMF 14.20(ix). -/
theorem conicalRho_mapping (β : ℝ) :
    Set.BijOn (conicalRho β) (Ioo (-1:ℝ) 1) univ ∧ StrictMonoOn (conicalRho β) (Ioo (-1:ℝ) 1) ∧
        conicalRho β 0=0 ∧ Tendsto (conicalRho β) (𝓝[>] (-1:ℝ)) atBot ∧
        Tendsto (conicalRho β) (𝓝[<] (1:ℝ)) atTop := by
  have hcont : ContinuousOn (conicalRho β) (Ioo (-1:ℝ) 1) :=
    fun x hx => (ConicalRho.hasDerivAt β hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (conicalRho β) (Ioo (-1:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(ConicalRho.hasDerivAt β hx).deriv]
    have hx2 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    have : 0 < Real.sqrt (1+β^2-β^2*x^2) :=
      Real.sqrt_pos.2 (by nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) hx2.le])
    positivity
  have h0 : conicalRho β 0 = 0 := by simp [conicalRho]
  refine ⟨⟨mapsTo_univ _ _, hmono.injOn, fun y _ => ?_⟩, hmono, h0, ConicalRho.tendsto_neg_one β,
    ConicalRho.tendsto_one β⟩
  obtain ⟨a, ha, hay⟩ := (((ConicalRho.tendsto_neg_one β).eventually (eventually_lt_atBot y)).and
    (Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num))).exists
  obtain ⟨b, hb, hby⟩ := (((ConicalRho.tendsto_one β).eventually (eventually_gt_atTop y)).and
    (Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num))).exists
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have := hmono hby hay h
    linarith
  have hsub : Icc a b ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo hay.1 hby.2
  obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc hab (hcont.mono hsub) ⟨ha.le, hb.le⟩
  exact ⟨c, hsub hc, hcy⟩

/-- DLMF 14.20.22: for `A > 0`, with `β = τ/μ`, `𝖯^{-μ}_{-1/2+iτ}(x) = (exp(μβ arctan
β)/(Γ(μ+1)(1+β²)^{μ/2})) exp(-μ ρ(β,x)) (1+β²-β²x²)^{-1/4} (1 + O(1/μ))` as `μ → ∞`, uniformly for
`x ∈ (-1, 1)` and `0 ≤ τ ≤ Aμ`. -/
@[dlmf 14.20.E22]
theorem conicalP_two_large_mu_uniform {A : ℝ} (hA : 0 < A) :
    (fun p : ℝ × ℝ × ℝ => let μ:=p.1; let τ:=p.2.1; let x:=p.2.2; let β:=conicalBeta μ τ;
        conicalP τ μ x/(exp (μ*β*Real.arctan β)/(Gamma (μ+1)*(1+β^2:ℂ)^((μ:ℂ)/2))*exp
        (-μ*conicalRho β x)/(1+β^2-x^2*β^2:ℂ)^(1/4:ℂ))-1)
        =O[legendreUniformFilter {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-1:ℝ) 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ A*p.1}]
        (fun p : ℝ × ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  sorry

end DLMF.Legendre
