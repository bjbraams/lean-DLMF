/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Digamma
public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
import DLMF.ExpIntegrals.TransformTools.LaplaceAndFourier
import DLMF.ExpIntegrals.Representations
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMF.ExpIntegrals.Basic.Properties
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Quadratic moments of `Ci` and the sine-integral tail

Squared and product integrals of `Ci` and `Si - π/2` over `(0, ∞)` (DLMF 6.14.5–6.14.7), by
integration by parts and explicit antiderivatives, and the real `E₁` with its bounds.

## Main definitions

* `ExpIntegralTransforms.realE1`: the real `E₁`, through `Ein`, defined for all real `t`.
* `ExpIntegralTransforms.cosSiSinCiPrimitive`: the primitive of `cos t si(t) + sin t Ci(t)`,
  continuous at `0`.

## Main results

* `ExpIntegralTransforms.integral_cosIntegral_sq`,
  `ExpIntegralTransforms.integral_sinIntegralTail_sq`: `∫₀^∞ Ci² = ∫₀^∞ (Si - π/2)² = π/2`.
* `ExpIntegralTransforms.integral_cosIntegral_mul_sinIntegralTail`:
  `∫₀^∞ Ci(t) (Si(t) - π/2) dt = log 2`.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF

open scoped Real Topology Nat

namespace DLMF.Confluent

/-- `t · Ci(t)² → 0` as `t → 0⁺`. -/
theorem ExpIntegralTransforms.tendsto_mul_cosIntegral_sq :
    Tendsto (fun t => t * Real.cosIntegral t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set c : ℝ → ℝ := fun t => -Real.cosIntegralCin t + Real.eulerMascheroniConstant
  have hc : Continuous c := ExpIntegralTransforms.continuous_cosIntegralCin.neg.add continuous_const
  have e : ∀ t, 0 < t → t * Real.cosIntegral t ^ 2 =
      t * c t ^ 2 + 2 * c t * (t * Real.log t) + (Real.log t * t ^ (1/2:ℝ)) ^ 2 := by
    intro t ht
    have : (t ^ (1/2:ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    rw [mul_pow, this, Real.cosIntegral]; ring
  have h1 : Tendsto (fun t => t * c t ^ 2) (𝓝[>] 0) (𝓝 (0 * c 0 ^ 2)) :=
    ((continuous_id.mul (hc.pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => 2 * c t * (t * Real.log t)) (𝓝[>] 0)
      (𝓝 (2 * c 0 * (0 * Real.log 0))) :=
    (((continuous_const.mul hc).mul Real.continuous_mul_log).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).pow 2
  have := (h1.add h2).add h3
  simp only [zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (e t ht).symm

/-- `t ↦ t · Ci(t)²` is continuous on `[0, R]`. -/
theorem ExpIntegralTransforms.continuousOn_mul_cosIntegral_sq (R : ℝ) :
    ContinuousOn (fun t => t * Real.cosIntegral t ^ 2) (Icc 0 R) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    have : ContinuousWithinAt (fun t => t * Real.cosIntegral t ^ 2) (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      simpa using ExpIntegralTransforms.tendsto_mul_cosIntegral_sq
    exact this.mono Icc_subset_Ici_self
  · exact (continuousAt_id.mul
        ((ExpIntegralTransforms.continuousAt_cosIntegral h).pow 2)).continuousWithinAt

/-- Integration by parts: `∫₀^R Ci² = R Ci(R)² - 2 ∫₀^R cos t · Ci(t) dt`. -/
theorem ExpIntegralTransforms.integral_cosIntegral_sq_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0:ℝ)..R, Real.cosIntegral t ^ 2 =
      R * Real.cosIntegral R ^ 2 - 2 * ∫ t in (0:ℝ)..R, Real.cos t * Real.cosIntegral t := by
  have hi1 : IntervalIntegrable (fun t => Real.cosIntegral t ^ 2) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact ExpIntegralTransforms.integrableOn_cosIntegral_sq.mono_set Ioc_subset_Ioi_self
  have hi2 := (ExpIntegralTransforms.intervalIntegrable_cos_mul_cosIntegral R).const_mul 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (ExpIntegralTransforms.continuousOn_mul_cosIntegral_sq R)
        (f' := fun t => Real.cosIntegral t ^ 2 +
      2 * (Real.cos t * Real.cosIntegral t)) (fun x hx => ?_) (hi1.add hi2)
  · rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  · have hx0 : 0 < x := hx.1
    have := (hasDerivAt_id x).mul ((Real.hasDerivAt_cosIntegral hx0).pow 2)
    refine this.congr_deriv ?_
    simp only [id, one_mul, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring

/-- `∫₀^∞ Ci(t)² dt = π/2`. -/
theorem ExpIntegralTransforms.integral_cosIntegral_sq : ∫ t in Ioi (0:ℝ),
    Real.cosIntegral t ^ 2 = π / 2 := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
      ExpIntegralTransforms.integrableOn_cosIntegral_sq tendsto_id
  refine tendsto_nhds_unique hlim ?_
  have h1 : Tendsto (fun R => R * Real.cosIntegral R ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4:ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    have h := ExpIntegralTransforms.abs_cosIntegral_le hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc R * |Real.cosIntegral R| ^ 2 ≤ R * (2 / R) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) hR.le
      _ = 4 / id R := by simp only [id]; field_simp; ring
  have := h1.sub (ExpIntegralTransforms.tendsto_integral_cos_mul_cosIntegral.const_mul 2)
  rw [show (0:ℝ) - 2 * -(π / 4) = π / 2 by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [id]
  rw [ExpIntegralTransforms.integral_cosIntegral_sq_eq hR]

/-- `t ↦ Si(t) - π/2` is continuous. -/
theorem ExpIntegralTransforms.continuous_sinIntegralTail : Continuous fun t =>
    Real.sinIntegral t - π / 2 :=
  ExpIntegralTransforms.continuous_sinIntegral.sub continuous_const

/-- `(Si - π/2)²` is integrable on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_sinIntegralTail_sq :
    IntegrableOn (fun t => (Real.sinIntegral t - π / 2) ^ 2) (Ioi 0) := by
  refine ExpIntegralTransforms.integrableOn_Ioi_of_bound (A := 9) (B := 0) (C := 4)
    (ExpIntegralTransforms.continuous_sinIntegralTail.pow 2).aestronglyMeasurable (fun t ht => ?_)
        (fun t ht => ?_)
  · have h := ExpIntegralTransforms.abs_sinIntegralTail_le_small ht.1.le ht.2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, zero_mul, add_zero]
    calc |Real.sinIntegral t - π / 2| ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 9 := by norm_num
  · have h := ExpIntegralTransforms.abs_sinIntegralTail_le (by linarith : (0:ℝ) < t)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |Real.sinIntegral t - π / 2| ^ 2 ≤ (2 / t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 4 / t ^ 2 := by ring

/-- Integration by parts: `∫₀^R (Si - π/2)² = R (Si(R) - π/2)² - 2 ∫₀^R sin t (Si(t) - π/2) dt`. -/
theorem ExpIntegralTransforms.integral_sinIntegralTail_sq_eq (R : ℝ) :
    ∫ t in (0:ℝ)..R, (Real.sinIntegral t - π / 2) ^ 2 =
      R * (Real.sinIntegral R - π / 2) ^ 2 -
        2 * ∫ t in (0:ℝ)..R, Real.sin t * (Real.sinIntegral t - π / 2) := by
  have hi1 : IntervalIntegrable (fun t => (Real.sinIntegral t - π / 2) ^ 2) volume 0 R :=
    (ExpIntegralTransforms.continuous_sinIntegralTail.pow 2).intervalIntegrable 0 R
  have hi2 : IntervalIntegrable
      (fun t => 2 * (Real.sin t * (Real.sinIntegral t - π / 2))) volume 0 R :=
    ((Real.continuous_sin.mul ExpIntegralTransforms.continuous_sinIntegralTail).intervalIntegrable
        0 R).const_mul 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t * (Real.sinIntegral t - π / 2) ^ 2)
        (f' := fun t => (Real.sinIntegral t - π / 2) ^ 2 +
      2 * (Real.sin t * (Real.sinIntegral t - π / 2))) (fun x _ => ?_) (hi1.add hi2)
  · rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  · have := (hasDerivAt_id x).mul (((Real.hasDerivAt_sinIntegral x).sub_const (π / 2)).pow 2)
    refine this.congr_deriv ?_
    simp only [id, one_mul, Nat.cast_ofNat, Pi.pow_apply]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [Real.sinc_of_ne_zero hx]
    field_simp
    ring

/-- `∫₀^∞ (Si(t) - π/2)² dt = π/2`. -/
theorem ExpIntegralTransforms.integral_sinIntegralTail_sq : ∫ t in Ioi (0:ℝ),
    (Real.sinIntegral t - π / 2) ^ 2 = π / 2 := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
      ExpIntegralTransforms.integrableOn_sinIntegralTail_sq tendsto_id
  refine tendsto_nhds_unique hlim ?_
  have h1 : Tendsto (fun R => R * (Real.sinIntegral R - π / 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4:ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    have h := ExpIntegralTransforms.abs_sinIntegralTail_le hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc R * |Real.sinIntegral R - π / 2| ^ 2 ≤ R * (2 / R) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) hR.le
      _ = 4 / id R := by simp only [id]; field_simp; ring
  have := h1.sub (ExpIntegralTransforms.tendsto_integral_sin_mul_sinIntegralTail.const_mul 2)
  rw [show (0:ℝ) - 2 * -(π / 4) = π / 2 by ring] at this
  refine this.congr' (Eventually.of_forall fun R => ?_)
  simp only [id]
  rw [ExpIntegralTransforms.integral_sinIntegralTail_sq_eq R]

/-- The primitive of `cos t si(t) + sin t Ci(t)`, continuous at `0`. -/
@[expose]
noncomputable def ExpIntegralTransforms.cosSiSinCiPrimitive (t : ℝ) : ℝ :=
  Real.sin t * (Real.sinIntegral t - π / 2) - Real.cos t *
      (-Real.cosIntegralCin t + Real.eulerMascheroniConstant) +
    (-Real.cosIntegralCin (2 * t) + Real.eulerMascheroniConstant) + Real.log 2 +
    Real.sin (t / 2) * Real.sinc (t / 2) * (t * Real.log t)

/-- Explicit formula for `ExpIntegralTransforms.cosSiSinCiPrimitive` at `t > 0`. -/
theorem ExpIntegralTransforms.cosSiSinCiPrimitive_eq {t : ℝ} (ht : 0 < t) :
    ExpIntegralTransforms.cosSiSinCiPrimitive t =
    Real.sin t * (Real.sinIntegral t - π / 2) - Real.cos t * Real.cosIntegral t +
        Real.cosIntegral (2 * t) := by
  have h1 : Real.sin (t / 2) * Real.sinc (t / 2) * (t * Real.log t) =
      (1 - Real.cos t) * Real.log t := by
    rw [Real.sinc_of_ne_zero (by positivity)]
    have : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      rw [h2, Real.cos_sq']; ring
    rw [this]; field_simp; ring
  rw [ExpIntegralTransforms.cosSiSinCiPrimitive, h1, Real.cosIntegral, Real.cosIntegral,
      Real.log_mul (by norm_num) ht.ne']
  ring

/-- `ExpIntegralTransforms.cosSiSinCiPrimitive` is continuous. -/
theorem ExpIntegralTransforms.continuous_cosSiSinCiPrimitive : Continuous
    ExpIntegralTransforms.cosSiSinCiPrimitive := by
  unfold ExpIntegralTransforms.cosSiSinCiPrimitive
  have hc := ExpIntegralTransforms.continuous_cosIntegralCin
  have hs := ExpIntegralTransforms.continuous_sinIntegral
  have hl := Real.continuous_mul_log
  fun_prop

/-- Derivative of `ExpIntegralTransforms.cosSiSinCiPrimitive`: `cos x (Si(x) - π/2) + sin x Ci(x)`
for `x > 0`. -/
theorem ExpIntegralTransforms.hasDerivAt_cosSiSinCiPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt ExpIntegralTransforms.cosSiSinCiPrimitive
        (Real.cos x * (Real.sinIntegral x - π / 2) + Real.sin x * Real.cosIntegral x) x := by
  have hev : ExpIntegralTransforms.cosSiSinCiPrimitive =ᶠ[𝓝 x] fun t =>
      Real.sin t * (Real.sinIntegral t - π / 2) - Real.cos t * Real.cosIntegral t +
          Real.cosIntegral (2 * t) := by
    filter_upwards [lt_mem_nhds hx] with t ht using ExpIntegralTransforms.cosSiSinCiPrimitive_eq ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 := (Real.hasDerivAt_sin x).mul ((Real.hasDerivAt_sinIntegral x).sub_const (π / 2))
  have h2 := (Real.hasDerivAt_cos x).mul (Real.hasDerivAt_cosIntegral hx)
  have h3 := (Real.hasDerivAt_cosIntegral (by positivity : 0 < 2 * x)).comp x
    ((hasDerivAt_id x).const_mul 2)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [Real.sinc_of_ne_zero hx.ne', Real.cos_two_mul]
  simp only [mul_one]
  have := Real.sin_sq_add_cos_sq x
  field_simp
  nlinarith [this]

/-- `ExpIntegralTransforms.cosSiSinCiPrimitive 0 = log 2`. -/
theorem ExpIntegralTransforms.cosSiSinCiPrimitive_zero : ExpIntegralTransforms.cosSiSinCiPrimitive 0
    = Real.log 2 := by
  simp [ExpIntegralTransforms.cosSiSinCiPrimitive, Real.cosIntegralCin]

/-- `ExpIntegralTransforms.cosSiSinCiPrimitive(t) → 0` as `t → ∞`. -/
theorem ExpIntegralTransforms.tendsto_cosSiSinCiPrimitive : Tendsto
    ExpIntegralTransforms.cosSiSinCiPrimitive atTop (𝓝 0) := by
  have hb : ∀ (f g : ℝ → ℝ), (∀ x, |f x| ≤ 1) → Tendsto g atTop (𝓝 0) →
      Tendsto (fun x => f x * g x) atTop (𝓝 0) := fun f g hf hg => by
    refine squeeze_zero_norm (a := fun x => ‖g x‖) (fun x => ?_) (by simpa using hg.norm)
    rw [norm_mul, Real.norm_eq_abs (f x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  have h1 := hb _ _ Real.abs_sin_le_one ExpIntegralTransforms.tendsto_sinIntegralTail_real
  have h2 := hb _ _ Real.abs_cos_le_one ExpIntegralTransforms.tendsto_cosIntegral_real
  have h3 := ExpIntegralTransforms.tendsto_cosIntegral_real.comp
      (tendsto_id.const_mul_atTop two_pos)
  have := (h1.sub h2).add h3
  simp only [sub_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [ExpIntegralTransforms.cosSiSinCiPrimitive_eq ht]; rfl

/-- `∫₀^R (cos t (Si(t) - π/2) + sin t Ci(t)) dt = ExpIntegralTransforms.cosSiSinCiPrimitive R - log
2`. -/
theorem ExpIntegralTransforms.integral_cos_si_add_sin_ci {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0:ℝ)..R, (Real.cos t * (Real.sinIntegral t - π / 2) + Real.sin t * Real.cosIntegral t) =
      ExpIntegralTransforms.cosSiSinCiPrimitive R - Real.log 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      ExpIntegralTransforms.continuous_cosSiSinCiPrimitive.continuousOn
    (fun x hx => ExpIntegralTransforms.hasDerivAt_cosSiSinCiPrimitive hx.1)
    (((Real.continuous_cos.mul ExpIntegralTransforms.continuous_sinIntegralTail).add
      ExpIntegralTransforms.continuous_sin_mul_cosIntegral).intervalIntegrable 0 R),
          ExpIntegralTransforms.cosSiSinCiPrimitive_zero]

/-- `Ci · (Si - π/2)` is integrable on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_cosIntegral_mul_sinIntegralTail :
    IntegrableOn (fun t => Real.cosIntegral t * (Real.sinIntegral t - π / 2)) (Ioi 0) := by
  refine ExpIntegralTransforms.integrableOn_Ioi_of_bound (A := 6) (B := 12) (C := 4)
    (ExpIntegralTransforms.measurable_cosIntegral.mul
        ExpIntegralTransforms.continuous_sinIntegralTail.measurable).aestronglyMeasurable
    (fun t ht => ?_) (fun t ht => ?_)
  · have h := ExpIntegralTransforms.abs_cosIntegral_le_small ht.1 ht.2
    have h' := ExpIntegralTransforms.abs_sinIntegralTail_le_small ht.1.le ht.2
    have h1 := ExpIntegralTransforms.rpow_quarter_le ht.1 ht.2
    rw [abs_mul]
    calc |Real.cosIntegral t| * |Real.sinIntegral t - π / 2| ≤ (2 + 4 * t ^ (-(1/4:ℝ))) * 3 :=
          mul_le_mul h h' (abs_nonneg _)
            (by have := Real.rpow_nonneg ht.1.le (-(1/4:ℝ)); linarith)
      _ ≤ 6 + 12 * t ^ (-(1/2:ℝ)) := by nlinarith
  · have ht0 : (0:ℝ) < t := by linarith
    have h := ExpIntegralTransforms.abs_cosIntegral_le ht0
    have h' := ExpIntegralTransforms.abs_sinIntegralTail_le ht0
    rw [abs_mul]
    calc |Real.cosIntegral t| * |Real.sinIntegral t - π / 2| ≤ (2 / t) * (2 / t) :=
          mul_le_mul h h' (abs_nonneg _) (by positivity)
      _ = 4 / t ^ 2 := by ring

/-- Integration by parts for `∫₀^R Ci(t) (Si(t) - π/2) dt`. -/
theorem ExpIntegralTransforms.integral_cosIntegral_mul_sinIntegralTail_eq {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0:ℝ)..R, Real.cosIntegral t * (Real.sinIntegral t - π / 2) =
      R * Real.cosIntegral R * (Real.sinIntegral R - π / 2) -
          (ExpIntegralTransforms.cosSiSinCiPrimitive R - Real.log 2) := by
  have hi1 : IntervalIntegrable (fun t => Real.cosIntegral t * (Real.sinIntegral t - π / 2))
      volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    exact ExpIntegralTransforms.integrableOn_cosIntegral_mul_sinIntegralTail.mono_set
        Ioc_subset_Ioi_self
  have hi2 : IntervalIntegrable
      (fun t => Real.cos t * (Real.sinIntegral t - π / 2) + Real.sin t *
          Real.cosIntegral t) volume 0 R :=
    ((Real.continuous_cos.mul ExpIntegralTransforms.continuous_sinIntegralTail).add
      ExpIntegralTransforms.continuous_sin_mul_cosIntegral).intervalIntegrable 0 R
  have hc : Continuous fun t => t * Real.cosIntegral t * (Real.sinIntegral t - π / 2) :=
    ExpIntegralTransforms.continuous_mul_cosIntegral.mul
        ExpIntegralTransforms.continuous_sinIntegralTail
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc.continuousOn
    (f' := fun t => Real.cosIntegral t * (Real.sinIntegral t - π / 2) +
      (Real.cos t * (Real.sinIntegral t - π / 2) + Real.sin t * Real.cosIntegral t))
          (fun x hx => ?_)
    (hi1.add hi2)
  · rw [intervalIntegral.integral_add hi1 hi2,
        ExpIntegralTransforms.integral_cos_si_add_sin_ci hR] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  · have hx0 : 0 < x := hx.1
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosIntegral hx0)).mul
      ((Real.hasDerivAt_sinIntegral x).sub_const (π / 2))
    refine this.congr_deriv ?_
    rw [Real.sinc_of_ne_zero hx0.ne']
    simp only [id, one_mul, Pi.mul_apply]
    field_simp
    ring

/-- `∫₀^∞ Ci(t) (Si(t) - π/2) dt = log 2`. -/
theorem ExpIntegralTransforms.integral_cosIntegral_mul_sinIntegralTail :
    ∫ t in Ioi (0:ℝ), Real.cosIntegral t * (Real.sinIntegral t - π / 2) = Real.log 2 := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
      ExpIntegralTransforms.integrableOn_cosIntegral_mul_sinIntegralTail
    tendsto_id
  refine tendsto_nhds_unique hlim ?_
  have h1 : Tendsto (fun R => R * Real.cosIntegral R * (Real.sinIntegral R - π / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (4:ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    have h := ExpIntegralTransforms.abs_cosIntegral_le hR
    have h' := ExpIntegralTransforms.abs_sinIntegralTail_le hR
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hR]
    calc R * |Real.cosIntegral R| * |Real.sinIntegral R - π / 2| ≤ R * (2 / R) * (2 / R) := by
          gcongr
      _ = 4 / id R := by simp only [id]; field_simp; ring
  have := h1.sub (ExpIntegralTransforms.tendsto_cosSiSinCiPrimitive.sub_const (Real.log 2))
  rw [show (0:ℝ) - (0 - Real.log 2) = Real.log 2 by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [id]
  rw [ExpIntegralTransforms.integral_cosIntegral_mul_sinIntegralTail_eq hR]

/-- Real `E₁` through `Ein`, defined for all real `t`. -/
@[expose]
noncomputable def ExpIntegralTransforms.realE1 (t : ℝ) : ℝ := Real.expIntegralEin t - Real.log t -
    Real.eulerMascheroniConstant

/-- The entire exponential integral `Ein` is continuous on `ℝ`. -/
theorem ExpIntegralTransforms.continuous_expIntegralEin : Continuous Real.expIntegralEin := by
  have h : Real.expIntegralEin = fun x : ℝ => (expIntegralEin (x:ℂ)).re := by
    funext x; rw [expIntegralEin_ofReal]; simp
  rw [h]
  exact Complex.continuous_re.comp (differentiable_expIntegralEin.continuous.comp continuous_ofReal)

/-- `E₁(t)` equals the real function `ExpIntegralTransforms.realE1 t` for `t > 0`. -/
theorem ExpIntegralTransforms.E1_ofReal {t : ℝ} (ht : 0 < t) : expIntegralE 1 t =
    (ExpIntegralTransforms.realE1 t : ℂ) :=
  expIntegralE_one_eq_Ein ht

/-- Derivative of the real `E₁`: `-e^{-x}/x` for `x > 0`. -/
theorem ExpIntegralTransforms.hasDerivAt_realE1 {x : ℝ} (hx : 0 < x) : HasDerivAt
    ExpIntegralTransforms.realE1 (-Real.exp (-x) / x) x := by
  have := ((LogIntegralPrincipalValue.hasDerivAt_ein hx.ne').sub
      (Real.hasDerivAt_log hx.ne')).sub_const
    Real.eulerMascheroniConstant
  refine this.congr_deriv ?_
  field_simp; ring

/-- `0 ≤ E₁(t) ≤ e^{-t}/t` for `t > 0`. -/
theorem ExpIntegralTransforms.realE1_bounds {t : ℝ} (ht : 0 < t) : 0 ≤
    ExpIntegralTransforms.realE1 t ∧ ExpIntegralTransforms.realE1 t ≤ Real.exp (-t) / t := by
  have h := expIntegralE_one_eq_integral ht
  rw [ExpIntegralTransforms.E1_ofReal ht, ofReal_inj] at h
  rw [h]
  have hi := integrableOn_exp_neg_div ht
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    have : (0:ℝ) < s := lt_trans ht hs
    positivity
  · have he := exp_neg_integrableOn_Ioi t one_pos
    simp only [neg_mul, one_mul] at he
    have hi2 : IntegrableOn (fun s : ℝ => Real.exp (-s) / t) (Ioi t) := he.div_const t
    calc ∫ s in Ioi t, Real.exp (-s) / s ≤ ∫ s in Ioi t, Real.exp (-s) / t :=
          setIntegral_mono_on hi hi2 measurableSet_Ioi fun s hs =>
            div_le_div_of_nonneg_left (Real.exp_pos _).le ht (le_of_lt hs)
      _ = Real.exp (-t) / t := by rw [integral_div, integral_exp_neg_Ioi]

/-- `|Ein(t)| ≤ 1` for `0 ≤ t ≤ 1`. -/
theorem ExpIntegralTransforms.abs_expIntegralEin_le {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : |Real.expIntegralEin t| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun s : ℝ => (1 - Real.exp (-s)) / s) (fun s hs => ?_)
  · rw [Real.expIntegralEin, ← Real.norm_eq_abs]
    calc _ ≤ 1 * |t - 0| := h
      _ ≤ 1 := by rw [sub_zero, abs_of_nonneg ht]; linarith
  · rw [uIoc_of_le ht] at hs
    have hs0 : 0 < s := hs.1
    have h1 := Real.add_one_le_exp (-s)
    have h2 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, abs_of_pos (by linarith), div_le_one hs0]
    linarith

/-- `|E₁(t)| ≤ 2 + 4 t^{-1/4}` for `0 < t ≤ 1`. -/
theorem ExpIntegralTransforms.abs_realE1_le_small {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |ExpIntegralTransforms.realE1 t| ≤ 2 + 4 * t ^ (-(1/4:ℝ)) := by
  have h1 := ExpIntegralTransforms.abs_expIntegralEin_le ht.le ht1
  have h2 := ExpIntegralTransforms.abs_log_le ht ht1
  have h3 := Real.eulerMascheroniConstant_lt_two_thirds
  have h4 := Real.one_half_lt_eulerMascheroniConstant
  rw [ExpIntegralTransforms.realE1]
  calc |Real.expIntegralEin t - Real.log t - Real.eulerMascheroniConstant|
      ≤ |Real.expIntegralEin t| + |Real.log t| + |Real.eulerMascheroniConstant| := by
        have := abs_sub (Real.expIntegralEin t - Real.log t) Real.eulerMascheroniConstant
        have := abs_sub (Real.expIntegralEin t) (Real.log t)
        linarith
    _ ≤ 2 + 4 * t ^ (-(1/4:ℝ)) := by
        rw [abs_of_pos (by linarith : (0:ℝ) < Real.eulerMascheroniConstant)]; linarith

/-- `|E₁(t)| ≤ 1/t` for `t ≥ 1`. -/
theorem ExpIntegralTransforms.realE1_le_recip {t : ℝ} (ht : 1 ≤ t) : |ExpIntegralTransforms.realE1
    t| ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h1, h2⟩ := ExpIntegralTransforms.realE1_bounds ht0
  rw [abs_of_nonneg h1]
  refine h2.trans (div_le_div_of_nonneg_right ?_ ht0.le)
  exact Real.exp_le_one_iff.2 (by linarith)

/-- The real `E₁` is measurable. -/
theorem ExpIntegralTransforms.measurable_realE1 : Measurable ExpIntegralTransforms.realE1 := by
  unfold ExpIntegralTransforms.realE1
  exact (ExpIntegralTransforms.continuous_expIntegralEin.measurable.sub
      Real.measurable_log).sub_const _

/-- `E₁²` is integrable on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_realE1_sq : IntegrableOn
    (fun t => ExpIntegralTransforms.realE1 t ^ 2) (Ioi 0) := by
  refine ExpIntegralTransforms.integrableOn_Ioi_of_bound (A := 4) (B := 32) (C := 1)
    (ExpIntegralTransforms.measurable_realE1.pow_const 2).aestronglyMeasurable (fun t ht => ?_)
        (fun t ht => ?_)
  · have h := ExpIntegralTransforms.abs_realE1_le_small ht.1 ht.2
    have h1 := ExpIntegralTransforms.rpow_quarter_le ht.1 ht.2
    have h2 := ExpIntegralTransforms.one_le_rpow ht.1 ht.2
    have hq : (t ^ (-(1/4:ℝ))) ^ 2 = t ^ (-(1/2:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |ExpIntegralTransforms.realE1 t| ^ 2 ≤ (2 + 4 * t ^ (-(1/4:ℝ))) ^ 2 :=
           pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 4 + 16 * t ^ (-(1/4:ℝ)) + 16 * (t ^ (-(1/4:ℝ))) ^ 2 := by ring
      _ ≤ 4 + 32 * t ^ (-(1/2:ℝ)) := by rw [hq]; nlinarith
  · have h := ExpIntegralTransforms.realE1_le_recip ht.le
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |ExpIntegralTransforms.realE1 t| ^ 2 ≤ (1 / t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = 1 / t ^ 2 := by ring

/-- `e^{-t} E₁(t)` is integrable on `(0, ∞)`. -/
theorem ExpIntegralTransforms.integrableOn_exp_mul_realE1 :
    IntegrableOn (fun t => Real.exp (-t) * ExpIntegralTransforms.realE1 t) (Ioi 0) := by
  refine ExpIntegralTransforms.integrableOn_Ioi_of_bound (A := 2) (B := 4) (C := 1)
    ((Real.continuous_exp.comp continuous_neg).measurable.mul
        ExpIntegralTransforms.measurable_realE1).aestronglyMeasurable
    (fun t ht => ?_) (fun t ht => ?_)
  · have h := ExpIntegralTransforms.abs_realE1_le_small ht.1 ht.2
    have h1 := ExpIntegralTransforms.rpow_quarter_le ht.1 ht.2
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t) * |ExpIntegralTransforms.realE1 t| ≤ 1 * |ExpIntegralTransforms.realE1 t| :=
          mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ ≤ 2 + 4 * t ^ (-(1/2:ℝ)) := by linarith
  · have ht0 : (0:ℝ) < t := by linarith
    have h := ExpIntegralTransforms.realE1_le_recip ht.le
    have he : Real.exp (-t) ≤ 1 / t := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le ht0 (by linarith [Real.add_one_le_exp t])
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t) * |ExpIntegralTransforms.realE1 t| ≤ (1 / t) * (1 / t) :=
          mul_le_mul he h (abs_nonneg _) (by positivity)
      _ = 1 / t ^ 2 := by ring

/-- `t (c(t) + log t)² → 0` as `t → 0⁺` for continuous `c`. -/
theorem ExpIntegralTransforms.tendsto_mul_sq_add_log {c : ℝ → ℝ} (hc : Continuous c) (σ : ℝ) :
    Tendsto (fun t => t * (c t + σ * Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have e : ∀ t, 0 < t → t * (c t + σ * Real.log t) ^ 2 =
      t * c t ^ 2 + 2 * σ * c t * (t * Real.log t) + σ ^ 2 * (Real.log t * t ^ (1/2:ℝ)) ^ 2 := by
    intro t ht
    have : (t ^ (1/2:ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    rw [mul_pow (Real.log t), this]; ring
  have h1 : Tendsto (fun t => t * c t ^ 2) (𝓝[>] 0) (𝓝 (0 * c 0 ^ 2)) :=
    ((continuous_id.mul (hc.pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => 2 * σ * c t * (t * Real.log t)) (𝓝[>] 0)
      (𝓝 (2 * σ * c 0 * (0 * Real.log 0))) :=
    (((continuous_const.mul hc).mul Real.continuous_mul_log).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).pow
      2).const_mul (σ ^ 2)
  have := (h1.add h2).add h3
  simp only [zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (e t ht).symm

end DLMF.Confluent

end
