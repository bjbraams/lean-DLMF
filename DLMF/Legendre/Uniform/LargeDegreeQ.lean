/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.Asymptotics.Basic
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMF.Bessel.KIntegrals
import DLMF.Gamma.Asymptotics.ShiftedStirling
import DLMFMathlib.Analysis.Asymptotics.ShiftedPowerLaplace
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.HyperbolicRatio
import DLMFMathlib.MeasureTheory.Integral.WeightedTail
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Uniform large-degree asymptotics of the Olver Legendre function

A logarithmic radial variable in the exterior integral for Olver's function puts it in
Laplace form. The positive-axis Bessel `K` integral has the same shifted power weight.
A tilted first moment and the positive-ray Gamma ratio estimate give DLMF 14.15.14 uniformly
for all positive hyperbolic radii.
-/

public noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace DLMF.Legendre

open DLMF.Bessel

namespace LargeDegreeQ

/-- Logarithmic correction comparing a hyperbolic difference with a shifted power. -/
private def logCorrection (ξ r : ℝ) : ℝ :=
  Real.logSinhRatio (ξ + r / 2) + Real.logSinhRatio (r / 2) - Real.logSinhRatio ξ

/-- Interval bounds for the logarithmic correction. -/
private theorem logCorrection_mem_Icc {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    logCorrection ξ r ∈ Icc 0 r := by
  obtain ⟨hl, hu⟩ := Real.logSinhRatio_sub_bound hξ (show ξ < ξ + r / 2 by linarith)
  obtain ⟨hl', hu'⟩ := Real.logSinhRatio_nonneg_and_le (half_pos hr)
  unfold logCorrection
  constructor <;> linarith

/-- Factor the hyperbolic cosine difference using normalized hyperbolic sines. -/
private theorem cosh_sub_eq_shiftedPower_base {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    Real.cosh (ξ + r) - Real.cosh ξ =
      (Real.sinh ξ / (2 * ξ)) * ((r * (2 * ξ + r)) * Real.exp (logCorrection ξ r)) := by
  let p := ξ + r / 2
  let q := r / 2
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := half_pos hr
  have hs := Real.sinh_pos_iff.mpr hξ
  have he : Real.cosh (ξ + r) - Real.cosh ξ = 2 * Real.sinh p * Real.sinh q := by
    calc
      _ = Real.cosh (p + q) - Real.cosh (p - q) := congrArg₂ Sub.sub
        (congrArg Real.cosh (by unfold p q; ring)) (congrArg Real.cosh (by unfold p q; ring))
      _ = _ := by rw [Real.cosh_add p q, Real.cosh_sub p q]; ring
  rw [he]
  change _ = _ * (_ * Real.exp (Real.logSinhRatio p + Real.logSinhRatio q - Real.logSinhRatio ξ))
  rw [Real.exp_sub, Real.exp_add, Real.logSinhRatio_def, Real.logSinhRatio_def,
    Real.logSinhRatio_def, Real.exp_log (div_pos (Real.sinh_pos_iff.mpr hp) hp),
    Real.exp_log (div_pos (Real.sinh_pos_iff.mpr hq) hq), Real.exp_log (div_pos hs hξ)]
  field_simp [hξ.ne', hp.ne', hq.ne', hs.ne']
  unfold p q
  ring

/-- Multiplicative correction for the shifted-power approximation. -/
private def distortion (a ξ r : ℝ) : ℝ := Real.exp (a * logCorrection ξ r)

/-- Exponential upper bound for the multiplicative correction. -/
private theorem distortion_le (a : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    distortion a ξ r ≤ Real.exp (|a| * r) ∧
      |distortion a ξ r - 1| ≤ (|a| * r) * Real.exp (|a| * r) := by
  have h := logCorrection_mem_Icc hξ hr
  have hB : |a * logCorrection ξ r| ≤ |a| * r := by
    rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  constructor
  · exact Real.exp_le_exp.mpr ((le_abs_self _).trans hB)
  · exact (TauCeti.abs_exp_sub_one_le_mul_exp_abs _).trans
      (mul_le_mul hB (Real.exp_le_exp.mpr hB) (Real.exp_pos _).le ((abs_nonneg _).trans hB))

/-- Rewrite a real power of the hyperbolic difference with its correction. -/
private theorem cosh_sub_rpow_eq (a : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    (Real.cosh (ξ + r) - Real.cosh ξ) ^ a =
      (Real.sinh ξ / (2 * ξ)) ^ a * (Real.shiftedPowerWeight a (2 * ξ) r * distortion a ξ r) := by
  have hs := Real.sinh_pos_iff.mpr hξ
  have hbase : 0 < r * (2 * ξ + r) := mul_pos hr (by positivity)
  rw [cosh_sub_eq_shiftedPower_base hξ hr,
    Real.mul_rpow (by positivity) (mul_nonneg hbase.le (Real.exp_pos _).le),
    Real.mul_rpow hbase.le (Real.exp_pos _).le, Real.shiftedPowerWeight_def, distortion,
    ← Real.exp_mul, mul_comm (logCorrection ξ r)]

/-- Shifted-power Laplace kernel for comparison with Bessel K. -/
private def laplaceKernel (a k ξ r : ℝ) : ℝ :=
  Real.shiftedPowerWeight a (2 * ξ) r * Real.exp (-(k * r))

/-- Integrability of the comparison Laplace kernel on the positive ray. -/
private theorem integrableOn_laplaceKernel {a k ξ : ℝ} (ha : -1 < a) (hk : 0 < k) (hξ : 0 < ξ) :
    IntegrableOn (laplaceKernel a k ξ) (Ioi 0) := by
  have h := Real.integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (b := 2 * ξ) (q := 0)
    (show -1 < a + 0 by rwa [add_zero]) (by positivity) hk
  change IntegrableOn (fun r => Real.shiftedPowerWeight a (2 * ξ) r * Real.exp (-(k * r))) (Ioi 0)
  simpa only [Real.rpow_zero, one_mul] using h

/-- Integrability after multiplication by the hyperbolic correction. -/
private theorem integrableOn_distortedKernel {a k ξ : ℝ} (ha : -1 < a) (hk : |a| < k)
    (hξ : 0 < ξ) :
    IntegrableOn (fun r => laplaceKernel a k ξ r * distortion a ξ r) (Ioi 0) := by
  refine (integrableOn_laplaceKernel ha (sub_pos.mpr hk) hξ).mono'
    (by
      unfold laplaceKernel distortion logCorrection Real.logSinhRatio Real.shiftedPowerWeight
      fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  have hr' : 0 < r := hr
  have hw := (Real.shiftedPowerWeight_pos a (show 0 < 2 * ξ by positivity) hr').le
  have hF : 0 ≤ laplaceKernel a k ξ r := mul_nonneg hw (Real.exp_pos _).le
  have hR : 0 ≤ distortion a ξ r := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hF hR)]
  refine (mul_le_mul_of_nonneg_left (distortion_le a hξ hr').1 hF).trans_eq ?_
  unfold laplaceKernel
  rw [mul_assoc, ← Real.exp_add, show -(k * r) + |a| * r = -((k - |a|) * r) by ring]

/-- Logarithmic coordinate translating the exterior endpoint to zero. -/
private def exteriorRadialCoordinate (ξ t : ℝ) : ℝ :=
  Real.log (Real.cosh ξ + Real.sinh ξ * Real.cosh t) - ξ

/-- Positivity of the argument of the radial logarithm. -/
private theorem cosh_plus_sinh_mul_cosh_pos {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    0 < Real.cosh ξ + Real.sinh ξ * Real.cosh t :=
  add_pos (Real.cosh_pos _) (mul_pos (Real.sinh_pos_iff.mpr hξ) (Real.cosh_pos _))

/-- Derivative of the logarithmic radial coordinate. -/
private theorem hasDerivAt_exteriorRadialCoordinate {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    HasDerivAt (exteriorRadialCoordinate ξ)
      (Real.sinh ξ * Real.sinh t / (Real.cosh ξ + Real.sinh ξ * Real.cosh t)) t := by
  have h := (((Real.hasDerivAt_cosh t).const_mul (Real.sinh ξ)).const_add (Real.cosh ξ)).log
    (cosh_plus_sinh_mul_cosh_pos hξ t).ne'
  unfold exteriorRadialCoordinate
  simpa only [div_eq_mul_inv, mul_comm (Real.sinh ξ * Real.sinh t)] using h.sub_const ξ

/-- Strict increase of the radial coordinate on the positive ray. -/
private theorem exteriorRadialCoordinate_strictMonoOn {ξ : ℝ} (hξ : 0 < ξ) :
    StrictMonoOn (exteriorRadialCoordinate ξ) (Ici 0) := by
  intro a ha b hb hab
  unfold exteriorRadialCoordinate
  apply sub_lt_sub_right
  apply Real.log_lt_log (cosh_plus_sinh_mul_cosh_pos hξ a)
  refine add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ?_ (Real.sinh_pos_iff.mpr hξ))
  exact Real.cosh_lt_cosh.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])

/-- The radial coordinate maps zero to zero. -/
private theorem exteriorRadialCoordinate_zero (ξ : ℝ) : exteriorRadialCoordinate ξ 0 = 0 := by
  simp only [exteriorRadialCoordinate, Real.cosh_zero, mul_one, Real.cosh_add_sinh,
    Real.log_exp, sub_self]

/-- Image of the radial interval under the logarithmic coordinate. -/
private theorem image_exteriorRadialCoordinate {ξ : ℝ} (hξ : 0 < ξ) :
    exteriorRadialCoordinate ξ '' Ioi 0 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : 0 < t := ht
    have ht'' : t ∈ Ici (0 : ℝ) := ht'.le
    change 0 < exteriorRadialCoordinate ξ t
    simpa only [exteriorRadialCoordinate_zero] using
      exteriorRadialCoordinate_strictMonoOn hξ (show (0 : ℝ) ∈ Ici 0 by simp) ht'' ht'
  · intro hr
    have hs := Real.sinh_pos_iff.mpr hξ
    have h' : 1 < (Real.exp (ξ + r) - Real.cosh ξ) / Real.sinh ξ := by
      rw [lt_div_iff₀ hs, one_mul]
      have h := Real.exp_lt_exp.mpr (show ξ < ξ + r by linarith [hr.out])
      rw [← Real.cosh_add_sinh] at h
      linarith
    let t := Real.arcosh ((Real.exp (ξ + r) - Real.cosh ξ) / Real.sinh ξ)
    have ht : 0 < t := Real.arcosh_pos h'
    refine ⟨t, ht, ?_⟩
    unfold exteriorRadialCoordinate t
    rw [Real.cosh_arcosh h'.le,
      show Real.sinh ξ * ((Real.exp (ξ + r) - Real.cosh ξ) / Real.sinh ξ) =
        Real.exp (ξ + r) - Real.cosh ξ by field_simp [hs.ne'],
      add_sub_cancel, Real.log_exp, add_sub_cancel_left]

/-- Hyperbolic cosine identity in the new radial coordinate. -/
private theorem cosh_exteriorRadialCoordinate (ξ v : ℝ) (hξ : 0 < ξ) :
    let x := Real.cosh ξ
    let s := Real.sinh ξ
    let X := x + s * Real.cosh v
    let r := exteriorRadialCoordinate ξ v
    Real.cosh (ξ + r) - x = (Real.sinh v ^ 2 * s ^ 2) / (2 * X) := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  let X := x + s * Real.cosh v
  let r := exteriorRadialCoordinate ξ v
  have hX : 0 < X := cosh_plus_sinh_mul_cosh_pos hξ v
  have he : ξ + r = Real.log X := by
    change ξ + (Real.log X - ξ) = Real.log X
    ring
  change Real.cosh (ξ + r) - x = _
  rw [he, Real.cosh_eq, Real.exp_neg, Real.exp_log hX]
  have hs : x ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ξ
  have ht := Real.cosh_sq_sub_sinh_sq v
  have hY : X ^ 2 + 1 - 2 * X * x = Real.sinh v ^ 2 * s ^ 2 := by
    unfold X
    linear_combination -hs + s ^ 2 * ht
  calc
    _ = (X ^ 2 + 1 - 2 * X * x) / (2 * X) := by field_simp [hX.ne']
    _ = _ := by rw [hY]

/-- Real exterior integral kernel for Olver Q. -/
private def exteriorKernel (ν μ ξ v : ℝ) : ℝ :=
  (Real.sinh v) ^ (2 * μ) / (Real.cosh ξ + Real.sinh ξ * Real.cosh v) ^ (ν + μ + 1)

/-- Laplace kernel after the logarithmic radial substitution. -/
private def translatedKernel (ν μ ξ r : ℝ) : ℝ :=
  (Real.cosh (ξ + r) - Real.cosh ξ) ^ (μ - 1 / 2) * Real.exp (-((ν + 1 / 2) * (ξ + r)))

/-- Express the translated kernel through the corrected comparison kernel. -/
private theorem translatedKernel_eq_distorted (ν μ : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    translatedKernel ν μ ξ r =
      ((Real.sinh ξ / (2 * ξ)) ^ (μ - 1 / 2) * Real.exp (-((ν + 1 / 2) * ξ))) *
        (laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r * distortion (μ - 1 / 2) ξ r) := by
  rw [translatedKernel, cosh_sub_rpow_eq (μ - 1 / 2) hξ hr,
    show -((ν + 1 / 2) * (ξ + r)) = -((ν + 1 / 2) * ξ) + -((ν + 1 / 2) * r) by ring,
    Real.exp_add, laplaceKernel]
  ring

/-- Jacobian identity for the exterior substitution. -/
private theorem exteriorKernel_eq_jacobian (ν μ : ℝ) {ξ v : ℝ} (hξ : 0 < ξ) (hv : 0 < v) :
    exteriorKernel ν μ ξ v =
      (Real.sinh ξ * Real.sinh v / (Real.cosh ξ + Real.sinh ξ * Real.cosh v)) *
        ((2 : ℝ) ^ (μ - 1 / 2) / Real.sinh ξ ^ (2 * μ) *
          translatedKernel ν μ ξ (exteriorRadialCoordinate ξ v)) := by
  let a := μ - 1 / 2
  let k := ν + 1 / 2
  let s := Real.sinh ξ
  let S := Real.sinh v
  let X := Real.cosh ξ + s * Real.cosh v
  let r := exteriorRadialCoordinate ξ v
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hS : 0 < S := Real.sinh_pos_iff.mpr hv
  have hX : 0 < X := cosh_plus_sinh_mul_cosh_pos hξ v
  have he : ξ + r = Real.log X := by
    change ξ + (Real.log X - ξ) = Real.log X
    ring
  have hY := cosh_exteriorRadialCoordinate ξ v hξ
  change Real.cosh (ξ + r) - Real.cosh ξ = S ^ 2 * s ^ 2 / (2 * X) at hY
  have hP : (S ^ 2 * s ^ 2 / (2 * X)) ^ a = (S ^ (2 * a) * s ^ (2 * a)) / (2 ^ a * X ^ a) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX.le,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hS.le, ← Real.rpow_mul hs.le]
    norm_num
  have hE : Real.exp (-(k * (ξ + r))) = X ^ (-k) := by
    rw [he, Real.rpow_def_of_pos hX]
    congr 1
    ring
  have hSa : S ^ (2 * a) * S = S ^ (2 * μ) := by
    rw [← Real.rpow_add_one hS.ne', show 2 * a + 1 = 2 * μ by unfold a; ring]
  have hsa : s ^ (2 * a) * s = s ^ (2 * μ) := by
    rw [← Real.rpow_add_one hs.ne', show 2 * a + 1 = 2 * μ by unfold a; ring]
  have hXa : X ^ a * X * X ^ k = X ^ (ν + μ + 1) := by
    rw [← Real.rpow_add_one hX.ne', ← Real.rpow_add hX,
      show a + 1 + k = ν + μ + 1 by unfold a k; ring]
  change S ^ (2 * μ) / X ^ (ν + μ + 1) =
    s * S / X * (2 ^ a / s ^ (2 * μ) *
      ((Real.cosh (ξ + r) - Real.cosh ξ) ^ a * Real.exp (-(k * (ξ + r)))))
  rw [hY, hP, hE, Real.rpow_neg hX.le, ← hXa, ← hSa, ← hsa]
  field_simp [hs.ne', hS.ne', hX.ne', (Real.rpow_pos_of_pos hX a).ne',
    (Real.rpow_pos_of_pos hX k).ne', (Real.rpow_pos_of_pos hs (2 * a)).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a).ne']

/-- Transform the exterior integral to the translated Laplace integral. -/
private theorem integral_exteriorKernel_eq_translated {ν μ ξ : ℝ} (hμ : 0 ≤ μ)
    (hν : |μ - 1 / 2| < ν + 1 / 2) (hξ : 0 < ξ) :
    IntegrableOn (exteriorKernel ν μ ξ) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), exteriorKernel ν μ ξ v) =
        (2 ^ (μ - 1 / 2) / Real.sinh ξ ^ (2 * μ)) *
          ∫ r in Ioi (0 : ℝ), translatedKernel ν μ ξ r := by
  let a := μ - 1 / 2
  let k := ν + 1 / 2
  let C := (2 : ℝ) ^ a / Real.sinh ξ ^ (2 * μ)
  let F (r : ℝ) := C * translatedKernel ν μ ξ r
  let d (v : ℝ) := Real.sinh ξ * Real.sinh v / (Real.cosh ξ + Real.sinh ξ * Real.cosh v)
  have ha : -1 < a := by unfold a; linarith
  have hI : IntegrableOn (translatedKernel ν μ ξ) (Ioi 0) := by
    have hi : IntegrableOn (fun r => ((Real.sinh ξ / (2 * ξ)) ^ a * Real.exp (-(k * ξ))) *
        (laplaceKernel a k ξ r * distortion a ξ r)) (Ioi 0) :=
      (integrableOn_distortedKernel ha hν hξ).const_mul _
    exact hi.congr_fun (fun r hr => (translatedKernel_eq_distorted ν μ hξ hr).symm)
      measurableSet_Ioi
  have hd (v : ℝ) (_ : v ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (exteriorRadialCoordinate ξ) (d v) (Ioi 0) v :=
    (hasDerivAt_exteriorRadialCoordinate hξ v).hasDerivWithinAt
  have hm := (exteriorRadialCoordinate_strictMonoOn hξ).mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  have he : EqOn (fun v => |d v| • F (exteriorRadialCoordinate ξ v))
      (exteriorKernel ν μ ξ) (Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    have hd' : 0 < d v := div_pos (mul_pos (Real.sinh_pos_iff.mpr hξ) (Real.sinh_pos_iff.mpr hv'))
      (cosh_plus_sinh_mul_cosh_pos hξ v)
    change |d v| • F (exteriorRadialCoordinate ξ v) = _
    rw [abs_of_pos hd', smul_eq_mul]
    exact (exteriorKernel_eq_jacobian ν μ hξ hv').symm
  have hin := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hm.injOn F)
  rw [image_exteriorRadialCoordinate hξ] at hin
  refine ⟨(hin.mp (hI.const_mul C)).congr_fun he measurableSet_Ioi, ?_⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hm.injOn F
  rw [image_exteriorRadialCoordinate hξ, setIntegral_congr_fun measurableSet_Ioi he] at h
  rw [← h]
  exact integral_const_mul C (translatedKernel ν μ ξ)

/-- Scale factor for the exterior representation of Olver Q. -/
private def exteriorFactor (ν μ ξ : ℝ) : ℝ :=
  Real.sqrt π * Real.sinh ξ ^ μ / ((2 : ℝ) ^ μ * Real.Gamma (μ + 1 / 2) * Real.Gamma (ν - μ + 1))

/-- Complex integrand including the scale of the exterior representation. -/
private def complexExteriorKernel (ν μ ξ v : ℝ) : ℂ :=
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  Real.sqrt π * (s ^ μ : ℝ) /
      (2 ^ (μ : ℂ) * Complex.Gamma ((μ : ℂ) + 1 / 2) * Complex.Gamma ((ν : ℂ) - μ + 1)) *
      (Real.sinh v : ℂ) ^ (2 * (μ : ℂ)) /
        ((x : ℂ) + (s : ℂ) * Real.cosh v) ^ ((ν : ℂ) + μ + 1)

/-- Identify the complex integrand with its real counterpart. -/
private theorem complexExteriorKernel_eq_ofReal (ν μ : ℝ) {ξ v : ℝ}
    (hξ : 0 < ξ) (hv : 0 < v) :
    complexExteriorKernel ν μ ξ v =
      Complex.ofReal (exteriorFactor ν μ ξ * exteriorKernel ν μ ξ v) := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  have hS : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have hX : 0 < x + s * Real.cosh v := cosh_plus_sinh_mul_cosh_pos hξ v
  unfold complexExteriorKernel exteriorFactor exteriorKernel
  dsimp only
  rw [show (ν : ℂ) + μ + 1 = ((ν + μ + 1 : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) ^ (μ : ℂ) = (((2 : ℝ) ^ μ : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat],
    show (μ : ℂ) + 1 / 2 = ((μ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) - μ + 1 = ((ν - μ + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (2 : ℂ) * μ = ((2 * μ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hS.le,
    show (x : ℂ) + (s : ℂ) * (Real.cosh v : ℂ) = ((x + s * Real.cosh v : ℝ) : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_cpow hX.le]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  change _ = _ * (Real.sinh v ^ (2 * μ) / (x + s * Real.cosh v) ^ (ν + μ + 1))
  ring

/-- Exterior integral representation of Olver Q. -/
private theorem olverQ_eq_exteriorKernel {ν μ ξ : ℝ} (hμ : 0 ≤ μ)
    (hν : |μ - 1 / 2| < ν + 1 / 2) (hν' : μ < ν + 1) (hξ : 0 < ξ) :
    olverQ ν μ (Real.cosh ξ) = Complex.ofReal (exteriorFactor ν μ ξ *
      ∫ v in Ioi (0 : ℝ), exteriorKernel ν μ ξ v) := by
  let x := Real.cosh ξ
  let s := Real.sinh ξ
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have hx : 1 < x := Real.one_lt_cosh.mpr hξ.ne'
  have hsq : x ^ 2 - 1 = s ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq ξ
    unfold x s
    linarith
  have hsqrt : Real.sqrt (x ^ 2 - 1) = s := by rw [hsq, Real.sqrt_sq hs.le]
  have hP : ((x : ℂ)^2 - 1) ^ ((μ : ℂ) / 2) = (s ^ μ : ℝ) := by
    rw [show (x : ℂ)^2 - 1 = ((s^2 : ℝ) : ℂ) by rw [← hsq]; push_cast; ring,
      show (μ : ℂ) / 2 = ((μ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (sq_nonneg s), ← Real.rpow_natCast,
      ← Real.rpow_mul hs.le, show (↑(2 : ℕ) : ℝ) * (μ / 2) = μ by norm_num; ring]
  have h := olverQ_real_integral (ν := (ν : ℂ)) (μ := (μ : ℂ))
    (by simpa only [Complex.ofReal_re] using (show -1 / 2 < μ by linarith))
    (by simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re] using hν') hx
  rw [hP, hsqrt] at h
  let F := complexExteriorKernel ν μ ξ
  change DLMF.Core.HasIntegralAtTop F 0 _ at h
  have he : EqOn F (fun v => Complex.ofReal (exteriorFactor ν μ ξ * exteriorKernel ν μ ξ v))
      (Ioi 0) := fun v hv => complexExteriorKernel_eq_ofReal ν μ hξ hv
  have hi := (integral_exteriorKernel_eq_translated hμ hν hξ).1
  have hI₀ : IntegrableOn (fun v => Complex.ofReal
      (exteriorFactor ν μ ξ * exteriorKernel ν μ ξ v)) (Ioi 0) :=
    (hi.const_mul (exteriorFactor ν μ ξ)).ofReal (𝕜 := ℂ)
  have hI : IntegrableOn F (Ioi 0) := hI₀.congr_fun he.symm measurableSet_Ioi
  have he' := tendsto_nhds_unique h.tendsto (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id)
  rw [he', setIntegral_congr_fun measurableSet_Ioi he, integral_complex_ofReal, integral_const_mul]

/-- Common scale in the Olver Q and Bessel K representations. -/
private def commonFactor (ν μ ξ : ℝ) : ℝ :=
  Real.sqrt π * (2 * ξ) ^ (-μ) * Real.sqrt (ξ / Real.sinh ξ) /
    (Real.Gamma (μ + 1 / 2) * Real.Gamma (ν - μ + 1)) * Real.exp (-((ν + 1 / 2) * ξ))

/-- Algebraic identity for the common scale. -/
private theorem commonFactor_eq (ν μ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    exteriorFactor ν μ ξ * (2 ^ (μ - 1 / 2) / Real.sinh ξ ^ (2 * μ)) *
      ((Real.sinh ξ / (2 * ξ)) ^ (μ - 1 / 2) * Real.exp (-((ν + 1 / 2) * ξ))) =
        commonFactor ν μ ξ := by
  let a := μ - 1 / 2
  let s := Real.sinh ξ
  let E := Real.exp (-((ν + 1 / 2) * ξ))
  have hs : 0 < s := Real.sinh_pos_iff.mpr hξ
  have ht : 0 < (2 : ℝ) := by norm_num
  have hS : (s ^ μ * (s ^ (2 * μ))⁻¹) * s ^ a = (Real.sqrt s)⁻¹ := by
    rw [← Real.rpow_neg hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs,
      show μ + -(2 * μ) + a = -(1 / 2) by unfold a; ring,
      Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have hX : 2 ^ a * ((2 * ξ) ^ a)⁻¹ * ((2 : ℝ) ^ μ)⁻¹ = (2 * ξ) ^ (-μ) * Real.sqrt ξ := by
    rw [Real.mul_rpow ht.le hξ.le, mul_inv_rev, mul_left_comm (2 ^ a),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', mul_one, ← Real.rpow_neg hξ.le,
      ← Real.rpow_neg ht.le, Real.mul_rpow ht.le hξ.le, Real.sqrt_eq_rpow]
    rw [show (2 : ℝ) ^ (-μ) * ξ ^ (-μ) * ξ ^ (1 / 2 : ℝ) =
        2 ^ (-μ) * (ξ ^ (-μ) * ξ ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_add hξ, show -μ + 1 / 2 = -a by unfold a; ring, mul_comm]
  unfold exteriorFactor commonFactor
  change (Real.sqrt π * s ^ μ / (2 ^ μ * Real.Gamma (μ + 1 / 2) * Real.Gamma (ν - μ + 1))) *
    (2 ^ a / s ^ (2 * μ)) * ((s / (2 * ξ)) ^ a * E) = _
  rw [Real.div_rpow hs.le (by positivity), Real.sqrt_div hξ.le]
  calc
    _ = (Real.sqrt π / (Real.Gamma (μ + 1 / 2) * Real.Gamma (ν - μ + 1))) *
        ((s ^ μ * (s ^ (2 * μ))⁻¹) * s ^ a) *
        (2 ^ a * ((2 * ξ) ^ a)⁻¹ * ((2 : ℝ) ^ μ)⁻¹) * E := by ring
    _ = _ := by rw [hS, hX]; change _ = _ * E; ring

/-- Factor Olver Q into the common scale and the corrected integral. -/
private theorem olverQ_eq_commonFactor {ν μ ξ : ℝ} (hμ : 0 ≤ μ)
    (hν : |μ - 1 / 2| < ν + 1 / 2) (hν' : μ < ν + 1) (hξ : 0 < ξ) :
    olverQ ν μ (Real.cosh ξ) = Complex.ofReal (commonFactor ν μ ξ *
      ∫ r in Ioi (0 : ℝ),
        laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r * distortion (μ - 1 / 2) ξ r) := by
  rw [olverQ_eq_exteriorKernel hμ hν hν' hξ, (integral_exteriorKernel_eq_translated hμ hν hξ).2]
  have he : (∫ r in Ioi (0 : ℝ), translatedKernel ν μ ξ r) =
      ((Real.sinh ξ / (2 * ξ)) ^ (μ - 1 / 2) * Real.exp (-((ν + 1 / 2) * ξ))) *
        ∫ r in Ioi (0 : ℝ),
          laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r * distortion (μ - 1 / 2) ξ r := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr =>
      translatedKernel_eq_distorted ν μ hξ hr
  rw [he, Complex.ofReal_inj, ← mul_assoc, ← mul_assoc, commonFactor_eq ν μ hξ]

/-- Bound the integral error caused by the hyperbolic correction. -/
private theorem integral_distortedKernel_error {a k ξ : ℝ} (ha : -1 < a) (hk : 0 < k)
    (hξ : 0 < ξ) (hlarge : |a| ≤ k / 2) :
    |(∫ r in Ioi (0 : ℝ), laplaceKernel a k ξ r * distortion a ξ r) -
      ∫ r in Ioi (0 : ℝ), laplaceKernel a k ξ r| ≤
      (|a| * (16 * 16 ^ |a|) / k) * ∫ r in Ioi (0 : ℝ), laplaceKernel a k ξ r := by
  let F := laplaceKernel a k ξ
  let R := distortion a ξ
  let J (r : ℝ) := r * Real.exp (|a| * r) * F r
  have hI := integrableOn_laplaceKernel ha hk hξ
  have hR := integrableOn_distortedKernel ha (show |a| < k by linarith) hξ
  have hJ : IntegrableOn J (Ioi 0) := Real.integrableOn_tilted_shiftedPowerWeight_first_moment
    ha (by positivity) (show |a| < k by linarith)
  change |(∫ r in Ioi (0 : ℝ), F r * R r) - ∫ r in Ioi (0 : ℝ), F r| ≤ _
  rw [← integral_sub hR hI, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), |a| * J r := by
      refine setIntegral_mono_on (hR.sub hI).norm (hJ.const_mul _) measurableSet_Ioi fun r hr => ?_
      have hr' : 0 < r := hr
      have hw : 0 ≤ F r := mul_nonneg (Real.shiftedPowerWeight_pos a (by positivity) hr').le
        (Real.exp_pos _).le
      change ‖F r * R r - F r‖ ≤ _
      rw [show F r * R r - F r = F r * (R r - 1) by ring, norm_mul,
        Real.norm_of_nonneg hw, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (distortion_le a hξ hr').2 hw).trans_eq (by unfold J; ring)
    _ ≤ |a| * ((16 * 16 ^ |a| / k) * ∫ r in Ioi (0 : ℝ), F r) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.integral_tilted_shiftedPowerWeight_first_moment_le ha hk (by positivity) hlarge)
        (abs_nonneg _)
    _ = _ := by ring

/-- Gamma and degree correction between the two normalizations. -/
private def normalization (μ ν : ℝ) : ℝ :=
  (Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1) / ν ^ (2 * μ)) *
    (1 + 1 / (2 * ν)) ^ (-μ)

/-- Positivity of the relative normalization. -/
private theorem normalization_pos {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) (hν' : μ < ν + 1) :
    0 < normalization μ ν := by
  unfold normalization
  exact mul_pos (div_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos hν _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Alternative expression for the relative normalization. -/
private theorem normalization_eq {μ ν : ℝ} (hν : 0 < ν) :
    normalization μ ν =
      Real.Gamma (ν + μ + 1) / (Real.Gamma (ν - μ + 1) * ν ^ μ * (ν + 1 / 2) ^ μ) := by
  have hk : 0 < ν + 1 / 2 := by positivity
  rw [normalization, show 1 + 1 / (2 * ν) = (ν + 1 / 2) / ν by field_simp [hν.ne'],
    Real.rpow_neg (div_nonneg hk.le hν.le), Real.div_rpow hk.le hν.le,
    show 2 * μ = μ + μ by ring, Real.rpow_add hν]
  field_simp [(Real.rpow_pos_of_pos hν μ).ne', (Real.rpow_pos_of_pos hk μ).ne']

/-- Rewrite the leading Bessel K term with the common scale. -/
private theorem bessel_leading_eq_commonFactor {μ ν ξ : ℝ} (hμ : 0 ≤ μ)
    (hν : 0 < ν) (hν' : μ < ν + 1) (hξ : 0 < ξ) :
    (ν : ℂ) ^ (μ : ℂ) / Complex.Gamma ((ν : ℂ) + μ + 1) *
      (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK μ ((ν + 1 / 2) * ξ) =
      Complex.ofReal (commonFactor ν μ ξ / normalization μ ν * ∫ r in Ioi (0 : ℝ),
        laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r) := by
  let k := ν + 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hs := Real.sinh_pos_iff.mpr hξ
  have hφ : (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (ξ / Real.sinh ξ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg hξ.le hs.le)]
  rw [show ((ν : ℂ) + 1 / 2) * ξ = ((k * ξ : ℝ) : ℂ) by unfold k; push_cast; ring,
    Bessel.besselK_eq_shiftedPower_laplace_integral (by linarith : -1 / 2 < μ) hk hξ,
    hφ, ← Complex.ofReal_cpow hν.le,
    show (ν : ℂ) + μ + 1 = ((ν + μ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  have hB : 0 < 2 * ξ := by positivity
  have hG := (Real.Gamma_pos_of_pos (by linarith : 0 < ν + μ + 1)).ne'
  have hG' := (Real.Gamma_pos_of_pos (by linarith : 0 < ν - μ + 1)).ne'
  have hR : (k / (2 * ξ)) ^ μ = k ^ μ * (2 * ξ) ^ (-μ) := by
    rw [Real.div_rpow hk.le hB.le, Real.rpow_neg hB.le, div_eq_mul_inv]
  rw [hR, commonFactor, normalization_eq hν]
  change _ = _ / (Real.Gamma (ν + μ + 1) / (Real.Gamma (ν - μ + 1) * ν ^ μ * k ^ μ)) * _
  unfold k laplaceKernel
  field_simp [hG, hG', (Real.rpow_pos_of_pos hν μ).ne', (Real.rpow_pos_of_pos hk μ).ne']

/-- Large-degree estimate for the real Gamma quotient. -/
private theorem real_gammaRatio_large_degree {μ : ℝ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ν : ℝ in atTop,
      |Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1) / ν ^ (2 * μ) - 1| ≤ B / ν := by
  let a := μ + 1
  let b := -μ + 1
  have h := DLMF.Gamma.Gamma_ratio_expansion (a : ℂ) (b : ℂ) 1
  obtain ⟨B, hB⟩ := h.exists_pos
  refine ⟨B, hB.1.le, ?_⟩
  filter_upwards [hB.2.bound, eventually_gt_atTop (0 : ℝ)] with ν hν hνp
  simp only [Finset.sum_range_one, DLMF.Gamma.stirlingRatioG_zero, pow_zero, div_one, mul_one,
    Nat.cast_one] at hν
  rw [show (ν : ℂ) + a = ((ν + μ + 1 : ℝ) : ℂ) by unfold a; push_cast; ring,
    show (ν : ℂ) + b = ((ν - μ + 1 : ℝ) : ℂ) by unfold b; push_cast; ring,
    show (a : ℂ) - b = ((2 * μ : ℝ) : ℂ) by unfold a b; push_cast; ring,
    show ((2 * μ : ℝ) : ℂ) - 1 = ((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow hνp.le, ← Complex.ofReal_cpow hνp.le, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hνp _)] at hν
  have hp := Real.rpow_pos_of_pos hνp (2 * μ)
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hpow : ν ^ (2 * μ - 1) = ν ^ (2 * μ) / ν := by
    rw [Real.rpow_sub hνp, Real.rpow_one]
  rw [hpow] at hν
  exact hν.trans_eq (by ring)

/-- Estimate the error from shifting a power of the degree. -/
private theorem shifted_power_error {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) :
    let b := (1 + 1 / (2 * ν)) ^ (-μ)
    0 ≤ b ∧ b ≤ 1 ∧ |b - 1| ≤ μ / (2 * ν) := by
  let x := 1 + 1 / (2 * ν)
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hb : x ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hμ)
  refine ⟨Real.rpow_nonneg hxp.le _, hb, ?_⟩
  change |x ^ (-μ) - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hb), Real.rpow_def_of_pos hxp]
  have h := Real.add_one_le_exp (Real.log x * (-μ))
  have hlog := Real.log_le_sub_one_of_pos hxp
  have hL : Real.log x * μ ≤ μ / (2 * ν) := by
    have h' := mul_le_mul_of_nonneg_right hlog hμ
    have he : x - 1 = 1 / (2 * ν) := by unfold x; ring
    rw [he] at h'
    exact h'.trans_eq (by ring)
  linarith only [h, hL, mul_neg (Real.log x) μ]

/-- Estimate the deviation of the relative normalization from one. -/
private theorem normalization_error {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ν : ℝ in atTop, |normalization μ ν - 1| ≤ B / ν := by
  obtain ⟨B, hB, h⟩ := real_gammaRatio_large_degree (μ := μ)
  refine ⟨B + μ / 2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with ν hν hνp
  let a := Real.Gamma (ν + μ + 1) / Real.Gamma (ν - μ + 1) / ν ^ (2 * μ)
  let b := (1 + 1 / (2 * ν)) ^ (-μ)
  obtain ⟨hb, hb1, hbE⟩ := shifted_power_error hμ hνp
  have hb₀ : 0 ≤ b := hb
  change |a * b - 1| ≤ _
  have ha : |a - 1| ≤ B / ν := hν
  calc
    _ = |(a - 1) * b + (b - 1)| := by congr 1; ring
    _ ≤ |a - 1| * b + |b - 1| := by
      simpa only [abs_mul, abs_of_nonneg hb₀] using abs_add_le ((a - 1) * b) (b - 1)
    _ ≤ B / ν * 1 + μ / (2 * ν) := add_le_add (mul_le_mul ha hb1 hb (by positivity)) hbE
    _ = _ := by ring

/-- Strict positivity of the comparison Laplace integral. -/
private theorem integral_laplaceKernel_pos {a k ξ : ℝ} (ha : -1 < a) (hk : 0 < k) (hξ : 0 < ξ) :
    0 < ∫ r in Ioi (0 : ℝ), laplaceKernel a k ξ r := by
  have hI := integrableOn_laplaceKernel ha hk hξ
  have hJ := intervalIntegrable_of_integrableOn_Ioi zero_le_one hI
  have h (r : ℝ) (hr : 0 < r) : 0 < laplaceKernel a k ξ r :=
    mul_pos (Real.shiftedPowerWeight_pos a (by positivity) hr) (Real.exp_pos _)
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hJ (fun r hr => h r hr.1) zero_lt_one
  exact hpos.trans_le (integral_zero_to_le_integral_Ioi zero_le_one hI (fun r hr => (h r hr).le))

/-- Express the ratio of the two functions using the normalized Laplace integrals. -/
private theorem ratio_eq_normalized_integral {μ ν ξ : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν)
    (hν' : μ < ν + 1) (hlarge : |μ - 1 / 2| < ν + 1 / 2) (hξ : 0 < ξ) :
    olverQ ν μ (Real.cosh ξ) / ((ν : ℂ) ^ (μ : ℂ) / Complex.Gamma ((ν : ℂ) + μ + 1) *
      (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK μ ((ν + 1 / 2) * ξ)) =
      Complex.ofReal (normalization μ ν *
        ((∫ r in Ioi (0 : ℝ),
          laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r * distortion (μ - 1 / 2) ξ r) /
          ∫ r in Ioi (0 : ℝ), laplaceKernel (μ - 1 / 2) (ν + 1 / 2) ξ r)) := by
  let a := μ - 1 / 2
  let k := ν + 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hN := (normalization_pos hμ hν hν').ne'
  have hJ := (integral_laplaceKernel_pos (a := a) (by unfold a; linarith) hk hξ).ne'
  have hC : 0 < commonFactor ν μ ξ := by
    have hs := Real.sinh_pos_iff.mpr hξ
    have hG := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 / 2)
    have hG' := Real.Gamma_pos_of_pos (by linarith : 0 < ν - μ + 1)
    unfold commonFactor
    positivity
  rw [olverQ_eq_commonFactor hμ hlarge hν' hξ, bessel_leading_eq_commonFactor hμ hν hν' hξ,
    ← Complex.ofReal_div, Complex.ofReal_inj]
  field_simp [hC.ne', hN, hJ]

/-- Large-degree error bound uniform in the positive radial variable. -/
private theorem large_degree_error_bound {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ B : ℝ, ∀ᶠ ν : ℝ in atTop, ∀ ξ > (0 : ℝ),
      ‖olverQ ν μ (Real.cosh ξ) / ((ν : ℂ) ^ (μ : ℂ) / Complex.Gamma ((ν : ℂ) + μ + 1) *
        (ξ / Real.sinh ξ : ℂ) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK μ ((ν + 1 / 2) * ξ)) - 1‖ ≤
        B / ν := by
  let a := μ - 1 / 2
  let C := |a| * (16 * 16 ^ |a|)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨B, hB, hB'⟩ := normalization_error hμ
  refine ⟨(1 + B) * C + B, ?_⟩
  filter_upwards [hB', eventually_ge_atTop (1 + μ + 2 * |a|)] with ν hν hlarge ξ hξ
  have hν1 : 1 ≤ ν := by linarith [abs_nonneg a]
  have hνp : 0 < ν := one_pos.trans_le hν1
  have hν' : μ < ν + 1 := by linarith [abs_nonneg a]
  let k := ν + 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hlarge' : |a| ≤ k / 2 := by unfold k; linarith
  have hlarge'' : |a| < k := by linarith
  have hNa : |normalization μ ν| ≤ 1 + B := by
    have ht := abs_add_le (normalization μ ν - 1) 1
    rw [sub_add_cancel, abs_one] at ht
    have hBν : B / ν ≤ B := (div_le_iff₀ hνp).mpr (le_mul_of_one_le_right hB hν1)
    linarith
  let F := laplaceKernel a k ξ
  let J := ∫ r in Ioi (0 : ℝ), F r
  let R := (∫ r in Ioi (0 : ℝ), F r * distortion a ξ r) / J
  have hJ : 0 < J := integral_laplaceKernel_pos (by unfold a; linarith) hk hξ
  have hR : |R - 1| ≤ C / ν := by
    unfold R
    rw [div_sub_one hJ.ne', abs_div, abs_of_pos hJ, div_le_iff₀ hJ]
    exact (integral_distortedKernel_error (by unfold a; linarith) hk hξ hlarge').trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC hνp (by unfold k; linarith)) hJ.le)
  rw [ratio_eq_normalized_integral hμ hνp hν' hlarge'' hξ,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |normalization μ ν * R - 1| ≤ _
  calc
    _ = |normalization μ ν * (R - 1) + (normalization μ ν - 1)| := by congr 1; ring
    _ ≤ |normalization μ ν| * |R - 1| + |normalization μ ν - 1| := by
      simpa only [abs_mul] using abs_add_le (normalization μ ν * (R - 1)) (normalization μ ν - 1)
    _ ≤ (1 + B) * (C / ν) + B / ν :=
      add_le_add (mul_le_mul hNa hR (abs_nonneg _) (by positivity)) hν
    _ = _ := by ring

end LargeDegreeQ

open Complex in
/-- DLMF 14.15.14: for fixed `μ ≥ 0`, `𝑸^μ_ν(cosh ξ) = ν^μ/Γ(ν+μ+1) · (ξ/sinh ξ)^{1/2} K_μ((ν+1/2)ξ)
(1 + O(1/ν))` as `ν → ∞`, uniformly for `ξ > 0`. -/
@[dlmf 14.15.E14]
theorem olverQ_large_degree_uniform {μ : ℝ} (hμ : 0 ≤ μ) :
    (fun p : ℝ × ℝ => let ν:=p.1; let ξ:=p.2;
        olverQ ν μ (Real.cosh ξ)/((ν:ℂ)^(μ:ℂ)/Gamma (ν+μ+1)*(ξ/Real.sinh ξ:ℂ)^(1/2:ℂ)*besselK μ
        ((ν+1/2)*ξ))-1) =O[comap Prod.fst atTop ⊓ 𝓟 {p : ℝ × ℝ | 0 < p.2}]
        (fun p : ℝ × ℝ => (p.1:ℂ)⁻¹) := by
  obtain ⟨B, hB⟩ := LargeDegreeQ.large_degree_error_bound hμ
  refine isBigO_iff.mpr ⟨B, ?_⟩
  rw [eventually_inf_principal]
  filter_upwards [hB.comap (Prod.fst : ℝ × ℝ → ℝ),
    (eventually_gt_atTop (0 : ℝ)).comap (Prod.fst : ℝ × ℝ → ℝ)] with p hp hν hξ
  simpa only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hν.le, div_eq_mul_inv]
    using hp p.2 hξ


end DLMF.Legendre
