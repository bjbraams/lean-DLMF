/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Arc length and curvature of the Cornu curve

Temme, *Special Functions* (1996), §7.4, (7.26), pp. 182–185,
synopsis TEM-07-11. The curve uses Temme's scaled Fresnel functions
`C₁,S₁`, not the DLMF argument convention.
The proof differentiates the existing Fresnel primitives and uses Mathlib's
Euclidean-space norm and coordinate differentiation APIs.
-/

public noncomputable section
open MeasureTheory
open scoped Real
namespace DLMF.Confluent

/-- The Cornu curve in Temme's parameter, with Euclidean rather than supremum norm,
Temme (7.26), synopsis TEM-07-11. -/
@[expose]
def Real.cornuCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(fresnelC1 t).re, (fresnelS1 t).re]

/-- The Fresnel coordinate formula for the Cornu curve, Temme (7.26). -/
theorem Real.cornuCurve_def (t : ℝ) : Real.cornuCurve t =
    WithLp.toLp 2 ![(fresnelC1 t).re, (fresnelS1 t).re] := rfl

/-- The derivatives in Temme's scaled Fresnel normalization. -/
private lemma hasDerivAt_scaled_fresnel (z : ℂ) :
    HasDerivAt fresnelC1 ((Real.sqrt (2 / Real.pi) : ℝ) * Complex.cos (z ^ 2)) z ∧
      HasDerivAt fresnelS1 ((Real.sqrt (2 / Real.pi) : ℝ) * Complex.sin (z ^ 2)) z := by
  have hs : (Real.pi : ℂ) * (Real.sqrt (2 / Real.pi) : ℂ) ^ 2 = 2 := by
    norm_cast
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have harg : (Real.pi : ℂ) * ((Real.sqrt (2 / Real.pi) : ℂ) * z) ^ 2 / 2 = z ^ 2 := by
    rw [mul_pow]
    linear_combination (z ^ 2 / 2) * hs
  constructor
  · rw [show fresnelC1 = (fun w => fresnelC ((Real.sqrt (2 / Real.pi) : ℂ) * w)) from rfl]
    have h := (hasDerivAt_fresnelC_complex ((Real.sqrt (2 / Real.pi) : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (Real.sqrt (2 / Real.pi) : ℂ))
    rw [harg] at h
    simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using h
  · rw [show fresnelS1 = (fun w => fresnelS ((Real.sqrt (2 / Real.pi) : ℂ) * w)) from rfl]
    have h := (hasDerivAt_fresnelS_complex ((Real.sqrt (2 / Real.pi) : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (Real.sqrt (2 / Real.pi) : ℂ))
    rw [harg] at h
    simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using h

/-- The tangent vector of the Cornu curve in the Euclidean norm convention. -/
private lemma hasDerivAt_cornuCurve (t : ℝ) :
    HasDerivAt Real.cornuCurve
      (WithLp.toLp 2 ![Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2),
        Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2)]) t := by
  have hc : HasDerivAt (fun u : ℝ => ![(fresnelC1 u).re, (fresnelS1 u).re])
      ![Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2),
        Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2)] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [← Complex.ofReal_pow, ← Complex.ofReal_cos, Complex.mul_re] using
        (hasDerivAt_scaled_fresnel (t : ℂ)).1.real_of_complex
    · simpa [← Complex.ofReal_pow, ← Complex.ofReal_sin, Complex.mul_re] using
        (hasDerivAt_scaled_fresnel (t : ℂ)).2.real_of_complex
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt
    |>.comp_hasDerivAt t hc

/-- Constant speed in Temme's Cornu parameter, Temme (7.26), TEM-07-11. -/
theorem Real.norm_deriv_cornuCurve (t : ℝ) :
    ‖deriv Real.cornuCurve t‖ = Real.sqrt (2 / Real.pi) := by
  rw [(hasDerivAt_cornuCurve t).deriv]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (by positivity)]

/-- Arc length of the initial Cornu segment, Temme (7.26), synopsis TEM-07-11. -/
theorem Real.integral_norm_deriv_cornuCurve {t : ℝ} (ht : 0 ≤ t) :
    (∫ s : ℝ in (0 : ℝ)..t, ‖deriv Real.cornuCurve s‖) =
      Real.sqrt (2 / Real.pi) * t := by
  calc
    _ = Real.sqrt (2 / Real.pi) * |t| := by
      simp only [Real.norm_deriv_cornuCurve, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, abs_of_nonneg ht, mul_comm]
    _ = _ := by rw [abs_of_nonneg ht]

/-- Curvature of the Cornu curve, hence curvature equals `π` times arc length,
Temme (7.26), pp. 182–185, synopsis TEM-07-11. -/
theorem Real.curvature_cornuCurve {t : ℝ} (ht : 0 ≤ t) :
    |(deriv Real.cornuCurve t) 0 * (iteratedDeriv 2 Real.cornuCurve t) 1 -
      (deriv Real.cornuCurve t) 1 * (iteratedDeriv 2 Real.cornuCurve t) 0| /
        ‖deriv Real.cornuCurve t‖ ^ 3 = Real.sqrt (2 * Real.pi) * t := by
  have he : deriv Real.cornuCurve = fun u =>
      WithLp.toLp 2 ![Real.sqrt (2 / Real.pi) * Real.cos (u ^ 2),
        Real.sqrt (2 / Real.pi) * Real.sin (u ^ 2)] :=
    funext fun u => (hasDerivAt_cornuCurve u).deriv
  have hd : HasDerivAt (deriv Real.cornuCurve)
      (WithLp.toLp 2 ![-(Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2) * (2 * t)),
        Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2) * (2 * t)]) t := by
    rw [he]
    have hv : HasDerivAt
        (fun u : ℝ => ![Real.sqrt (2 / Real.pi) * Real.cos (u ^ 2),
          Real.sqrt (2 / Real.pi) * Real.sin (u ^ 2)])
        ![-(Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2) * (2 * t)),
          Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2) * (2 * t)] t := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [mul_assoc] using
          (((hasDerivAt_id t).pow 2).cos.const_mul (Real.sqrt (2 / Real.pi)))
      · simpa [mul_assoc] using
          (((hasDerivAt_id t).pow 2).sin.const_mul (Real.sqrt (2 / Real.pi)))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt
      |>.comp_hasDerivAt t hv
  have hsecond : iteratedDeriv 2 Real.cornuCurve t =
      WithLp.toLp 2 ![-(Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2) * (2 * t)),
        Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2) * (2 * t)] := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd.deriv
  rw [Real.norm_deriv_cornuCurve, (hasDerivAt_cornuCurve t).deriv, hsecond]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1
    field_simp
  have hdet : Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2) *
        (Real.sqrt (2 / Real.pi) * Real.cos (t ^ 2) * (2 * t)) -
      Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2) *
        -(Real.sqrt (2 / Real.pi) * Real.sin (t ^ 2) * (2 * t)) =
        Real.sqrt (2 / Real.pi) ^ 2 * (2 * t) := by
    calc
      _ = Real.sqrt (2 / Real.pi) ^ 2 * (2 * t) *
          (Real.cos (t ^ 2) ^ 2 + Real.sin (t ^ 2) ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hdet, abs_of_nonneg (by positivity), div_eq_iff (pow_ne_zero _ hs.ne')]
  linear_combination -(Real.sqrt (2 / Real.pi) ^ 2 * t) * hprod

end DLMF.Confluent
