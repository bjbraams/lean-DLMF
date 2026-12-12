module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.BasicSolution
import all DLMF.Mathieu.SpectralContinuity
import DLMFMathlib.Analysis.ODE.SturmDeformationContinuity

/-!
# Continuity of the reflected separated eigenvalues

Lagrange's identity gives a continuous divided difference in the spectral parameter.
Its nonvanishing at a zero allows the ordered roots to be followed as the modulus varies.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Lame

/-- Wronskian sign determined by the order of the even and odd solutions. -/
private def limitWronskianSign (odd : Bool) : ℝ := if odd then -1 else 1

/-- The Wronskian sign squares to one. -/
private theorem limitWronskianSign_mul_self (odd : Bool) :
    limitWronskianSign odd * limitWronskianSign odd = 1 := by
  cases odd <;> norm_num [limitWronskianSign]

/-- Wronskian of the two normalized solutions of opposite parity. -/
private theorem limitBasicSolution_wronskian (θ : ℝ) (odd : Bool) (k a x : ℝ) :
    limitBasicSolution θ odd k a x * deriv (limitBasicSolution θ (!odd) k a) x -
        deriv (limitBasicSolution θ odd k a) x * limitBasicSolution θ (!odd) k a x =
      limitWronskianSign odd := by
  let y := limitBasicSolution θ odd k a
  let z := limitBasicSolution θ (!odd) k a
  let W (t : ℝ) := y t * deriv z t - deriv y t * z t
  obtain ⟨hy₀, hy₁, hy⟩ := limitBasicSolution_initial_and_isSol θ odd k a
  obtain ⟨hz₀, hz₁, hz⟩ := limitBasicSolution_initial_and_isSol θ (!odd) k a
  have hd (t : ℝ) : HasDerivAt W 0 t := by
    refine (((hy.hasDerivAt t).mul (hz.2 t)).sub
      ((hy.2 t).mul (hz.hasDerivAt t))).congr_deriv ?_
    ring
  change W x = _
  rw [isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (f := W) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => (hd t).deriv) (mem_univ x) (mem_univ 0)]
  simp only [W, y, z, hy₀, hy₁, hz₀, hz₁]
  cases odd <;> norm_num [ODE.basicInitValue, ODE.basicInitSlope, limitWronskianSign]

/-- Integral of the product of two normalized solutions with given spectral parameters. -/
private def limitBasicProductIntegral (θ : ℝ) (odd other : Bool) (k a a' : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(π / 2),
    limitBasicSolution θ odd k a' u * limitBasicSolution θ other k a u

/-- The product integral varies continuously in the modulus and spectral parameters. -/
private theorem continuous_limitBasicProductIntegral (θ : ℝ) (odd other : Bool) :
    Continuous (fun p : ℝ × ℝ × ℝ => limitBasicProductIntegral θ odd other p.1 p.2.1 p.2.2) := by
  simp only [limitBasicProductIntegral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h₁ : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      limitBasicSolution θ odd p.1.1 p.1.2.2 p.2) := by
    simpa only [Function.comp_def] using
      (continuous_limitBasicSolution θ odd).comp
        ((continuous_fst.fst.prodMk continuous_fst.snd.snd).prodMk continuous_snd)
  have h₂ : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      limitBasicSolution θ other p.1.1 p.1.2.1 p.2) := by
    simpa only [Function.comp_def] using
      (continuous_limitBasicSolution θ other).comp
        ((continuous_fst.fst.prodMk continuous_fst.snd.fst).prodMk continuous_snd)
  exact h₁.mul h₂

/-- Lagrange identity for two solutions at different spectral parameters. -/
private theorem limitBasic_lagrange (θ : ℝ) (odd other : Bool) (k a a' : ℝ) :
    let y := limitBasicSolution θ other k a
    let Y := limitBasicSolution θ odd k a'
    (a' - a) * limitBasicProductIntegral θ odd other k a a' =
      (Y (π / 2) * deriv y (π / 2) - deriv Y (π / 2) * y (π / 2)) -
        (Y 0 * deriv y 0 - deriv Y 0 * y 0) := by
  dsimp only
  let y := limitBasicSolution θ other k a
  let Y := limitBasicSolution θ odd k a'
  have hy := (limitBasicSolution_initial_and_isSol θ other k a).2.2
  have hY := (limitBasicSolution_initial_and_isSol θ odd k a').2.2
  rw [limitBasicProductIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Y u * deriv y u - deriv Y u * y u) (fun u _ => ?_)
    (((hY.continuous.mul hy.continuous).const_mul (a' - a)).intervalIntegrable 0 (π / 2))
  exact (((hY.hasDerivAt u).mul (hy.2 u)).sub
    ((hY.2 u).mul (hy.hasDerivAt u))).congr_deriv (by ring)

/-- Continuous divided difference of the characteristic function. -/
private def limitCharacteristicSlope (θ : ℝ) (odd other : Bool) (k a a' : ℝ) : ℝ :=
  limitWronskianSign odd * (limitCharacteristic θ odd other k a *
      limitBasicProductIntegral θ odd (!odd) k a a' -
    limitCharacteristic θ (!odd) other k a * limitBasicProductIntegral θ odd odd k a a')

/-- The characteristic difference factors through the spectral parameter difference. -/
private theorem limitCharacteristic_sub (θ : ℝ) (odd other : Bool) (k a a' : ℝ) :
    limitCharacteristic θ odd other k a' - limitCharacteristic θ odd other k a =
      (a' - a) * limitCharacteristicSlope θ odd other k a a' := by
  let y := limitBasicSolution θ odd k a
  let z := limitBasicSolution θ (!odd) k a
  let Y := limitBasicSolution θ odd k a'
  let s := limitWronskianSign odd
  let L : ℝ := π / 2
  have H1 := limitBasic_lagrange θ odd odd k a a'
  have H2 := limitBasic_lagrange θ odd (!odd) k a a'
  change (a' - a) * _ = (Y L * deriv y L - deriv Y L * y L) -
    (Y 0 * deriv y 0 - deriv Y 0 * y 0) at H1
  change (a' - a) * _ = (Y L * deriv z L - deriv Y L * z L) -
    (Y 0 * deriv z 0 - deriv Y 0 * z 0) at H2
  have he₀ : Y 0 = y 0 := (limitBasicSolution_initial_and_isSol θ odd k a').1.trans
    (limitBasicSolution_initial_and_isSol θ odd k a).1.symm
  have he₁ : deriv Y 0 = deriv y 0 := (limitBasicSolution_initial_and_isSol θ odd k a').2.1.trans
    (limitBasicSolution_initial_and_isSol θ odd k a).2.1.symm
  rw [he₀, he₁] at H1 H2
  have hW₀ : y 0 * deriv z 0 - deriv y 0 * z 0 = s :=
    limitBasicSolution_wronskian θ odd k a 0
  have hW : y L * deriv z L - deriv y L * z L = s :=
    limitBasicSolution_wronskian θ odd k a L
  have hS : s * s = 1 := limitWronskianSign_mul_self odd
  cases other
  · change deriv Y L - deriv y L = (a' - a) * (s * (deriv y L * _ - deriv z L * _))
    linear_combination -(s * deriv y L) * H2 + (s * deriv z L) * H1 -
      s * deriv Y L * hW + s * deriv y L * hW₀ - (deriv Y L - deriv y L) * hS
  · change Y L - y L = (a' - a) * (s * (y L * _ - z L * _))
    linear_combination -(s * y L) * H2 + (s * z L) * H1 -
      s * Y L * hW + s * y L * hW₀ - (Y L - y L) * hS

/-- The divided difference is continuous including on the diagonal. -/
private theorem continuous_limitCharacteristicSlope (θ : ℝ) (odd other : Bool) :
    Continuous (fun p : ℝ × ℝ × ℝ => limitCharacteristicSlope θ odd other p.1 p.2.1 p.2.2) := by
  have h (b : Bool) :
      Continuous (fun p : ℝ × ℝ × ℝ => limitCharacteristic θ b other p.1 p.2.1) := by
    simpa only [Function.comp_def] using
      (continuous_limitCharacteristic θ b other).comp (continuous_fst.prodMk continuous_snd.fst)
  exact Continuous.const_mul
    (((h odd).mul (continuous_limitBasicProductIntegral θ odd (!odd))).sub
      ((h (!odd)).mul (continuous_limitBasicProductIntegral θ odd odd))) _

/-- The diagonal value of the divided difference is the spectral derivative. -/
private theorem hasDerivAt_limitCharacteristic (θ : ℝ) (odd other : Bool) (k a : ℝ) :
    HasDerivAt (limitCharacteristic θ odd other k)
      (limitCharacteristicSlope θ odd other k a a) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous (fun a' => limitCharacteristicSlope θ odd other k a a') := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_limitCharacteristicSlope θ odd other).comp
        ((continuous_const (y := k)).prodMk ((continuous_const (y := a)).prodMk continuous_id))
  refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun a' ha' => ?_)
  rw [slope_def_field, limitCharacteristic_sub]
  field_simp [sub_ne_zero.mpr ha']

/-- The spectral derivative is nonzero at a characteristic root. -/
private theorem limitCharacteristicSlope_ne_zero (θ : ℝ) (odd other : Bool) {k a : ℝ}
    (h : limitCharacteristic θ odd other k a = 0) :
    limitCharacteristicSlope θ odd other k a a ≠ 0 := by
  have hW := limitBasicSolution_wronskian θ odd k a (π / 2)
  have hS : limitWronskianSign odd ≠ 0 := by cases odd <;> norm_num [limitWronskianSign]
  have hZ : limitCharacteristic θ (!odd) other k a ≠ 0 := by
    intro hz
    cases other <;> simp only [limitCharacteristic, ODE.sturmCharacteristic_def,
      Bool.false_eq_true, ↓reduceIte] at h hz <;>
      exact hS (by
        simpa only [limitBasicSolution, h, hz, mul_zero, zero_mul, sub_zero] using hW.symm)
  obtain ⟨hy₀, hy₁, hy⟩ := limitBasicSolution_initial_and_isSol θ odd k a
  have hI : 0 < limitBasicProductIntegral θ odd odd k a a :=
    DLMF.Mathieu.SpectralContinuity.integral_mul_self_pos hy.hasDerivAt
      (by cases odd <;> simp [hy₀, hy₁, ODE.basicInitValue, ODE.basicInitSlope])
      (half_pos Real.pi_pos)
  simp only [limitCharacteristicSlope, h, zero_mul, zero_sub, mul_neg, neg_ne_zero]
  exact mul_ne_zero hS (mul_ne_zero hZ hI.ne')

end DLMF.Lame
