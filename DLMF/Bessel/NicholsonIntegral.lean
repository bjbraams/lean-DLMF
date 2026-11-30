/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.CylinderMagnitude.Bounds
import DLMF.Bessel.BookIntegralTransforms
import DLMF.Bessel.KMellin
import DLMF.Bessel.ModifiedComparison
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMF.Bessel.ProductIntegral
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.Integral.LocallyUniform
import DLMFMathlib.Analysis.MellinBounds
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.BetaHalfLine
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.Equation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Nicholson's integral and locally uniform truncation

The Mellin transform of the squared ordinary-cylinder magnitude agrees with that of
Nicholson's hyperbolic Macdonald integral in a common strip. Mellin inversion gives the
identity there; holomorphic continuation covers every complex order and every argument
in the right half-plane. One common integrable majorant on parameter neighborhoods
also gives joint analyticity and locally uniform convergence of the finite cutoffs.

Joint analyticity uses `DifferentiableOn.analyticOnNhd_of_finiteDimensional` from
`TauCeti.Analysis.Complex.CauchyIntegralPolydisc`, after the dominated-parameter integral
has been proved holomorphic.
-/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.Bessel
namespace NicholsonIntegral
/-- Absolute integrability of the weighted Nicholson kernel in its common Mellin strip. -/
private theorem integrable_mellin_kernel {ν lam : ℂ}
    (hlam : 0 < lam.re) (hstrip : lam.re + 2 * |ν.re| < 1) :
    Integrable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (-lam) *
      besselK 0 ((2 * Real.sinh p.1 * p.2 : ℝ) : ℂ) * cosh (2 * ν * p.1))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let c : ℝ → ℝ := fun t => 2 * Real.sinh t
  let K : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) ^ (-lam) *
    besselK 0 ((c p.1 * p.2 : ℝ) : ℂ) * cosh (2 * ν * p.1)
  have hc (t : ℝ) (ht : 0 < t) : 0 < c t := by
    dsimp only [c]
    exact mul_pos two_pos (Real.sinh_pos_iff.mpr ht)
  have hlam1 : lam.re < 1 := by linarith [abs_nonneg ν.re]
  have hbase : MellinConvergent (fun x : ℝ => besselK 0 x) (1 - lam) := by
    have h := (besselK_mellin (μ := 1 - lam) (ν := 0) (by
      simp only [zero_re, abs_zero, sub_re, one_re]; linarith [hlam1])).1
    simpa only [MellinConvergent, smul_eq_mul] using h
  let C : ℝ := ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (-lam) * besselK 0 x‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hinner (t : ℝ) (ht : 0 < t) : IntegrableOn (fun x : ℝ => K (t, x)) (Ioi 0) := by
    have h := ((MellinConvergent.comp_mul_left (f := fun x : ℝ => besselK 0 x)
      (s := 1 - lam) (hc t ht)).mpr hbase).mul_const (cosh (2 * ν * t))
    simpa only [MellinConvergent, IntegrableOn, smul_eq_mul, sub_sub_cancel_left, K] using h
  have hnorminner (t : ℝ) (ht : 0 < t) :
      (∫ x : ℝ in Ioi 0, ‖K (t, x)‖) =
        (c t) ^ (lam.re - 1) * C * ‖cosh (2 * ν * t)‖ := by
    have h := MeasureTheory.integral_norm_cpow_smul_comp_mul_Ioi
      (fun x : ℝ => besselK 0 x) (1 - lam) (hc t ht)
    simp only [smul_eq_mul, sub_sub_cancel_left, sub_re, one_re, neg_sub] at h
    dsimp only [K]
    simp_rw [norm_mul]
    rw [integral_mul_const]
    convert congrArg (fun u : ℝ => u * ‖cosh (2 * ν * t)‖) h using 1
    · simp only [norm_mul]
  have hmeas : AEStronglyMeasurable K
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have harg : 0 < c p.1 * p.2 := mul_pos (hc p.1 hp1) hp2
    have hpow : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-lam)) p.2 :=
      continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr hp2)
    have hK := (hasDerivAt_besselK 0
      (ofReal_mem_slitPlane.mpr harg)).continuousAt.comp_of_eq
      (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => ((c q.1 * q.2 : ℝ) : ℂ)) p) rfl
    exact ((hpow.comp continuous_snd.continuousAt).mul hK).mul (by fun_prop)
      |>.continuousWithinAt
  have hb := (Complex.integrableOn_and_integral_sinh_cpow_mul_exp
    (a := (lam.re : ℂ)) (b := ((2 * |ν.re| : ℝ) : ℂ))
    (by simpa using hlam) (by simpa only [add_re, ofReal_re] using hstrip)).1.norm
  have hb' : IntegrableOn (fun t : ℝ => Real.sinh t ^ (lam.re - 1) *
      Real.exp (2 * |ν.re| * t)) (Ioi 0) := by
    apply hb.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (Real.sinh_pos_iff.mpr ht), norm_exp]
    simp only [sub_re, ofReal_re, one_re, mul_re, ofReal_im, mul_zero, sub_zero]
  have houter : IntegrableOn (fun t : ℝ => ∫ x : ℝ in Ioi 0, ‖K (t, x)‖) (Ioi 0) := by
    refine (hb'.const_mul ((2 : ℝ) ^ (lam.re - 1) * C)).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hcosh : ‖cosh (2 * ν * t)‖ ≤ Real.exp (2 * |ν.re| * t) := by
      have h := (Complex.norm_cosh_le_cosh_re (2 * ν * t)).trans
        (Real.cosh_le_exp_abs _)
      have hre : (2 * ν * (t : ℂ)).re = 2 * ν.re * t := by simp
      rw [hre, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht] at h
      exact h
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (K (t, x))),
      hnorminner t ht]
    calc
      _ ≤ (c t) ^ (lam.re - 1) * C * Real.exp (2 * |ν.re| * t) :=
        mul_le_mul_of_nonneg_left hcosh (mul_nonneg (Real.rpow_nonneg (hc t ht).le _) hC)
      _ = _ := by
        dsimp only [c]
        rw [Real.mul_rpow (by norm_num) (Real.sinh_pos_iff.mpr ht).le]
        ring
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner t ht
  · exact houter
/-- Dilation of the order-zero Macdonald Mellin transform. -/
private theorem integral_cpow_mul_besselK_zero_mul (lam : ℂ) (hlam : lam.re < 1)
    {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-lam) * besselK 0 ((c * x : ℝ) : ℂ)) =
      (c : ℂ) ^ (lam - 1) * (2 : ℂ) ^ (-lam - 1) * Gamma ((1 - lam) / 2) ^ 2 := by
  have h := mellin_comp_mul_left (fun x : ℝ => besselK 0 x) (1 - lam) hc
  rw [mellin_besselK (ν := 0) (by
    simp only [zero_re, abs_zero, sub_re, one_re]; linarith)] at h
  simp only [mellin, smul_eq_mul, sub_sub_cancel_left, sub_zero, add_zero] at h
  convert h using 1
  rw [show -(1 - lam) = lam - 1 by ring, show 1 - lam - 2 = -lam - 1 by ring]
  ring

/-- Mellin transform of Nicholson's hyperbolic integral in its initial common strip. -/
private theorem integrableOn_and_integral_cpow_mul_nicholson {ν lam : ℂ}
    (hlam : 0 < lam.re) (hstrip : lam.re + 2 * |ν.re| < 1) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-lam) *
      ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t))
      (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-lam) *
        ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)) =
        Gamma ((1 - lam) / 2) ^ 2 / 4 * (2 : ℂ) ^ (-lam - 1) *
          (betaIntegral lam ((1 - lam) / 2 - ν) + betaIntegral lam ((1 - lam) / 2 + ν)) := by
  let K : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) ^ (-lam) *
    besselK 0 ((2 * Real.sinh p.1 * p.2 : ℝ) : ℂ) * cosh (2 * ν * p.1)
  have hi : Integrable K ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    integrable_mellin_kernel hlam hstrip
  have hpoint (t x : ℝ) : K (t, x) = (x : ℂ) ^ (-lam) *
      (besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)) := by
    have harg : (((2 * Real.sinh t * x : ℝ) : ℂ)) = 2 * (x : ℂ) * Real.sinh t := by
      push_cast
      ring
    dsimp only [K]
    rw [harg]
    ring
  have hfi (x : ℝ) : (∫ t : ℝ in Ioi 0, K (t, x)) = (x : ℂ) ^ (-lam) *
      ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t) := by
    simp_rw [hpoint]
    rw [integral_const_mul]
  have hlam1 : lam.re < 1 := by linarith [abs_nonneg ν.re]
  have hinner (t : ℝ) (ht : 0 < t) : (∫ x : ℝ in Ioi 0, K (t, x)) =
      (Gamma ((1 - lam) / 2) ^ 2 / 4) *
        ((Real.sinh t : ℂ) ^ (lam - 1) * cosh (2 * ν * t)) := by
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hc : 0 < 2 * Real.sinh t := by positivity
    dsimp only [K]
    rw [integral_mul_const, integral_cpow_mul_besselK_zero_mul lam hlam1 hc]
    have hpow : (((2 * Real.sinh t : ℝ) : ℂ)) ^ (lam - 1) =
        (2 : ℂ) ^ (lam - 1) * (Real.sinh t : ℂ) ^ (lam - 1) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        mul_cpow_ofReal_nonneg (a := 2) (by norm_num) hs.le (lam - 1)
    have htwo : (2 : ℂ) ^ (lam - 1) * (2 : ℂ) ^ (-lam - 1) = (1 / 4 : ℂ) := by
      rw [← cpow_add _ _ two_ne_zero, show lam - 1 + (-lam - 1) = (-2 : ℂ) by ring,
        show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
      norm_num
    rw [hpow]
    calc
      _ = ((2 : ℂ) ^ (lam - 1) * (2 : ℂ) ^ (-lam - 1)) *
          Gamma ((1 - lam) / 2) ^ 2 * ((Real.sinh t : ℂ) ^ (lam - 1) * cosh (2 * ν * t)) := by
        ring
      _ = _ := by rw [htwo]; ring
  have hb := Complex.integrableOn_and_integral_sinh_cpow_mul_cosh
    (a := lam) (b := 2 * ν) hlam (by
      have hre : (2 * ν).re = 2 * ν.re := by simp
      rw [hre, abs_mul, abs_of_pos two_pos]
      exact hstrip)
  constructor
  · exact hi.integral_prod_right.congr (Eventually.of_forall hfi)
  · calc
      _ = ∫ x : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, K (t, x) := by simp_rw [hfi]
      _ = ∫ t : ℝ in Ioi 0, ∫ x : ℝ in Ioi 0, K (t, x) := (integral_integral_swap hi).symm
      _ = (Gamma ((1 - lam) / 2) ^ 2 / 4) * ∫ t : ℝ in Ioi 0,
          (Real.sinh t : ℂ) ^ (lam - 1) * cosh (2 * ν * t) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
      _ = _ := by
        rw [hb.2]
        rw [show (1 - lam - 2 * ν) / 2 = (1 - lam) / 2 - ν by ring,
          show (1 - lam + 2 * ν) / 2 = (1 - lam) / 2 + ν by ring]
        ring
/-- A reflection-formula identity for the Nicholson Mellin moment: for `0 < Re A, Re(A ± v) < 1`
and `sin(πv) ≠ 0`, the combination of Gamma quotients arising from `J_ν² + Y_ν²` collapses to
`Γ(A)²/π² (Γ(A+v)/Γ(1-A+v) + Γ(A-v)/Γ(1-A-v))`. -/
theorem Gamma_reflection_quotient_identity (A v : ℂ)
    (hA : 0 < A.re) (hB : A.re < 1)
    (hplus : 0 < (A + v).re) (hplus' : (A + v).re < 1)
    (hminus : 0 < (A - v).re) (hminus' : (A - v).re < 1)
    (hv : sin (Real.pi * v) ≠ 0) :
    (((Gamma (A + v) / Gamma (1 - A + v) + Gamma (A - v) / Gamma (1 - A - v)) /
        Gamma (1 - A) ^ 2 -
      2 * cos (Real.pi * v) * Gamma A /
        (Gamma (1 - A - v) * Gamma (1 - A) * Gamma (1 - A + v))) /
      sin (Real.pi * v) ^ 2) =
      Gamma A ^ 2 / (Real.pi : ℂ) ^ 2 *
        (Gamma (A + v) / Gamma (1 - A + v) + Gamma (A - v) / Gamma (1 - A - v)) := by
  have hrefl (z : ℂ) (hz : 0 < z.re) (hz' : z.re < 1) :
      Gamma z * Gamma (1 - z) * sin (Real.pi * z) = Real.pi := by
    have hg0 := Gamma_ne_zero_of_re_pos hz
    have hg1 := Gamma_ne_zero_of_re_pos (s := 1 - z) (by simp only [sub_re, one_re]; linarith)
    have h := Gamma_mul_Gamma_one_sub z
    have hs : sin (Real.pi * z) ≠ 0 := by
      intro hn
      rw [hn, div_zero] at h
      exact (mul_ne_zero hg0 hg1) h
    exact (eq_div_iff hs).mp h
  have hrA := hrefl A hA hB
  have hrplus := hrefl (A + v) hplus hplus'
  have hrminus := hrefl (A - v) hminus hminus'
  rw [show 1 - (A + v) = 1 - A - v by ring] at hrplus
  rw [show 1 - (A - v) = 1 - A + v by ring] at hrminus
  have hsum : sin (Real.pi * (A + v)) + sin (Real.pi * (A - v)) =
      2 * sin (Real.pi * A) * cos (Real.pi * v) := by
    rw [mul_add, mul_sub, sin_add, sin_sub]
    ring
  have hprod : sin (Real.pi * (A + v)) * sin (Real.pi * (A - v)) =
      sin (Real.pi * A) ^ 2 - sin (Real.pi * v) ^ 2 := by
    rw [mul_add, mul_sub, sin_add, sin_sub]
    linear_combination (sin (Real.pi * A)) ^ 2 * (sin_sq_add_cos_sq (Real.pi * v)) -
      (sin (Real.pi * v)) ^ 2 * (sin_sq_add_cos_sq (Real.pi * A))
  have he : (Gamma (A + v) * Gamma (1 - A - v) + Gamma (A - v) * Gamma (1 - A + v)) *
      (sin (Real.pi * A) ^ 2 - sin (Real.pi * v) ^ 2) =
      2 * Real.pi * sin (Real.pi * A) * cos (Real.pi * v) := by
    rw [← hprod]
    calc
      _ = (Gamma (A + v) * Gamma (1 - A - v) * sin (Real.pi * (A + v))) *
          sin (Real.pi * (A - v)) +
          (Gamma (A - v) * Gamma (1 - A + v) * sin (Real.pi * (A - v))) *
          sin (Real.pi * (A + v)) := by ring
      _ = _ := by rw [hrplus, hrminus, ← mul_add, add_comm, hsum]; ring
  have hmain : (Real.pi : ℂ) ^ 2 *
      (Gamma (A + v) * Gamma (1 - A - v) + Gamma (A - v) * Gamma (1 - A + v) -
        2 * cos (Real.pi * v) * Gamma A * Gamma (1 - A)) =
      sin (Real.pi * v) ^ 2 * (Gamma A * Gamma (1 - A)) ^ 2 *
        (Gamma (A + v) * Gamma (1 - A - v) + Gamma (A - v) * Gamma (1 - A + v)) := by
    linear_combination (Gamma A * Gamma (1 - A)) ^ 2 * he +
      (2 * Real.pi * cos (Real.pi * v) * Gamma A * Gamma (1 - A) -
        (Gamma A * Gamma (1 - A) * sin (Real.pi * A) + Real.pi) *
          (Gamma (A + v) * Gamma (1 - A - v) + Gamma (A - v) * Gamma (1 - A + v))) * hrA
  have hG : Gamma (1 - A) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp only [sub_re, one_re]; linarith)
  have hGp : Gamma (1 - A + v) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [sub_re, add_re, one_re] at *; linarith)
  have hGm : Gamma (1 - A - v) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [sub_re, add_re, one_re] at *; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_comm (Real.pi : ℂ) v] at hv hmain ⊢
  field_simp [hG, hGp, hGm, hv, hpi]
  linear_combination hmain

/-- The real-part bounds of the Mellin strip for `J_ν² + Y_ν²`: with `A = (1 - λ)/2`, all of
`A`, `A + ν`, `A - ν` have real part in `(0, 1)`. -/
private theorem re_bounds_nicholsonStrip {ν lam : ℂ} (hlam : 0 < lam.re)
    (hstrip : lam.re + 2 * |ν.re| < 1) :
    0 < ((1 - lam) / 2).re ∧ ((1 - lam) / 2).re < 1 ∧ 0 < ((1 - lam) / 2 + ν).re ∧
      ((1 - lam) / 2 + ν).re < 1 ∧ 0 < ((1 - lam) / 2 - ν).re ∧ ((1 - lam) / 2 - ν).re < 1 := by
  simp only [add_re, sub_re, div_ofNat_re, one_re]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg ν.re, neg_abs_le ν.re, le_abs_self ν.re]

/-- For non-integer `ν`, `x^{-λ} (J_ν² + Y_ν²)` is the combination
`(J_ν² + J_{-ν}² - 2 cos(πν) J_ν J_{-ν}) x^{-λ} / sin²(πν)`. -/
private theorem cpow_mul_cylinder_magnitude_eq {ν lam : ℂ} (hsin : sin (Real.pi * ν) ≠ 0)
    (x : ℝ) : (x : ℂ) ^ (-lam) * (besselJ ν x ^ 2 + besselY ν x ^ 2) =
      (besselJ ν x * besselJ ν x * (x : ℂ) ^ (-lam) +
          besselJ (-ν) x * besselJ (-ν) x * (x : ℂ) ^ (-lam) -
        2 * cos (Real.pi * ν) * (besselJ ν x * besselJ (-ν) x * (x : ℂ) ^ (-lam))) /
        sin (Real.pi * ν) ^ 2 := by
  have hsin' : sin (ν * Real.pi) ≠ 0 := by simpa only [mul_comm] using hsin
  have hn : ∀ k : ℤ, ν ≠ k := by
    intro k hk
    apply hsin'
    rw [hk, sin_int_mul_pi]
  rw [besselY_eq_of_not_int hn, besselD]
  rw [mul_comm (Real.pi : ℂ) ν]
  field_simp [hsin']
  linear_combination (x : ℂ) ^ (-lam) * besselJ ν x ^ 2 * sin_sq_add_cos_sq (ν * Real.pi)

set_option maxHeartbeats 1000000 in
/-- Mellin moment of the squared ordinary-cylinder magnitude in its initial common strip. -/
private theorem integrableOn_and_integral_cpow_mul_cylinder_magnitude {ν lam : ℂ}
    (hlam : 0 < lam.re) (hstrip : lam.re + 2 * |ν.re| < 1)
    (hsin : sin (Real.pi * ν) ≠ 0) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-lam) *
      (besselJ ν x ^ 2 + besselY ν x ^ 2)) (Ioi 0) ∧
      (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-lam) * (besselJ ν x ^ 2 + besselY ν x ^ 2)) =
        (2 : ℂ) ^ (-lam) / (Real.pi : ℂ) ^ 2 * Gamma lam * Gamma ((1 - lam) / 2) ^ 2 *
          (Gamma ((1 - lam) / 2 + ν) / Gamma ((1 + lam) / 2 + ν) +
            Gamma ((1 - lam) / 2 - ν) / Gamma ((1 + lam) / 2 - ν)) := by
  let A := (1 - lam) / 2
  let B := (1 + lam) / 2
  let P : ℂ → ℂ → ℝ → ℂ := fun a b x => besselJ a x * besselJ b x * (x : ℂ) ^ (-lam)
  have hpp := integral_besselJ_mul_besselJ_cpow (μ := ν) (ν := ν) hlam (by
    simp only [add_re, one_re]; linarith [neg_abs_le ν.re, hstrip])
  have hmm := integral_besselJ_mul_besselJ_cpow (μ := -ν) (ν := -ν) hlam (by
    simp only [add_re, neg_re, one_re]; linarith [le_abs_self ν.re])
  have hpm := integral_besselJ_mul_besselJ_cpow (μ := ν) (ν := -ν) hlam (by
    simp only [add_re, neg_re, one_re]
    linarith [abs_nonneg ν.re])
  have hpoint (x : ℝ) : (x : ℂ) ^ (-lam) * (besselJ ν x ^ 2 + besselY ν x ^ 2) =
      (P ν ν x + P (-ν) (-ν) x - 2 * cos (Real.pi * ν) * P ν (-ν) x) /
        sin (Real.pi * ν) ^ 2 := cpow_mul_cylinder_magnitude_eq hsin x
  have hi : IntegrableOn (fun x : ℝ =>
      (P ν ν x + P (-ν) (-ν) x - 2 * cos (Real.pi * ν) * P ν (-ν) x) /
        sin (Real.pi * ν) ^ 2) (Ioi 0) :=
    ((hpp.1.add hmm.1).sub (hpm.1.const_mul (2 * cos (Real.pi * ν)))).div_const _
  have hppv : (∫ x : ℝ in Ioi 0, P ν ν x) = (2 : ℂ) ^ (-lam) * Gamma lam *
      Gamma (A + ν) / (Gamma B ^ 2 * Gamma (B + ν)) := by
    rw [hpp.2]
    rw [show (ν + ν - lam + 1) / 2 = A + ν by dsimp only [A]; ring,
      show (-ν + ν + lam + 1) / 2 = B by dsimp only [B]; ring,
      show (ν + ν + lam + 1) / 2 = B + ν by dsimp only [B]; ring,
      show (ν - ν + lam + 1) / 2 = B by dsimp only [B]; ring]
    simp only [cpow_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  have hmmv : (∫ x : ℝ in Ioi 0, P (-ν) (-ν) x) = (2 : ℂ) ^ (-lam) * Gamma lam *
      Gamma (A - ν) / (Gamma B ^ 2 * Gamma (B - ν)) := by
    rw [hmm.2]
    rw [show (-ν + -ν - lam + 1) / 2 = A - ν by dsimp only [A]; ring,
      show (- -ν + -ν + lam + 1) / 2 = B by dsimp only [B]; ring,
      show (-ν + -ν + lam + 1) / 2 = B - ν by dsimp only [B]; ring,
      show (-ν - -ν + lam + 1) / 2 = B by dsimp only [B]; ring]
    simp only [cpow_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  have hpmv : (∫ x : ℝ in Ioi 0, P ν (-ν) x) = (2 : ℂ) ^ (-lam) * Gamma lam *
      Gamma A / (Gamma (B - ν) * Gamma B * Gamma (B + ν)) := by
    rw [hpm.2]
    rw [show (ν + -ν - lam + 1) / 2 = A by dsimp only [A]; ring,
      show (-ν + -ν + lam + 1) / 2 = B - ν by dsimp only [B]; ring,
      show (ν + -ν + lam + 1) / 2 = B by dsimp only [B]; ring,
      show (ν - -ν + lam + 1) / 2 = B + ν by dsimp only [B]; ring]
    simp only [cpow_neg, div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨hA, hB, hAp, hAp', hAm, hAm'⟩ := re_bounds_nicholsonStrip (ν := ν) hlam hstrip
  have hgamma := Gamma_reflection_quotient_identity A ν hA hB hAp hAp' hAm hAm' hsin
  have hAB : 1 - A = B := by dsimp only [A, B]; ring
  rw [hAB] at hgamma
  refine ⟨hi.congr (Eventually.of_forall fun x => (hpoint x).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hpoint x), integral_div,
    integral_sub (f := fun x => P ν ν x + P (-ν) (-ν) x)
      (g := fun x => 2 * cos (Real.pi * ν) * P ν (-ν) x)
      (hpp.1.add hmm.1) (hpm.1.const_mul _),
    integral_add (f := P ν ν) (g := P (-ν) (-ν)) hpp.1 hmm.1,
    integral_const_mul, hppv, hmmv, hpmv]
  calc
    _ = ((2 : ℂ) ^ (-lam) * Gamma lam) *
        (((Gamma (A + ν) / Gamma (B + ν) + Gamma (A - ν) / Gamma (B - ν)) /
          Gamma B ^ 2 - 2 * cos (Real.pi * ν) * Gamma A /
            (Gamma (B - ν) * Gamma B * Gamma (B + ν))) / sin (Real.pi * ν) ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hgamma]; ring
/-- Nicholson's kernel admits a common integrable majorant near every order and
right-half-plane argument. -/
private theorem exists_integrable_bound (p : ℂ × ℂ) (hp : 0 < p.2.re) :
    ∃ V ∈ 𝓝 p, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ q ∈ V,
        ‖besselK 0 (2 * q.2 * Real.sinh t) * cosh (2 * q.1 * t)‖ ≤ g t := by
  let c : ℝ := p.2.re / 2
  let M : ℝ := ‖p.1‖ + 1
  have hc : 0 < c := half_pos hp
  have hM : 0 < M := by dsimp only [M]; positivity
  let V : Set (ℂ × ℂ) := Metric.ball p.1 1 ×ˢ Metric.ball p.2 c
  let g : ℝ → ℝ := fun t => ‖besselK 0 (2 * (c : ℂ) * Real.sinh t) *
    cosh (2 * (M : ℂ) * t)‖
  refine ⟨V, prod_mem_nhds (Metric.ball_mem_nhds _ one_pos) (Metric.ball_mem_nhds _ hc),
    g, (integrableOn_nicholson (ν := (M : ℂ)) (z := (c : ℂ)) (by simpa using hc)).norm, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q hq
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hqnorm : ‖q.1‖ < M := by
    have hd := mem_ball_iff_norm.mp hq.1
    dsimp only [M]
    linarith [norm_le_norm_sub_add q.1 p.1]
  have hqre : c ≤ q.2.re := by
    have hd := mem_ball_iff_norm.mp hq.2
    have hr := re_le_norm (p.2 - q.2)
    rw [sub_re, norm_sub_rev] at hr
    dsimp only [c] at *
    linarith
  have hqpos : 0 < q.2.re := hc.trans_le hqre
  have hre : (2 * q.2 * (Real.sinh t : ℂ)).re = 2 * q.2.re * Real.sinh t := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
    norm_num
  have hz : 0 < (2 * q.2 * (Real.sinh t : ℂ)).re := by rw [hre]; positivity
  have hk := norm_besselK_le_re_besselK (ν := 0) hz
  simp only [zero_re, ofReal_zero, hre] at hk
  have hkmono : (besselK (0 : ℂ) ((2 * q.2.re * Real.sinh t : ℝ) : ℂ)).re ≤
      (besselK (0 : ℂ) ((2 * c * Real.sinh t : ℝ) : ℂ)).re :=
    (Real.strictAntiOn_re_besselK 0).antitoneOn
      (mul_pos (mul_pos two_pos hc) hs) (mul_pos (mul_pos two_pos hqpos) hs)
      (by gcongr)
  have hKbound : ‖besselK 0 (2 * q.2 * Real.sinh t)‖ ≤
      ‖besselK 0 (2 * (c : ℂ) * Real.sinh t)‖ := by
    have h := hk.trans hkmono |>.trans (re_le_norm _)
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  have hνre : |q.1.re| ≤ M := (abs_re_le_norm q.1).trans hqnorm.le
  have hcosh : ‖cosh (2 * q.1 * (t : ℂ))‖ ≤ Real.cosh (2 * M * t) := by
    have h := Complex.norm_cosh_le_cosh_re (2 * q.1 * t)
    have hr : (2 * q.1 * (t : ℂ)).re = 2 * q.1.re * t := by simp
    rw [hr] at h
    apply h.trans (Real.cosh_le_cosh.mpr _)
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 from two_pos), abs_of_pos ht, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνre two_pos.le) ht.le
  have hcoshM : ‖cosh (2 * (M : ℂ) * (t : ℂ))‖ = Real.cosh (2 * M * t) := by
    rw [show 2 * (M : ℂ) * (t : ℂ) = ((2 * M * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  dsimp only [g]
  rw [norm_mul, norm_mul, hcoshM]
  exact mul_le_mul hKbound hcosh (norm_nonneg _) (norm_nonneg _)

end NicholsonIntegral

/-- Nicholson's hyperbolic integral is jointly holomorphic in its order and right-half-plane
argument. -/
theorem analyticOnNhd_nicholson_integral :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => ∫ t : ℝ in Ioi 0,
      besselK 0 (2 * p.2 * Real.sinh t) * cosh (2 * p.1 * t))
      {p : ℂ × ℂ | 0 < p.2.re} := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.2.re}
  let Φ : (ℂ × ℂ) → ℝ → ℂ := fun p t =>
    besselK 0 (2 * p.2 * Real.sinh t) * cosh (2 * p.1 * t)
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_re.comp continuous_snd)
  have hmeas (p : ℂ × ℂ) (hp : p ∈ U) :
      AEStronglyMeasurable (Φ p) (volume.restrict (Ioi 0)) :=
    (integrableOn_nicholson (ν := p.1) hp).aestronglyMeasurable
  have hdiff : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), DifferentiableOn ℂ (fun p => Φ p t) U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro p hp
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hre : (2 * p.2 * (Real.sinh t : ℂ)).re = 2 * p.2.re * Real.sinh t := by
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
      norm_num
    have hp0 : 0 < p.2.re := hp
    have hz : 0 < (2 * p.2 * (Real.sinh t : ℂ)).re := by
      rw [hre]
      exact mul_pos (mul_pos two_pos hp0) hs
    have hk := (hasDerivAt_besselK 0 (Or.inl hz)).differentiableAt.comp p
      (by fun_prop : DifferentiableAt ℂ (fun q : ℂ × ℂ => 2 * q.2 * Real.sinh t) p)
    exact (hk.mul (by fun_prop)).differentiableWithinAt
  have hdom : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ q ∈ V, ‖Φ q t‖ ≤ g t := by
    intro p hp
    exact NicholsonIntegral.exists_integrable_bound p hp
  have hd : DifferentiableOn ℂ (fun p : ℂ × ℂ => ∫ t : ℝ in Ioi 0, Φ p t) U :=
    Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0 hmeas hdiff hdom
  -- Tau Ceti's finite-dimensional Cauchy formula supplies joint analyticity.
  exact hd.analyticOnNhd_of_finiteDimensional hU

namespace NicholsonIntegral

/-- The continuous difference in Nicholson's formula has zero Mellin transform on the
initial common strip. -/
private theorem hasMellin_sub {ν lam : ℂ}
    (hlam : 0 < lam.re) (hstrip : lam.re + 2 * |ν.re| < 1)
    (hsin : sin (Real.pi * ν) ≠ 0) :
    HasMellin (fun x : ℝ => besselJ ν x ^ 2 + besselY ν x ^ 2 -
      (8 / (Real.pi : ℂ) ^ 2) *
        ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t))
      (1 - lam) 0 := by
  have hL := integrableOn_and_integral_cpow_mul_cylinder_magnitude hlam hstrip hsin
  have hR := integrableOn_and_integral_cpow_mul_nicholson hlam hstrip
  let A := (1 - lam) / 2
  let B := (1 + lam) / 2
  have hAp : 0 < (A + ν).re := by
    dsimp only [A]
    simp only [add_re, div_ofNat_re, sub_re, one_re]
    linarith [neg_abs_le ν.re]
  have hAm : 0 < (A - ν).re := by
    dsimp only [A]
    simp only [div_ofNat_re, sub_re, one_re]
    linarith [le_abs_self ν.re]
  have hvalues :
      (2 : ℂ) ^ (-lam) / (Real.pi : ℂ) ^ 2 * Gamma lam * Gamma A ^ 2 *
          (Gamma (A + ν) / Gamma (B + ν) + Gamma (A - ν) / Gamma (B - ν)) =
        (8 / (Real.pi : ℂ) ^ 2) *
          (Gamma A ^ 2 / 4 * (2 : ℂ) ^ (-lam - 1) *
            (betaIntegral lam (A - ν) + betaIntegral lam (A + ν))) := by
    rw [betaIntegral_eq_Gamma_mul_div _ _ hlam hAm,
      betaIntegral_eq_Gamma_mul_div _ _ hlam hAp,
      show lam + (A - ν) = B - ν by dsimp only [A, B]; ring,
      show lam + (A + ν) = B + ν by dsimp only [A, B]; ring,
      cpow_sub _ _ two_ne_zero, cpow_one]
    ring
  have hpoint (x : ℝ) :
      (x : ℂ) ^ ((1 - lam) - 1) •
        (besselJ ν x ^ 2 + besselY ν x ^ 2 - (8 / (Real.pi : ℂ) ^ 2) *
          ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)) =
      (x : ℂ) ^ (-lam) * (besselJ ν x ^ 2 + besselY ν x ^ 2) -
        (8 / (Real.pi : ℂ) ^ 2) * ((x : ℂ) ^ (-lam) *
          ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)) := by
    rw [smul_eq_mul, sub_sub_cancel_left]
    ring
  constructor
  · dsimp only [MellinConvergent]
    exact (hL.1.sub (hR.1.const_mul _)).congr
      (Eventually.of_forall fun x => (hpoint x).symm)
  · dsimp only [mellin]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hpoint x),
      integral_sub (f := fun x : ℝ => (x : ℂ) ^ (-lam) * (besselJ ν x ^ 2 + besselY ν x ^ 2))
        (g := fun x : ℝ => (8 / (Real.pi : ℂ) ^ 2) * ((x : ℂ) ^ (-lam) *
          ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)))
        hL.1 (hR.1.const_mul _), integral_const_mul, hL.2, hR.2]
    exact sub_eq_zero.mpr hvalues

set_option maxHeartbeats 2000000 in
/-- Nicholson's integral follows from equality of Mellin transforms in the initial order
strip and continuity on the positive axis. -/
private theorem eq_of_small_re_order {ν : ℂ} (hν : |ν.re| < 1 / 4)
    (hsin : sin (Real.pi * ν) ≠ 0) {x : ℝ} (hx : 0 < x) :
    besselJ ν x ^ 2 + besselY ν x ^ 2 = (8 / (Real.pi : ℂ) ^ 2) *
      ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t) := by
  let f : ℝ → ℂ := fun x => besselJ ν x ^ 2 + besselY ν x ^ 2 -
    (8 / (Real.pi : ℂ) ^ 2) *
      ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)
  have hHas (y : ℝ) : HasMellin f ((1 / 2 : ℂ) + y * I) 0 := by
    have hre : (1 - ((1 / 2 : ℂ) + y * I)).re = 1 / 2 := by norm_num
    have h := hasMellin_sub
      (ν := ν) (lam := 1 - ((1 / 2 : ℂ) + y * I)) (by rw [hre]; norm_num)
      (by rw [hre]; linarith [hν]) hsin
    rw [show 1 - (1 - ((1 / 2 : ℂ) + y * I)) = (1 / 2 : ℂ) + y * I by ring] at h
    exact h
  have hzero (y : ℝ) : mellin f ((1 / 2 : ℂ) + y * I) = 0 := (hHas y).2
  have hfi : MellinConvergent f (1 / 2 : ℂ) := by
    simpa only [ofReal_zero, zero_mul, add_zero] using (hHas 0).1
  have hF : VerticalIntegrable (mellin f) (1 / 2 : ℝ) := by
    dsimp only [VerticalIntegrable]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    simp_rw [hzero]
    exact integrable_zero _ _ _
  have hJ : ContinuousAt (fun t : ℝ => besselJ ν t) x :=
    (hasDerivAt_besselJ (ν := ν) (ofReal_mem_slitPlane.mpr hx)).continuousAt.comp_of_eq
      continuous_ofReal.continuousAt rfl
  have hY : ContinuousAt (fun t : ℝ => besselY ν t) x :=
    (hasDerivAt_besselY ν (ofReal_mem_slitPlane.mpr hx)).continuousAt.comp_of_eq
      continuous_ofReal.continuousAt rfl
  have hN : ContinuousAt (fun x : ℝ => ∫ t : ℝ in Ioi 0,
      besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t)) x := by
    have h := (analyticOnNhd_nicholson_integral (ν, (x : ℂ)) (by simpa using hx)).continuousAt
    exact h.comp (f := fun y : ℝ => (ν, (y : ℂ))) (x := x)
      (continuous_const.continuousAt.prodMk continuous_ofReal.continuousAt)
  have hcont : ContinuousAt f x := (hJ.pow 2 |>.add (hY.pow 2)).sub (hN.const_mul _)
  have hfiReal : MellinConvergent f ((1 / 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hfi
  have hinv := mellinInv_mellin_eq (1 / 2) f hx hfiReal hF hcont
  have hinv0 : mellinInv (1 / 2) (mellin f) x = 0 := by
    dsimp only [mellinInv]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    simp_rw [hzero, smul_zero]
    simp only [integral_zero, smul_zero]
  have hfx : f x = 0 := hinv.symm.trans hinv0
  exact sub_eq_zero.mp hfx

/-- Nicholson's identity on the positive argument axis holds for every complex order. -/
private theorem eq_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ ν x ^ 2 + besselY ν x ^ 2 = (8 / (Real.pi : ℂ) ^ 2) *
      ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * ν * t) := by
  let F : ℂ → ℂ := fun μ => besselJ μ x ^ 2 + besselY μ x ^ 2
  let G : ℂ → ℂ := fun μ => (8 / (Real.pi : ℂ) ^ 2) *
    ∫ t : ℝ in Ioi 0, besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * μ * t)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hF : AnalyticOnNhd ℂ F univ := by
    intro μ _
    exact (((differentiable_besselJ_order hx0).analyticAt μ).fun_pow 2).fun_add
      (((differentiable_besselY_order hx0).analyticAt μ).fun_pow 2)
  have hG : AnalyticOnNhd ℂ G univ := by
    intro μ _
    have hN : AnalyticAt ℂ (fun μ : ℂ => ∫ t : ℝ in Ioi 0,
        besselK 0 (2 * (x : ℂ) * Real.sinh t) * cosh (2 * μ * t)) μ := by
      exact (analyticOnNhd_nicholson_integral (μ, (x : ℂ)) (by simpa using hx)).comp
        (f := fun η : ℂ => (η, (x : ℂ))) (x := μ)
        (analyticAt_id.prod analyticAt_const)
    exact analyticAt_const.fun_mul hN
  let a : ℂ := 1 / 8
  have ha : |a.re| < 1 / 4 := by dsimp only [a]; norm_num
  have hsin : sin (Real.pi * a) ≠ 0 := by
    have hs : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by linarith [Real.pi_pos])
    have he : sin (Real.pi * a) = ((Real.sin (Real.pi / 8) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin]
      congr 1
      dsimp only [a]
      push_cast
      ring
    rw [he]
    exact ofReal_ne_zero.mpr hs.ne'
  have hsmall : ∀ᶠ μ : ℂ in 𝓝 a, |μ.re| < 1 / 4 :=
    (isOpen_lt continuous_re.abs continuous_const).mem_nhds ha
  have hnonzero : ∀ᶠ μ : ℂ in 𝓝 a, sin (Real.pi * μ) ≠ 0 :=
    (by fun_prop : ContinuousAt (fun μ : ℂ => sin (Real.pi * μ)) a).eventually_ne hsin
  have hlocal : F =ᶠ[𝓝 a] G := by
    filter_upwards [hsmall, hnonzero] with μ hμ hn
    exact eq_of_small_re_order hμ hn hx
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ (mem_univ a)
    hlocal (mem_univ ν)


end NicholsonIntegral

/-- Nicholson's integral for complex argument in the right half-plane. Olver,
Chapter 9, Theorem 7.1, pp. 340–342. The existing `nicholson_integral` is its
real-argument specialization. -/
theorem nicholson_integral_of_re_pos {ν z : ℂ} (hz : 0 < z.re) :
    besselJ ν z ^ 2 + besselY ν z ^ 2 =
      8 / (Real.pi ^ 2 : ℂ) *
        ∫ t in Ioi (0 : ℝ), besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t) := by
  let U : Set ℂ := {z | 0 < z.re}
  let F : ℂ → ℂ := fun z => besselJ ν z ^ 2 + besselY ν z ^ 2
  let G : ℂ → ℂ := fun z => (8 / (Real.pi : ℂ) ^ 2) *
    ∫ t : ℝ in Ioi 0, besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hFD : DifferentiableOn ℂ F U := by
    intro w hw
    have hs : w ∈ slitPlane := Or.inl hw
    exact (((hasDerivAt_besselJ (ν := ν) hs).differentiableAt.pow 2).add
      ((hasDerivAt_besselY ν hs).differentiableAt.pow 2)).differentiableWithinAt
  have hF := hFD.analyticOnNhd hU
  have hG : AnalyticOnNhd ℂ G U := by
    intro w hw
    have hN : AnalyticAt ℂ (fun z : ℂ => ∫ t : ℝ in Ioi 0,
        besselK 0 (2 * z * Real.sinh t) * cosh (2 * ν * t)) w := by
      exact (analyticOnNhd_nicholson_integral (ν, w) hw).comp
        (f := fun η : ℂ => (ν, η)) (x := w) (analyticAt_const.prod analyticAt_id)
    exact analyticAt_const.fun_mul hN
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), F w = G w := by
    apply frequently_of_forall_nat_add (c := 1)
    intro n
    exact NicholsonIntegral.eq_ofReal ν (by positivity)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG (convex_halfSpace_re_gt 0).isPreconnected
    (by dsimp only [U]; norm_num : (1 : ℂ) ∈ U) hfreq hz


/-- Nicholson's integral for `J_ν² + Y_ν²` (AAR §4.13). -/
theorem nicholson_integral {ν : ℂ} {x : ℝ} (hx : 0 < x) :
    (besselJ ν x) ^ 2 + (besselY ν x) ^ 2 =
      (8 / (π ^ 2 : ℂ)) *
        ∫ t : ℝ in Set.Ioi (0 : ℝ),
          cosh (2 * ν * (t : ℂ)) * besselK 0 (2 * x * Real.sinh t : ℂ) := by
  have h := nicholson_integral_of_re_pos (ν := ν) (z := (x : ℂ)) (by simpa using hx)
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    mul_comm, mul_left_comm, mul_assoc] using h

set_option maxHeartbeats 1000000 in
/-- The truncated Nicholson integrals converge locally uniformly in both order and
right-half-plane argument. Olver, Chapter 9, Theorem 7.1, pp. 340–342. -/
theorem tendstoLocallyUniformlyOn_nicholson :
    TendstoLocallyUniformlyOn
      (fun T : ℝ => fun p : ℂ × ℂ =>
        ∫ t in (0 : ℝ)..T, besselK 0 (2 * p.2 * Real.sinh t) * cosh (2 * p.1 * t))
      (fun p : ℂ × ℂ =>
        (Real.pi ^ 2 : ℂ) / 8 * (besselJ p.1 p.2 ^ 2 + besselY p.1 p.2 ^ 2))
      atTop {p : ℂ × ℂ | 0 < p.2.re} := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.2.re}
  let Φ : (ℂ × ℂ) → ℝ → ℂ := fun p t =>
    besselK 0 (2 * p.2 * Real.sinh t) * cosh (2 * p.1 * t)
  have hI : ∀ p ∈ U, IntegrableOn (Φ p) (Ioi (0 : ℝ)) := by
    intro p hp
    exact integrableOn_nicholson (ν := p.1) (z := p.2) hp
  have hdom : ∀ p ∈ U, ∃ V ∈ 𝓝[U] p, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ q ∈ V, ‖Φ q t‖ ≤ g t := by
    intro p hp
    obtain ⟨V, hV, g, hg, hbound⟩ := NicholsonIntegral.exists_integrable_bound p hp
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, g, hg, hbound⟩
  have h :=
    MeasureTheory.tendstoLocallyUniformlyOn_intervalIntegral_integral_Ioi_of_locally_dominated
    (P := ℂ × ℂ) (E := ℂ) (μ := volume) (U := U) (a := 0) (f := Φ) hI hdom
  apply h.congr_right
  intro p hp
  dsimp only [Φ]
  rw [nicholson_integral_of_re_pos (ν := p.1) (z := p.2) hp]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

end DLMF.Bessel
