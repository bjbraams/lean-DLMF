/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Elementary.AlgebraicValues
import TauCeti.Analysis.Complex.Sqrt
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMFMathlib.Analysis.Complex.NonInteger

/-!
# Continued regularized quadratic binomial values

The quadratic binomial values of DLMF 15.4.17–15.4.18 extend to the full principal
cut plane. Their regularized forms include all lower-parameter poles: continuity of the
series in its parameters supplies the disk identities at exceptional parameters before
analytic continuation in the argument.

The branch check uses `Complex.sqrt_re_pos_iff` from the pinned
`TauCeti.Analysis.Complex.Sqrt`.

## Main results

* `regularizedGaussHypergeometric_quadratic_binomial`: DLMF 15.4.17
* `regularizedGaussHypergeometric_quadratic_binomial_derivative`: The regularized principal
  continuation of DLMF 15.4.18 holds on the entire cut plane, with no exclusion of lower-parameter
  poles
-/

public noncomputable section
open Complex Filter Set
open scoped Topology
namespace DLMF.Hypergeometric

/-- The regularized quadratic binomial identity on the disk includes every lower
parameter, by continuity of the regularized series and reciprocal Gamma. -/
private theorem regularizedGaussHypergeometric_quadratic_binomial_of_norm_lt_one
    (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHypergeometric a (a + 1 / 2) (1 + 2 * a) z =
      (Gamma (1 + 2 * a))⁻¹ * ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (-2 * a) := by
  let B : ℂ := (1 + (1 - z) ^ (1 / 2 : ℂ)) / 2
  -- TauCeti fixes the principal-root branch by its positive-real-part characterization.
  have hroot : 0 < ((1 - z) ^ (1 / 2 : ℂ)).re := by
    simpa only [Complex.sqrt, one_div] using
      (Complex.sqrt_re_pos_iff (1 - z)).mpr (mem_cutPlane.mp (mem_cutPlane_of_norm_lt_one hz))
  have hB : B ∈ slitPlane := Or.inl (by
    dsimp only [B]
    rw [div_ofNat_re, add_re, one_re]
    linarith [hroot])
  let F : ℂ → ℂ := fun c => regularizedGaussHGFun ((c - 1) / 2) (c / 2) c z
  let G : ℂ → ℂ := fun c => (Gamma c)⁻¹ * B ^ (1 - c)
  have hF : ContinuousAt F (1 + 2 * a) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp
      (by fun_prop) (by fun_prop) (by fun_prop) hz _ (mem_univ _)).continuousAt
  have hG : ContinuousAt G (1 + 2 * a) :=
    (differentiable_one_div_Gamma.continuous.continuousAt).mul
      ((continuousAt_const_cpow (slitPlane_ne_zero hB)).comp
        (continuousAt_const.sub continuousAt_id))
  have h := Complex.eq_of_continuousAt_of_integerComplement hF hG (fun c hc => ?_)
  · rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
    dsimp only [F, G, B] at h
    simpa only [show ((1 + 2 * a) - 1) / 2 = a by ring,
      show (1 + 2 * a) / 2 = a + 1 / 2 by ring,
      show 1 - (1 + 2 * a) = -2 * a by ring] using h
  · have hc' : ∀ n : ℕ, c ≠ -(n : ℂ) := by
      intro n hn
      exact (Complex.forall_of_mem_integerComplement hc) (-(n : ℤ))
        (by simpa only [Int.cast_neg, Int.cast_natCast] using hn)
    have hbin := quadratic_binomial (a := (c - 1) / 2)
      (by simpa only [show 1 + 2 * ((c - 1) / 2) = c by ring] using hc') hz
    simp only [show 1 + 2 * ((c - 1) / 2) = c by ring,
      show (c - 1) / 2 + 1 / 2 = c / 2 by ring,
      show -2 * ((c - 1) / 2) = 1 - c by ring] at hbin
    rw [ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hc' hz,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz] at hbin
    dsimp only [F, G, B]
    calc
      _ = (Gamma c)⁻¹ * (Gamma c * regularizedGaussHGFun ((c - 1) / 2) (c / 2) c z) := by
        field_simp [Gamma_ne_zero hc']
      _ = _ := by rw [hbin]
/-- The derivative quadratic binomial identity on the disk retains all exceptional
lower parameters after regularization. -/
private theorem regularizedGaussHypergeometric_quadratic_binomial_derivative_of_norm_lt_one
    (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHypergeometric a (a + 1 / 2) (2 * a) z =
      (Gamma (2 * a))⁻¹ * (1 - z) ^ (-(1 / 2) : ℂ) *
        ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (1 - 2 * a) := by
  let B : ℂ := (1 + (1 - z) ^ (1 / 2 : ℂ)) / 2
  -- TauCeti fixes the principal-root branch by its positive-real-part characterization.
  have hroot : 0 < ((1 - z) ^ (1 / 2 : ℂ)).re := by
    simpa only [Complex.sqrt, one_div] using
      (Complex.sqrt_re_pos_iff (1 - z)).mpr (mem_cutPlane.mp (mem_cutPlane_of_norm_lt_one hz))
  have hB : B ∈ slitPlane := Or.inl (by
    dsimp only [B]
    rw [div_ofNat_re, add_re, one_re]
    linarith [hroot])
  let F : ℂ → ℂ := fun c => regularizedGaussHGFun (c / 2) ((c + 1) / 2) c z
  let G : ℂ → ℂ := fun c => (Gamma c)⁻¹ * (1 - z) ^ (-(1 / 2) : ℂ) * B ^ (1 - c)
  have hF : ContinuousAt F (2 * a) :=
    (analyticOnNhd_regularizedGaussHypergeometricFun_comp
      (by fun_prop) (by fun_prop) (by fun_prop) hz _ (mem_univ _)).continuousAt
  have hG : ContinuousAt G (2 * a) :=
    ((differentiable_one_div_Gamma.continuous.continuousAt).mul_const
      ((1 - z) ^ (-(1 / 2) : ℂ))).mul
      ((continuousAt_const_cpow (slitPlane_ne_zero hB)).comp
        (continuousAt_const.sub continuousAt_id))
  have h := Complex.eq_of_continuousAt_of_integerComplement hF hG (fun c hc => ?_)
  · rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
    dsimp only [F, G, B] at h
    simpa only [show (2 * a) / 2 = a by ring,
      show (2 * a + 1) / 2 = a + 1 / 2 by ring] using h
  · have hc' : ∀ n : ℕ, c ≠ -(n : ℂ) := by
      intro n hn
      exact (Complex.forall_of_mem_integerComplement hc) (-(n : ℤ))
        (by simpa only [Int.cast_neg, Int.cast_natCast] using hn)
    have hbin := quadratic_binomial_derivative (a := c / 2)
      (by simpa only [show 2 * (c / 2) = c by ring] using hc') hz
    simp only [show 2 * (c / 2) = c by ring,
      show c / 2 + 1 / 2 = (c + 1) / 2 by ring] at hbin
    rw [ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric hc' hz,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz] at hbin
    dsimp only [F, G, B]
    calc
      _ = (Gamma c)⁻¹ * (Gamma c * regularizedGaussHGFun (c / 2) ((c + 1) / 2) c z) := by
        field_simp [Gamma_ne_zero hc']
      _ = _ := by rw [hbin]; ring

/-- The regularized principal continuation of DLMF 15.4.17 holds on the entire cut
plane, including all exceptional lower parameters through the reciprocal Gamma factor. -/
@[dlmf 15.4.E17]
theorem regularizedGaussHypergeometric_quadratic_binomial
    (a : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a (a + 1 / 2) (1 + 2 * a) z =
      (Gamma (1 + 2 * a))⁻¹ * ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (-2 * a) := by
  let L : ℂ → ℂ := regularizedGaussHypergeometric a (a + 1 / 2) (1 + 2 * a)
  let R : ℂ → ℂ := fun w => (Gamma (1 + 2 * a))⁻¹ *
    ((1 + (1 - w) ^ (1 / 2 : ℂ)) / 2) ^ (-2 * a)
  have hL : AnalyticOnNhd ℂ L cutPlane := analyticOnNhd_regularizedGaussHypergeometric _ _ _
  have hR : AnalyticOnNhd ℂ R cutPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_cutPlane
    intro w hw
    have hs := mem_cutPlane.mp hw
    have hp : DifferentiableAt ℂ (fun w : ℂ => (1 - w) ^ (1 / 2 : ℂ)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow
        (differentiableAt_const (1 / 2 : ℂ)) hs
    -- TauCeti fixes the principal-root branch throughout the full slit plane.
    have hroot : 0 < ((1 - w) ^ (1 / 2 : ℂ)).re := by
      simpa only [Complex.sqrt, one_div] using (Complex.sqrt_re_pos_iff (1 - w)).mpr hs
    have hB : (1 + (1 - w) ^ (1 / 2 : ℂ)) / 2 ∈ slitPlane := Or.inl (by
      rw [div_ofNat_re, add_re, one_re]
      linarith [hroot])
    exact (((((differentiableAt_const (1 : ℂ)).add hp).div_const 2).cpow
      (differentiableAt_const (-2 * a)) hB).const_mul _).differentiableWithinAt
  have heq : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
    exact regularizedGaussHypergeometric_quadratic_binomial_of_norm_lt_one a
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_cutPlane
    (mem_cutPlane_of_norm_lt_one (by simp)) heq hz

/-- The regularized principal continuation of DLMF 15.4.18 holds on the entire cut
plane, with no exclusion of lower-parameter poles. -/
@[dlmf 15.4.E18]
theorem regularizedGaussHypergeometric_quadratic_binomial_derivative
    (a : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a (a + 1 / 2) (2 * a) z =
      (Gamma (2 * a))⁻¹ * (1 - z) ^ (-(1 / 2) : ℂ) *
        ((1 + (1 - z) ^ (1 / 2 : ℂ)) / 2) ^ (1 - 2 * a) := by
  let L : ℂ → ℂ := regularizedGaussHypergeometric a (a + 1 / 2) (2 * a)
  let R : ℂ → ℂ := fun w => (Gamma (2 * a))⁻¹ * (1 - w) ^ (-(1 / 2) : ℂ) *
    ((1 + (1 - w) ^ (1 / 2 : ℂ)) / 2) ^ (1 - 2 * a)
  have hL : AnalyticOnNhd ℂ L cutPlane := analyticOnNhd_regularizedGaussHypergeometric _ _ _
  have hR : AnalyticOnNhd ℂ R cutPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_cutPlane
    intro w hw
    have hs := mem_cutPlane.mp hw
    have hp : DifferentiableAt ℂ (fun w : ℂ => (1 - w) ^ (1 / 2 : ℂ)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow
        (differentiableAt_const (1 / 2 : ℂ)) hs
    -- TauCeti fixes the principal-root branch throughout the full slit plane.
    have hroot : 0 < ((1 - w) ^ (1 / 2 : ℂ)).re := by
      simpa only [Complex.sqrt, one_div] using (Complex.sqrt_re_pos_iff (1 - w)).mpr hs
    have hB : (1 + (1 - w) ^ (1 / 2 : ℂ)) / 2 ∈ slitPlane := Or.inl (by
      rw [div_ofNat_re, add_re, one_re]
      linarith [hroot])
    have hm : DifferentiableAt ℂ (fun w : ℂ => (1 - w) ^ (-(1 / 2) : ℂ)) w :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow
        (differentiableAt_const (-(1 / 2) : ℂ)) hs
    exact ((hm.const_mul _).mul ((((differentiableAt_const (1 : ℂ)).add hp).div_const 2).cpow
      (differentiableAt_const (1 - 2 * a)) hB)).differentiableWithinAt
  have heq : L =ᶠ[𝓝 (0 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
    exact regularizedGaussHypergeometric_quadratic_binomial_derivative_of_norm_lt_one a
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_cutPlane
    (mem_cutPlane_of_norm_lt_one (by simp)) heq hz


end DLMF.Hypergeometric
