/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.EulerHalfLine
public import DLMF.Legendre.Basic.Associated
public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import Mathlib.Analysis.SpecialFunctions.Arcosh
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.GaussRepresentations
import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.ArgumentContinuation
import ComplexAnalysis.Pow
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
public import DLMF.Legendre.IntegralRepresentations.HalfAngle

/-!
# Exterior associated Legendre integral representations

This file proves the hyperbolic integral representations of the associated Legendre functions
outside the cut `(-∞, 1]`: DLMF 14.25.2 on `ℂ ∖ (-∞, 1]`, and the half-line integral behind
DLMF 14.12.4. The proofs use Euler's integral for `𝐅`, Pfaff's transformation and, for `𝑸^μ_ν`,
the inverse Joukowski map `ζ = z - √(z²-1)`. Helper names live in the namespace
`ExteriorIntegral`. The half-angle substitution, the inverse Joukowski map and DLMF 14.25.1
live in `DLMF.Legendre.IntegralRepresentations.HalfAngle`.

## Main definitions

* `ExteriorIntegral.zetaForm`: the `ζ`-form
  `√π (z²-1)^{μ/2} 2^μ ζ^{ν+μ+1} 𝐅(ν+μ+1, μ+1/2; ν+3/2; ζ²)`.

## Main results

* `ExteriorIntegral.olverQ_eq_zetaForm`: the `ζ`-form of `𝑸^μ_ν` on `ℂ ∖ (-∞, 1]`, from the
  quadratic transformation DLMF 15.8.15 on `(1, ∞)`.
* `olverQ_complex_integral`: DLMF 14.25.2.
* `associatedP_cosh_integral`: DLMF 14.12.4, by the substitution `v = e^{±t}/q`,
  Euler's half-line integral, Pfaff, the quadratic transformation 15.8.13 and DLMF 14.3.18.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Legendre

/-! ### DLMF 14.25.2 -/

/-- `z + √(z²-1) cosh t = ζ⁻¹ ((cosh t + 1)/2) (1 - ζ² s)`, split into principal powers. -/
theorem ExteriorIntegral.cpow_sqrtSqSubOne_cosh {z : ℂ} (hz : z-1 ∈ slitPlane) {t : ℝ}
    (ht : 0 < t) (p : ℂ) :
    (z + ExteriorIntegral.sqrtSqSubOne z * Real.cosh t) ^ p =
        ((ExteriorIntegral.invJoukowski z) ^ p)⁻¹ *
      (((Real.cosh t + 1)/2 : ℝ) : ℂ)^p *
          (1 - (ExteriorIntegral.invJoukowski z)^2 * (ExteriorIntegral.halfAngle t : ℂ))^p := by
  set ζ := ExteriorIntegral.invJoukowski z with hζ
  have hζ0 : ζ ≠ 0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hζs : ζ ∈ slitPlane := ExteriorIntegral.invJoukowski_mem_slitPlane hz
  have hζ1 : ‖ζ‖ < 1 := ExteriorIntegral.norm_invJoukowski_lt_one hz
  have hc1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
  have hs0 : 0 < ExteriorIntegral.halfAngle t := div_pos (by linarith) (by linarith)
  have hs1 : ExteriorIntegral.halfAngle t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr : (0:ℝ) < (Real.cosh t + 1)/2 := by linarith
  set B : ℂ := 1 - ζ^2 * (ExteriorIntegral.halfAngle t : ℂ) with hB
  have hBre : 0 < B.re := by
    have : ‖ζ^2 * (ExteriorIntegral.halfAngle t : ℂ)‖ < 1 := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      have : ‖ζ‖^2 < 1 := by nlinarith [norm_nonneg ζ]
      nlinarith
    have := re_le_norm (ζ^2 * (ExteriorIntegral.halfAngle t : ℂ))
    simp only [hB, sub_re, one_re]; linarith
  have hB0 : B ≠ 0 := fun h => by simp [h] at hBre
  have hroot : ExteriorIntegral.sqrtSqSubOne z = z - ζ := by
      simp [hζ, ExteriorIntegral.invJoukowski]
  have h2z := ExteriorIntegral.two_mul_eq hz
  rw [← hζ] at h2z
  have halg : z + ExteriorIntegral.sqrtSqSubOne z * Real.cosh t = (((Real.cosh t + 1)/2 : ℝ) : ℂ) *
      (ζ⁻¹ * B) := by
    have hcp : (Real.cosh t : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show Real.cosh t + 1 ≠ 0 by linarith)
    have hz' : z = (ζ + ζ⁻¹)/2 := by linear_combination h2z/2
    rw [hroot, hB, ExteriorIntegral.halfAngle, hz']
    simp only [ofReal_div, ofReal_sub, ofReal_add, ofReal_one, ofReal_ofNat]
    field_simp; ring
  have hW0 : ζ⁻¹ * B ≠ 0 := mul_ne_zero (inv_ne_zero hζ0) hB0
  rw [halg, ExteriorIntegral.cpow_mul_of_im (Or.inl hr) hW0 (Or.inl (by simp)) p]
  have hsplit : (ζ⁻¹ * B)^p = (ζ⁻¹)^p * B^p := by
    rcases lt_or_ge 0 ζ.re with h | h
    · refine Complex.mul_cpow_of_re_pos ?_ hBre p
      rw [inv_re]; exact div_pos h (normSq_pos.mpr hζ0)
    · have him : ζ.im ≠ 0 := by
        rcases mem_slitPlane_iff.mp hζs with h' | h'
        · linarith
        · exact h'
      have hBim : B.im = -(ExteriorIntegral.halfAngle t * (2 * ζ.re * ζ.im)) := by
        simp only [hB, sub_im, one_im, zero_sub, pow_two, mul_im, ofReal_re, ofReal_im]
        ring
      rcases lt_or_eq_of_le h with h' | h'
      · refine ExteriorIntegral.cpow_mul_of_im (Complex.inv_mem_slitPlane hζs) hB0 (Or.inr ?_) p
        rw [inv_im, hBim]
        have hn := normSq_pos.mpr hζ0
        have : -ζ.im / normSq ζ * -(ExteriorIntegral.halfAngle t * (2 * ζ.re * ζ.im)) =
            2 * ExteriorIntegral.halfAngle t * ζ.re * ζ.im^2 / normSq ζ := by ring
        rw [this]
        exact div_neg_of_neg_of_pos (by
          have : 0 < ζ.im^2 := by positivity
          have : 2 * ExteriorIntegral.halfAngle t * ζ.re < 0 := by nlinarith
          nlinarith) hn
      · rw [mul_comm, ExteriorIntegral.cpow_mul_of_im (Or.inl hBre) (inv_ne_zero hζ0)
          (Or.inl (by rw [hBim, h']; ring)) p, mul_comm]
  rw [hsplit, inv_cpow _ _ (slitPlane_arg_ne_pi hζs)]
  ring

/-- The integrand of DLMF 14.25.2 after the substitution `s = tanh²(t/2)`. -/
theorem ExteriorIntegral.associatedQ_kernel_eq {ν μ z : ℂ} (hz : z-1 ∈ slitPlane) {t : ℝ}
    (ht : 0 < t) :
    (Real.sinh t:ℂ)^(2*μ) / (z + ExteriorIntegral.sqrtSqSubOne z * Real.cosh t)^(ν+μ+1) =
      2^(2*μ) * (ExteriorIntegral.invJoukowski z)^(ν+μ+1) *
      (|ExteriorIntegral.halfAngleDeriv t| •
          eulerKernel (ν+μ+1) (μ+1/2) (ν+3/2) ((ExteriorIntegral.invJoukowski z)^2)
          (ExteriorIntegral.halfAngle t)) := by
  have hc1 : 1 < Real.cosh t := Real.one_lt_cosh.mpr (ne_of_gt ht)
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hs0 : 0 < ExteriorIntegral.halfAngle t := div_pos (by linarith) (by linarith)
  have hs1 : 0 < 1 - ExteriorIntegral.halfAngle t := by
    rw [show 1 - ExteriorIntegral.halfAngle t = 2 / (Real.cosh t + 1) by
        rw [ExteriorIntegral.halfAngle]; field_simp; ring]
    exact div_pos two_pos (by linarith)
  have hr : 0 < (Real.cosh t + 1)/2 := by linarith
  have hd : 0 < |ExteriorIntegral.halfAngleDeriv t| :=
      abs_pos.mpr (by rw [ExteriorIntegral.halfAngleDeriv]; positivity)
  obtain ⟨l1, l2, l3, l4, l5⟩ := ExteriorIntegral.halfAngle_logs ht
  have hζ0 := ExteriorIntegral.invJoukowski_ne_zero hz
  have hX0 : 1 - (ExteriorIntegral.invJoukowski z)^2 * (ExteriorIntegral.halfAngle t : ℂ) ≠ 0 := by
    have hc : (ExteriorIntegral.invJoukowski z)^2 ∈ cutPlane := by
      refine mem_cutPlane_of_norm_lt_one ?_
      rw [norm_pow]; have := ExteriorIntegral.norm_invJoukowski_lt_one hz;
          nlinarith [norm_nonneg (ExteriorIntegral.invJoukowski z)]
    exact slitPlane_ne_zero (one_sub_mul_mem_slitPlane hc ⟨hs0.le, by linarith⟩)
  rw [ExteriorIntegral.cpow_sqrtSqSubOne_cosh hz ht, eulerKernel, real_smul,
    show (1:ℂ) - (ExteriorIntegral.halfAngle t : ℂ) =
        ((1 - ExteriorIntegral.halfAngle t : ℝ) : ℂ) by push_cast; ring,
    cpow_neg, show (2:ℂ)^(2*μ) = ((2:ℝ):ℂ)^(2*μ) by norm_num,
    Complex.ofReal_cpow_eq_exp hs, Complex.ofReal_cpow_eq_exp two_pos,
        Complex.ofReal_cpow_eq_exp hr,
    Complex.ofReal_cpow_eq_exp hs0, Complex.ofReal_cpow_eq_exp hs1,
    show ((|ExteriorIntegral.halfAngleDeriv t| : ℝ) : ℂ) =
        exp (Real.log |ExteriorIntegral.halfAngleDeriv t| : ℂ) by
      rw [← ofReal_exp, Real.exp_log hd]]
  have hA : (ExteriorIntegral.invJoukowski z)^(ν+μ+1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hζ0)
  have hX : (1 - (ExteriorIntegral.invJoukowski z)^2 *
      (ExteriorIntegral.halfAngle t : ℂ))^(ν+μ+1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hX0)
  have key : exp (Real.log (Real.sinh t) * (2*μ)) = exp (Real.log 2 * (2*μ)) *
      exp (Real.log |ExteriorIntegral.halfAngleDeriv t| : ℂ) *
          exp (Real.log (ExteriorIntegral.halfAngle t) * (μ+1/2-1)) *
      exp (Real.log (1 - ExteriorIntegral.halfAngle t) * (ν+3/2-(μ+1/2)-1)) *
      exp (Real.log ((Real.cosh t + 1)/2) * (ν+μ+1)) := by
    simp only [← exp_add]
    congr 1
    rw [l2, l3, l4, l5]
    have l1' : (2:ℂ) * Real.log (Real.sinh t) = Real.log (Real.cosh t - 1) +
        Real.log (Real.cosh t + 1) := by
      exact_mod_cast l1
    push_cast
    linear_combination (μ - 1/2) * l1'
  rw [key]
  field_simp

/-- The closed form produced by the integral in DLMF 14.25.2:
`√π (z²-1)^{μ/2} 2^μ ζ^{ν+μ+1} 𝐅(ν+μ+1, μ+1/2; ν+3/2; ζ²)`. -/
@[expose]
noncomputable def ExteriorIntegral.zetaForm (ν μ z : ℂ) : ℂ :=
  Real.sqrt π * legendreBranchPower μ z * 2^μ * (ExteriorIntegral.invJoukowski z)^(ν+μ+1) *
    regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2) ((ExteriorIntegral.invJoukowski z)^2)

/-- The defining equation of `zetaForm`. -/
theorem ExteriorIntegral.zetaForm_def (ν μ z : ℂ) :
    zetaForm ν μ z =
      Real.sqrt π * legendreBranchPower μ z * 2^μ * (ExteriorIntegral.invJoukowski z)^(ν+μ+1) *
        regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2)
          ((ExteriorIntegral.invJoukowski z)^2) :=
  rfl

/-- `ExteriorIntegral.zetaForm ν μ` is analytic on `ℂ ∖ (-∞, 1]`. -/
theorem ExteriorIntegral.zetaForm_analyticAt (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    AnalyticAt ℂ (ExteriorIntegral.zetaForm ν μ) z := by
  have hp : z+1 ∈ slitPlane := ExteriorIntegral.add_one hz
  have hζ := ExteriorIntegral.invJoukowski_analyticAt hz
  have hB : AnalyticAt ℂ (legendreBranchPower μ) z := by
    unfold legendreBranchPower
    fun_prop (disch := assumption)
  have hc : (ExteriorIntegral.invJoukowski z)^2 ∈ cutPlane := by
    refine mem_cutPlane_of_norm_lt_one ?_
    rw [norm_pow]; have := ExteriorIntegral.norm_invJoukowski_lt_one hz;
        nlinarith [norm_nonneg (ExteriorIntegral.invJoukowski z)]
  have hF : AnalyticAt ℂ
      (fun w => regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2)
          ((ExteriorIntegral.invJoukowski w)^2)) z :=
    (analyticAt_regularizedGaussHypergeometric _ _ _ hc).comp_of_eq (hζ.pow 2) rfl
  have hP : AnalyticAt ℂ (fun w => (ExteriorIntegral.invJoukowski w)^(ν+μ+1)) z :=
    hζ.cpow analyticAt_const (ExteriorIntegral.invJoukowski_mem_slitPlane hz)
  unfold ExteriorIntegral.zetaForm
  exact (((analyticAt_const.mul hB).mul analyticAt_const).mul hP).mul hF

/-- The `ζ`-form of `𝑸^μ_ν` on `(1, ∞)`, by the quadratic transformation DLMF 15.8.15. -/
theorem ExteriorIntegral.olverQ_eq_zetaForm_real (ν μ : ℂ) (hc : ∀ k : ℕ, ν + 3/2 ≠ -(k:ℂ))
    {x : ℝ} (hx : 1 < x) :
    olverQ ν μ x = ExteriorIntegral.zetaForm ν μ x := by
  have hz : (x:ℂ) - 1 ∈ slitPlane := LaplaceIntegrals.one_lt_mem hx
  obtain ⟨hq0, hq1⟩ := ExteriorIntegral.real_bounds hx
  set q := x - Real.sqrt (x^2-1) with hqdef
  have hζ : ExteriorIntegral.invJoukowski x = (q:ℂ) := ExteriorIntegral.invJoukowski_real hx
  have h2x : 2 * (x:ℂ) = q + (q:ℂ)⁻¹ := by rw [← hζ]; exact ExteriorIntegral.two_mul_eq hz
  have hq0' : (q:ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hxr : x = (1+q^2)/(2*q) := by
    have : (2*x:ℝ) = q + q⁻¹ := by exact_mod_cast h2x
    field_simp; linarith
        [this, show q * q⁻¹ = 1 from mul_inv_cancel₀ hq0.ne', show (2*x)*q = q*q +
        q⁻¹*q by rw [this]; ring,
      show q⁻¹ * q = 1 from inv_mul_cancel₀ hq0.ne']
  have hx0 : 0 < x := by linarith
  have hn1 : ‖((q^2:ℝ):ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith
  have harg : 1/(x:ℂ)^2 = 4*((q^2:ℝ):ℂ)/(1+((q^2:ℝ):ℂ))^2 := by
    rw [hxr]; push_cast; field_simp; norm_num
  have hn2 : ‖4*((q^2:ℝ):ℂ)/(1+((q^2:ℝ):ℂ))^2‖ < 1 := by
    rw [← harg, norm_div, norm_one, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    rw [div_lt_one (by positivity)]; nlinarith
  have hc' : ∀ k : ℕ, ν + μ + 1 - (μ + 1/2) + 1 ≠ -(k:ℂ) := by
    intro k; rw [show ν + μ + 1 - (μ + 1/2) + 1 = ν + 3/2 by ring]; exact hc k
  have hqt := quadratic_well_poised_plus (a := ν+μ+1) (b := μ+1/2) hc' hn1 hn2
  rw [show ν + μ + 1 - (μ + 1/2) + 1 = ν + 3/2 by ring] at hqt
  unfold olverQ ExteriorIntegral.zetaForm
  rw [hζ, harg, show ((q:ℂ))^2 = ((q^2:ℝ):ℂ) by push_cast; ring,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hn1,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hn2,
    regularizedGaussHypergeometricFun_eq_div_Gamma hc,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc, hqt,
    ordinaryHypergeometric_symm, show (ν+μ+2)/2 = (ν+μ+1+1)/2 by ring]
  -- powers of positive reals
  have h1q : (1:ℂ) + ((q^2:ℝ):ℂ) = ((1+q^2:ℝ):ℂ) := by push_cast; ring
  have hpos : 0 < 1 + q^2 := by positivity
  rw [h1q, cpow_neg, Complex.ofReal_cpow_eq_exp hpos, Complex.ofReal_cpow_eq_exp hq0,
      Complex.ofReal_cpow_eq_exp hx0,
    show (2:ℂ)^μ = ((2:ℝ):ℂ)^μ by norm_num, show (2:ℂ)^(ν+1) = ((2:ℝ):ℂ)^(ν+1) by norm_num,
    Complex.ofReal_cpow_eq_exp two_pos, Complex.ofReal_cpow_eq_exp two_pos]
  have hl : Real.log (1+q^2) = Real.log 2 + Real.log q + Real.log x := by
    rw [← Real.log_mul two_ne_zero hq0.ne', ← Real.log_mul (by positivity) hx0.ne', hxr]
    congr 1; field_simp
  have e : exp (Real.log 2 * μ) * exp (Real.log q * (ν+μ+1)) * exp (Real.log 2 * (ν+1)) *
      exp (Real.log x * (ν+μ+1)) = exp (Real.log (1+q^2) * (ν+μ+1)) := by
    simp only [← exp_add]; congr 1; rw [hl]; push_cast; ring
  have : exp (Real.log (1+q^2) * (ν+μ+1)) ≠ 0 := exp_ne_zero _
  have : exp (Real.log 2 * (ν+1)) ≠ 0 := exp_ne_zero _
  have : exp (Real.log x * (ν+μ+1)) ≠ 0 := exp_ne_zero _
  rw [← e]
  field_simp

/-- The `ζ`-form of `𝑸^μ_ν` on `ℂ ∖ (-∞, 1]` (identity theorem from `(1, ∞)`). -/
theorem ExteriorIntegral.olverQ_eq_zetaForm (ν μ : ℂ) (hc : ∀ k : ℕ, ν + 3/2 ≠ -(k:ℂ)) {z : ℂ}
    (hz : z-1 ∈ slitPlane) :
    olverQ ν μ z = ExteriorIntegral.zetaForm ν μ z := by
  set D : Set ℂ := {w : ℂ | w-1 ∈ slitPlane}
  have h2 : ((2 : ℝ) : ℂ) ∈ D := by show ((2 : ℝ) : ℂ) - 1 ∈ slitPlane; norm_num
  refine (olverQ_analytic ν μ).eqOn_of_preconnected_of_frequently_eq
    (fun w hw => ExteriorIntegral.zetaForm_analyticAt ν μ hw)
        Complex.isPreconnected_setOf_sub_one_mem_slitPlane h2 ?_ hz
  have ht := Complex.tendsto_ofReal_nhdsNE 2
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with t ht
  exact ExteriorIntegral.olverQ_eq_zetaForm_real ν μ hc ht

/-- DLMF 14.25.2, proved by the substitution `s = tanh²(t/2)`, Euler's integral and the `ζ`-form. -/
@[dlmf 14.25.E2]
theorem olverQ_complex_integral {ν μ : ℂ} (h0 : -1/2 < μ.re) (h1 : μ.re < (ν+1).re) {z : ℂ} (hz :
    z-1 ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ =>
        Real.sqrt π*legendreBranchPower μ
        z/(2^μ*Gamma (μ+1/2)*Gamma
        (ν-μ+1))*((Real.sinh t:ℂ)^(2*μ)/(z+exp ((log (z-1)+log (z+1))/2)*Real.cosh t)^(ν+μ+1))) 0
        (olverQ ν μ z) := by
  have hx : (ExteriorIntegral.invJoukowski z)^2 ∈ cutPlane := by
    refine mem_cutPlane_of_norm_lt_one ?_
    rw [norm_pow]; have := ExteriorIntegral.norm_invJoukowski_lt_one hz;
        nlinarith [norm_nonneg (ExteriorIntegral.invJoukowski z)]
  have hb : 0 < (μ+1/2).re := by simp; linarith
  have hcb : 0 < (ν+3/2-(μ+1/2)).re := by simp at h1 ⊢; linarith
  have hg := intervalIntegrable_eulerKernel (a := ν+μ+1) hb hcb hx
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hg
  obtain ⟨hI, hE⟩ := ExteriorIntegral.halfAngle_changeOfVariables hg
  set K : ℂ := Real.sqrt π*legendreBranchPower μ z/(2^μ*Gamma (μ+1/2)*Gamma (ν-μ+1)) *
    (2^(2*μ) * (ExteriorIntegral.invJoukowski z)^(ν+μ+1))
  have hf : ∀ t ∈ Ioi (0:ℝ), K *
      (|ExteriorIntegral.halfAngleDeriv t| • eulerKernel (ν+μ+1) (μ+1/2) (ν+3/2)
      ((ExteriorIntegral.invJoukowski z)^2) (ExteriorIntegral.halfAngle t)) =
          Real.sqrt π*legendreBranchPower μ z/(2^μ*Gamma (μ+1/2)*
        Gamma (ν-μ+1))*((Real.sinh t:ℂ)^(2*μ)/(z+exp ((log (z-1)+log (z+1))/2)*Real.cosh
            t)^(ν+μ+1)) := by
    intro t ht
    have := ExteriorIntegral.associatedQ_kernel_eq (ν := ν) (μ := μ) hz ht
    rw [ExteriorIntegral.sqrtSqSubOne] at this
    rw [this]; simp only [K]; ring
  have hint := IntegrableOn.congr_fun (hI.const_mul K) hf measurableSet_Ioi
  have hval := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hf
  rw [integral_const_mul, hE] at hval
  have hG := regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricIntegral
      (a := ν+μ+1) hb hcb hx
  rw [regularizedGaussHypergeometricIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hG
  have hG1 : Gamma (μ+1/2) ≠ 0 := Gamma_ne_zero_of_re_pos hb
  have hG2 : Gamma (ν-μ+1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [show ν-μ+1 = ν+3/2-(μ+1/2) by ring]; exact hcb)
  have hint' : ∫ s in Ioo (0:ℝ) 1,
      eulerKernel (ν+μ+1) (μ+1/2) (ν+3/2) ((ExteriorIntegral.invJoukowski z)^2) s =
      Gamma (μ+1/2) * Gamma (ν-μ+1) *
          regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2)
              ((ExteriorIntegral.invJoukowski z)^2) := by
    rw [hG, show ν+3/2-(μ+1/2) = ν-μ+1 by ring, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hG1 hG2),
      one_mul]
  rw [hint'] at hval
  have hlim := hasIntegralAtTop_of_integrableOn hint
  rw [← hval] at hlim
  have hc : ∀ k : ℕ, ν + 3/2 ≠ -(k:ℂ) := by
    intro k hk
    have := congrArg re hk; simp at this h1
    linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  suffices hv : K * (Gamma (μ+1/2) * Gamma (ν-μ+1) *
      regularizedGaussHypergeometric (ν+μ+1) (μ+1/2) (ν+3/2)
          ((ExteriorIntegral.invJoukowski z)^2)) =
          olverQ ν μ z by
    rw [hv] at hlim; exact hlim
  rw [ExteriorIntegral.olverQ_eq_zetaForm ν μ hc hz, ExteriorIntegral.zetaForm]
  simp only [K]
  have h22 : (2:ℂ)^(2*μ) = 2^μ * 2^μ := by
    rw [two_mul, cpow_add _ _ two_ne_zero]
  have : (2:ℂ)^μ ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  rw [h22]
  have hG1' : Gamma ((μ*2+1)/2) ≠ 0 := by rwa [show (μ*2+1)/2 = μ+1/2 by ring]
  field_simp

/-! ### Helpers for DLMF 14.12.4 (namespace `ExteriorIntegral`) -/

/-- The half-line Euler kernel of DLMF 14.12.4 at `v = E/q`, with `2qx = 1 + q²`. -/
theorem ExteriorIntegral.halfLine_point (ν μ : ℂ) {x q E : ℝ} (hq : 0 < q)
    (hqx : 1 + q^2 = 2*q*x) (hE : 0 < E) :
    ((E/q : ℝ):ℂ) * eulerHalfLineKernel (μ+1/2) (ν+μ+1) (μ-ν) (((q^2)⁻¹ : ℝ) : ℂ) (E/q) =
      (q:ℂ)^(μ-ν) * (2:ℂ)^(-(μ+1/2)) * (E:ℂ)^(ν+1/2) * ((x + (E + E⁻¹)/2 : ℝ):ℂ)^(-(μ+1/2)) := by
  have hv : 0 < E/q := div_pos hE hq
  have hX : 0 < x + (E + E⁻¹)/2 := by
    have : 0 < x := by nlinarith
    positivity
  have hsum : Real.log (q+E) + Real.log (1+q*E) =
      Real.log E + Real.log 2 + Real.log q + Real.log (x + (E + E⁻¹)/2) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul hE.ne' two_ne_zero,
      ← Real.log_mul (by positivity) hq.ne', ← Real.log_mul (by positivity) hX.ne']
    congr 1
    field_simp
    nlinarith [hqx]
  have l1 : Real.log (E/q) = Real.log E - Real.log q := Real.log_div hE.ne' hq.ne'
  have l2 : Real.log (1 + E/q) = Real.log (q+E) - Real.log q := by
    rw [← Real.log_div (by positivity) hq.ne']; congr 1; field_simp
  have l3 : Real.log ((q^2)⁻¹ + E/q) = Real.log (1+q*E) - 2*Real.log q := by
    rw [show 2*Real.log q = Real.log (q^2) by rw [Real.log_pow]; push_cast; ring,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  unfold eulerHalfLineKernel
  rw [show (1:ℂ) + ((E/q:ℝ):ℂ) = ((1 + E/q : ℝ):ℂ) by push_cast; ring,
    show (((q^2)⁻¹:ℝ):ℂ) + ((E/q:ℝ):ℂ) = (((q^2)⁻¹ + E/q : ℝ):ℂ) by push_cast; ring,
    show (2:ℂ)^(-(μ+1/2)) = ((2:ℝ):ℂ)^(-(μ+1/2)) by norm_num,
    Complex.ofReal_cpow_eq_exp hv, Complex.ofReal_cpow_eq_exp (by positivity : (0:ℝ) < 1 + E/q),
    Complex.ofReal_cpow_eq_exp (by positivity : (0:ℝ) < (q^2)⁻¹ + E/q),
        Complex.ofReal_cpow_eq_exp hq,
    Complex.ofReal_cpow_eq_exp two_pos, Complex.ofReal_cpow_eq_exp hE,
        Complex.ofReal_cpow_eq_exp hX,
    show ((E/q:ℝ):ℂ) = exp (Real.log (E/q) : ℂ) by rw [← ofReal_exp, Real.exp_log hv]]
  simp only [← exp_add]
  congr 1
  rw [l1, l2, l3]
  have hsum' : ((Real.log (q+E) : ℝ):ℂ) + Real.log (1+q*E) =
      Real.log E + Real.log 2 + Real.log q + Real.log (x + (E + E⁻¹)/2) := by exact_mod_cast hsum
  push_cast
  linear_combination (-(μ+1/2)) * hsum'

/-- The substitutions `v = e^{±t}/q` split a half-line integral at `1/q`. -/
theorem ExteriorIntegral.exp_split {q : ℝ} (hq : 0 < q) {K : ℝ → ℂ} (hK : IntegrableOn K (Ioi 0)) :
    IntegrableOn (fun t => (Real.exp t / q) • K (Real.exp t / q)) (Ioi 0) ∧
    IntegrableOn (fun t => (Real.exp (-t) / q) • K (Real.exp (-t) / q)) (Ioi 0) ∧
    ∫ t in Ioi 0, ((Real.exp t / q) • K (Real.exp t / q) + (Real.exp (-t) / q) •
        K (Real.exp (-t) / q)) =
      ∫ v in Ioi 0, K v := by
  -- the increasing branch on `[0, ∞)`
  have hd1 : ∀ t ∈ Ici (0:ℝ),
      HasDerivWithinAt (fun t => Real.exp t / q) (Real.exp t / q) (Ici 0) t :=
    fun t _ => ((Real.hasDerivAt_exp t).div_const q).hasDerivWithinAt
  have hi1 : InjOn (fun t => Real.exp t / q) (Ici 0) := fun a _ b _ h => by
    have : Real.exp a = Real.exp b := by
      have := congrArg (· * q) h; simpa [div_mul_cancel₀ _ hq.ne'] using this
    exact Real.exp_injective this
  have him1 : (fun t => Real.exp t / q) '' Ici 0 = Ici (1/q) := by
    ext v; constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_le_div_of_nonneg_right
          (by simpa using Real.one_le_exp (show (0:ℝ) ≤ t from ht)) hq.le
    · intro hv
      have hv' : 1 ≤ q * v := by
        have := mul_le_mul_of_nonneg_left (show 1/q ≤ v from hv) hq.le
        rwa [mul_one_div_cancel hq.ne'] at this
      refine ⟨Real.log (q*v), Real.log_nonneg hv', ?_⟩
      simp only
      rw [Real.exp_log (by linarith)]; field_simp
  -- the decreasing branch on `(0, ∞)`
  have hd2 : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t => Real.exp (-t) / q) (-(Real.exp (-t) / q))
      (Ioi 0) t := fun t _ => by
    have h : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact ((h.div_const q).congr_deriv (by ring)).hasDerivWithinAt
  have hi2 : InjOn (fun t => Real.exp (-t) / q) (Ioi 0) := fun a _ b _ h => by
    have : Real.exp (-a) = Real.exp (-b) := by
      have := congrArg (· * q) h; simpa [div_mul_cancel₀ _ hq.ne'] using this
    linarith [Real.exp_injective this]
  have him2 : (fun t => Real.exp (-t) / q) '' Ioi 0 = Ioo 0 (1/q) := by
    ext v; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by positivity, div_lt_div_of_pos_right ?_ hq⟩
      exact Real.exp_lt_one_iff.mpr (by simp at ht ⊢; linarith [show (0:ℝ) < t from ht])
    · rintro ⟨hv0, hv⟩
      have hv' : q * v < 1 := by
        have := mul_lt_mul_of_pos_left hv hq
        rwa [mul_one_div_cancel hq.ne'] at this
      refine ⟨-Real.log (q*v), ?_, ?_⟩
      · simp only [mem_Ioi, Left.neg_pos_iff]; exact Real.log_neg (by positivity) hv'
      · simp only [neg_neg]; rw [Real.exp_log (by positivity)]; field_simp
  have hK1 : IntegrableOn K (Ici (1/q)) := hK.mono_set (fun v (hv : 1/q ≤ v) =>
    show (0:ℝ) < v from lt_of_lt_of_le (by positivity : (0:ℝ) < 1/q) hv)
  have hK2 : IntegrableOn K (Ioo 0 (1/q)) := hK.mono_set Ioo_subset_Ioi_self
  have c1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd1 hi1 K
  have c1I := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hd1 hi1 K
  have c2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd2 hi2 K
  have c2I := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd2 hi2 K
  rw [him1] at c1 c1I; rw [him2] at c2 c2I
  have a1 : ∀ t : ℝ, |Real.exp t / q| = Real.exp t / q := fun t => abs_of_pos (by positivity)
  have a2 : ∀ t : ℝ, |-(Real.exp (-t) / q)| = Real.exp (-t) / q := fun t => by
    rw [abs_neg]; exact abs_of_pos (by positivity)
  simp only [a1] at c1 c1I; simp only [a2] at c2 c2I
  have I1 : IntegrableOn (fun t => (Real.exp t / q) • K (Real.exp t / q)) (Ioi 0) :=
    (c1I.mp hK1).mono_set Ioi_subset_Ici_self
  have I2 := c2I.mp hK2
  refine ⟨I1, I2, ?_⟩
  rw [integral_add I1 I2, ← integral_Ici_eq_integral_Ioi, ← c1, ← c2, add_comm,
    ← setIntegral_union (Set.disjoint_left.mpr fun v (hv : v ∈ Ioo 0 (1/q)) (hv' : v ∈ Ici (1/q)) =>
      absurd (show 1/q ≤ v from hv') (not_le.mpr hv.2)) measurableSet_Ici hK2 hK1,
    Ioo_union_Ici_eq_Ioi (by positivity)]

/-- The hypergeometric value behind DLMF 14.12.4:
`𝐅(μ+1/2, μ-ν; 2μ+1; 1-q⁻²) = q^{2(μ-ν)} (qx)^{ν-μ} Γ(μ+1)/Γ(2μ+1) 𝐅((μ-ν)/2, (μ-ν+1)/2; μ+1;
1-1/x²)`. -/
theorem ExteriorIntegral.cosh_hypergeometric (ν μ : ℂ) (hμ : -1/2 < μ.re) {x q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hqx : 1 + q^2 = 2*q*x) :
    regularizedGaussHypergeometric (μ+1/2) (μ-ν) (2*μ+1) (1 - (((q^2)⁻¹:ℝ):ℂ)) =
      exp (Real.log q * (2*(μ-ν))) * exp ((Real.log q + Real.log x) * (ν-μ)) *
        (Gamma (μ+1) / Gamma (2*μ+1)) *
        regularizedGaussHypergeometric ((μ-ν)/2) ((μ-ν+1)/2) (μ+1) (1 - 1/(x:ℂ)^2) := by
  have hx0 : 0 < x := by nlinarith
  have hx1 : 1 < x := by
    by_contra h; push Not at h
    nlinarith [mul_pos hq0 (sub_pos.mpr hq1),
        mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ 2*q)]
  have hq2 : 0 < (q^2)⁻¹ := by positivity
  have hw : 1 - (((q^2)⁻¹:ℝ):ℂ) ∈ cutPlane := by
    rw [mem_cutPlane, sub_sub_cancel]; exact Or.inl (by simp only [ofReal_re]; exact hq2)
  have hc : ∀ k : ℕ, 2*μ+1 ≠ -(k:ℂ) := fun k hk => by
    have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hc2 : ∀ k : ℕ, 2*(μ+1/2) ≠ -(k:ℂ) := fun k => by
                                                       rw [show 2*(μ+1/2) =
                                                         2*μ+1 by ring]; exact hc k
  have hc3 : ∀ k : ℕ, μ+1/2+1/2 ≠ -(k:ℂ) := fun k hk => by
    have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hc4 : ∀ k : ℕ, μ+1 ≠ -(k:ℂ) := fun k => by rw [show μ+1 = μ+1/2+1/2 by ring]; exact hc3 k
  have hz1 : ‖((1-q^2:ℝ):ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> nlinarith
  have hratio : (((1-q^2:ℝ):ℂ)/(2-((1-q^2:ℝ):ℂ)))^2 = 1 - 1/(x:ℂ)^2 := by
    have hR : ((1-q^2)/(2-(1-q^2)))^2 = 1 - 1/x^2 := by
      have : x = (1+q^2)/(2*q) := by field_simp; linarith
      rw [show (2:ℝ) - (1-q^2) = 1+q^2 by ring, this]; field_simp; ring
    have := congrArg (fun r : ℝ => (r:ℂ)) hR
    push_cast at this ⊢; exact this
  have hz2 : ‖(1:ℂ) - 1/(x:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ) - 1/(x:ℂ)^2 = ((1 - 1/x^2 : ℝ):ℂ) by push_cast; ring, norm_real,
                                                          Real.norm_eq_abs,
      abs_lt]
    have : 0 < 1/x^2 := by positivity
    have : 1/x^2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    constructor <;> linarith
  have hquad := quadratic_double_denominator (a := μ-ν) (b := μ+1/2)
      (z := ((1-q^2:ℝ):ℂ)) hc2 hc3 hz1
  rw [hratio, show μ+1/2+1/2 = μ+1 by ring, show 2*(μ+1/2) = 2*μ+1 by ring] at hquad
  rw [regularizedGaussHypergeometric_symm _ _ _ hw, regularizedGaussHypergeometric_pfaff _ _ _ hw,
    show 2*μ+1-(μ+1/2) = μ+1/2 by ring, sub_sub_cancel,
    show (1 - (((q^2)⁻¹:ℝ):ℂ))/((1 - (((q^2)⁻¹:ℝ):ℂ)) - 1) = ((1-q^2:ℝ):ℂ) by
      push_cast
      have : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      field_simp; ring,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz1,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc,
    hquad, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz2,
        regularizedGaussHypergeometricFun_eq_div_Gamma hc4,
    Complex.ofReal_cpow_eq_exp hq2,
    show (1:ℂ) - ((1-q^2:ℝ):ℂ)/2 = ((q*x:ℝ):ℂ) by
      rw [← show 1 - (1-q^2)/2 = q*x by linarith]; push_cast; ring,
    Complex.ofReal_cpow_eq_exp (by positivity : (0:ℝ) < q*x), Real.log_inv, Real.log_pow,
    Real.log_mul hq0.ne' hx0.ne']
  have hG1 : Gamma (2*μ+1) ≠ 0 := Gamma_ne_zero hc
  have hG2 : Gamma (μ+1) ≠ 0 := Gamma_ne_zero hc4
  field_simp
  push_cast
  ring_nf

/-- The constant in DLMF 14.12.4, by the duplication formula. -/
theorem ExteriorIntegral.cosh_value (ν μ F P : ℂ) {x q : ℝ} (hq0 : 0 < q) (hx0 : 0 < x)
    (ha : 0 < (ν+μ+1).re) (h : 0 < (μ-ν).re) (hμ : -1/2 < μ.re) :
    Real.sqrt 2*Gamma (μ+1/2)*P/(Real.sqrt π*Gamma (ν+μ+1)*Gamma (μ-ν)) /
      (2 * ((q:ℂ)^(μ-ν) * (2:ℂ)^(-(μ+1/2)))) * (Gamma (ν + μ + 1) * Gamma (μ - ν) *
      (cexp (↑(Real.log q) * (2 * (μ - ν))) * cexp ((↑(Real.log q) + ↑(Real.log x)) * (ν - μ)) *
          (Gamma (μ + 1) / Gamma (2 * μ + 1)) * F)) =
      2^(-μ) * (x:ℂ)^(ν-μ) * P * F := by
  have hdup := Complex.Gamma_mul_Gamma_add_half (μ+1/2)
  rw [show μ+1/2+1/2 = μ+1 by ring, show 2*(μ+1/2) = 2*μ+1 by ring] at hdup
  have hc : ∀ k : ℕ, 2*μ+1 ≠ -(k:ℂ) := fun k hk => by
    have := congrArg re hk; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hGa : Gamma (μ+1/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGs : Gamma (ν+μ+1) ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hGd : Gamma (μ-ν) ≠ 0 := Gamma_ne_zero_of_re_pos h
  have hG2 : Gamma (2*μ+1) ≠ 0 := Gamma_ne_zero hc
  have hpi : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Gamma (μ+1) / Gamma (2*μ+1) = 2^(1-(2*μ+1)) * Real.sqrt π / Gamma (μ+1/2) := by
    rw [eq_div_iff hGa, div_mul_eq_mul_div, div_eq_iff hG2, mul_comm (Gamma (μ+1)), hdup]; ring
  rw [hG1]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) = exp (Real.log 2 * (1/2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, ofReal_exp]; push_cast; ring_nf
  have h2 : ∀ w : ℂ, (2:ℂ)^w = exp (Real.log 2 * w) := fun w => by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.ofReal_cpow_eq_exp two_pos]
  rw [hs2, h2, h2, h2, Complex.ofReal_cpow_eq_exp hq0, Complex.ofReal_cpow_eq_exp hx0]
  have e : exp (Real.log 2 * (1/2)) * exp (Real.log 2 * (1 - (2*μ+1))) *
      exp (↑(Real.log q) * (2 * (μ - ν))) * exp ((↑(Real.log q) + ↑(Real.log x)) * (ν - μ)) =
      exp (Real.log 2 : ℂ) * (exp (Real.log q * (μ-ν)) * exp (Real.log 2 * (-(μ+1/2)))) *
        (exp (Real.log 2 * (-μ)) * exp (Real.log x * (ν-μ))) := by
    simp only [← exp_add]; congr 1; ring
  have h2e : exp (Real.log 2 : ℂ) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
  rw [h2e] at e
  have hne : exp (Real.log q * (μ-ν)) * exp (Real.log 2 * (-(μ+1/2))) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  calc _ = (exp (Real.log 2 * (1/2)) * exp (Real.log 2 * (1 - (2*μ+1))) *
      exp (↑(Real.log q) * (2 * (μ - ν))) * exp ((↑(Real.log q) + ↑(Real.log x)) * (ν - μ))) /
      (2 * (exp (Real.log q * (μ-ν)) * exp (Real.log 2 * (-(μ+1/2))))) * (P * F) *
      ((Gamma (μ+1/2) * (Gamma (μ+1/2))⁻¹) * ((Real.sqrt π:ℂ) * (Real.sqrt π:ℂ)⁻¹) *
      (Gamma (ν+μ+1) * (Gamma (ν+μ+1))⁻¹) * (Gamma (μ-ν) * (Gamma (μ-ν))⁻¹)) := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ hGa, mul_inv_cancel₀ hpi, mul_inv_cancel₀ hGs, mul_inv_cancel₀ hGd, e,
        mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hne)]
      ring

/-- associatedP cosh integral. The hypothesis `hν` is implied by `hconv` and is not used. -/
@[dlmf 14.12.E4]
theorem associatedP_cosh_integral {ν μ : ℂ} (h : 0 < (μ-ν).re) (hconv : -1 < (μ+ν).re)
    {x : ℝ} (hx : 1 < x) :
    HasIntegralAtTop (fun t : ℝ =>
        Real.sqrt 2*Gamma (μ+1/2)*(x^2-1:ℂ)^(μ/2)/(Real.sqrt π*Gamma (ν+μ+1)*Gamma (μ-ν))*cosh
        ((ν+1/2)*t)/(x+Real.cosh t:ℂ)^(μ+1/2)) 0 (associatedP ν (-μ) x) := by
  set r := Real.sqrt (x^2-1) with hr
  have hr2 : r^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set q := x - r with hqdef
  have hqx : 1 + q^2 = 2*q*x := by rw [hqdef]; nlinarith [hr2]
  have hq0 : 0 < q := by
    have : r < x := by nlinarith
    linarith
  have hq1 : q < 1 := by
    have : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    nlinarith
  have hμ : -1/2 < μ.re := by simp at h hconv; linarith
  have ha : 0 < (ν+μ+1).re := by simp at hconv ⊢; linarith
  have hz : 0 < ((((q^2)⁻¹:ℝ)):ℂ).re := by simp only [ofReal_re]; positivity
  obtain ⟨hKI, hKv⟩ := eulerHalfLine_integrable_integral (p := μ+1/2) ha h hz
  rw [show ν+μ+1+(μ-ν) = 2*μ+1 by ring,
                                    ExteriorIntegral.cosh_hypergeometric ν μ hμ hq0 hq1 hqx] at hKv
  obtain ⟨I1, I2, hsum⟩ := ExteriorIntegral.exp_split hq0 hKI
  set C : ℂ := (q:ℂ)^(μ-ν) * (2:ℂ)^(-(μ+1/2))
  have hp : ∀ t : ℝ, (Real.exp t / q) • eulerHalfLineKernel (μ+1/2) (ν+μ+1) (μ-ν) (((q^2)⁻¹:ℝ):ℂ)
      (Real.exp t / q) + (Real.exp (-t) / q) • eulerHalfLineKernel (μ+1/2) (ν+μ+1) (μ-ν)
      (((q^2)⁻¹:ℝ):ℂ) (Real.exp (-t) / q) =
      2*C * (cosh ((ν+1/2)*t)/(x+Real.cosh t:ℂ)^(μ+1/2)) := by
    intro t
    rw [real_smul, real_smul, ExteriorIntegral.halfLine_point ν μ hq0 hqx (Real.exp_pos t),
      ExteriorIntegral.halfLine_point ν μ hq0 hqx (Real.exp_pos (-t)), ← Real.exp_neg,
          ← Real.exp_neg, neg_neg,
      show Real.exp (-t) + Real.exp t = Real.exp t + Real.exp (-t) by ring, ← Real.cosh_eq,
      Complex.ofReal_cpow_eq_exp (Real.exp_pos t),
          Complex.ofReal_cpow_eq_exp (Real.exp_pos (-t)), Real.log_exp,
      Real.log_exp]
    have hc : cosh ((ν+1/2)*t) = (exp ((t:ℂ)*(ν+1/2)) + exp (((-t:ℝ):ℂ)*(ν+1/2)))/2 := by
      rw [Complex.cosh]; push_cast; ring_nf
    rw [hc, show ((x + Real.cosh t : ℝ):ℂ) = (x:ℂ) + (Real.cosh t:ℂ) by push_cast; ring]
    simp only [C, cpow_neg]
    ring
  set Cst : ℂ := Real.sqrt 2*Gamma (μ+1/2)*(x^2-1:ℂ)^(μ/2)/(Real.sqrt π*Gamma (ν+μ+1)*Gamma (μ-ν))
  have hC : C ≠ 0 := mul_ne_zero
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hq0.ne')))
    (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
  have hf : ∀ t ∈ Ioi (0:ℝ), Cst/(2*C) *
      ((Real.exp t / q) • eulerHalfLineKernel (μ+1/2) (ν+μ+1) (μ-ν)
      (((q^2)⁻¹:ℝ):ℂ) (Real.exp t / q) + (Real.exp (-t) / q) • eulerHalfLineKernel (μ+1/2) (ν+μ+1)
      (μ-ν) (((q^2)⁻¹:ℝ):ℂ) (Real.exp (-t) / q)) =
      Real.sqrt 2*Gamma (μ+1/2)*(x^2-1:ℂ)^(μ/2)/(Real.sqrt π*Gamma (ν+μ+1)*Gamma (μ-ν))*
        cosh ((ν+1/2)*t)/(x+Real.cosh t:ℂ)^(μ+1/2) := by
    intro t _
    rw [hp t]; simp only [Cst]; field_simp
  have hint := IntegrableOn.congr_fun ((I1.add I2).const_mul (Cst/(2*C))) hf measurableSet_Ioi
  have hval : (∫ t in Ioi (0:ℝ), Real.sqrt 2*Gamma (μ+1/2)*(x^2-1:ℂ)^(μ/2)/(Real.sqrt π*
      Gamma (ν+μ+1)*Gamma (μ-ν))*cosh ((ν+1/2)*t)/(x+Real.cosh t:ℂ)^(μ+1/2)) =
      Cst / (2 * C) * (Gamma (ν + μ + 1) * Gamma (μ - ν) *
      (cexp (↑(Real.log q) * (2 * (μ - ν))) * cexp ((↑(Real.log q) + ↑(Real.log x)) * (ν - μ)) *
          (Gamma (μ + 1) / Gamma (2 * μ + 1)) *
        regularizedGaussHypergeometric ((μ - ν) / 2) ((μ - ν + 1) / 2) (μ + 1)
            (1 - 1 / ↑x ^ 2))) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hf, integral_const_mul, hsum, hKv]
  have hlim := hasIntegralAtTop_of_integrableOn hint
  rw [hval] at hlim
  suffices hv : Cst / (2 * C) * (Gamma (ν + μ + 1) * Gamma (μ - ν) *
      (cexp (↑(Real.log q) * (2 * (μ - ν))) * cexp ((↑(Real.log q) + ↑(Real.log x)) * (ν - μ)) *
          (Gamma (μ + 1) / Gamma (2 * μ + 1)) *
        regularizedGaussHypergeometric ((μ - ν) / 2) ((μ - ν + 1) / 2) (μ + 1) (1 - 1 / ↑x ^ 2))) =
      associatedP ν (-μ) x by
    rw [hv] at hlim; exact hlim
  have hx0 : 0 < x := by linarith
  rw [associatedP_neg_order_eq_hypergeometric_one_sub_inv_sq ν μ (LaplaceIntegrals.one_lt_mem hx)
      (by simp; linarith),
    OrthogonalityIntegrals.legendreBranchPower_real μ hx]
  exact ExteriorIntegral.cosh_value ν μ _ _ hq0 hx0 ha h hμ

end DLMF.Legendre
end
