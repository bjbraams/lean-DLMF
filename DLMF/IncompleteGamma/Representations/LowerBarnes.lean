/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.Bessel.Basic.Definitions
import DLMF.Core.PrincipalValue

import DLMF.IncompleteGamma.SeriesRecurrences
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Integral.PrincipalValue
import DLMFMathlib.Analysis.Integral.CauchyBoundary
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Confluent.Integrals.Stieltjes
import DLMF.Confluent.IncompleteGamma
import DLMF.Confluent.Continuation
import DLMF.Confluent.IntegralRepresentations.BarnesAndConnections
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.VerticalBounds
import DLMF.Confluent.Whittaker
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Bessel.Basic.SecondKind
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DLMF.IncompleteGamma.Representations.LowerTrigonometric

/-!
# Indented-contour and Mellin–Barnes integrals of the incomplete Gamma functions

The indented-contour representation DLMF 8.6.9, vertical-contour estimates, and the
Mellin–Barnes representations DLMF 8.6.10 and 8.6.11. The representations DLMF 8.6.1–8.6.8
live in `DLMF.IncompleteGamma.Representations.LowerTrigonometric`.

## Main definitions

* `upperIncGammaMBIntegrand`: the Mellin–Barnes integrand `Γ(s+a) z^{-s}/s` of DLMF 8.6.11.
* `IncompleteGammaBarnes.lowerIntegrand`: the Mellin–Barnes integrand `Γ(s) z^{a-s}/(a-s)` of DLMF
  8.6.10.

## Main results

* `upperIncompleteGamma_indented_integral`: the indented-contour representation DLMF 8.6.9.
* `lowerIncompleteGamma_mellinBarnes`: DLMF 8.6.10, with the separating contour expressed by a
  vertical line and the crossed-pole residue.
* `upperIncompleteGamma_mellinBarnes`: DLMF 8.6.11, from the Barnes integral for `U` (DLMF 13.4.18).
-/

public noncomputable section

open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- The indented Gamma formula at a positive real argument, with either logarithmic branch. -/
theorem upperIncompleteGamma_indented_integral_ofReal {a : ℂ} (ha : -1<a.re)
    {x ε : ℝ} (hx : 0<x) (hε : ε=1 ∨ ε = -1) :
    upperIncompleteGammaOnLog (-a) (log (x:ℂ)+(ε:ℂ)*π*I) =
      exp (x:ℂ)*exp (-(ε:ℂ)*π*I*a)/Gamma (1+a)*
        (upperGammaIndentPV a x-(ε:ℂ)*π*I*exp (-(x:ℂ))) := by
  apply UpperGammaPrincipalValue.upperIncompleteGammaOnLog_eq_of_tendsto ha hx hε
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^a*exp (-(x:ℂ)*t)) (Ioi 0) := by
    have h := Complex.integrableOn_cpow_mul_exp_neg_mul (b := a+1) (z := (x:ℂ))
      (by simp; linarith) (by simpa using hx)
    simpa only [add_sub_cancel_right, neg_mul] using h
  have hd : DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^a*exp (-(x:ℂ)*t)) 1 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^a) 1 := by
      have h := (hasDerivAt_id ((1:ℝ):ℂ)).cpow_const (c := a) (by simp)
      exact (h.comp_ofReal (z := 1)).differentiableAt
    exact h1.mul (by fun_prop)
  have hb := MeasureTheory.tendsto_integral_Ioi_div_sub_add_sign_mul_I
    (by norm_num : (0:ℝ)<1) hε hi hd
  have hp := upperGammaIndentPV_eq_compact_add_tail (z := (x:ℂ)) ha (by simpa using hx)
  norm_num only [mul_one, ofReal_one, one_cpow, one_mul] at hb
  simp only [neg_mul] at hp hb ⊢
  simpa only [sub_div, ← hp] using hb

/-- DLMF 8.6.9: for `Re a > -1`, `Re z > 0` and `ε = ±1`, on the logarithmic plane
`Γ(-a, z e^{επi}) = (e^z e^{-επia}/Γ(1+a)) (⨍₀^∞ t^a e^{-zt}/(t-1) dt - επi e^{-z})`. -/
@[dlmf 8.6.E9]
theorem upperIncompleteGamma_indented_integral {a z : ℂ} (ha : -1 < a.re) (hz : 0 < z.re) {ε : ℝ}
    (hε : ε=1 ∨ ε = -1) :
    upperIncompleteGammaOnLog (-a) (log z+ε*π*I)=exp z*exp (-ε*π*I*a)/Gamma
        (1+a)*(upperGammaIndentPV a z-ε*π*I*exp (-z)) := by
  let U : Set ℂ := {w | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  let F : ℂ → ℂ := fun w => upperIncompleteGammaOnLog (-a) (log w + ε * π * I)
  let G : ℂ → ℂ := fun w => exp w * exp (-ε * π * I * a) / Gamma (1 + a) *
    (upperGammaIndentPV a w - ε * π * I * exp (-w))
  have hF : AnalyticOnNhd ℂ F U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hlog : DifferentiableAt ℂ (fun v => log v + ε * π * I) w :=
      (Complex.differentiableAt_log (Or.inl hw)).add_const (ε * π * I)
    simpa only [F, Function.comp_def] using!
      ((hasDerivAt_upperIncompleteGammaOnLog (-a) (log w + ε * π * I)).differentiableAt.comp
        w hlog).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hpv : DifferentiableAt ℂ (upperGammaIndentPV a) w :=
      (differentiableOn_upperGammaIndentPV ha).differentiableAt (hU.mem_nhds hw)
    have hc : DifferentiableAt ℂ (fun v : ℂ =>
        exp v * exp (-ε * π * I * a) / Gamma (1 + a)) w := by fun_prop
    have he : DifferentiableAt ℂ (fun v : ℂ => ε * π * I * exp (-v)) w := by fun_prop
    simpa only [G] using! (hc.mul (hpv.sub he)).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      simpa using Complex.tendsto_ofReal_nhdsNE 1
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hx
    exact upperIncompleteGamma_indented_integral_ofReal ha hx hε
  exact hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq hz

/-- The Mellin–Barnes integrand `Γ(s+a) z^{-s}/s`, `s = c+iy`, of DLMF 8.6.11. -/
@[expose]
noncomputable def upperIncGammaMBIntegrand (a z : ℂ) (c y : ℝ) : ℂ :=
  Gamma ((c+y*I)+a)*z^(-((c:ℂ)+y*I))/((c:ℂ)+y*I)

/-- The Mellin–Barnes integrand is continuous in `y`. -/
theorem continuous_upperIncGammaMBIntegrand (a : ℂ) {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c)
    (hca : 0 < c+a.re) : Continuous (upperIncGammaMBIntegrand a z c) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  unfold upperIncGammaMBIntegrand
  refine ContinuousAt.div (ContinuousAt.mul ?_ ?_) (by fun_prop) ?_
  · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp; linarith)).comp (by fun_prop)
  · exact (Continuous.const_cpow (f := fun y : ℝ => -((c:ℂ)+y*I)) (by fun_prop)
        (Or.inl hz)).continuousAt
  · intro h; have := congrArg re h; simp at this; linarith

/-- Uniform bound for the Mellin–Barnes integrand on `‖z‖ ≥ ρ`, `|arg z| ≤ θ`. -/
theorem norm_upperIncGammaMBIntegrand_le (a : ℂ) {c : ℝ} (hc : 0 < c) (hca : 0 < c+a.re) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ {ρ θ : ℝ}, 0 < ρ → ∀ z : ℂ, ρ ≤ ‖z‖ → |arg z| ≤ θ → ∀ y : ℝ,
      ‖upperIncGammaMBIntegrand a z c y‖ ≤
        C * ρ ^ (-c) / c * ((1 + |y|) ^ K * Real.exp (-((π/2-θ) * |y|))) := by
  obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le hca a.im
  refine ⟨C, K, fun {ρ θ} hρ z hzρ hθ y => ?_⟩
  have hz : z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hzρ)
  have e : ((c:ℂ)+y*I)+a = ((c + a.re : ℝ) : ℂ) + I * ((a.im : ℂ) + (y : ℂ)) := by
    apply Complex.ext <;> simp; ring
  have h1 := hC y; rw [← e] at h1
  have h2 : ‖z^(-((c:ℂ)+y*I))‖ ≤ ρ ^ (-c) * Real.exp (θ * |y|) := by
    rw [norm_cpow_of_ne_zero hz]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, add_im, mul_im, zero_add]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hρ hzρ (by linarith)) (Real.exp_le_exp.mpr ?_)
      (by positivity) (by positivity)
    calc -(arg z * -y) = arg z * y := by ring
      _ ≤ |arg z * y| := le_abs_self _
      _ = |arg z| * |y| := abs_mul _ _
      _ ≤ θ * |y| := by gcongr
  have h3 : ‖((c:ℂ)+y*I)‖⁻¹ ≤ 1/c := by
    rw [one_div]
    refine inv_anti₀ hc ?_
    have := Complex.abs_re_le_norm ((c:ℂ)+y*I)
    simp at this
    rwa [abs_of_pos hc] at this
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  unfold upperIncGammaMBIntegrand
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_inv]
  calc _ ≤ (C * (1 + |y|) ^ K * Real.exp (-(π * |y|) / 2)) * (ρ ^ (-c) * Real.exp (θ * |y|)) *
        (1/c) := by gcongr
    _ = _ := by
      have : Real.exp (-(π * |y|) / 2) * Real.exp (θ * |y|) = Real.exp (-((π/2-θ) * |y|)) := by
        rw [← Real.exp_add]; ring_nf
      rw [← this]; ring

/-- The Mellin–Barnes integrand is integrable for `Re z > 0`. -/
theorem integrable_upperIncGammaMBIntegrand (a : ℂ) {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c)
    (hca : 0 < c+a.re) : Integrable (upperIncGammaMBIntegrand a z c) := by
  obtain ⟨C, K, hCK⟩ := norm_upperIncGammaMBIntegrand_le a hc hca
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hθ : |arg z| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (c := π/2-|arg z|) (by linarith)
    K).const_mul (C * ‖z‖ ^ (-c) / c)).mono'
    (continuous_upperIncGammaMBIntegrand a hz0 hc hca).aestronglyMeasurable
    (Eventually.of_forall fun y => hCK (norm_pos_iff.mpr hz0) z le_rfl le_rfl y)

/-- The Mellin–Barnes integral is holomorphic in `z` on the right half-plane. -/
theorem differentiableOn_integral_upperIncGammaMBIntegrand (a : ℂ) {c : ℝ} (hc : 0 < c)
    (hca : 0 < c+a.re) :
    DifferentiableOn ℂ (fun z => ∫ y, upperIncGammaMBIntegrand a z c y) {z : ℂ | 0 < z.re} := by
  obtain ⟨C, K, hCK⟩ := norm_upperIncGammaMBIntegrand_le a hc hca
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine Complex.differentiableOn_integral_of_locally_dominated hU (fun z hz => ?_) ?_ ?_
  · exact (continuous_upperIncGammaMBIntegrand a (fun h => by
      rw [h] at hz; simp at hz) hc hca).aestronglyMeasurable
  · refine Eventually.of_forall fun y z hz => ?_
    have hz' : z ∈ slitPlane := Or.inl hz
    unfold upperIncGammaMBIntegrand
    refine (DifferentiableAt.div_const (DifferentiableAt.const_mul ?_ _) _).differentiableWithinAt
    exact differentiableAt_id.cpow (differentiableAt_const _) hz'
  · intro z0 hz0
    have hz00 : z0 ≠ 0 := fun h => by rw [h] at hz0; simp at hz0
    have hθ : |arg z0| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz0)
    obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, |arg z0| < θ ∧ θ < π/2 :=
        ⟨(|arg z0| + π/2)/2, by linarith, by linarith⟩
    have hρ : 0 < ‖z0‖/2 := by have := norm_pos_iff.mpr hz00; linarith
    have harg : ∀ᶠ z in 𝓝 z0, |arg z| < θ :=
      ((continuousAt_arg (Or.inl hz0)).abs).eventually_lt continuousAt_const hθ1
    have hnorm : ∀ᶠ z in 𝓝 z0, ‖z0‖/2 < ‖z‖ :=
      continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
    refine ⟨_, harg.and hnorm, fun y => C * (‖z0‖/2) ^ (-c) / c *
      ((1 + |y|) ^ K * Real.exp (-((π/2-θ) * |y|))), ?_, Eventually.of_forall fun y z hz =>
        hCK hρ z hz.2.le hz.1.le y⟩
    exact (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (c := π/2-θ) (by linarith)
      K).const_mul _

/-- DLMF 8.6.11 for real `x > 0`, from the Barnes integral for `U` (DLMF 13.4.18). -/
theorem integral_upperIncGammaMBIntegrand_ofReal (a : ℂ) {x : ℝ} (hx : 0 < x) {c : ℝ} (hc : 0 < c)
    (hca : 0 < c+a.re) :
    ∫ y, upperIncGammaMBIntegrand a x c y = 2*π*upperIncompleteGamma a x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hB := kummerU_barnes_exp (a := 1-a) (b := 1-a) (σ := c+a.re) hx
    (by simp; linarith) hca
  set σ : ℝ := c+a.re with hσ
  set H : ℝ → ℂ := fun t => Gamma (σ + I*t) / (-a + σ + I*t) * (x:ℂ)^(-(σ + I*t)) with hH
  have hG : ∀ t : ℝ, Gamma (1 - a - 1 + σ + I * t) * Gamma (σ + I * t) /
      Gamma (1 - a + σ + I * t) * (x : ℂ) ^ (-(σ + I * t)) * I = H t * I := by
    intro t
    have hw : -a + σ + I*t ≠ 0 := fun h => by
      have := congrArg re h; simp [hσ] at this; linarith
    have hw' : Gamma (-a + σ + I*t) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [hσ]; linarith)
    rw [show 1 - a - 1 + σ + I * t = -a + σ + I*t by ring,
      show 1 - a + σ + I * t = (-a + σ + I*t) + 1 by ring, Gamma_add_one _ hw, hH]
    field_simp
  rw [integral_congr_ae (ae_of_all _ hG), integral_mul_const] at hB
  have hshift : ∫ y, upperIncGammaMBIntegrand a x c y = ∫ y, (x:ℂ)^a * H (y + a.im) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e1 : (σ:ℂ) + I*((y + a.im : ℝ) : ℂ) = ((c:ℂ)+y*I)+a := by
      apply Complex.ext <;> simp [hσ]
    have e2 : -a + (σ:ℂ) + I*((y + a.im : ℝ) : ℂ) = (c:ℂ)+y*I := by
      rw [add_assoc, e1]; ring
    simp only [hH, upperIncGammaMBIntegrand]
    rw [e2, e1, show -(((c:ℂ)+y*I)+a) = -((c:ℂ)+y*I) + -a by ring,
      cpow_add _ _ hx0, cpow_neg (x:ℂ) a]
    have hxa : (x:ℂ)^a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hx0)
    field_simp
  rw [hshift, integral_const_mul, integral_add_right_eq_self (fun t => H t) a.im,
      upperIncompleteGamma, hB]
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : exp (-(x:ℂ)) * exp x = 1 := by rw [← exp_add]; simp
  rw [show (1:ℂ) - (1 - a) = a by ring]
  field_simp
  linear_combination -((x:ℂ)^a * (∫ t, H t)) * he

/-- DLMF 8.6.11: for `Re z > 0`, `c > 0` and `c + Re a > 0`, the integral over the vertical line
`Re s = c` of `Γ(s + a) z^{-s}/s` (in the variable `y`, `s = c + iy`) converges absolutely and
equals `2π Γ(a, z)`. -/
@[dlmf 8.6.E11]
theorem upperIncompleteGamma_mellinBarnes (a : ℂ) {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c)
    (hca : 0 < c+a.re) :
    HasIntegralWholeLine (fun y : ℝ => let s : ℂ := c+y*I; Gamma (s+a)*z^(-s)/s)
        (2*π*upperIncompleteGamma a z) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF := (differentiableOn_integral_upperIncGammaMBIntegrand a hc hca).analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun z => 2*π*upperIncompleteGamma a z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    unfold upperIncompleteGamma
    exact ((differentiableAt_neg_iff.mpr differentiableAt_id |>.cexp).mul
      (differentiableAt_kummerU _ _ (Or.inl hz))).const_mul _ |>.differentiableWithinAt
  have h1 : (1:ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1:ℂ), (∫ y, upperIncGammaMBIntegrand a w c y) =
      2*π*upperIncompleteGamma a w := by
    have hmap : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      have := continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {(1:ℝ)}ᶜ)
        (t := {(1:ℂ)}ᶜ) (x := 1) (fun x hx h => hx (by simp at h ⊢; exact_mod_cast h))
      simpa using this
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1:ℝ), (∫ y, upperIncGammaMBIntegrand a (x:ℂ) c y) =
        2*π*upperIncompleteGamma a x := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx
      exact integral_upperIncGammaMBIntegrand_ofReal a hx hc hca
    exact hmap.frequently hev.frequently
  have heq := hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_halfSpace_re_gt (0:ℝ)).isPreconnected h1 hfreq hz
  have hint := integrable_upperIncGammaMBIntegrand a hz hc hca
  have hfun : (fun y : ℝ => let s : ℂ := c+y*I; Gamma (s+a)*z^(-s)/s) =
      upperIncGammaMBIntegrand a z c := rfl
  rw [hfun]
  refine ⟨_, _, hasIntegralAtBot_of_integrableOn hint.integrableOn,
    hasIntegralAtTop_of_integrableOn hint.integrableOn, ?_⟩
  rw [intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  exact heq

/-! ### Tools for DLMF 8.6.10 -/

/-- The Mellin–Barnes integrand `Γ(s) z^{a-s}/(a-s)`, `s = c+iy`, of DLMF 8.6.10. -/
@[expose]
noncomputable def IncompleteGammaBarnes.lowerIntegrand (a z : ℂ) (c y : ℝ) : ℂ :=
  Gamma (c+y*I)/(a-(c+y*I))*z^(a-(c+y*I))

/-- A whole-line improper integral of an integrable function is its Lebesgue integral. -/
theorem IncompleteGammaBarnes.integral_eq {f : ℝ → ℂ} {v : ℂ} (hf : Integrable f)
    (h : HasIntegralWholeLine f v) :
    ∫ y, f y = v := by
  obtain ⟨u, w, hu, hw, huw⟩ := h
  have hu' := tendsto_nhds_unique hu.tendsto
    (intervalIntegral_tendsto_integral_Iic 0 hf.integrableOn tendsto_id)
  have hw' := tendsto_nhds_unique hw.tendsto
    (intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn tendsto_id)
  rw [← huw, hu', hw', intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn]

/-- An integrable function has its Lebesgue integral as whole-line improper integral. -/
theorem IncompleteGammaBarnes.hasIntegralWholeLine {f : ℝ → ℂ} (hf : Integrable f) :
    HasIntegralWholeLine f (∫ y, f y) :=
  hasIntegralWholeLine_of_integrable hf

/-- The 8.6.10 integrand is the negative of a shifted 8.6.11 integrand. -/
theorem IncompleteGammaBarnes.lowerIntegrand_eq_upper (a z : ℂ) (c y : ℝ) :
    IncompleteGammaBarnes.lowerIntegrand a z c y =
        -upperIncGammaMBIntegrand a z (c - a.re) (y - a.im) := by
  unfold IncompleteGammaBarnes.lowerIntegrand upperIncGammaMBIntegrand
  rw [show ((c - a.re : ℝ) : ℂ) + ((y - a.im : ℝ) : ℂ) * I = (c + y*I) - a by
    apply Complex.ext <;> simp, sub_add_cancel, neg_sub, ← neg_sub (c + y*I : ℂ) a, div_neg]
  ring

/-- DLMF 8.6.10 to the right of the pole: the line integral is `-2π Γ(a,z)`. -/
theorem IncompleteGammaBarnes.integral_right {a z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c)
    (hca : a.re < c) :
    Integrable (IncompleteGammaBarnes.lowerIntegrand a z c) ∧ ∫ y,
        IncompleteGammaBarnes.lowerIntegrand a z c y = -(2*π*upperIncompleteGamma a z) := by
  have hc0 : 0 < c - a.re := by linarith
  have hca' : 0 < (c - a.re) + a.re := by linarith
  have hint := integrable_upperIncGammaMBIntegrand a hz hc0 hca'
  have hfun : IncompleteGammaBarnes.lowerIntegrand a z c = fun y =>
      -upperIncGammaMBIntegrand a z (c - a.re) (y - a.im) :=
    funext fun y => IncompleteGammaBarnes.lowerIntegrand_eq_upper a z c y
  have hv := upperIncompleteGamma_mellinBarnes a hz hc0 hca'
  have hv' : ∫ y, upperIncGammaMBIntegrand a z (c - a.re) y = 2*π*upperIncompleteGamma a z :=
    IncompleteGammaBarnes.integral_eq hint hv
  refine ⟨hfun ▸ (hint.comp_sub_right a.im).neg, ?_⟩
  rw [hfun, integral_neg,
      integral_sub_right_eq_self (fun y => upperIncGammaMBIntegrand a z (c - a.re) y) a.im, hv']

/-- Pointwise bound for the 8.6.10 integrand. -/
theorem IncompleteGammaBarnes.norm_lowerIntegrand_le (a : ℂ) {z : ℂ} (hz : z ≠ 0) (c y : ℝ) :
    ‖IncompleteGammaBarnes.lowerIntegrand a z c y‖ ≤ ‖Gamma (c+y*I)‖ *
        (‖z‖^(a.re - c) * Real.exp (|arg z| * |a.im|) *
      Real.exp (|arg z| * |y|)) / ‖a - (c+y*I)‖ := by
  unfold IncompleteGammaBarnes.lowerIntegrand
  have hre : (a - (c+y*I)).re = a.re - c := by simp
  have him : (a - (c+y*I)).im = a.im - y := by simp
  have hexp : (Real.exp (arg z * (a.im - y)))⁻¹ ≤
      Real.exp (|arg z| * |a.im|) * Real.exp (|arg z| * |y|) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -(arg z * (a.im - y)) ≤ |arg z * (a.im - y)| := neg_le_abs _
    have h2 : |arg z * (a.im - y)| ≤ |arg z| * (|a.im| + |y|) := by
      rw [abs_mul]; gcongr; exact abs_sub _ _
    linarith
  rw [norm_mul, norm_div, norm_cpow_of_ne_zero hz, hre, him, div_eq_mul_inv (‖z‖^_)]
  calc ‖Gamma (c+y*I)‖ / ‖a - (c+y*I)‖ * (‖z‖^(a.re - c) * (Real.exp (arg z * (a.im - y)))⁻¹)
      ≤ ‖Gamma (c+y*I)‖ / ‖a - (c+y*I)‖ * (‖z‖^(a.re - c) *
          (Real.exp (|arg z| * |a.im|) * Real.exp (|arg z| * |y|))) := by gcongr
    _ = _ := by ring

/-- `|Γ(x+iy)| ≤ Γ(x)/Γ(x') |Γ(x'+iy)|` for `0 < x ≤ x'`. -/
theorem IncompleteGammaBarnes.norm_Gamma_le {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') (y : ℝ) :
    ‖Gamma (x + I*y)‖ ≤ Real.Gamma x / Real.Gamma x' * ‖Gamma (x' + I*y)‖ := by
  have hx' : 0 < x' := hx.trans_le hxx
  have h1 := DLMF.Gamma.norm_Gamma_sq_eq hx y
  have h2 := DLMF.Gamma.norm_Gamma_sq_eq hx' y
  have hP := DLMF.Gamma.gammaVertProd_anti hx hxx y
  have hP1 := DLMF.Gamma.one_le_gammaVertProd x' y
  have hG' := Real.Gamma_pos_of_pos hx'
  have hG := Real.Gamma_pos_of_pos hx
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, h1, h2]
  calc Real.Gamma x ^ 2 / DLMF.Gamma.gammaVertProd x y
      ≤ Real.Gamma x ^ 2 / DLMF.Gamma.gammaVertProd x' y :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hP
    _ = _ := by field_simp

/-- `(1+u)^K e^{-bu} → 0`. -/
theorem IncompleteGammaBarnes.tendsto_poly_exp {b : ℝ} (hb : 0 < b) (K : ℕ) :
    Tendsto (fun u : ℝ => (1 + u) ^ K * Real.exp (-(b * u))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
    ((tendsto_id.const_mul_atTop hb).comp (tendsto_atTop_add_const_left _ 1 tendsto_id))).const_mul
    ((b ^ K)⁻¹ * Real.exp b)
  rw [mul_zero] at h
  refine h.congr fun u => ?_
  simp only [Function.comp_def, id]
  rw [mul_pow, show -(b * (1 + u)) = -b + -(b*u) by ring, Real.exp_add, Real.exp_neg b]
  have : b ^ K ≠ 0 := by positivity
  field_simp

/-- The 8.6.10 integrand is integrable on every line `Re s = c > 0` missing the pole. -/
theorem IncompleteGammaBarnes.integrable {a z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c)
    (hca : c ≠ a.re) :
    Integrable (IncompleteGammaBarnes.lowerIntegrand a z c) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hθ : |arg z| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le hc 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  set d : ℝ := |a.re - c| with hd
  have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hca))
  have hne : ∀ y : ℝ, d ≤ ‖a - (c + y*I)‖ := fun y => by
    have := Complex.abs_re_le_norm (a - (c + y*I)); simpa [hd] using this
  have hcont : Continuous (IncompleteGammaBarnes.lowerIntegrand a z c) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    unfold IncompleteGammaBarnes.lowerIntegrand
    refine ContinuousAt.mul (ContinuousAt.div ?_ (by fun_prop) ?_) ?_
    · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp [hc])).comp (by fun_prop)
    · intro h; have := hne y; rw [h, norm_zero] at this; linarith
    · exact (Continuous.const_cpow (f := fun y : ℝ => a - ((c:ℂ)+y*I)) (by fun_prop)
        (Or.inl hz0)).continuousAt
  set M : ℝ := C * (‖z‖^(a.re - c) * Real.exp (|arg z| * |a.im|)) / d
  refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg (c := π/2-|arg z|) (by linarith)
    K).const_mul M).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h1 := hC y
  rw [show ((c:ℝ):ℂ) + I * (((0:ℝ):ℂ) + (y:ℂ)) = c + y*I by push_cast; ring] at h1
  refine (IncompleteGammaBarnes.norm_lowerIntegrand_le a hz0 c y).trans ?_
  have hA : 0 ≤ ‖z‖^(a.re - c) * Real.exp (|arg z| * |a.im|) := by positivity
  calc ‖Gamma (c+y*I)‖ * (‖z‖^(a.re - c) * Real.exp (|arg z| * |a.im|) *
        Real.exp (|arg z| * |y|)) / ‖a - (c+y*I)‖
      ≤ (C * (1 + |y|) ^ K * Real.exp (-(π * |y|) / 2)) * (‖z‖^(a.re - c) *
          Real.exp (|arg z| * |a.im|) * Real.exp (|arg z| * |y|)) / d := by
        gcongr
        exact hne y
    _ = M * ((1 + |y|) ^ K * Real.exp (-((π/2 - |arg z|) * |y|))) := by
        have : Real.exp (-(π * |y|) / 2) * Real.exp (|arg z| * |y|) =
            Real.exp (-((π/2 - |arg z|) * |y|)) := by rw [← Real.exp_add]; ring_nf
        simp only [M]; rw [← this]; field_simp

/-- The 8.6.10 integrand in the residue-shift form `φ(s)/(s-a)`. -/
theorem IncompleteGammaBarnes.lowerIntegrand_eq_div (a z : ℂ) (x T : ℝ) :
    (-(Gamma ((x:ℂ)+T*I) * z^(a-((x:ℂ)+T*I)))) / ((x:ℂ)+T*I - a) =
        IncompleteGammaBarnes.lowerIntegrand a z x T := by
  unfold IncompleteGammaBarnes.lowerIntegrand; rw [neg_div, ← div_neg, neg_sub]; ring

open scoped Interval in
/-- Horizontal cross-sections of the 8.6.10 integrand vanish at `±i∞`. -/
theorem IncompleteGammaBarnes.horizontal {a z : ℂ} (hz : 0 < z.re) {c c' : ℝ} (hc : 0 < c)
    (hcc : c ≤ c') :
    Tendsto (fun T : ℝ => ∫ x in c..c', (-(Gamma ((x:ℂ)+T*I) * z^(a-((x:ℂ)+T*I)))) /
      ((x:ℂ)+T*I - a)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => ∫ x in c..c', (-(Gamma ((x:ℂ)+T*I) * z^(a-((x:ℂ)+T*I)))) /
      ((x:ℂ)+T*I - a)) atBot (𝓝 0) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hθ : |arg z| < π/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hc' : 0 < c' := hc.trans_le hcc
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := c) (b := c')).exists_bound_of_continuousOn
      (f := Real.Gamma)
    (fun x hx => (Real.differentiableAt_Gamma (fun m h => by
      have : (0:ℝ) < x := hc.trans_le hx.1
      linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])).continuousAt.continuousWithinAt)
  obtain ⟨C, K, hC⟩ := DLMF.Gamma.exists_norm_Gamma_le hc'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  have hGc' := Real.Gamma_pos_of_pos hc'
  set A : ℝ := ‖z‖^(a.re - c) + ‖z‖^(a.re - c')
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hA : ∀ x ∈ Icc c c', ‖z‖^(a.re - x) ≤ A := by
    intro x hx
    rcases le_total 1 ‖z‖ with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show a.re - x ≤ a.re - c by linarith [hx.1])
      linarith [Real.rpow_nonneg hzn.le (a.re - c')]
    · have := Real.rpow_le_rpow_of_exponent_ge hzn h1 (show a.re - c' ≤ a.re - x by linarith [hx.2])
      linarith [Real.rpow_nonneg hzn.le (a.re - c)]
  set b : ℝ := π/2 - |arg z|
  have hb : 0 < b := by simp only [b]; linarith
  set K0 : ℝ := (c' - c) * (|G| / Real.Gamma c' * C * A * Real.exp (|arg z| * |a.im|))
  have key : ∀ T : ℝ, 1 ≤ |a.im - T| → ‖∫ x in c..c', (-(Gamma ((x:ℂ)+T*I) * z^(a-((x:ℂ)+T*I)))) /
      ((x:ℂ)+T*I - a)‖ ≤ K0 * ((1 + |T|) ^ K * Real.exp (-(b * |T|))) := by
    intro T hT
    have hpt : ∀ x ∈ Ι c c', ‖(-(Gamma ((x:ℂ)+T*I) * z^(a-((x:ℂ)+T*I)))) / ((x:ℂ)+T*I - a)‖ ≤
        |G| / Real.Gamma c' * C * A * Real.exp (|arg z| * |a.im|) *
          ((1 + |T|) ^ K * Real.exp (-(b * |T|))) := by
      intro x hx
      rw [uIoc_of_le hcc] at hx
      have hxI : x ∈ Icc c c' := ⟨hx.1.le, hx.2⟩
      have hx0 : 0 < x := hc.trans hx.1
      rw [IncompleteGammaBarnes.lowerIntegrand_eq_div]
      refine (IncompleteGammaBarnes.norm_lowerIntegrand_le a hz0 x T).trans ?_
      have hg1 : ‖Gamma ((x:ℂ)+T*I)‖ ≤ |G| / Real.Gamma c' * (C * (1 + |T|) ^ K *
          Real.exp (-(π * |T|) / 2)) := by
        rw [show (x:ℂ)+T*I = x + I*T by ring]
        refine (IncompleteGammaBarnes.norm_Gamma_le hx0 hxI.2 T).trans ?_
        have hGx : Real.Gamma x ≤ |G| := by
          have := hG x hxI; rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans (this.trans (le_abs_self G))
        gcongr
        exact hC T
      have hden : 1 ≤ ‖a - ((x:ℂ)+T*I)‖ := by
        have := Complex.abs_im_le_norm (a - ((x:ℂ)+T*I)); simp at this; linarith
      have hexp : Real.exp (-(π * |T|) / 2) * Real.exp (|arg z| * |T|) = Real.exp (-(b * |T|)) := by
        rw [← Real.exp_add]; simp only [b]; ring_nf
      calc ‖Gamma ((x:ℂ)+T*I)‖ * (‖z‖^(a.re - x) * Real.exp (|arg z| * |a.im|) *
            Real.exp (|arg z| * |T|)) / ‖a - ((x:ℂ)+T*I)‖
          ≤ ‖Gamma ((x:ℂ)+T*I)‖ * (‖z‖^(a.re - x) * Real.exp (|arg z| * |a.im|) *
            Real.exp (|arg z| * |T|)) := div_le_self (by positivity) hden
        _ ≤ (|G| / Real.Gamma c' * (C * (1 + |T|) ^ K * Real.exp (-(π * |T|) / 2))) *
            (A * Real.exp (|arg z| * |a.im|) * Real.exp (|arg z| * |T|)) := by
            gcongr
            · exact hA x hxI
        _ = _ := by rw [← hexp]; ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hcc)] at this
    calc _ ≤ _ := this
      _ = K0 * ((1 + |T|) ^ K * Real.exp (-(b * |T|))) := by simp only [K0]; ring
  have hlim := IncompleteGammaBarnes.tendsto_poly_exp hb K
  constructor
  · refine squeeze_zero_norm' ?_ (by simpa using (hlim.comp tendsto_abs_atTop_atTop).const_mul K0)
    filter_upwards [eventually_ge_atTop (a.im + 1)] with T hT
    exact key T (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
  · refine squeeze_zero_norm' ?_ (by simpa using (hlim.comp tendsto_abs_atBot_atTop).const_mul K0)
    filter_upwards [eventually_le_atBot (a.im - 1)] with T hT
    exact key T (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- The value of the 8.6.10 line integral. -/
theorem IncompleteGammaBarnes.integral_value {a z : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (hz : 0 < z.re)
    {c : ℝ} (hc : 0 < c)
    (hca : c ≠ a.re) :
    ∫ y, IncompleteGammaBarnes.lowerIntegrand a z c y =
        2*π*(lowerIncompleteGamma a z-(if a.re < c then Gamma a else 0)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hsum := lowerIncompleteGamma_add_upperIncompleteGamma ha hz0
  by_cases h : a.re < c
  · simp only [h, ↓reduceIte]
    have hR := (IncompleteGammaBarnes.integral_right hz hc h).2
    linear_combination hR - 2*π*hsum
  · simp only [h, ↓reduceIte, sub_zero]
    have hlt : c < a.re := lt_of_le_of_ne (not_lt.mp h) hca
    set c' : ℝ := a.re + 1
    have hc' : 0 < c' := by simp only [c']; linarith
    have hR := IncompleteGammaBarnes.integral_right hz hc'
        (show a.re < c' by simp only [c']; linarith)
    set Φ : ℂ → ℂ := fun s => -(Gamma s * z^(a-s)) with hΦdef
    have e : ∀ c0 : ℝ, (fun y : ℝ => Φ ((c0:ℂ) + y*I) / ((c0:ℂ)+y*I - a)) =
        IncompleteGammaBarnes.lowerIntegrand a z c0 :=
      fun c0 => funext fun y => IncompleteGammaBarnes.lowerIntegrand_eq_div a z c0 y
    have hΦ : DifferentiableOn ℂ Φ (re ⁻¹' Icc c c') := by
      intro s hs
      have hs0 : 0 < s.re := hc.trans_le hs.1
      refine DifferentiableAt.differentiableWithinAt ?_
      refine ((Complex.differentiableAt_Gamma s fun m hm => ?_).mul
        ((differentiableAt_const a).sub differentiableAt_id |>.const_cpow (Or.inl hz0))).neg
      have := congrArg re hm; simp at this; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
    have hH := IncompleteGammaBarnes.horizontal (a := a) hz hc
        (show c ≤ c' by simp only [c']; linarith)
    have hshift := Complex.BarnesResidue.vertical_shift (p := a) hlt
      (show a.re < c' by simp only [c']; linarith) hΦ
      (by rw [e c]; exact IncompleteGammaBarnes.integrable hz hc hca)
          (by rw [e c']; exact hR.1) hH.1 hH.2
    rw [show (fun y : ℝ => Φ ((c':ℂ) + y*I) / ((c':ℂ)+y*I - a)) =
        IncompleteGammaBarnes.lowerIntegrand a z c' from e c',
      show (fun y : ℝ => Φ ((c:ℂ) + y*I) / ((c:ℂ)+y*I - a)) =
          IncompleteGammaBarnes.lowerIntegrand a z c from e c,
          hR.2] at hshift
    simp only [hΦdef, sub_self, cpow_zero, mul_one] at hshift
    linear_combination -hshift - 2*π*hsum

/-- The separating contour expressed by a vertical line and its crossed-pole residue. -/
@[dlmf 8.6.E10]
theorem lowerIncompleteGamma_mellinBarnes {a z : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (hz : 0 < z.re) {c : ℝ}
    (hc : 0 < c) (hca : c ≠ a.re) :
    HasIntegralWholeLine (fun y : ℝ => let s : ℂ := c+y*I; Gamma s/(a-s)*z^(a-s))
        (2*π*(lowerIncompleteGamma a z-(if a.re < c then Gamma a else 0))) := by
  have hfun : (fun y : ℝ => let s : ℂ := c+y*I; Gamma s/(a-s)*z^(a-s)) =
      IncompleteGammaBarnes.lowerIntegrand a z c := rfl
  rw [hfun, ← IncompleteGammaBarnes.integral_value ha hz hc hca]
  exact IncompleteGammaBarnes.hasIntegralWholeLine (IncompleteGammaBarnes.integrable hz hc hca)

end DLMF.Confluent
end
