/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMFMathlib.Analysis.Analytic.OfScalarsUnique
import DLMFMathlib.Analysis.Asymptotics.Watson
import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.LaplaceInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vertical inversion contours for the Marcum functions (Temme §11.4)

Temme, *Special Functions* (1996), Chapter 11, equations (11.67)–(11.69), pages 300–301. The
integrals use the upward vertical parametrization `s = c + it`; its tangent `i` cancels the `i`
in `2πi`. Powers are principal, positive on the positive real axis. On the right
of the pole, the central gamma distribution has a vertical Laplace inversion
formula, and its Poisson mixture may be summed before integration. Moving the
line past the simple pole gives the complementary formula.

## Main definitions

* `marcumVerticalKernel`: the integrand `e^{x/s + ys} s^{-μ}/(1 - s)` on the line `Re s = c`.

## Main results

* `integrable_marcumVerticalKernel'`, `integrable_marcumVerticalKernel`: absolute
  integrability on every line `Re s = c` with `c > 0`, `c ≠ 1`.
* `marcumQ_eq_vertical_integral`: `Q_μ(x,y)` from a line with `0 < c < 1`.
* `marcumP_eq_vertical_integral`: `P_μ(x,y)` from a line with `c > 1`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Statistical

/-- The Marcum inversion kernel `e^{x/s + ys} s^{-μ}/(1 - s)` on the vertical line
`s = c + it`, as a function of `t` (Temme (11.67)–(11.69)); the factor `ds = i dt` is absorbed
into the prefactors of the inversion formulas. `s^{-μ}` is the principal power. -/
@[expose]
def marcumVerticalKernel (μ x y c t : ℝ) : ℂ :=
  let s : ℂ := c + t * I
  exp (x / s + y * s) * s ^ (-(μ : ℂ)) / (1 - s)

/-- The defining formula of the vertical inversion kernel. -/
theorem marcumVerticalKernel_def (μ x y c t : ℝ) :
    marcumVerticalKernel μ x y c t =
      exp (x / (c + t * I) + y * (c + t * I)) *
        (c + t * I) ^ (-(μ : ℂ)) / (1 - (c + t * I)) := rfl

/-- Vertical contour with real part c, parametrized by height t. -/
private def marcumLine (c t : ℝ) : ℂ := c + t * I

/-- Coordinate formula for the vertical contour. -/
private theorem marcumLine_def (c t : ℝ) : marcumLine c t = c + t * I := rfl

/-- The vertical contour has constant real part. -/
@[simp] private theorem marcumLine_re (c t : ℝ) : (marcumLine c t).re = c := by simp [marcumLine]

/-- The contour height equals its imaginary part. -/
@[simp] private theorem marcumLine_im (c t : ℝ) : (marcumLine c t).im = t := by simp [marcumLine]

/-- Continuity of the vertical parametrization. -/
private theorem continuous_marcumLine (c : ℝ) : Continuous (marcumLine c) := by
  unfold marcumLine
  fun_prop

/-- A vertical line in the open right half-plane avoids the branch cut. -/
private theorem marcumLine_slit {c : ℝ} (hc : 0 < c) (t : ℝ) : marcumLine c t ∈ slitPlane :=
  Or.inl (by simpa only [marcumLine_re] using hc)

/-- The real coordinate bounds the contour norm from below. -/
private theorem le_norm_marcumLine {c : ℝ} (t : ℝ) : c ≤ ‖marcumLine c t‖ := by
  calc
    c = (marcumLine c t).re := (marcumLine_re c t).symm
    _ ≤ _ := (le_abs_self _).trans (abs_re_le_norm _)

/-- The horizontal distance to one bounds the distance to the pole from below. -/
private theorem le_norm_sub_marcumLine {c : ℝ} (t : ℝ) : |1 - c| ≤ ‖1 - marcumLine c t‖ := by
  simpa only [sub_re, one_re, marcumLine_re] using abs_re_le_norm (1 - marcumLine c t)

/-- Continuity of the Marcum kernel along an admissible vertical line. -/
private theorem continuous_marcumVerticalKernel {μ x y c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    Continuous (marcumVerticalKernel μ x y c) := by
  have hc' : 0 < |1 - c| := abs_pos.mpr (sub_ne_zero.mpr hc1.symm)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hL := (continuous_marcumLine c).continuousAt (x := t)
  have hD : 1 - marcumLine c t ≠ 0 := norm_pos_iff.mp
    (hc'.trans_le (le_norm_sub_marcumLine t))
  have hExp : ContinuousAt (fun u : ℝ => exp ((x : ℂ) / marcumLine c u + y * marcumLine c u)) t :=
    (((continuousAt_const.div hL (slitPlane_ne_zero (marcumLine_slit hc t))).add
      (continuousAt_const.mul hL)).cexp)
  have hConst : ContinuousAt (fun _ : ℝ => -(μ : ℂ)) t := continuousAt_const
  have hPow := hL.cpow hConst (marcumLine_slit hc t)
  exact (hExp.mul hPow).div (continuousAt_const.sub hL) hD

/-- Uniform bound for the exponential factor on the vertical line. -/
private theorem norm_marcumLine_exp_le {x y c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖exp ((x : ℂ) / marcumLine c t + y * marcumLine c t)‖ ≤ Real.exp (|x| / c + y * c) := by
  let s := marcumLine c t
  change ‖exp ((x : ℂ) / s + y * s)‖ ≤ Real.exp (|x| / c + y * c)
  have hRe : ((x : ℂ) / s).re ≤ |x| / c := by
    refine ((le_abs_self _).trans (abs_re_le_norm _)).trans ?_
    rw [norm_div, norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc (le_norm_marcumLine t)
  rw [norm_exp, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    show s.re = c from marcumLine_re _ _]
  exact Real.exp_le_exp.mpr (add_le_add_left hRe _)

/-- Norm of the negative real power along the vertical line. -/
private theorem norm_marcumLine_cpow_neg {μ c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖marcumLine c t ^ (-(μ : ℂ))‖ = ‖marcumLine c t‖ ^ (-μ) := by
  let s := marcumLine c t
  have hs : 0 < ‖s‖ := hc.trans_le (le_norm_marcumLine t)
  change ‖s ^ (-(μ : ℂ))‖ = ‖s‖ ^ (-μ)
  rw [norm_cpow_of_ne_zero (norm_pos_iff.mp hs)]
  simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, mul_zero, Real.exp_zero, div_one]

/-- Decay estimate for the vertical kernel. -/
private theorem norm_marcumVerticalKernel_le {μ x y c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) (t : ℝ) :
    ‖marcumVerticalKernel μ x y c t‖ ≤
      (Real.exp (|x| / c + y * c) * (1 + |1 - c|⁻¹)) * ‖marcumLine c t‖ ^ (-(μ+1)) := by
  let s := marcumLine c t
  have hs : 0 < ‖s‖ := hc.trans_le (le_norm_marcumLine t)
  have hd : 0 < |1 - c| := abs_pos.mpr (sub_ne_zero.mpr hc1.symm)
  have hd' : 0 < ‖1 - s‖ := hd.trans_le (le_norm_sub_marcumLine t)
  have hRatio : ‖s‖ / ‖1 - s‖ ≤ 1 + |1 - c|⁻¹ := by
    have H : ‖s‖ ≤ 1 + ‖1 - s‖ := by
      have hh := norm_sub_le (1 : ℂ) (1 - s)
      rwa [sub_sub_cancel, norm_one] at hh
    calc
      _ ≤ (1 + ‖1 - s‖) / ‖1 - s‖ := div_le_div_of_nonneg_right H hd'.le
      _ = 1 + ‖1 - s‖⁻¹ := by rw [add_div, div_self hd'.ne', one_div, add_comm]
      _ ≤ _ := add_le_add_right (inv_anti₀ hd (le_norm_sub_marcumLine t)) 1
  change ‖exp ((x : ℂ) / s + y * s) * s ^ (-(μ : ℂ)) / (1 - s)‖ ≤ _
  rw [norm_div, norm_mul, norm_marcumLine_cpow_neg (μ := μ) hc t, show -μ = -(μ+1)+1 by ring,
    Real.rpow_add hs, Real.rpow_one]
  have hExp : ‖exp ((x : ℂ) / s + y * s)‖ ≤ Real.exp (|x| / c + y * c) :=
    norm_marcumLine_exp_le hc t
  calc
    _ = ‖exp ((x : ℂ) / s + y * s)‖ * (‖s‖ / ‖1 - s‖) * ‖s‖ ^ (-(μ+1)) := by ring
    _ ≤ _ := by gcongr

/-- The vertical inversion kernel is absolutely integrable on every vertical line
`Re s = c` with `c > 0`, `c ≠ 1`, for positive order `μ` and all real `x, y`: on the line
`|exp(x/s + ys)| ≤ exp(|x|/c + yc)`, and `|s^{-μ}/(1-s)|` decays like `|t|^{-μ-1}`.
Stronger than Temme (11.67)–(11.69), which assume `x > 0` and `y > 0`. -/
theorem integrable_marcumVerticalKernel' {μ x y c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hc1 : c ≠ 1) : Integrable (marcumVerticalKernel μ x y c) := by
  have h := (Complex.integrable_norm_vertical_rpow (by linarith : 1 < μ+1) hc).1
  exact ((h.const_mul (Real.exp (|x| / c + y*c) * (1 + |1-c|⁻¹))).mono'
    (continuous_marcumVerticalKernel hc hc1).aestronglyMeasurable
    (Eventually.of_forall (norm_marcumVerticalKernel_le hc hc1)))

-- Keep Temme's hypotheses in the source form; the primed theorem drops them.
-- `_hx`, `_hy` are hypotheses of the source statement; the proof does not use them.
/-- The vertical inversion kernel is absolutely integrable on every vertical line
`Re s = c` with `c > 0`, `c ≠ 1`, for `μ, x, y > 0` (Temme (11.67)–(11.69)). The signs of `x`
and `y` are not needed; see `integrable_marcumVerticalKernel'`. -/
theorem integrable_marcumVerticalKernel {μ x y c : ℝ} (hμ : 0 < μ)
    (_hx : 0 < x) (_hy : 0 < y) (hc : 0 < c) (hc1 : c ≠ 1) :
    Integrable (marcumVerticalKernel μ x y c) :=
  integrable_marcumVerticalKernel' hμ hc hc1

/-- Regularized gamma function tilted by the factor exp(−wt). -/
private def marcumGammaTilt (ν : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  exp (-w * t) * (TauCeti.regularizedGamma ν t : ℂ)

/-- Continuity of the exponentially tilted regularized gamma function. -/
private theorem continuous_marcumGammaTilt (ν : ℝ) (w : ℂ) :
    Continuous (marcumGammaTilt ν w) := by
  have h : Continuous (fun t : ℝ => (TauCeti.regularizedGamma ν t : ℂ)) :=
    continuous_ofReal.comp (TauCeti.continuous_regularizedGamma ν)
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-w * t))).mul h

/-- Exponential majorant for the tilted regularized gamma function. -/
private theorem norm_marcumGammaTilt_le (ν : ℝ) (w : ℂ) (t : ℝ) :
    ‖marcumGammaTilt ν w t‖ ≤ Real.exp (-w.re * t) := by
  have he : ‖exp (-w * (t : ℂ))‖ = Real.exp (-w.re * t) := by rw [norm_exp]; simp
  rw [marcumGammaTilt, norm_mul, he, norm_real, Real.norm_of_nonneg (TauCeti.regularizedGamma_nonneg
    _ _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.regularizedGamma_le_one _ _)

/-- Restricting the tilt to its support leaves it unchanged. -/
private theorem marcumGammaTilt_eq_indicator (ν : ℝ) (w : ℂ) :
    (Ioi (0 : ℝ)).indicator (marcumGammaTilt ν w) = marcumGammaTilt ν w := by
  funext t
  by_cases ht : 0 < t
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), marcumGammaTilt,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (le_of_not_gt ht), ofReal_zero, mul_zero]

/-- Integrability of the tilted gamma function on the positive ray. -/
private theorem integrableOn_marcumGammaTilt (ν : ℝ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (marcumGammaTilt ν w) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 hw).mono'
    (continuous_marcumGammaTilt ν w).aestronglyMeasurable.restrict
    (Eventually.of_forall (norm_marcumGammaTilt_le ν w))

/-- Integrability of the tilted gamma function on the real line. -/
private theorem integrable_marcumGammaTilt (ν : ℝ) {w : ℂ} (hw : 0 < w.re) :
    Integrable (marcumGammaTilt ν w) := by
  rw [← marcumGammaTilt_eq_indicator ν w, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_marcumGammaTilt ν hw

/-- Gamma density multiplied by the exponential tilt. -/
private def marcumGammaTiltDensity (ν : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((ν : ℂ) - 1) * exp (-((w + 1) * t)) / Gamma ν

/-- Integrability of the tilted gamma density on the positive ray. -/
private theorem integrableOn_marcumGammaTiltDensity {ν : ℝ} (hν : 0 < ν)
    {w : ℂ} (hw : 0 < w.re) : IntegrableOn (marcumGammaTiltDensity ν w) (Ioi 0) := by
  have hW : 0 < (w+1).re := by simp; linarith
  have h := integrableOn_exp_neg_mul_smul_cpow_sub_one (s := (ν : ℂ)) (by simpa using hν) hW
  refine (h.div_const (Gamma (ν : ℂ))).norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · unfold marcumGammaTiltDensity
    fun_prop
  · simp only [marcumGammaTiltDensity, norm_div, norm_mul, norm_smul, norm_exp, Real.norm_eq_abs,
      Real.abs_exp]
    have he : (-((w + 1) * (t : ℂ))).re = -((w+1).re) * t := by
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
    rw [he, mul_comm]

/-- Derivative of the tilted regularized gamma function on the positive ray. -/
private theorem hasDerivAt_marcumGammaTilt {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (w : ℂ) :
    HasDerivAt (marcumGammaTilt ν w)
      (marcumGammaTiltDensity ν w t - w * marcumGammaTilt ν w t) t := by
  have hF := (TauCeti.hasDerivAt_regularizedGamma hν ht).ofReal_comp
  have hE := (((hasDerivAt_id t).ofReal_comp).const_mul (-w)).cexp
  refine (show HasDerivAt (marcumGammaTilt ν w) _ t from hE.fun_mul hF).congr_deriv ?_
  simp only [id_eq, ofReal_one, mul_one, marcumGammaTilt, marcumGammaTiltDensity, ofReal_mul,
    ofReal_div, ofReal_exp, ofReal_neg, ofReal_cpow ht.le, ofReal_sub, ofReal_one, ← Gamma_ofReal]
  have hExp : exp (-w * (t : ℂ)) * exp (-t) = exp (-((w + 1) * t)) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    _ = (t : ℂ) ^ ((ν : ℂ) - 1) * (exp (-w * (t : ℂ)) * exp (-t)) / Gamma ν -
        w * (exp (-w * t) * (TauCeti.regularizedGamma ν t : ℂ)) := by ring
    _ = _ := by rw [hExp]

/-- Decay of the tilted regularized gamma function at infinity. -/
private theorem tendsto_marcumGammaTilt {ν : ℝ} {w : ℂ} (hw : 0 < w.re) :
    Tendsto (marcumGammaTilt ν w) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall (norm_marcumGammaTilt_le ν w)) ?_
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hw))

/-- Evaluate the integral of the tilted gamma function. -/
private theorem integral_marcumGammaTilt {ν : ℝ} (hν : 0 < ν) {w : ℂ} (hw : 0 < w.re) :
    (∫ t : ℝ, marcumGammaTilt ν w t) = (w + 1) ^ (-(ν : ℂ)) / w := by
  have hA := integrableOn_marcumGammaTilt ν hw
  have hD := integrableOn_marcumGammaTiltDensity hν hw
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (continuous_marcumGammaTilt ν w).continuousAt.continuousWithinAt
    (fun t ht => hasDerivAt_marcumGammaTilt hν ht w)
    (hD.sub (hA.const_mul w)) (tendsto_marcumGammaTilt hw)
  have he₀ : marcumGammaTilt ν w 0 = 0 := by
    simp [marcumGammaTilt, TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
  rw [he₀, sub_zero, integral_sub hD (hA.const_mul w), integral_const_mul] at hF
  have hD' : (∫ t in Ioi (0 : ℝ), marcumGammaTiltDensity ν w t) = (w + 1) ^ (-(ν : ℂ)) := by
    unfold marcumGammaTiltDensity
    rw [integral_div, integral_cpow_mul_cexp_neg_mul_Ioi (by simpa using hν : 0 < (ν : ℂ).re)
      (by simp; linarith : 0 < (w + 1).re)]
    have hΓ : Gamma (ν : ℂ) ≠ 0 :=
      Gamma_ne_zero (ne_neg_natCast_of_re_pos (by simpa only [ofReal_re] using hν))
    exact mul_div_cancel_left₀ _ hΓ
  have hT : (∫ t : ℝ, marcumGammaTilt ν w t) = ∫ t in Ioi (0 : ℝ), marcumGammaTilt ν w t := by
    rw [← integral_indicator measurableSet_Ioi, marcumGammaTilt_eq_indicator]
  rw [hD'] at hF
  rw [hT]
  exact (eq_div_iff (fun h => hw.ne' (by rw [h, zero_re]))).mpr (by linear_combination -hF)

/-- Vertical integral representation of the regularized gamma function at zero noncentrality. -/
private theorem regularizedGamma_eq_marcumVertical_at_zero {ν y c : ℝ} (hν : 0 < ν)
    (hc : 1 < c) : (TauCeti.regularizedGamma ν y : ℂ) =
      -exp (-(y : ℂ)) / (2 * π) * ∫ t : ℝ, marcumVerticalKernel ν 0 y c t := by
  let f (t : ℝ) := (TauCeti.regularizedGamma ν t : ℂ)
  let d : ℝ := c - 1
  let L (t : ℝ) := marcumLine c t ^ (-(ν : ℂ)) / (marcumLine c t - 1)
  have hc' := zero_lt_one.trans hc
  have hd : 0 < d := sub_pos.mpr hc
  have hD (t : ℝ) : (d : ℂ) + t * I = marcumLine c t - 1 := by
    simp only [d, marcumLine, ofReal_sub, ofReal_one]
    ring
  have hLi : Integrable L := by
    have H := (integrable_marcumVerticalKernel' (x := 0) (y := 0) hν hc' hc.ne').neg
    convert H using 1
    funext t
    simp only [L, Pi.neg_apply, marcumVerticalKernel_def, ← marcumLine_def, ofReal_zero,
      zero_div, zero_mul,
      add_zero, exp_zero, one_mul]
    rw [show marcumLine c t - 1 = -(1 - marcumLine c t) by ring, div_neg]
  have hL (t : ℝ) : L t = ∫ u : ℝ, exp (-((d : ℂ) + t * I) * u) • f u := by
    change L t = ∫ u : ℝ, marcumGammaTilt ν (marcumLine d t) u
    rw [integral_marcumGammaTilt hν (by simpa only [marcumLine_re] using hd)]
    dsimp only [L]
    rw [show marcumLine d t = marcumLine c t - 1 from hD t, sub_add_cancel]
  have hf : ContinuousAt f y :=
    (continuous_ofReal.comp (TauCeti.continuous_regularizedGamma ν)).continuousAt
  have hi := integral_vertical_laplace_eq (c := d) (x := y)
    (show Integrable (marcumGammaTilt ν (d : ℂ)) from
      integrable_marcumGammaTilt ν (w := (d : ℂ)) (by simpa only [ofReal_re] using hd)) hL hLi hf
  have hE : (fun t : ℝ => exp (((d : ℂ) + t * I) * y) • L t) =
      fun t => -exp (-(y : ℂ)) * marcumVerticalKernel ν 0 y c t := by
    funext t
    have he : marcumLine d t * y = (y : ℂ) * marcumLine c t + -(y : ℂ) := by
      rw [marcumLine_def, hD]
      ring
    simp only [L, he, exp_add, smul_eq_mul, marcumVerticalKernel_def, ← marcumLine_def, ofReal_zero,
      zero_div, zero_add]
    rw [show marcumLine c t - 1 = -(1 - marcumLine c t) by ring, div_neg]
    ring
  rw [hE, integral_const_mul, smul_eq_mul] at hi
  change f y = _
  rw [← hi]
  ring

/-- Absorb an order shift into the zero-noncentrality kernel. -/
private theorem marcumVerticalKernel_zero_x_shift {ν y c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    marcumVerticalKernel (ν + n) 0 y c t =
      marcumVerticalKernel ν 0 y c t / (marcumLine c t) ^ n := by
  have hs := slitPlane_ne_zero (marcumLine_slit hc t)
  simp only [marcumVerticalKernel_def, ← marcumLine_def, ofReal_zero, zero_div, zero_add,
    ofReal_add,
    ofReal_natCast, neg_add_rev]
  rw [show -(n : ℂ) + -(ν : ℂ) = -(ν : ℂ) - n by ring,
    cpow_sub _ _ hs, cpow_natCast]
  simp only [div_eq_mul_inv]
  ring

/-- Factor out the exponential in the noncentrality parameter. -/
private theorem marcumVerticalKernel_x_factor (μ x y c t : ℝ) :
    marcumVerticalKernel μ x y c t =
      exp ((x : ℂ) / marcumLine c t) * marcumVerticalKernel μ 0 y c t := by
  simp only [marcumVerticalKernel_def, ← marcumLine_def, ofReal_zero,
    exp_add, div_eq_mul_inv, zero_mul, exp_zero]
  ring

/-- Expand the vertical kernel into shifted zero-noncentrality kernels. -/
private theorem hasSum_marcumVerticalKernels {μ x y c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasSum (fun n : ℕ => (poissonWeight x n : ℂ) * marcumVerticalKernel (μ + n) 0 y c t)
      (exp (-(x : ℂ)) * marcumVerticalKernel μ x y c t) := by
  let s := marcumLine c t
  let K := marcumVerticalKernel μ 0 y c t
  rw [marcumVerticalKernel_x_factor, ← mul_assoc]
  refine (((Complex.hasSum_pow_div_factorial ((x : ℂ) / s)).mul_left
    (exp (-(x : ℂ)))).mul_right K).congr_fun fun n => ?_
  rw [marcumVerticalKernel_zero_x_shift hc]
  simp only [poissonWeight, ofReal_div, ofReal_mul, ofReal_exp, ofReal_neg, ofReal_pow,
    ofReal_natCast, div_pow]
  ring

/-- Summability of the integrated norms in the kernel expansion. -/
private theorem summable_integral_norm_marcumVerticalTerms {μ x y c : ℝ} (hμ : 0 < μ)
    (hx : 0 ≤ x) (hc : 0 < c) (hc1 : c ≠ 1) :
    Summable (fun n : ℕ => ∫ t : ℝ,
      ‖(poissonWeight x n : ℂ) * marcumVerticalKernel (μ + n) 0 y c t‖) := by
  let K := marcumVerticalKernel μ 0 y c
  have hK := (integrable_marcumVerticalKernel' (x := 0) (y := y) hμ hc hc1).norm
  have hi (n : ℕ) : Integrable (fun t : ℝ =>
      ‖(poissonWeight x n : ℂ) * marcumVerticalKernel (μ + n) 0 y c t‖) :=
    ((integrable_marcumVerticalKernel' (x := 0) (y := y)
      (by positivity : 0 < μ + (n : ℝ)) hc hc1).const_mul (poissonWeight x n : ℂ)).norm
  have hh (n : ℕ) (t : ℝ) :
      ‖(poissonWeight x n : ℂ) * marcumVerticalKernel (μ + n) 0 y c t‖ ≤
        (Real.exp (-x) * ((x / c) ^ n / n.factorial)) * ‖K t‖ := by
    rw [marcumVerticalKernel_zero_x_shift hc, norm_mul, norm_real,
      Real.norm_of_nonneg (poissonWeight_nonneg hx n), norm_div, norm_pow]
    have h := pow_le_pow_left₀ hc.le (le_norm_marcumLine (c := c) t) n
    calc
      _ ≤ poissonWeight x n * (‖K t‖ / c ^ n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hc _) h)
          (poissonWeight_nonneg hx n)
      _ = _ := by unfold poissonWeight; rw [div_pow]; ring
  have h := ((Real.summable_pow_div_factorial (x / c)).mul_left (Real.exp (-x))).mul_right
    (∫ t : ℝ, ‖K t‖)
  refine h.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)), ← integral_const_mul]
  exact integral_mono (hi n) (hK.const_mul _) (hh n)

/-- Contour integral for the noncentral chi-squared distribution: for `μ, x > 0`, real `y` and
`c > 1` (the line passes to the right of the pole `s = 1`),
`P_μ(x,y) = -e^{-x-y}/(2π) ∫_{-∞}^{∞} e^{x/s + ys} s^{-μ}/(1 - s) dt` with `s = c + it`
(Temme (11.67)–(11.69)). -/
theorem marcumP_eq_vertical_integral {μ x y c : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hc : 1 < c) :
    (marcumP μ x y : ℂ) = -exp (-(x : ℂ) - y) / (2 * π) *
      ∫ t : ℝ, marcumVerticalKernel μ x y c t := by
  have hc' := zero_lt_one.trans hc
  let T (n : ℕ) (t : ℝ) := (poissonWeight x n : ℂ) * marcumVerticalKernel (μ + n) 0 y c t
  have hI (n : ℕ) : Integrable (T n) :=
    (integrable_marcumVerticalKernel' (x := 0) (y := y)
      (by positivity : 0 < μ + (n : ℝ)) hc' hc.ne').const_mul _
  have hS : Summable (fun n => ∫ t : ℝ, ‖T n t‖) :=
    summable_integral_norm_marcumVerticalTerms hμ hx.le hc' hc.ne'
  have hInter := integral_tsum_of_summable_integral_norm hI hS
  have hSum (t : ℝ) : (∑' n : ℕ, T n t) =
      exp (-(x : ℂ)) * marcumVerticalKernel μ x y c t :=
    (hasSum_marcumVerticalKernels hc' t).tsum_eq
  have hE : (fun t : ℝ => ∑' n : ℕ, T n t) =
      fun t : ℝ => exp (-(x : ℂ)) * marcumVerticalKernel μ x y c t := funext hSum
  rw [hE, integral_const_mul] at hInter
  rw [marcumP_def, ofReal_tsum]
  simp only [ofReal_mul]
  calc
    _ = ∑' n : ℕ, (-exp (-(y : ℂ)) / (2 * π)) * (∫ t : ℝ, T n t) := by
      refine tsum_congr fun n => ?_
      rw [regularizedGamma_eq_marcumVertical_at_zero (by positivity : 0 < μ + (n : ℝ)) hc,
        show (∫ t : ℝ, T n t) = (poissonWeight x n : ℂ) * ∫ t : ℝ,
          marcumVerticalKernel (μ + n) 0 y c t from integral_const_mul _ _]
      ring
    _ = _ := by
      rw [tsum_mul_left, hInter, sub_eq_add_neg, exp_add]
      ring

/-- Signed exponential and power factor in the Marcum contour integrand. -/
private def marcumContourNumerator (μ x y : ℝ) (s : ℂ) : ℂ :=
  -(exp ((x : ℂ) / s + y * s) * s ^ (-(μ : ℂ)))

/-- Separate the numerator and pole of the vertical kernel. -/
private theorem marcumVerticalKernel_eq_contourNumerator (μ x y c t : ℝ) :
    marcumVerticalKernel μ x y c t =
      marcumContourNumerator μ x y (marcumLine c t) / (marcumLine c t - 1) := by
  simp only [marcumVerticalKernel_def, ← marcumLine_def, marcumContourNumerator, neg_div]
  rw [show 1 - marcumLine c t = -(marcumLine c t - 1) by ring, div_neg]

/-- Holomorphy of the contour numerator in the right half-plane. -/
private theorem differentiableOn_marcumContourNumerator (μ x y : ℝ) {c d : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (marcumContourNumerator μ x y) (re ⁻¹' Icc c d) := by
  intro s hs
  have hSlit : s ∈ slitPlane := Or.inl (hc.trans_le hs.1)
  have hI : DifferentiableAt ℂ (fun u : ℂ => u) s := differentiableAt_id
  have hX : DifferentiableAt ℂ (fun _ : ℂ => (x : ℂ)) s := differentiableAt_const _
  have hY : DifferentiableAt ℂ (fun _ : ℂ => (y : ℂ)) s := differentiableAt_const _
  have hE : DifferentiableAt ℂ (fun u : ℂ => (x : ℂ) / u + y * u) s :=
    (hX.div hI (slitPlane_ne_zero hSlit)).add (hY.mul hI)
  have hP : DifferentiableAt ℂ (fun u : ℂ => u ^ (-(μ : ℂ))) s :=
    hI.cpow_const hSlit
  exact ((hE.cexp.mul hP).neg).differentiableWithinAt

/-- Bound the contour integrand along the horizontal edges. -/
private theorem norm_marcumContour_horizontal_le {μ x y c d u t : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hy : 0 ≤ y) (hu : u ∈ Icc c d) (ht : 0 < |t|) :
    ‖marcumContourNumerator μ x y (marcumLine u t) / (marcumLine u t - 1)‖ ≤
      Real.exp (|x| / c + y * d) * |t| ^ (-(μ + 1)) := by
  let s := marcumLine u t
  have hu₀ := hc.trans_le hu.1
  have hS : |t| ≤ ‖s‖ := by simpa only [s, marcumLine_im] using abs_im_le_norm s
  have hD : |t| ≤ ‖s - 1‖ := by
    simpa only [sub_im, one_im, sub_zero, s, marcumLine_im] using abs_im_le_norm (s-1)
  have hE : ‖exp ((x : ℂ) / s + y * s)‖ ≤ Real.exp (|x| / c + y * d) := by
    refine (norm_marcumLine_exp_le hu₀ t).trans (Real.exp_le_exp.mpr ?_)
    exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg x) hc hu.1)
      (mul_le_mul_of_nonneg_left hu.2 hy)
  have hP : ‖s‖ ^ (-μ) ≤ |t| ^ (-μ) :=
    Real.rpow_le_rpow_of_nonpos ht hS (neg_nonpos.mpr hμ.le)
  change ‖marcumContourNumerator μ x y s / (s - 1)‖ ≤ _
  rw [marcumContourNumerator, norm_div, norm_neg, norm_mul, norm_marcumLine_cpow_neg (μ := μ) hu₀ t]
  calc
    _ ≤ Real.exp (|x| / c + y * d) * |t| ^ (-μ) / |t| := by
      exact (div_le_div_of_nonneg_left (by positivity) ht hD).trans'
        (div_le_div_of_nonneg_right (mul_le_mul hE hP (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.exp_pos _).le) (ht.trans_le hD).le)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_sub_one ht.ne']
      congr 2
      ring

/-- The horizontal integrals vanish as the contour height tends to infinity. -/
private theorem tendsto_integral_marcumContour_horizontal {μ x y c d : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hy : 0 ≤ y) (hcd : c ≤ d) {l : Filter ℝ}
    (h : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => ∫ u in c..d,
      marcumContourNumerator μ x y (marcumLine u t) / (marcumLine u t - 1)) l (𝓝 0) := by
  have hTail := ((tendsto_rpow_neg_atTop (show 0 < μ + 1 by linarith)).comp h).const_mul
    (Real.exp (|x| / c + y * d) * |d - c|)
  rw [mul_zero] at hTail
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hTail
  filter_upwards [h.eventually_gt_atTop 0] with t ht
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
    (C := Real.exp (|x| / c + y * d) * |t| ^ (-(μ+1)))
    (f := fun u : ℝ => marcumContourNumerator μ x y (marcumLine u t) / (marcumLine u t - 1))
    (fun u hu => norm_marcumContour_horizontal_le hμ hc hy
      (uIcc_of_le hcd ▸ uIoc_subset_uIcc hu) ht)
  exact H.trans_eq (by simp only [Function.comp_apply]; ring)

/-- Shift the vertical line and account for the pole at one. -/
private theorem integral_marcumVerticalKernel_shift {μ x y c d : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hcl : c < 1) (hd : 1 < d) (hy : 0 ≤ y) :
    (∫ t : ℝ, marcumVerticalKernel μ x y d t) -
      (∫ t : ℝ, marcumVerticalKernel μ x y c t) = -(2 * π * exp ((x : ℂ) + y)) := by
  have hcd := hcl.trans hd
  have hIc := integrable_marcumVerticalKernel' (x := x) (y := y) hμ hc hcl.ne
  have hId := integrable_marcumVerticalKernel' (x := x) (y := y) hμ (zero_lt_one.trans hd) hd.ne'
  change Integrable (fun t : ℝ => marcumVerticalKernel μ x y c t) at hIc
  change Integrable (fun t : ℝ => marcumVerticalKernel μ x y d t) at hId
  simp_rw [marcumVerticalKernel_eq_contourNumerator] at hIc hId
  have H := Complex.BarnesResidue.vertical_shift (p := 1)
    (by simpa only [one_re] using hcl) (by simpa only [one_re] using hd)
    (differentiableOn_marcumContourNumerator μ x y hc) hIc hId
    (tendsto_integral_marcumContour_horizontal hμ hc hy hcd.le tendsto_abs_atTop_atTop)
    (tendsto_integral_marcumContour_horizontal hμ hc hy hcd.le tendsto_abs_atBot_atTop)
  change (∫ t : ℝ, marcumContourNumerator μ x y (marcumLine d t) / (marcumLine d t - 1)) -
    (∫ t : ℝ, marcumContourNumerator μ x y (marcumLine c t) / (marcumLine c t - 1)) =
      2 * (π : ℂ) * marcumContourNumerator μ x y 1 at H
  simp_rw [← marcumVerticalKernel_eq_contourNumerator] at H
  simpa only [marcumContourNumerator, div_one, mul_one, one_cpow, mul_neg] using H

/-- Contour integral for the Marcum function: for `μ, x, y > 0` and `0 < c < 1` (the line
passes to the left of the pole `s = 1`),
`Q_μ(x,y) = e^{-x-y}/(2π) ∫_{-∞}^{∞} e^{x/s + ys} s^{-μ}/(1 - s) dt` with `s = c + it`
(Temme (11.67)–(11.69)). -/
theorem marcumQ_eq_vertical_integral {μ x y c : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hc1 : c < 1) :
    (marcumQ μ x y : ℂ) = exp (-(x : ℂ) - y) / (2 * π) *
      ∫ t : ℝ, marcumVerticalKernel μ x y c t := by
  let A := exp (-(x : ℂ) - y) / (2 * π)
  let L : ℂ := ∫ t : ℝ, marcumVerticalKernel μ x y c t
  let R : ℂ := ∫ t : ℝ, marcumVerticalKernel μ x y 2 t
  have hShift : R - L = -(2 * π * exp ((x : ℂ) + y)) :=
    integral_marcumVerticalKernel_shift hμ hc hc1 (by norm_num) hy.le
  have hP : (marcumP μ x y : ℂ) = -A * R := by
    simpa only [A, R, neg_div] using marcumP_eq_vertical_integral (y := y) hμ hx
      (show 1 < (2 : ℝ) by norm_num)
  have hQ : (marcumQ μ x y : ℂ) = 1 - (marcumP μ x y : ℂ) := by
    exact_mod_cast eq_sub_of_add_eq' (marcumP_add_marcumQ μ hx.le y)
  have hE : A * (2 * π * exp ((x : ℂ) + y)) = 1 := by
    have H : exp (-(x : ℂ) - y) * exp ((x : ℂ) + y) = 1 := by
      rw [← exp_add, show -(x : ℂ) - y + ((x : ℂ) + y) = 0 by ring, exp_zero]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    calc
      _ = (exp (-(x : ℂ) - y) * exp ((x : ℂ) + y)) * ((2 * π) / (2 * π) : ℂ) := by
        unfold A
        ring
      _ = _ := by rw [H, div_self (mul_ne_zero two_ne_zero hπ), mul_one]
  change (marcumQ μ x y : ℂ) = A * L
  rw [hQ, hP]
  linear_combination A * hShift - hE

end DLMF.Statistical
