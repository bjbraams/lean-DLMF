/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaContinuation
import DLMF.IncompleteGamma.Beta
import DLMF.IncompleteGamma.BetaGammaContinuationLocus
import DLMF.IncompleteGamma.BetaGammaContourLevels
import DLMF.IncompleteGamma.BetaRealTransitionCore
import DLMF.IncompleteGamma.GammaInversion
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.LaplaceInversion
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
/-!
# Vertical comparison integrals for the beta-to-gamma deformation

The beta and upper gamma kernels have vertical inversion formulas with a residue
term when the line lies on the opposite side of the pole. The Hankel endpoints and
their images are connected to these vertical lines by segments on which the
integrals tend to zero.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Real Topology

namespace DLMF.Statistical.BetaGammaDeformation

/-- The complex plane with the real axis removed except for the gap `(l,r)`. -/
@[expose] def realGapDomain (l r : ℝ) : Set ℂ :=
  {z | z.im ≠ 0 ∨ z.re ∈ Ioo l r}

/-- The plane with a real gap is open. -/
theorem isOpen_realGapDomain (l r : ℝ) : IsOpen (realGapDomain l r) :=
  (isOpen_ne_fun continuous_im continuous_const).union (isOpen_Ioo.preimage continuous_re)

/-- Each real point in the gap is a star center of the domain. -/
theorem starConvex_realGapDomain {l r c : ℝ} (hc : c ∈ Ioo l r) :
    StarConvex ℝ (c : ℂ) (realGapDomain l r) := by
  intro z hz a b ha hb hab
  by_cases hb₀ : b = 0
  · have ha₁ : a = 1 := by linarith
    simp only [ha₁, hb₀, one_smul, zero_smul, add_zero]
    exact Or.inr (by simpa only [ofReal_re] using hc)
  rcases hz with h | h
  · left
    simpa only [real_smul, add_im, mul_im, ofReal_im, ofReal_re, mul_zero, zero_mul,
      add_zero, zero_add] using mul_ne_zero hb₀ h
  · right
    simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact convex_Ioo l r hc h ha hb hab

/-- The upward vertical line whose real part is `c`. -/
@[expose] def betaVertical (c y : ℝ) : ℂ := c + y * I

/-- The real part along the upward vertical line. -/
@[simp] theorem betaVertical_re (c y : ℝ) : (betaVertical c y).re = c := by simp [betaVertical]

/-- The imaginary part along the upward vertical line. -/
@[simp] theorem betaVertical_im (c y : ℝ) : (betaVertical c y).im = y := by simp [betaVertical]

/-- The real coordinate bounds the norm of every point on the vertical line from below. -/
private theorem le_norm_betaVertical (c y : ℝ) : c ≤ ‖betaVertical c y‖ := by
  simpa only [betaVertical_re] using re_le_norm (betaVertical c y)

/-- The vertical contour lies in the domain with a real gap. -/
private theorem betaVertical_mem_realGapDomain {l r c : ℝ} (hc : c ∈ Ioo l r) (y : ℝ) :
    betaVertical c y ∈ realGapDomain l r := Or.inr (by simpa only [betaVertical_re] using hc)

/-- The constant velocity of the upward vertical line. -/
theorem hasDerivAt_betaVertical (c y : ℝ) : HasDerivAt (betaVertical c) I y := by
  have H := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (c : ℂ)
  simpa only [betaVertical, ofRealCLM_apply, ofReal_one, one_mul] using! H

/-- The straight segment from `z` to `w`, with real parameter in `[0,1]`. -/
@[expose] def betaSegment (z w : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * (w - z)

/-- The left endpoint of the affine segment is its starting point. -/
@[simp] private theorem betaSegment_zero (z w : ℂ) : betaSegment z w 0 = z := by simp [betaSegment]

/-- The right endpoint of the affine segment. -/
@[simp] theorem betaSegment_one (z w : ℂ) : betaSegment z w 1 = w := by simp [betaSegment]

/-- The velocity of the segment is the difference of its endpoints. -/
private theorem hasDerivAt_betaSegment (z w : ℂ) (t : ℝ) :
    HasDerivAt (betaSegment z w) (w - z) t := by
  have H := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
  simpa only [betaSegment, ofRealCLM_apply, ofReal_one, one_mul] using! H

/-- Integrating the derivative of a primitive along an affine segment. -/
theorem integral_mul_betaSegment_eq_sub {P f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hP : ∀ p ∈ U, HasDerivAt P (f p) p) (hF : ContinuousOn f U)
    (hU : MapsTo (betaSegment z w) (Icc 0 1) U) :
    (∫ t in (0 : ℝ)..1, f (betaSegment z w t) * (w - z)) = P w - P z := by
  simpa only [betaSegment_zero, betaSegment_one] using
    integral_mul_deriv_path_eq_sub (a := 0) (b := 1) hP hF
      (by simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hU) (fun t _ =>
        hasDerivAt_betaSegment z w t) continuousOn_const

/-- The affine interpolation of imaginary parts along a segment. -/
theorem betaSegment_im (z w : ℂ) (t : ℝ) :
    (betaSegment z w t).im = (1 - t) * z.im + t * w.im := by
  simp only [betaSegment, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im]
  ring

/-- Real part of a point on the connecting segment. -/
private theorem betaSegment_re (z w : ℂ) (t : ℝ) :
    (betaSegment z w t).re = (1 - t) * z.re + t * w.re := by
  simp only [betaSegment, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re]
  ring

/-- Vertical endpoint of the connector at a height proportional to the radius. -/
private def betaConnectorEndpoint (c d : ℝ) (z : ℂ) : ℂ :=
  betaVertical c (d * ‖z‖)

/-- Length bound for the connecting segment. -/
private theorem norm_betaConnector_length_le {c d : ℝ} (hd : |d| = 1) {z : ℂ} (hc : |c| ≤ ‖z‖) :
    ‖betaConnectorEndpoint c d z - z‖ ≤ 3 * ‖z‖ := by
  have H := norm_sub_le (betaConnectorEndpoint c d z) z
  have H' := norm_add_le (c : ℂ) ((d * ‖z‖ : ℝ) * I)
  change ‖betaConnectorEndpoint c d z‖ ≤ _ at H'
  rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
    abs_mul, hd, one_mul, abs_of_nonneg (norm_nonneg z)] at H'
  linarith

/-- The connector stays in the domain with a real gap. -/
private theorem betaConnector_mem_realGapDomain {l r c d : ℝ} (hd : |d| = 1) {z : ℂ}
    (hz : 0 < d * z.im) :
    MapsTo (betaSegment z (betaConnectorEndpoint c d z)) (Icc 0 1) (realGapDomain l r) := by
  intro t ht
  left
  have hd₂ : d * d = 1 := by nlinarith [sq_abs d, congrArg (· ^ (2 : ℕ)) hd]
  have hZ : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => by
    rw [e, zero_im, mul_zero] at hz
    exact (lt_irrefl 0) hz)
  have he : d * (betaSegment z (betaConnectorEndpoint c d z) t).im =
      (1 - t) * (d * z.im) + t * ‖z‖ := by
    rw [betaSegment_im, betaConnectorEndpoint, betaVertical_im]
    linear_combination t * ‖z‖ * hd₂
  have hPos : 0 < (1 - t) * (d * z.im) + t * ‖z‖ := by
    rcases ht.1.eq_or_lt with h₀ | h₀
    · simpa only [← h₀, sub_zero, one_mul, zero_mul, add_zero] using hz
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz.le) (mul_pos h₀ hZ)
  intro h
  rw [h, mul_zero] at he
  exact hPos.ne' he.symm

/-- Lower bound for the distance of the connector from zero. -/
private theorem norm_betaConnector_point_ge {c d : ℝ} (hd : |d| = 1) {z : ℂ}
    (hz : 0 < d * z.im) (hc : |c| ≤ ‖z‖) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖z‖ / 4 ≤ ‖betaSegment z (betaConnectorEndpoint c d z) t‖ := by
  let w := betaConnectorEndpoint c d z
  let u := betaSegment z w t
  rcases le_or_gt t (1 / 4) with h | h
  · have he : u - z = (t : ℂ) * (w - z) := by simp only [u, betaSegment]; ring
    have H := norm_sub_le u (u-z)
    rw [sub_sub_cancel, he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at H
    have h₀ := mul_le_mul h (norm_betaConnector_length_le hd hc) (norm_nonneg _) (by
      norm_num : (0:ℝ) ≤ 1/4)
    linarith
  · have hd₂ : d * d = 1 := by nlinarith [sq_abs d, congrArg (· ^ (2 : ℕ)) hd]
    have he : d * u.im = (1 - t) * (d * z.im) + t * ‖z‖ := by
      dsimp only [u, w]
      rw [betaSegment_im, betaConnectorEndpoint, betaVertical_im]
      linear_combination t * ‖z‖ * hd₂
    calc
      _ ≤ t * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_right h.le (norm_nonneg z)]
      _ ≤ d * u.im := by rw [he]; linarith [mul_nonneg (sub_nonneg.mpr ht.2) hz.le]
      _ ≤ |d * u.im| := le_abs_self _
      _ = |u.im| := by rw [abs_mul, hd, one_mul]
      _ ≤ _ := abs_im_le_norm _

/-- Limit of a primitive difference along the connector. -/
private theorem tendsto_primitive_connector {f P : ℂ → ℂ} {l r c d α C : ℝ} {K : Filter ℝ}
    {z : ℝ → ℂ} (hd : |d| = 1) (hα : 0 < α) (hC : 0 ≤ C)
    (hF : ContinuousOn f (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (f s) s)
    (hz : Tendsto (fun u => ‖z u‖) K atTop)
    (hIm : ∀ᶠ u in K, 0 < d * (z u).im)
    (hBound : ∀ᶠ u in K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (betaSegment (z u) (betaConnectorEndpoint c d (z u)) t)‖ ≤ C * ‖z u‖ ^ (-(α + 1))) :
    Tendsto (fun u => P (betaConnectorEndpoint c d (z u)) - P (z u)) K (𝓝 0) := by
  have hL := ((tendsto_rpow_neg_atTop hα).comp hz).const_mul (3 * C)
  rw [mul_zero] at hL
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hL
  filter_upwards [hIm, hBound, hz.eventually_ge_atTop (max 1 |c|)] with u hIm hBound hNorm
  let w := betaConnectorEndpoint c d (z u)
  have hR : 0 < ‖z u‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hNorm)
  have hW := norm_betaConnector_length_le hd ((le_max_right (1 : ℝ) |c|).trans hNorm)
  change ‖w - z u‖ ≤ 3 * ‖z u‖ at hW
  rw [← integral_mul_betaSegment_eq_sub hP hF (betaConnector_mem_realGapDomain hd hIm)]
  have he : 3 * C * ‖z u‖ ^ (-α) = (C * ‖z u‖ ^ (-(α + 1))) * (3 * ‖z u‖) := by
    have hPow : ‖z u‖ ^ (-α) = ‖z u‖ ^ (-(α+1)) * ‖z u‖ := by
      rw [← Real.rpow_add_one hR.ne']
      congr 1
      ring
    rw [hPow]
    ring
  change _ ≤ 3 * C * ‖z u‖ ^ (-α)
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (C * ‖z u‖ ^ (-(α + 1))) * (3 * ‖z u‖))
    (fun t ht => ?_)).trans_eq (by norm_num)
  rw [norm_mul]
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
  exact mul_le_mul (hBound t ht') hW (norm_nonneg _) (by positivity)

/-- Limit of the primitive difference on a vertical line. -/
private theorem tendsto_primitive_vertical_difference {f P : ℂ → ℂ} {l r c : ℝ} {K : Filter
  ℝ} [K.IsCountablyGenerated]
    {zL zR : ℝ → ℂ} (hc : c ∈ Ioo l r)
    (hF : ContinuousOn f (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (f s) s)
    (hi : Integrable (fun y : ℝ => f (betaVertical c y) * I))
    (hMinus : Tendsto (fun u => ‖zL u‖) K atTop)
    (hPlus : Tendsto (fun u => ‖zR u‖) K atTop)
    (hL : Tendsto (fun u => P (betaConnectorEndpoint c (-1) (zL u)) - P (zL u)) K (𝓝 0))
    (hR : Tendsto (fun u => P (betaConnectorEndpoint c 1 (zR u)) - P (zR u)) K (𝓝 0)) :
    Tendsto (fun u => P (zR u) - P (zL u)) K (𝓝 (∫ y : ℝ, f (betaVertical c y) * I)) := by
  have HV := intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp hMinus) hPlus
  have h : Tendsto (fun u => P (betaConnectorEndpoint c 1 (zR u)) -
      P (betaConnectorEndpoint c (-1) (zL u))) K (𝓝 (∫ y : ℝ, f (betaVertical c y) * I)) := by
    apply HV.congr
    intro u
    simp only [betaConnectorEndpoint, one_mul, neg_one_mul, Function.comp_apply]
    exact integral_mul_deriv_path_eq_sub hP hF
      (fun y _ => betaVertical_mem_realGapDomain hc y)
      (fun y _ => hasDerivAt_betaVertical c y) continuousOn_const
  have hE := (h.sub hR).add hL
  simp only [sub_zero, add_zero] at hE
  exact hE.congr fun u => by ring

/-- The unnormalized beta inversion integrand, with its simple pole at `x`. -/
@[expose] def betaRawKernel (p q x : ℝ) (s : ℂ) : ℂ :=
  s ^ (-(p : ℂ)) * (1 - s) ^ (-(q : ℂ)) / (s - x)

/-- The unnormalized gamma inversion integrand, with its simple pole at `η`. -/
@[expose] def gammaRawKernel (p q η : ℝ) (s : ℂ) : ℂ :=
  exp ((p : ℂ) * s) * s ^ (-(q : ℂ)) / (s - η)

/-- The factor restoring the beta inversion normalization at its pole. -/
@[expose] def betaRawScale (p q x : ℝ) : ℂ :=
  (x : ℂ) ^ (p : ℂ) * (1 - (x : ℂ)) ^ (q : ℂ)

/-- The factor restoring the gamma inversion normalization at its pole. -/
@[expose] def gammaRawScale (p q η : ℝ) : ℂ :=
  exp (-(p : ℂ) * η) * (η : ℂ) ^ (q : ℂ)

/-- Analyticity of the numerator of the unscaled beta kernel. -/
private theorem analyticAt_betaRawNumerator {p q : ℝ} {s : ℂ}
    (hs : s ∈ slitPlane) (hs' : 1 - s ∈ slitPlane) :
    AnalyticAt ℂ (fun u : ℂ => u ^ (-(p : ℂ)) * (1 - u) ^ (-(q : ℂ))) s :=
  (analyticAt_id.cpow analyticAt_const hs).fun_mul
    ((analyticAt_const.fun_sub analyticAt_id).cpow analyticAt_const hs')

/-- Analyticity of the unscaled beta kernel. -/
private theorem analyticAt_betaRawKernel {p q x : ℝ} {s : ℂ}
    (hs : s ∈ slitPlane) (hs' : 1 - s ∈ slitPlane) (hx : s ≠ (x : ℂ)) :
    AnalyticAt ℂ (betaRawKernel p q x) s :=
  (analyticAt_betaRawNumerator hs hs').fun_div (analyticAt_id.fun_sub analyticAt_const)
    (sub_ne_zero.mpr hx)

/-- Analyticity of the unscaled gamma kernel. -/
private theorem analyticAt_gammaRawKernel {p q η : ℝ} {s : ℂ}
    (hs : s ∈ slitPlane) (hη : s ≠ (η : ℂ)) :
    AnalyticAt ℂ (gammaRawKernel p q η) s :=
  (((analyticAt_const.fun_mul analyticAt_id).cexp').fun_mul
    (analyticAt_id.cpow analyticAt_const hs)).fun_div (analyticAt_id.fun_sub analyticAt_const)
    (sub_ne_zero.mpr hη)

/-- Norm formula for a complex power with negative real exponent. -/
private theorem norm_cpow_neg_real (s : ℂ) (p : ℝ) : ‖s ^ (-(p : ℂ))‖ = ‖s‖ ^ (-p) := by
  rw [← ofReal_neg, norm_cpow_real]

/-- Upper bound on the unscaled beta kernel. -/
private theorem norm_betaRawKernel_le {p q x d : ℝ} {s : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < d) (h₁ : d ≤ ‖s‖) (h₂ : d ≤ ‖1 - s‖) (h₃ : d ≤ ‖s - (x : ℂ)‖) :
    ‖betaRawKernel p q x s‖ ≤ d ^ (-(p + q + 1)) := by
  rw [betaRawKernel, norm_div, norm_mul, norm_cpow_neg_real, norm_cpow_neg_real]
  have ha := Real.rpow_le_rpow_of_nonpos hd h₁ (neg_nonpos.mpr hp)
  have hb := Real.rpow_le_rpow_of_nonpos hd h₂ (neg_nonpos.mpr hq)
  calc
    _ ≤ d ^ (-p) * d ^ (-q) / d := by
      exact ((div_le_div_of_nonneg_right
        (mul_le_mul ha hb (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hd.le _))
        (hd.trans_le h₃).le)).trans (div_le_div_of_nonneg_left (by positivity) hd h₃)
    _ = _ := by
      rw [← Real.rpow_add hd, ← Real.rpow_sub_one hd.ne']
      congr 1
      ring

/-- Upper bound on the unscaled gamma kernel. -/
private theorem norm_gammaRawKernel_le {p q η c d : ℝ} {s : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 0 < d) (hc : s.re ≤ c) (h₁ : d ≤ ‖s‖) (h₂ : d ≤ ‖s - (η : ℂ)‖) :
    ‖gammaRawKernel p q η s‖ ≤ Real.exp (p * c) * d ^ (-(q + 1)) := by
  rw [gammaRawKernel, norm_div, norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, norm_cpow_neg_real]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hp)
  have hP := Real.rpow_le_rpow_of_nonpos hd h₁ (neg_nonpos.mpr hq)
  calc
    _ ≤ Real.exp (p * c) * d ^ (-q) / d := by
      exact (div_le_div_of_nonneg_right
        (mul_le_mul he hP (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
        (hd.trans_le h₂).le).trans (div_le_div_of_nonneg_left (by positivity) hd h₂)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hd.ne']
      congr 2
      ring

/-- Estimate the vertical coordinate norm from its components. -/
private theorem norm_betaVertical_le_of_parts {d y : ℝ} {s : ℂ}
    (hd : 0 ≤ d) (h₁ : d ≤ |s.re|) (h₂ : |s.im| = |y|) :
    ‖betaVertical d y‖ ≤ ‖s‖ := by
  rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq, betaVertical_re, betaVertical_im]
  apply Real.sqrt_le_sqrt
  rw [← sq_abs s.re, ← sq_abs s.im, h₂, sq_abs y]
  gcongr

/-- Integrability of the unscaled beta kernel along a vertical line. -/
private theorem integrable_betaRawKernel_vertical {p q x c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hxc : c ≠ x) :
    Integrable (fun y : ℝ => betaRawKernel p q x (betaVertical c y)) := by
  let d := min c (min (1 - c) |c - x|)
  have hd : 0 < d := lt_min hc.1 (lt_min (sub_pos.mpr hc.2) (abs_pos.mpr (sub_ne_zero.mpr hxc)))
  have h := (Complex.integrable_norm_vertical_rpow (a := p + q + 1) (by linarith) hd).1
  refine h.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (show Measurable (fun y : ℝ => betaRawKernel p q x (betaVertical c y)) from by
      unfold betaRawKernel betaVertical
      fun_prop).aestronglyMeasurable
  · let s := betaVertical c y
    have H₁ : d ≤ |s.re| := by
      simp only [s, betaVertical_re, abs_of_pos hc.1]
      exact min_le_left _ _
    have H₂ : d ≤ |(1 - s).re| := by
      simp only [sub_re, one_re, s, betaVertical_re, abs_of_pos (sub_pos.mpr hc.2)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have H₃ : d ≤ |(s - (x : ℂ)).re| := by
      simp only [sub_re, ofReal_re, s, betaVertical_re]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact norm_betaRawKernel_le hp.le hq.le
      (hd.trans_le (le_norm_betaVertical d y))
      (norm_betaVertical_le_of_parts hd.le H₁ (by simp))
      (norm_betaVertical_le_of_parts hd.le H₂ (by simp))
      (norm_betaVertical_le_of_parts hd.le H₃ (by simp))

/-- Decay of the beta integral along horizontal segments. -/
private theorem tendsto_integral_betaRawKernel_horizontal {p q x c d : ℝ}
    (hp : 0 < p) (hq : 0 < q) {L : Filter ℝ}
    (hL : Tendsto (fun t : ℝ => |t|) L atTop) :
    Tendsto (fun t : ℝ => ∫ y in c..d, betaRawKernel p q x (betaVertical y t)) L (𝓝 0) := by
  have H := ((tendsto_rpow_neg_atTop (show 0 < p + q + 1 by linarith)).comp hL).mul_const |d - c|
  rw [zero_mul] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H
  filter_upwards [hL.eventually_gt_atTop 0] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  exact norm_betaRawKernel_le hp.le hq.le ht
    (by simpa only [betaVertical_im] using abs_im_le_norm (betaVertical u t))
    (by simpa only [sub_im, one_im, betaVertical_im, zero_sub, abs_neg] using
      abs_im_le_norm (1 - betaVertical u t))
    (by simpa only [sub_im, ofReal_im, sub_zero, betaVertical_im] using
      abs_im_le_norm (betaVertical u t - (x : ℂ)))

/-- The beta scaling factor is nonzero. -/
private theorem betaRawScale_ne_zero {p q x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaRawScale p q x ≠ 0 := by
  have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hx₁ : 1 - (x : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hx₀)) (cpow_ne_zero_iff.mpr (Or.inl hx₁))

/-- The beta normalization is the reciprocal of the numerator at the pole. -/
theorem betaRawScale_mul_numerator (p q : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaRawScale p q x * ((x : ℂ) ^ (-(p : ℂ)) * (1 - (x : ℂ)) ^ (-(q : ℂ))) = 1 := by
  rw [betaRawScale, cpow_neg, cpow_neg, ← mul_inv]
  exact mul_inv_cancel₀ (betaRawScale_ne_zero hx)

/-- The beta inversion integral on a vertical line, including the residue when the line
lies left of the pole. -/
theorem regularizedIncompleteBeta_eq_betaRawKernel_vertical {p q x c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hcx : c ≠ x) :
    DLMF.Statistical.regularizedIncompleteBeta p q x =
      (if c < x then 1 else 0) + betaRawScale p q x / (2 * π) *
        ∫ y : ℝ, betaRawKernel p q x (betaVertical c y) := by
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hScale := betaRawScale_ne_zero (p := p) (q := q) hx
  have hRight {d : ℝ} (hdx : x < d) (hd : d < 1) :
      DLMF.Statistical.regularizedIncompleteBeta p q x =
        betaRawScale p q x / (2 * π) * ∫ y : ℝ, betaRawKernel p q x (betaVertical d y) := by
    have hi := integrable_betaRawKernel_vertical hp hq ⟨hx.1.trans hdx, hd⟩ hdx.ne'
    obtain ⟨u, w, hu, hw, huv⟩ :=
      DLMF.Statistical.regularizedIncompleteBeta_mellinBarnes hp hq hx.1 hdx hd
    change u + w = 2 * π * DLMF.Statistical.regularizedIncompleteBeta p q x / betaRawScale
      p q x at huv
    obtain ⟨u', w', hu', hw', huv'⟩ := DLMF.Core.hasIntegralWholeLine_of_integrable hi
    have he : (∫ y : ℝ, betaRawKernel p q x (betaVertical d y)) =
        2 * π * DLMF.Statistical.regularizedIncompleteBeta p q x / betaRawScale p q x := by
      rw [← huv', ← huv, tendsto_nhds_unique hu.tendsto hu'.tendsto,
        tendsto_nhds_unique hw.tendsto hw'.tendsto]
    rw [he]
    field_simp [hπ, hScale]
  rcases lt_or_gt_of_ne hcx with hcx | hcx
  · let d := (x + 1) / 2
    have hxd : x < d := by dsimp only [d]; linarith [hx.2]
    have hd : d < 1 := by dsimp only [d]; linarith [hx.2]
    let φ (s : ℂ) := s ^ (-(p : ℂ)) * (1 - s) ^ (-(q : ℂ))
    have hφ : DifferentiableOn ℂ φ (re ⁻¹' Icc c d) := fun s hs =>
      (analyticAt_betaRawNumerator (Or.inl (hc.1.trans_le hs.1))
        (Or.inl (by rw [sub_re, one_re]; exact sub_pos.mpr (hs.2.trans_lt
          hd)))).differentiableAt.differentiableWithinAt
    have hI := Complex.BarnesResidue.vertical_shift (p := (x : ℂ))
      (by simpa only [ofReal_re] using hcx) (by simpa only [ofReal_re] using hxd) hφ
      (integrable_betaRawKernel_vertical hp hq hc hcx.ne)
      (integrable_betaRawKernel_vertical hp hq ⟨hx.1.trans hxd, hd⟩ hxd.ne')
      (tendsto_integral_betaRawKernel_horizontal hp hq tendsto_abs_atTop_atTop)
      (tendsto_integral_betaRawKernel_horizontal hp hq tendsto_abs_atBot_atTop)
    change (∫ y : ℝ, betaRawKernel p q x (betaVertical d y)) -
      (∫ y : ℝ, betaRawKernel p q x (betaVertical c y)) = (2 * π) * φ (x : ℂ) at hI
    rw [ite_eq_left hcx, hRight hxd hd]
    have H : betaRawScale p q x / (2 * π) *
        ((∫ y : ℝ, betaRawKernel p q x (betaVertical d y)) -
         ∫ y : ℝ, betaRawKernel p q x (betaVertical c y)) = 1 := by
      rw [hI]
      calc
        _ = betaRawScale p q x * φ (x : ℂ) := by field_simp [hπ]
        _ = _ := betaRawScale_mul_numerator p q hx
    linear_combination H
  · rw [ite_eq_right hcx.not_gt, zero_add]
    exact hRight hcx hc.2

/-- The gamma scaling factor is nonzero. -/
private theorem gammaRawScale_ne_zero {p q η : ℝ} (hη : 0 < η) : gammaRawScale p q η ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hη.ne')))

/-- Identify the inversion kernel with the unscaled gamma kernel. -/
private theorem gammaInversionKernel_eq_gammaRawKernel {p q η c : ℝ} (hη : 0 < η) (y : ℝ) :
    DLMF.Confluent.gammaInversionKernel q (p * η) (c / η - 1) (η⁻¹ * y) =
      (η : ℂ) * gammaRawScale p q η * gammaRawKernel p q η (betaVertical c y) := by
  let s := betaVertical c y
  let z : ℂ := ((c / η - 1 : ℝ) : ℂ) + ((η⁻¹ * y : ℝ) : ℂ) * I
  have hη₀ : (η : ℂ) ≠ 0 := ofReal_ne_zero.mpr hη.ne'
  have he : z = s / (η : ℂ) - 1 := by
    simp only [z, s, betaVertical, ofReal_sub, ofReal_one, ofReal_mul, ofReal_inv,
      div_eq_mul_inv]
    ring
  have hZ : 1 + z = s / (η : ℂ) := by rw [he]; ring
  have hZ' : (1 + z) ^ (q : ℂ) = s ^ (q : ℂ) / (η : ℂ) ^ (q : ℂ) := by
    rw [hZ, div_eq_mul_inv, mul_comm, ← ofReal_inv, TauCeti.ofReal_mul_cpow (inv_nonneg.mpr hη.le),
      ← ofReal_cpow (inv_nonneg.mpr hη.le), Real.inv_rpow hη.le, ofReal_inv, ofReal_cpow hη.le,
      div_eq_mul_inv, mul_comm]
  have hE : exp (((p * η : ℝ) : ℂ) * z) = exp (-(p : ℂ) * η) * exp ((p : ℂ) * s) := by
    rw [← exp_add]
    congr 1
    rw [he, ofReal_mul]
    field_simp [hη₀]
    ring
  have hS : z = (s - (η : ℂ)) / (η : ℂ) := by
    rw [sub_div, div_self hη₀, he]
  change exp (((p * η : ℝ) : ℂ) * z) / (z * (1 + z) ^ (q : ℂ)) = _
  rw [hE, hZ']
  rw [hS, gammaRawScale, gammaRawKernel, cpow_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Integrability of the unscaled gamma kernel along a vertical line. -/
private theorem integrable_gammaRawKernel_vertical {p q η c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hη : 0 < η) (hc : 0 < c) (hcη : c ≠ η) :
    Integrable (fun y : ℝ => gammaRawKernel p q η (betaVertical c y)) := by
  let d := c / η - 1
  have hd : -1 < d := by dsimp only [d]; linarith [div_pos hc hη]
  have hd₀ : d ≠ 0 := fun h => hcη ((div_eq_one_iff_eq hη.ne').mp (by
    dsimp only [d] at h
    linarith))
  have hi := DLMF.Confluent.integrable_gammaInversionKernel hq (mul_pos hp hη) hd hd₀
  have H := hi.comp_mul_left' (inv_ne_zero hη.ne')
  have he : (fun y : ℝ => DLMF.Confluent.gammaInversionKernel q (p * η) d (η⁻¹ * y)) =
      fun y : ℝ => ((η : ℂ) * gammaRawScale p q η) * gammaRawKernel p q η (betaVertical c y) :=
    funext (gammaInversionKernel_eq_gammaRawKernel hη)
  rw [he] at H
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_ne_zero
    (ofReal_ne_zero.mpr hη.ne') (gammaRawScale_ne_zero hη))) _).mp H

/-- The upper gamma inversion integral on a vertical line, including the residue when the
line lies right of the pole. -/
theorem regularizedIncompleteGammaQ_eq_gammaRawKernel_vertical {p q η c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hη : 0 < η) (hc : 0 < c) (hcη : c ≠ η) :
    DLMF.Confluent.regularizedIncompleteGammaQ q (p * η) =
      (if η < c then 1 else 0) - gammaRawScale p q η / (2 * π) *
        ∫ y : ℝ, gammaRawKernel p q η (betaVertical c y) := by
  let d := c / η - 1
  let G := DLMF.Confluent.gammaInversionKernel q (p * η) d
  let A := gammaRawScale p q η
  let U : ℂ := ∫ y : ℝ, gammaRawKernel p q η (betaVertical c y)
  have hd : -1 < d := by dsimp only [d]; linarith [div_pos hc hη]
  have hη₀ : (η : ℂ) ≠ 0 := ofReal_ne_zero.mpr hη.ne'
  have H := Measure.integral_comp_inv_mul_left G η
  simp_rw [G, d, gammaInversionKernel_eq_gammaRawKernel hη] at H
  rw [integral_const_mul, abs_of_pos hη, Complex.real_smul] at H
  have hEq : A * U = ∫ y : ℝ, G y := by
    apply mul_left_cancel₀ hη₀
    rw [← mul_assoc]
    exact H
  change _ = (if η < c then 1 else 0) - A / (2 * π) * U
  rw [show A / (2 * π) * U = (2 * π : ℂ)⁻¹ * (A * U) by ring, hEq]
  rw [← ofReal_mul p η]
  rcases lt_or_gt_of_ne hcη with hC | hC
  · have hd₀ : d < 0 := sub_neg.mpr ((div_lt_one hη).mpr hC)
    rw [ite_eq_right hC.not_gt, zero_sub,
      DLMF.Confluent.regularizedIncompleteGammaQ_eq_vertical_integral
      hq (mul_pos hp hη) hd hd₀]
    simp only [G, neg_mul]
  · have hd₀ : 0 < d := sub_pos.mpr ((one_lt_div hη).mpr hC)
    rw [ite_eq_left hC, DLMF.Confluent.regularizedIncompleteGammaQ_def,
      DLMF.Confluent.regularizedGamma_eq_vertical_integral hq (mul_pos hp hη) hd₀]

/-- Rewrite an inverse eighth power under scaling. -/
private theorem scale_inverse_rpow_eighth (v a : ℝ) (hv : 0 ≤ v) :
    (v / 8) ^ (-a) = (8 : ℝ) ^ a * v ^ (-a) := by
  rw [Real.div_rpow hv (by norm_num : (0 : ℝ) ≤ 8), Real.rpow_neg (x := 8) (by norm_num),
    div_inv_eq_mul, mul_comm]

/-- Decay of the beta primitive difference along the connector. -/
private theorem tendsto_betaRawKernel_primitive_connector {p q x l r c d : ℝ}
    {P : ℂ → ℂ} {K : Filter ℝ} {z : ℝ → ℂ} (hp : 0 < p) (hq : 0 < q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hd : |d| = 1)
    (hF : ContinuousOn (betaRawKernel p q x) (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (betaRawKernel p q x s) s)
    (hz : Tendsto (fun u => ‖z u‖) K atTop)
    (hIm : ∀ᶠ u in K, 0 < d * (z u).im) :
    Tendsto (fun u => P (betaConnectorEndpoint c d (z u)) - P (z u)) K (𝓝 0) := by
  apply tendsto_primitive_connector (α := p + q) (C := (8 : ℝ) ^ (p + q + 1))
    hd (add_pos hp hq) (by positivity) hF hP hz hIm
  filter_upwards [hIm, hz.eventually_ge_atTop (max 8 |c|)] with u hI hu
  intro t ht
  let R := ‖z u‖
  let s := betaSegment (z u) (betaConnectorEndpoint c d (z u)) t
  change ‖betaRawKernel p q x s‖ ≤ (8 : ℝ) ^ (p+q+1) * R ^ (-(p+q+1))
  have h8 : 8 ≤ R := (le_max_left _ _).trans hu
  have hC : |c| ≤ R := (le_max_right _ _).trans hu
  have hL : R / 4 ≤ ‖s‖ := norm_betaConnector_point_ge hd hI hC ht
  have h₁ := norm_sub_norm_le s (1 : ℂ)
  have hx' : ‖(x : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le
  have h₂ := norm_sub_norm_le s (x : ℂ)
  rw [norm_one, norm_sub_rev] at h₁
  rw [← scale_inverse_rpow_eighth _ _ (norm_nonneg _)]
  exact norm_betaRawKernel_le hp.le hq.le (by linarith) (by linarith) (by linarith) (by linarith)

/-- Decay of the gamma primitive difference along the connector. -/
private theorem tendsto_gammaRawKernel_primitive_connector {p q η l r c d : ℝ}
    {P : ℂ → ℂ} {K : Filter ℝ} {z : ℝ → ℂ} (hp : 0 < p) (hq : 0 < q)
    (hd : |d| = 1)
    (hF : ContinuousOn (gammaRawKernel p q η) (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (gammaRawKernel p q η s) s)
    (hz : Tendsto (fun u => ‖z u‖) K atTop)
    (hIm : ∀ᶠ u in K, 0 < d * (z u).im) (hRe : ∀ᶠ u in K, (z u).re ≤ c) :
    Tendsto (fun u => P (betaConnectorEndpoint c d (z u)) - P (z u)) K (𝓝 0) := by
  apply tendsto_primitive_connector (α := q) (C := Real.exp (p*c) * (8 : ℝ) ^ (q + 1))
    hd hq (by positivity) hF hP hz hIm
  filter_upwards [hIm, hRe, hz.eventually_ge_atTop (max (8 * (|η| + 1)) |c|)] with u hI hRe hu
  intro t ht
  let R := ‖z u‖
  let s := betaSegment (z u) (betaConnectorEndpoint c d (z u)) t
  change ‖gammaRawKernel p q η s‖ ≤ Real.exp (p*c) * (8 : ℝ) ^ (q+1) * R ^ (-(q+1))
  have h8 : 8 * (|η| + 1) ≤ R := (le_max_left _ _).trans hu
  have hC : |c| ≤ R := (le_max_right _ _).trans hu
  have hL : R / 4 ≤ ‖s‖ := norm_betaConnector_point_ge hd hI hC ht
  have he : s.re ≤ c := by
    simp only [s, betaSegment_re, betaConnectorEndpoint, betaVertical_re]
    calc
      _ ≤ (1 - t) * c + t * c :=
        add_le_add_left (mul_le_mul_of_nonneg_left hRe (sub_nonneg.mpr ht.2)) _
      _ = _ := by ring
  have h₁ := norm_sub_norm_le s (η : ℂ)
  rw [norm_real, Real.norm_eq_abs] at h₁
  have h0 : 0 < R/8 := by linarith [abs_nonneg η]
  have h1 : R/8 ≤ ‖s‖ := by linarith
  have h2 : R/8 ≤ ‖s - (η : ℂ)‖ := by linarith
  rw [mul_assoc, ← scale_inverse_rpow_eighth _ _ (norm_nonneg _)]
  exact norm_gammaRawKernel_le hp.le hq.le h0 he h1 h2

/-- Analyticity of the sinc function used in the contour parametrization. -/
private theorem analyticAt_sinc_beta (θ : ℝ) : AnalyticAt ℝ Real.sinc θ := by
  have he : Real.sinc = dslope Real.sin 0 := by
    funext x
    by_cases h : x = 0
    · simp [h, dslope_same]
    · rw [Real.sinc_of_ne_zero h, dslope_of_ne _ h, slope_def_field, sub_zero, Real.sin_zero,
        sub_zero]
  rw [he]
  exact (show AnalyticAt ℝ Real.sin θ from by fun_prop).dslope 0

/-- The prescribed Hankel parameterization is real analytic on its open interval. -/
theorem analyticAt_betaGammaHankelPoint {μ θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    AnalyticAt ℝ (betaGammaHankelPoint μ) θ := by
  have hA : AnalyticAt ℝ (fun t : ℝ => μ / Real.sinc t) θ :=
    analyticAt_const.fun_div (analyticAt_sinc_beta θ) (Real.sinc_pos (abs_lt.mpr hθ)).ne'
  have hB : AnalyticAt ℝ (fun t : ℝ => (μ / Real.sinc t : ℝ)) θ := hA
  have hC : AnalyticAt ℝ (fun t : ℝ => ((μ / Real.sinc t : ℝ) : ℂ)) θ :=
    (Complex.ofRealCLM.analyticAt _).comp hB
  have hE : AnalyticAt ℂ (fun z : ℂ => exp (I * z)) (θ : ℂ) :=
    (analyticAt_const.fun_mul analyticAt_id).cexp'
  have hE' : AnalyticAt ℝ (fun z : ℂ => exp (I * z)) (θ : ℂ) := hE.restrictScalars
  have hD : AnalyticAt ℝ (fun t : ℝ => exp (I * (t : ℂ))) θ :=
    hE'.comp (Complex.ofRealCLM.analyticAt θ)
  exact hC.fun_mul hD

/-- Parameters sufficiently near the upper end of the contour are positive. -/
theorem eventually_betaHankel_pos :
    ∀ᶠ t : ℝ in 𝓝[<] π, 0 < t ∧ t < π := by
  filter_upwards [(show ∀ᶠ t : ℝ in 𝓝 π, 0 < t from Ioi_mem_nhds Real.pi_pos).filter_mono
    nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht'
  exact ⟨ht, ht'⟩

/-- Endpoint behavior under negation of the Hankel parameter. -/
private theorem tendsto_neg_betaHankel_end :
    Tendsto (fun t : ℝ => -t) (𝓝[<] π) (𝓝[>] (-π)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_neg.tendsto (π : ℝ)).mono_left nhdsWithin_le_nhds,
    eventually_betaHankel_pos.mono fun _ h => neg_lt_neg h.2⟩

/-- Eventual sign after reversing the Hankel parameter. -/
private theorem eventually_betaHankel_neg :
    ∀ᶠ t : ℝ in 𝓝[>] (-π), -π < t ∧ t < 0 := by
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝 (-π), t < 0 from Iio_mem_nhds (neg_neg_of_pos Real.pi_pos)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
  exact ⟨ht, ht'⟩

/-- Cosine bound near the positive Hankel endpoint. -/
private theorem eventually_betaHankel_cos_posEnd :
    ∀ᶠ t : ℝ in 𝓝[<] π, Real.cos t ≤ -1 / 2 := by
  have H := Real.continuous_cos.continuousAt.eventually_lt continuousAt_const
    (by rw [Real.cos_pi]; norm_num : Real.cos π < -1 / 2)
  exact (H.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

/-- Cosine bound near the negative Hankel endpoint. -/
private theorem eventually_betaHankel_cos_negEnd :
    ∀ᶠ t : ℝ in 𝓝[>] (-π), Real.cos t ≤ -1 / 2 := by
  have H := Real.continuous_cos.continuousAt.eventually_lt continuousAt_const
    (by rw [Real.cos_neg, Real.cos_pi]; norm_num : Real.cos (-π) < -1 / 2)
  exact (H.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

/-- The sinc function tends to zero at the positive endpoint. -/
private theorem tendsto_betaHankel_sinc_posEnd :
    Tendsto Real.sinc (𝓝[<] π) (𝓝 0) := by
  have H := Real.continuous_sinc.tendsto π
  rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div] at H
  exact H.mono_left nhdsWithin_le_nhds

/-- The sinc function tends to zero at the negative endpoint. -/
private theorem tendsto_betaHankel_sinc_negEnd :
    Tendsto Real.sinc (𝓝[>] (-π)) (𝓝 0) := by
  have H := Real.continuous_sinc.tendsto (-π)
  rw [Real.sinc_neg, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div] at H
  exact H.mono_left nhdsWithin_le_nhds

/-- Divergence of the Hankel radius at the positive endpoint. -/
private theorem tendsto_betaHankel_norm_posEnd {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t => ‖betaGammaHankelPoint μ t‖) (𝓝[<] π) atTop :=
  tendsto_norm_hankelPoint hμ
    (eventually_betaHankel_pos.mono fun _ h => ⟨(neg_neg_of_pos Real.pi_pos).trans h.1, h.2⟩)
    tendsto_betaHankel_sinc_posEnd

/-- Divergence of the Hankel radius at the negative endpoint. -/
private theorem tendsto_betaHankel_norm_negEnd {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t => ‖betaGammaHankelPoint μ (-t)‖) (𝓝[<] π) atTop := by
  have H := tendsto_norm_hankelPoint hμ
    (eventually_betaHankel_neg.mono fun _ h => ⟨h.1, h.2.trans Real.pi_pos⟩)
    tendsto_betaHankel_sinc_negEnd
  exact H.comp tendsto_neg_betaHankel_end

/-- Divergence of the transformed radius at the positive endpoint. -/
private theorem tendsto_betaMapped_norm_posEnd {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t => ‖betaGammaContinuation μ (betaGammaHankelPoint μ t)‖) (𝓝[<] π) atTop :=
  tendsto_norm_betaGammaContinuation_hankel_atTop hμ
    (eventually_betaHankel_pos.mono fun _ h => ⟨(neg_neg_of_pos Real.pi_pos).trans h.1, h.2⟩)
    tendsto_betaHankel_sinc_posEnd eventually_betaHankel_cos_posEnd

/-- Divergence of the transformed radius at the negative endpoint. -/
private theorem tendsto_betaMapped_norm_negEnd {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t => ‖betaGammaContinuation μ (betaGammaHankelPoint μ (-t))‖) (𝓝[<] π) atTop := by
  have H := tendsto_norm_betaGammaContinuation_hankel_atTop hμ
    (eventually_betaHankel_neg.mono fun _ h => ⟨h.1, h.2.trans Real.pi_pos⟩)
    tendsto_betaHankel_sinc_negEnd eventually_betaHankel_cos_negEnd
  exact H.comp tendsto_neg_betaHankel_end

/-- Estimate the real part near the positive Hankel endpoint. -/
private theorem eventually_betaHankel_re_posEnd {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[<] π, (betaGammaHankelPoint μ t).re ≤ c := by
  filter_upwards [eventually_betaHankel_pos, eventually_betaHankel_cos_posEnd] with t ht hCos
  rw [re_hankelPoint hμ ⟨(neg_neg_of_pos Real.pi_pos).trans ht.1, ht.2⟩]
  exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (hCos.trans (by norm_num))).trans hc.le

/-- Estimate the real part near the negative Hankel endpoint. -/
private theorem eventually_betaHankel_re_negEnd {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[<] π, (betaGammaHankelPoint μ (-t)).re ≤ c := by
  have h : Tendsto (fun t : ℝ => -t) (𝓝[<] π) (𝓝[>] (-π)) := tendsto_neg_betaHankel_end
  have H : ∀ᶠ t in 𝓝[>] (-π), (betaGammaHankelPoint μ t).re ≤ c := by
    filter_upwards [eventually_betaHankel_neg, eventually_betaHankel_cos_negEnd] with t ht hCos
    rw [re_hankelPoint hμ ⟨ht.1, ht.2.trans Real.pi_pos⟩]
    exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (hCos.trans (by norm_num))).trans hc.le
  exact h.eventually H

/-- Sign relations between the Hankel parameters. -/
private theorem betaHankel_parameters_sign {t : ℝ} (ht : 0 < t ∧ t < π) :
    t ∈ Ioo (-π) π ∧ -t ∈ Ioo (-π) π := by
  exact ⟨⟨by linarith [Real.pi_pos, ht.1], ht.2⟩,
    ⟨by linarith [ht.2], by linarith [Real.pi_pos, ht.1]⟩⟩

/-- The endpoint difference on the Hankel path tends to the gamma inversion integral. -/
theorem tendsto_betaHankel_primitive_vertical {p q η l r c μ : ℝ} {P : ℂ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (hη : 0 < η) (hμ : 0 < μ) (hc₀ : 0 < c) (hcη : c ≠ η)
    (hc : c ∈ Ioo l r)
    (hF : ContinuousOn (gammaRawKernel p q η) (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (gammaRawKernel p q η s) s) :
    Tendsto (fun t => P (betaGammaHankelPoint μ t) - P (betaGammaHankelPoint μ (-t)))
      (𝓝[<] π) (𝓝 (∫ y : ℝ, gammaRawKernel p q η (betaVertical c y) * I)) := by
  have hI := (integrable_gammaRawKernel_vertical hp hq hη hc₀ hcη).mul_const I
  apply tendsto_primitive_vertical_difference hc hF hP hI
    (tendsto_betaHankel_norm_negEnd hμ) (tendsto_betaHankel_norm_posEnd hμ)
  · apply tendsto_gammaRawKernel_primitive_connector hp hq (by norm_num) hF hP
      (tendsto_betaHankel_norm_negEnd hμ) ?_ (eventually_betaHankel_re_negEnd hμ hc₀)
    filter_upwards [eventually_betaHankel_pos] with t ht
    rw [hankelPoint_im (betaHankel_parameters_sign ht).2, neg_one_mul, mul_neg, neg_neg]
    exact mul_pos hμ ht.1
  · apply tendsto_gammaRawKernel_primitive_connector hp hq (by norm_num) hF hP
      (tendsto_betaHankel_norm_posEnd hμ) ?_ (eventually_betaHankel_re_posEnd hμ hc₀)
    filter_upwards [eventually_betaHankel_pos] with t ht
    rw [hankelPoint_im (betaHankel_parameters_sign ht).1, one_mul]
    exact mul_pos hμ ht.1

/-- The endpoint difference on the mapped Hankel path tends to the oppositely oriented
beta inversion integral. -/
theorem tendsto_betaMapped_primitive_vertical {p q x l r c μ : ℝ} {P : ℂ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Ioo (0 : ℝ) 1) (hμ : 0 < μ)
    (hc₀ : c ∈ Ioo (0 : ℝ) 1) (hcx : c ≠ x) (hc : c ∈ Ioo l r)
    (hF : ContinuousOn (betaRawKernel p q x) (realGapDomain l r))
    (hP : ∀ s ∈ realGapDomain l r, HasDerivAt P (betaRawKernel p q x s) s) :
    Tendsto (fun t => P (betaGammaContinuation μ (betaGammaHankelPoint μ t)) -
      P (betaGammaContinuation μ (betaGammaHankelPoint μ (-t))))
      (𝓝[<] π) (𝓝 (-(∫ y : ℝ, betaRawKernel p q x (betaVertical c y) * I))) := by
  have hI := (integrable_betaRawKernel_vertical hp hq hc₀ hcx).mul_const I
  have H := tendsto_primitive_vertical_difference hc hF hP hI
    (tendsto_betaMapped_norm_posEnd hμ) (tendsto_betaMapped_norm_negEnd hμ)
    (tendsto_betaRawKernel_primitive_connector hp hq hx (by norm_num) hF hP
      (tendsto_betaMapped_norm_posEnd hμ) (by
        filter_upwards [eventually_betaHankel_pos] with t ht
        rw [neg_one_mul, neg_pos]
        exact (betaGammaContinuation_hankel_im_sign hμ (betaHankel_parameters_sign ht).1).1 ht.1))
    (tendsto_betaRawKernel_primitive_connector hp hq hx (by norm_num) hF hP
      (tendsto_betaMapped_norm_negEnd hμ) (by
        filter_upwards [eventually_betaHankel_pos] with t ht
        rw [one_mul]
        exact (betaGammaContinuation_hankel_im_sign hμ (betaHankel_parameters_sign ht).2).2
          (neg_neg_of_pos ht.1)))
  exact H.neg.congr fun t => by ring

/-- A real gap can contain a chosen inversion abscissa and exclude its pole. -/
theorem exists_realGapDomain {c x b : ℝ} (hc : c ∈ Ioo 0 b) (hx : x ∈ Ioo 0 b)
    (hcx : c ≠ x) :
    ∃ l r, 0 ≤ l ∧ r ≤ b ∧ c ∈ Ioo l r ∧ x ∉ Ioo l r := by
  rcases lt_or_gt_of_ne hcx with h | h
  · exact ⟨0, x, le_rfl, hx.2.le, ⟨hc.1, h⟩, fun h => (lt_irrefl x) h.2⟩
  · exact ⟨x, b, hx.1.le, le_rfl, ⟨h, hc.2⟩, fun h => (lt_irrefl x) h.1⟩

/-- A gap to the right of zero avoids the principal logarithm cut. -/
theorem slitPlane_mem_of_realGap {l r : ℝ} (hl : 0 ≤ l) {s : ℂ}
    (hs : s ∈ realGapDomain l r) : s ∈ slitPlane := by
  rcases hs with h | h
  · exact Or.inr h
  · exact Or.inl (hl.trans_lt h.1)

/-- Reflection about one sends the real gap domain into the slit plane. -/
private theorem one_sub_slitPlane_mem_of_realGap {l r : ℝ} (hr : r ≤ 1) {s : ℂ}
    (hs : s ∈ realGapDomain l r) : 1 - s ∈ slitPlane := by
  rcases hs with h | h
  · exact Or.inr (by simpa only [sub_im, one_im, zero_sub, neg_ne_zero] using h)
  · apply Or.inl
    rw [sub_re, one_re]
    exact sub_pos.mpr (h.2.trans_le hr)

/-- The real-gap domain excludes every real point outside the gap. -/
theorem ne_ofReal_of_realGap {l r x : ℝ} (hx : x ∉ Ioo l r) {s : ℂ}
    (hs : s ∈ realGapDomain l r) : s ≠ (x : ℂ) := by
  rintro rfl
  rcases hs with h | h
  · exact h (ofReal_im _)
  · exact hx (by simpa only [ofReal_re] using h)

/-- The beta kernel is holomorphic on a gap that avoids its logarithm cuts and pole. -/
theorem differentiableOn_betaRawKernel_realGap {p q x l r : ℝ} (hl : 0 ≤ l)
    (hr : r ≤ 1) (hx : x ∉ Ioo l r) :
    DifferentiableOn ℂ (betaRawKernel p q x) (realGapDomain l r) := fun _ hz =>
  (analyticAt_betaRawKernel (slitPlane_mem_of_realGap hl hz)
    (one_sub_slitPlane_mem_of_realGap hr hz) (ne_ofReal_of_realGap hx
      hz)).differentiableAt.differentiableWithinAt

/-- The gamma kernel is holomorphic on a gap that avoids its logarithm cut and pole. -/
theorem differentiableOn_gammaRawKernel_realGap {p q η l r : ℝ} (hl : 0 ≤ l)
    (hη : η ∉ Ioo l r) :
    DifferentiableOn ℂ (gammaRawKernel p q η) (realGapDomain l r) := fun _ hz =>
  (analyticAt_gammaRawKernel (slitPlane_mem_of_realGap hl hz)
    (ne_ofReal_of_realGap hη hz)).differentiableAt.differentiableWithinAt

end DLMF.Statistical.BetaGammaDeformation
