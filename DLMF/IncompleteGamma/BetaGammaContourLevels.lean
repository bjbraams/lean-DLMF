/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaGammaSaddleData
import DLMFMathlib.Topology.Order.AntitoneInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Piecewise

/-!
# Constant-imaginary-part phases on the beta and gamma contours

On the upper Hankel arc the gamma phase is real. The corresponding lower beta
arc is parametrized by the argument of `1 - t`. The real beta phase decreases
strictly from the saddle value to negative infinity. This determines one beta
point at every gamma phase level on that arc. Conjugation gives the other arc.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Real Topology ComplexConjugate

namespace DLMF.Statistical.BetaGammaDeformation

/-- A complex point in polar coordinates. -/
@[expose]
def polarPoint (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)

/-- The real projection of a polar point is radius times cosine. -/
private theorem polarPoint_re (r θ : ℝ) : (polarPoint r θ).re = r * Real.cos θ := by
  simp [polarPoint, Complex.exp_mul_I, Complex.mul_re, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- The imaginary projection of a polar point is radius times sine. -/
private theorem polarPoint_im (r θ : ℝ) : (polarPoint r θ).im = r * Real.sin θ := by
  simp [polarPoint, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- Within the principal argument range the logarithm separates radius and angle. -/
private theorem polarPoint_log {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    Complex.log (polarPoint r θ) = (Real.log r : ℂ) + (θ : ℂ) * I := by
  have him : ((θ : ℂ) * I).im = θ := by simp
  rw [polarPoint, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
    Complex.log_exp (him.symm ▸ hθ.1) (him.symm ▸ hθ.2)]

/-- The Hankel point in polar coordinates. -/
theorem hankelPoint_eq_polar (μ θ : ℝ) :
    betaGammaHankelPoint μ θ = polarPoint (μ / Real.sinc θ) θ := by
  simp only [betaGammaHankelPoint, polarPoint, mul_comm I]

/-- The imaginary part of a Hankel point is linear in its real parameter. -/
theorem hankelPoint_im {μ θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    (betaGammaHankelPoint μ θ).im = μ * θ := by
  rw [hankelPoint_eq_polar, polarPoint_im]
  by_cases h : θ = 0
  · simp [h]
  · have hs : Real.sin θ ≠ 0 := by
      intro h₀
      have h' := (Real.sinc_pos (abs_lt.mpr hθ)).ne'
      rw [Real.sinc_of_ne_zero h, h₀, zero_div] at h'
      contradiction
    rw [Real.sinc_of_ne_zero h]
    field_simp [h, hs]

/-- Conjugating a Hankel point reverses its angular parameter. -/
private theorem hankelPoint_conj (μ θ : ℝ) :
    betaGammaHankelPoint μ (-θ) = conj (betaGammaHankelPoint μ θ) := by
  rw [hankelPoint_eq_polar, hankelPoint_eq_polar]
  simp only [polarPoint, Real.sinc_neg, map_mul, ← Complex.exp_conj, conj_ofReal, conj_I,
    ofReal_neg, mul_neg, neg_mul]

/-- The center of the Hankel curve is the saddle. -/
theorem hankelPoint_zero (μ : ℝ) : betaGammaHankelPoint μ 0 = (μ : ℂ) := by
  rw [hankelPoint_eq_polar]
  simp [polarPoint]

/-- The Hankel curve is continuous between its two ends. -/
theorem continuousOn_hankelPoint (μ : ℝ) :
    ContinuousOn (betaGammaHankelPoint μ) (Ioo (-π) π) := by
  have hn : ∀ θ ∈ Ioo (-π) π, Real.sinc θ ≠ 0 :=
    fun θ hθ => (Real.sinc_pos (abs_lt.mpr hθ)).ne'
  have H := (continuousOn_const.div Real.continuous_sinc.continuousOn hn :
    ContinuousOn (fun θ : ℝ => μ / Real.sinc θ) (Ioo (-π) π))
  simp only [funext (hankelPoint_eq_polar μ), polarPoint]
  exact (Complex.continuous_ofReal.comp_continuousOn H).mul (by fun_prop)

/-- The Hankel curve stays in the principal slit plane. -/
theorem hankelPoint_slitPlane {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    betaGammaHankelPoint μ θ ∈ slitPlane := by
  by_cases h : θ = 0
  · rw [h, hankelPoint_zero]
    exact ofReal_mem_slitPlane.mpr hμ
  · exact Or.inr (by rw [hankelPoint_im hθ]; exact mul_ne_zero hμ.ne' h)

/-- Radius of the beta contour given by a ratio of normalized sines. -/
private def betaContourRadius (μ ψ : ℝ) : ℝ :=
  Real.sinc ψ / ((1 + μ) * Real.sinc ((1 + μ) * ψ))

/-- Radius of the complementary beta coordinate in normalized sine form. -/
private def betaContourComplementRadius (μ ψ : ℝ) : ℝ :=
  μ * Real.sinc (μ * ψ) / ((1 + μ) * Real.sinc ((1 + μ) * ψ))

/-- The point on the lower constant-imaginary-part beta phase arc. -/
def betaContourPoint (μ ψ : ℝ) : ℂ :=
  polarPoint (betaContourRadius μ ψ) (-(μ * ψ))

/-- The real beta phase on the lower contour. -/
def betaContourLevel (μ ψ : ℝ) : ℝ :=
  -Real.log (betaContourRadius μ ψ) - μ * Real.log (betaContourComplementRadius μ ψ)

/-- Off the saddle the radius reduces to a quotient of ordinary sines. -/
private theorem betaContourRadius_eq {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ioo 0 (π / (1 + μ))) :
    betaContourRadius μ ψ = Real.sin ψ / Real.sin ((1 + μ) * ψ) ∧
      betaContourComplementRadius μ ψ = Real.sin (μ * ψ) / Real.sin ((1 + μ) * ψ) := by
  have hb : 0 < 1 + μ := by positivity
  have hψ₀ := hψ.1.ne'
  have hθ : (1 + μ) * ψ ∈ Ioo 0 π :=
    ⟨mul_pos hb hψ.1, by have H := (lt_div_iff₀ hb).mp hψ.2; linarith⟩
  have hS := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have H := Real.sinc_of_ne_zero hθ.1.ne'
  have hP := Real.sinc_of_ne_zero (mul_pos hμ hψ.1).ne'
  rw [betaContourRadius, betaContourComplementRadius, Real.sinc_of_ne_zero hψ₀, H, hP]
  constructor <;> field_simp [hμ.ne', hb.ne', hψ₀, hS]

/-- Both radii are positive on the admissible angular interval. -/
private theorem betaContour_positiveRadii {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ico 0 (π / (1 + μ))) :
    0 < betaContourRadius μ ψ ∧ 0 < betaContourComplementRadius μ ψ := by
  have hb : 0 < 1 + μ := by positivity
  have hθ : (1 + μ) * ψ ∈ Ico 0 π :=
    ⟨mul_nonneg hb.le hψ.1, by have H := (lt_div_iff₀ hb).mp hψ.2; linarith⟩
  have H₀ : ψ ≤ (1 + μ) * ψ := by nlinarith [mul_nonneg hμ.le hψ.1]
  have H₁ : μ * ψ ≤ (1 + μ) * ψ := by linarith [hψ.1]
  have hs : 0 < Real.sinc ψ := Real.sinc_pos (by rw [abs_of_nonneg hψ.1]; linarith [hθ.2])
  have hs₁ : 0 < Real.sinc (μ * ψ) := Real.sinc_pos (by
    rw [abs_of_nonneg (mul_nonneg hμ.le hψ.1)]
    linarith [hθ.2])
  have hS : 0 < Real.sinc ((1 + μ) * ψ) :=
    Real.sinc_pos (by simpa only [abs_of_nonneg hθ.1] using hθ.2)
  exact ⟨div_pos hs (mul_pos hb hS), div_pos (mul_pos hμ hs₁) (mul_pos hb hS)⟩

/-- The complementary point has the prescribed polar coordinates. -/
private theorem betaContourComplement_eq {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ico 0 (π / (1 + μ))) :
    1 - betaContourPoint μ ψ = polarPoint (betaContourComplementRadius μ ψ) ψ := by
  by_cases h₀ : ψ = 0
  · subst ψ
    have hb : (1 + μ : ℝ) ≠ 0 := by positivity
    simp only [betaContourPoint, polarPoint, betaContourRadius, betaContourComplementRadius,
      Real.sinc_zero, ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    rw [← ofReal_one, ← ofReal_sub, ofReal_inj]
    field_simp [hb]
    ring
  have hψ' : ψ ∈ Ioo 0 (π / (1 + μ)) := ⟨lt_of_le_of_ne hψ.1 (Ne.symm h₀), hψ.2⟩
  obtain ⟨hr, hv⟩ := betaContourRadius_eq hμ hψ'
  have hS : Real.sin ((1 + μ) * ψ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (by positivity) hψ'.1)
    (by have h := (lt_div_iff₀ (by positivity : 0 < 1 + μ)).mp hψ.2; linarith)).ne'
  apply sub_eq_iff_eq_add.mpr
  apply Complex.ext
  · simp only [one_re, add_re, betaContourPoint, polarPoint_re, Real.cos_neg, hr, hv]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS, one_mul,
      show (1 + μ) * ψ = ψ + μ * ψ by ring, Real.sin_add]
    ring
  · simp only [one_im, add_im, betaContourPoint, polarPoint_im, Real.sin_neg, hr, hv]
    ring

/-- The beta phase is real on the lower contour. -/
theorem betaContour_phase {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ico 0 (π / (1 + μ))) :
    betaGammaBetaPhase μ (betaContourPoint μ ψ) = (betaContourLevel μ ψ : ℂ) := by
  have hb : 0 < 1 + μ := by positivity
  have H := (lt_div_iff₀ hb).mp hψ.2
  have H₀ := mul_nonneg hμ.le hψ.1
  obtain ⟨hr, hv⟩ := betaContour_positiveRadii hμ hψ
  rw [betaGammaBetaPhase, betaContourComplement_eq hμ hψ, betaContourPoint,
    polarPoint_log hr ⟨by nlinarith [hψ.1], by linarith [Real.pi_pos]⟩,
    polarPoint_log hv ⟨by linarith [hψ.1, Real.pi_pos], by nlinarith [hψ.1]⟩]
  simp only [betaContourLevel, ofReal_sub, ofReal_neg, ofReal_mul]
  ring

/-- Positive interior angles place the beta contour in the lower half-plane. -/
private theorem betaContour_im {μ ψ : ℝ} (hμ : 0 < μ) (hψ : ψ ∈ Ioo 0 (π / (1 + μ))) :
    (betaContourPoint μ ψ).im < 0 := by
  have h := (lt_div_iff₀ (by positivity : 0 < 1 + μ)).mp hψ.2
  have H := (betaContour_positiveRadii hμ ⟨hψ.1.le, hψ.2⟩).1
  rw [betaContourPoint, polarPoint_im, Real.sin_neg]
  exact mul_neg_of_pos_of_neg H (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos hμ hψ.1) (by linarith [hψ.1])))

/-- The contour starts at the real beta saddle. -/
private theorem betaContour_zero (μ : ℝ) :
    betaContourPoint μ 0 = (1 / (1 + μ) : ℂ) := by
  simp only [betaContourPoint, polarPoint, betaContourRadius, mul_zero, Real.sinc_zero, mul_one,
    neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, ofReal_div, ofReal_one, ofReal_add]

/-- The initial phase level equals the saddle constant. -/
private theorem betaContourLevel_zero {μ : ℝ} (hμ : 0 < μ) :
    betaContourLevel μ 0 =
      (betaGammaGammaPhase μ (μ : ℂ)).re + Real.betaGammaPhaseConstant μ := by
  have hb : 0 < 1 + μ := by positivity
  unfold betaContourLevel betaContourRadius betaContourComplementRadius betaGammaGammaPhase
    Real.betaGammaPhaseConstant
  simp only [mul_zero, mul_one, Real.sinc_zero, Real.log_div one_ne_zero hb.ne', Real.log_one,
    Real.log_div hμ.ne' hb.ne', ← Complex.ofReal_log hμ.le, ← ofReal_mul, ← ofReal_sub, ofReal_re]
  ring

/-- The function x cot x decreases strictly between zero and π. -/
private theorem strictAntiOn_angle_mul_cot :
    StrictAntiOn (fun u : ℝ => u * Real.cos u / Real.sin u) (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact (continuous_id.mul Real.continuous_cos).continuousOn.div Real.continuous_sin.continuousOn
      (fun x hx => (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
  intro u hu
  rw [interior_Ioo] at hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hD := ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).div (Real.hasDerivAt_sin u) hs.ne'
  change deriv (id * Real.cos / Real.sin) u < 0
  rw [hD.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs)
  have he := Real.sin_lt (show 0 < 2 * u by linarith [hu.1])
  rw [Real.sin_two_mul] at he
  simp only [id_eq, Pi.mul_apply]
  nlinarith [Real.sin_sq_add_cos_sq u, congrArg (u * ·) (Real.sin_sq_add_cos_sq u)]

/-- On the positive angular interval cosine lies strictly below sinc. -/
private theorem cos_lt_sinc_of_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Real.cos θ < Real.sinc θ := by
  let f (u : ℝ) := Real.sin u - u * Real.cos u
  have hM : StrictMonoOn f (Ico 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (by dsimp only [f]; fun_prop)
    intro u hu
    rw [interior_Ico] at hu
    have H := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u))
    have D : HasDerivAt f (u * Real.sin u) u := H.congr_deriv (by simp only [id_eq]; ring)
    rw [D.deriv]
    exact mul_pos hu.1 (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  have h := hM ⟨le_rfl, Real.pi_pos⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
  simp only [f, Real.sin_zero, zero_mul, sub_zero, sub_pos] at h
  rw [Real.sinc_of_ne_zero hθ.1.ne', lt_div_iff₀ hθ.1]
  linarith

/-- Away from the saddle the real Hankel phase is below the saddle level. -/
private theorem hankelPhase_real_lt {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π)
    (hθ₀ : θ ≠ 0) :
    (betaGammaGammaPhase μ (betaGammaHankelPoint μ θ)).im = 0 ∧
      (betaGammaGammaPhase μ (betaGammaHankelPoint μ θ)).re <
        (betaGammaGammaPhase μ (μ : ℂ)).re := by
  let r := μ / Real.sinc θ
  have hs := Real.sinc_pos (abs_lt.mpr hθ)
  have hr : 0 < r := div_pos hμ hs
  have hlog : Complex.log (betaGammaHankelPoint μ θ) = (Real.log r : ℂ) + (θ : ℂ) * I := by
    rw [hankelPoint_eq_polar, polarPoint_log hr ⟨hθ.1, hθ.2.le⟩]
  constructor
  · rw [betaGammaGammaPhase, hlog]
    simp only [sub_im, hankelPoint_im hθ, mul_im, add_re, add_im, I_re, I_im, ofReal_im, ofReal_re,
      zero_mul, add_zero, zero_add, mul_one, sub_self]
  · have hcos : Real.cos θ < Real.sinc θ := by
      have hh := cos_lt_sinc_of_pos ⟨abs_pos.mpr hθ₀, abs_lt.mpr hθ⟩
      rcases lt_or_gt_of_ne hθ₀ with hp | hp
      · simpa only [abs_of_neg hp, Real.cos_neg, Real.sinc_neg] using hh
      · simpa only [abs_of_pos hp] using hh
    have hrμ : μ ≤ r := by
      dsimp only [r]
      exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hμ.le (Real.sinc_le_one _))
    have hR : (betaGammaHankelPoint μ θ).re < μ := by
      rw [hankelPoint_eq_polar, polarPoint_re]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left hcos hμ
    rw [betaGammaGammaPhase, betaGammaGammaPhase, hlog, ← ofReal_log hμ.le]
    simp only [sub_re, mul_re, add_re, I_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hμ hrμ) hμ.le]

/-- The normalized sine quotient extends continuously to angle zero. -/
private theorem continuousOn_betaContourRadius {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaContourRadius μ) (Ico 0 (π / (1 + μ))) ∧
      ContinuousOn (betaContourComplementRadius μ) (Ico 0 (π / (1 + μ))) := by
  have hD : Continuous (fun ψ : ℝ => (1 + μ) * Real.sinc ((1 + μ) * ψ)) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).const_mul _
  have hn : ∀ ψ ∈ Ico 0 (π / (1 + μ)), (1 + μ) * Real.sinc ((1 + μ) * ψ) ≠ 0 := by
    intro ψ hp
    have hb : 0 < 1 + μ := by positivity
    have h := (lt_div_iff₀ hb).mp hp.2
    exact mul_ne_zero hb.ne' (Real.sinc_pos (by
      rw [abs_of_nonneg (mul_nonneg hb.le hp.1)]
      nlinarith)).ne'
  exact ⟨Real.continuous_sinc.continuousOn.div hD.continuousOn hn,
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).const_mul μ).continuousOn.div
      hD.continuousOn hn⟩

/-- The polar beta contour is continuous through its initial point. -/
private theorem continuousOn_betaContourPoint {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaContourPoint μ) (Ico 0 (π / (1 + μ))) := by
  exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_betaContourRadius hμ).1).mul
    (by fun_prop)

/-- The real phase level varies continuously along the angular interval. -/
private theorem continuousOn_betaContourLevel {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaContourLevel μ) (Ico 0 (π / (1 + μ))) := by
  obtain ⟨hr, hv⟩ := continuousOn_betaContourRadius hμ
  exact (hr.log (fun ψ hψ => (betaContour_positiveRadii hμ hψ).1.ne')).neg.sub
    ((hv.log (fun ψ hψ => (betaContour_positiveRadii hμ hψ).2.ne')).const_mul μ)

/-- The beta phase level is a combination of logarithms of sines. -/
private theorem betaContourLevel_log_sin {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ioo 0 (π / (1 + μ))) :
    betaContourLevel μ ψ = (1 + μ) * Real.log (Real.sin ((1 + μ) * ψ)) -
      Real.log (Real.sin ψ) - μ * Real.log (Real.sin (μ * ψ)) := by
  have hb : 0 < 1 + μ := by positivity
  have h := (lt_div_iff₀ hb).mp hψ.2
  have hs := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by nlinarith [mul_pos hμ hψ.1])
  have ht := Real.sin_pos_of_pos_of_lt_pi (mul_pos hμ hψ.1) (by nlinarith [hψ.1])
  have hu := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hψ.1) (by nlinarith)
  obtain ⟨hr, hv⟩ := betaContourRadius_eq hμ hψ
  rw [betaContourLevel, hr, hv, Real.log_div hs.ne' hu.ne', Real.log_div ht.ne' hu.ne']
  ring

/-- The derivative of the phase level is a weighted cotangent combination. -/
private theorem hasDerivAt_betaContourLevel {μ ψ : ℝ} (hμ : 0 < μ)
    (hψ : ψ ∈ Ioo 0 (π / (1 + μ))) :
    HasDerivAt (betaContourLevel μ)
      ((1 + μ) * ((1 + μ) * Real.cos ((1 + μ) * ψ)) / Real.sin ((1 + μ) * ψ) -
        Real.cos ψ / Real.sin ψ -
        μ * (μ * Real.cos (μ * ψ)) / Real.sin (μ * ψ)) ψ := by
  have hb : 0 < 1 + μ := by positivity
  have h := (lt_div_iff₀ hb).mp hψ.2
  have H (a : ℝ) (ha : 0 < a) (haπ : a * ψ < π) :
      HasDerivAt (fun u => Real.log (Real.sin (a * u)))
        (a * Real.cos (a * ψ) / Real.sin (a * ψ)) ψ := by
    have hd := ((Real.hasDerivAt_sin (a * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul a)).log
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hψ.1) haπ).ne'
    refine (show HasDerivAt _ _ _ from hd).congr_deriv ?_
    simp only [Function.comp_def, div_eq_mul_inv]
    ring
  have hd := (((H (1 + μ) hb (by nlinarith)).const_mul (1 + μ)).sub
    (H 1 zero_lt_one (by nlinarith [hψ.1, mul_pos hμ hψ.1]))).sub
      ((H μ hμ (by nlinarith [hψ.1])).const_mul μ)
  have hD : HasDerivAt (fun u => (1 + μ) * Real.log (Real.sin ((1 + μ) * u)) -
      Real.log (Real.sin u) - μ * Real.log (Real.sin (μ * u)))
      ((1 + μ) * ((1 + μ) * Real.cos ((1 + μ) * ψ) / Real.sin ((1 + μ) * ψ)) -
        Real.cos ψ / Real.sin ψ -
        μ * (μ * Real.cos (μ * ψ) / Real.sin (μ * ψ))) ψ := by
    simpa only [Pi.sub_def, one_mul] using hd
  refine (hD.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hψ.1 hψ.2] with u hu
  exact betaContourLevel_log_sin hμ hu

/-- The beta phase decreases strictly along the lower contour. -/
theorem strictAntiOn_betaContourLevel {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (betaContourLevel μ) (Ico 0 (π / (1 + μ))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (continuousOn_betaContourLevel hμ)
  intro ψ hψ
  rw [interior_Ico] at hψ
  let H (u : ℝ) := u * Real.cos u / Real.sin u
  have hb : 0 < 1 + μ := by positivity
  have h := (lt_div_iff₀ hb).mp hψ.2
  have hP : (1 + μ) * ψ ∈ Ioo 0 π := ⟨mul_pos hb hψ.1, by nlinarith⟩
  have h₁ : H ((1 + μ) * ψ) < H ψ :=
    strictAntiOn_angle_mul_cot ⟨hψ.1, by nlinarith [mul_pos hμ hψ.1]⟩ hP
      (by nlinarith [mul_pos hμ hψ.1])
  have h₂ : H ((1 + μ) * ψ) < H (μ * ψ) :=
    strictAntiOn_angle_mul_cot ⟨mul_pos hμ hψ.1, by nlinarith [hψ.1]⟩ hP
      (by nlinarith [hψ.1])
  have hn : (1 + μ) * H ((1 + μ) * ψ) - H ψ - μ * H (μ * ψ) < 0 := by
    linarith [mul_lt_mul_of_pos_left h₂ hμ]
  have he : ψ * deriv (betaContourLevel μ) ψ =
      (1 + μ) * H ((1 + μ) * ψ) - H ψ - μ * H (μ * ψ) := by
    rw [(hasDerivAt_betaContourLevel hμ hψ).deriv]
    dsimp only [H]
    ring
  exact neg_of_mul_neg_right (he.trans_lt hn) hψ.1.le

/-- The phase level falls to negative infinity at the angular endpoint. -/
private theorem tendsto_betaContourLevel_endpoint {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (betaContourLevel μ) (𝓝[<] (π / (1 + μ))) atBot := by
  let b := π / (1 + μ)
  have hb : 0 < b := div_pos Real.pi_pos (by positivity)
  have he : (1 + μ) * b = π := by dsimp only [b]; field_simp
  have hbp : b < π := by
    dsimp only [b]
    apply (div_lt_iff₀ (by positivity : 0 < 1 + μ)).mpr
    nlinarith [mul_pos hμ Real.pi_pos]
  have hbq : μ * b < π := by nlinarith
  have hnh : ∀ᶠ u in 𝓝[<] b, u ∈ Ioo 0 b := by
    have H : ∀ᶠ u in 𝓝 b, 0 < u := Ioi_mem_nhds hb
    exact (H.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hS : Tendsto (fun u : ℝ => Real.sin ((1 + μ) * u)) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hC : Continuous (fun u : ℝ => Real.sin ((1 + μ) * u)) := by fun_prop
      have ht : Tendsto (fun u : ℝ => Real.sin ((1 + μ) * u)) (𝓝[<] b)
          (𝓝 (Real.sin ((1 + μ) * b))) :=
        hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [he, Real.sin_pi] using ht
    · filter_upwards [hnh] with u hu
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hu.1)
        ((mul_lt_mul_of_pos_left hu.2 (by positivity : 0 < 1 + μ)).trans_eq he)
  have hL := (tendsto_const_mul_atBot_of_pos (by positivity : 0 < 1 + μ)).mpr
    (Real.tendsto_log_nhdsGT_zero.comp hS)
  have hs : ContinuousAt (fun u : ℝ => Real.log (Real.sin u)) b :=
    Real.continuous_sin.continuousAt.log (Real.sin_pos_of_pos_of_lt_pi hb hbp).ne'
  have ht : ContinuousAt (fun u : ℝ => Real.log (Real.sin (μ * u))) b :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.log
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hμ hb) hbq).ne'
  let r (u : ℝ) := Real.log (Real.sin u) + μ * Real.log (Real.sin (μ * u))
  have hR : ContinuousAt r b := hs.add (ht.const_mul μ)
  have hR' : ∀ᶠ u in 𝓝[<] b, r b - 1 < r u :=
    (hR.eventually_const_lt (by linarith : r b - 1 < r b)).filter_mono nhdsWithin_le_nhds
  apply tendsto_atBot.2
  intro y
  filter_upwards [hnh, hR', hL.eventually_le_atBot (y + r b - 1)] with u hu hru hL
  rw [betaContourLevel_log_sin hμ hu]
  dsimp only [r, Function.comp_def] at hru hL
  linarith

/-- The angular interval parametrizes all levels up to the saddle exactly once. -/
private theorem betaContourLevel_bijOn {μ : ℝ} (hμ : 0 < μ) :
    BijOn (betaContourLevel μ) (Ico 0 (π / (1 + μ))) (Iic (betaContourLevel μ 0)) := by
  let b := π / (1 + μ)
  let F := betaContourLevel μ
  have hb : 0 < b := by dsimp only [b]; positivity
  have h₀ : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  have hs := strictAntiOn_betaContourLevel hμ
  refine ⟨fun ψ hψ => hs.antitoneOn h₀ hψ hψ.1, hs.injOn, ?_⟩
  intro y hy
  have hLt : ∀ᶠ u in 𝓝[<] b, F u < y :=
    (tendsto_betaContourLevel_endpoint hμ).eventually_lt_atBot y
  have hN : ∀ᶠ u in 𝓝[<] b, u ∈ Ioo 0 b := by
    have H : ∀ᶠ u in 𝓝 b, 0 < u := Ioi_mem_nhds hb
    exact (H.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨u, hu, hFu⟩ := (hN.and hLt).exists
  have hC : ContinuousOn F (Icc 0 u) :=
    (continuousOn_betaContourLevel hμ).mono (fun x hx => ⟨hx.1, hx.2.trans_lt hu.2⟩)
  obtain ⟨v, hv, hEq⟩ := intermediate_value_Icc' hu.1.le hC
    (show y ∈ Icc (F u) (F 0) from ⟨hFu.le, hy⟩)
  exact ⟨v, ⟨hv.1, hv.2.trans_lt hu.2⟩, hEq⟩

/-- The inverse angular parameter of the beta contour level. -/
private def betaContourParameter (μ y : ℝ) : ℝ :=
  Function.invFunOn (betaContourLevel μ) (Ico 0 (π / (1 + μ))) y

/-- The inverse parameter realizes each level at or below the saddle. -/
private theorem betaContourParameter_spec {μ y : ℝ} (hμ : 0 < μ) (hy : y ≤ betaContourLevel μ 0) :
    betaContourParameter μ y ∈ Ico 0 (π / (1 + μ)) ∧
      betaContourLevel μ (betaContourParameter μ y) = y := by
  exact ⟨(betaContourLevel_bijOn hμ).surjOn.mapsTo_invFunOn hy,
    (betaContourLevel_bijOn hμ).surjOn.rightInvOn_invFunOn hy⟩

/-- The inverse angle varies continuously with the admissible phase level. -/
private theorem continuousOn_betaContourParameter {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaContourParameter μ) (Iic (betaContourLevel μ 0)) :=
  continuousOn_strictAnti_inverse (strictAntiOn_betaContourLevel hμ) (betaContourLevel_bijOn hμ)
    (fun _ hy => (betaContourParameter_spec hμ hy).1)
    (fun _ hy => (betaContourParameter_spec hμ hy).2)

/-- The principal beta phase commutes with conjugation away from both cuts. -/
theorem betaGammaBetaPhase_conj {μ : ℝ} {w : ℂ}
    (hw : w ∈ slitPlane) (hw₁ : 1 - w ∈ slitPlane) :
    betaGammaBetaPhase μ (conj w) = conj (betaGammaBetaPhase μ w) := by
  have ha := (mem_slitPlane_iff_arg.mp hw).1
  have hb := (mem_slitPlane_iff_arg.mp hw₁).1
  rw [betaGammaBetaPhase, betaGammaBetaPhase, map_sub, map_neg, map_mul, conj_ofReal,
    ← log_conj _ ha, ← log_conj _ hb, map_sub, map_one]

/-- The principal gamma phase commutes with conjugation away from its cut. -/
theorem betaGammaGammaPhase_conj {μ : ℝ} {w : ℂ} (hw : w ∈ slitPlane) :
    betaGammaGammaPhase μ (conj w) = conj (betaGammaGammaPhase μ w) := by
  have ha := (mem_slitPlane_iff_arg.mp hw).1
  rw [betaGammaGammaPhase, betaGammaGammaPhase, log_conj _ ha, map_sub, map_mul, conj_ofReal]

/-- Polar reconstruction from norm and principal argument recovers the point. -/
private theorem polarPoint_norm_arg (w : ℂ) : polarPoint ‖w‖ w.arg = w := by
  rw [polarPoint, Complex.exp_mul_I, norm_mul_cos_add_sin_mul_I]

/-- A lower-half-plane point with real beta phase lies on the contour. -/
theorem exists_betaContourPoint_eq_of_im_neg {μ : ℝ} (hμ : 0 < μ) {w : ℂ}
    (hw : w.im < 0) (hphase : (betaGammaBetaPhase μ w).im = 0) :
    ∃ ψ ∈ Ioo 0 (π / (1 + μ)), w = betaContourPoint μ ψ := by
  let ψ := Complex.arg (1 - w)
  let r := ‖w‖
  let v := ‖1 - w‖
  have hvIm : 0 < (1 - w).im := by simp only [sub_im, one_im, zero_sub, neg_pos]; exact hw
  have hr : 0 < r := norm_pos_iff.mpr (by intro h; rw [h, zero_im] at hw; linarith)
  have hψ : 0 < ψ := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hvIm.le) ?_
    intro h
    exact hvIm.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  have hψπ : ψ < π := by
    refine lt_of_le_of_ne (arg_le_pi _) ?_
    exact fun h => hvIm.ne' (Complex.arg_eq_pi_iff.mp h).2
  have ha : w.arg = -(μ * ψ) := by
    rw [betaGammaBetaPhase, sub_im, neg_im, mul_im, ofReal_im, ofReal_re, zero_mul,
      add_zero, log_im, log_im] at hphase
    dsimp only [ψ]
    linarith
  have haπ : μ * ψ < π := by have H := neg_pi_lt_arg w; rw [ha] at H; linarith
  have hW : w = polarPoint r (-(μ * ψ)) := by rw [← ha, polarPoint_norm_arg]
  have hV : 1 - w = polarPoint v ψ := (polarPoint_norm_arg (1 - w)).symm
  have hrEq : r * Real.cos (μ * ψ) + v * Real.cos ψ = 1 := by
    calc
      _ = (polarPoint r (-(μ * ψ)) + polarPoint v ψ).re := by
        simp only [add_re, polarPoint_re, Real.cos_neg]
      _ = _ := by rw [← hW, ← hV, add_sub_cancel, one_re]
  have hImEq : v * Real.sin ψ = r * Real.sin (μ * ψ) := by
    have H := congrArg Complex.im (show polarPoint r (-(μ * ψ)) + polarPoint v ψ = 1 by
      rw [← hW, ← hV, add_sub_cancel])
    simp only [add_im, one_im, polarPoint_im, Real.sin_neg, mul_neg] at H
    linarith
  have hSin : r * Real.sin ((1 + μ) * ψ) = Real.sin ψ := by
    rw [show (1 + μ) * ψ = μ * ψ + ψ by ring, Real.sin_add, mul_add]
    calc
      _ = (v * Real.cos ψ + r * Real.cos (μ * ψ)) * Real.sin ψ := by
        have h := congrArg (· * Real.cos ψ) hImEq
        linear_combination -h
      _ = _ := by rw [add_comm, hrEq, one_mul]
  have hpos : 0 < Real.sin ((1 + μ) * ψ) :=
    pos_of_mul_pos_right (hSin.symm ▸ Real.sin_pos_of_pos_of_lt_pi hψ hψπ) hr.le
  have hβ : (1 + μ) * ψ < π := by
    by_contra! h
    have hβ2 : (1 + μ) * ψ < 2 * π := by linarith
    have hsg : Real.sin ((1 + μ) * ψ - π) ≥ 0 :=
      Real.sin_nonneg_of_mem_Icc ⟨sub_nonneg.mpr h, by linarith [hβ2]⟩
    rw [Real.sin_sub_pi] at hsg
    linarith
  have hψB : ψ ∈ Ioo 0 (π / (1 + μ)) :=
    ⟨hψ, (lt_div_iff₀ (by positivity : 0 < 1 + μ)).mpr (by linarith)⟩
  refine ⟨ψ, hψB, ?_⟩
  rw [hW, betaContourPoint, (betaContourRadius_eq hμ hψB).1,
    (eq_div_iff hpos.ne').mpr hSin]

/-- The real gamma phase level including the beta normalization constant. -/
@[expose]
def hankelPhaseLevel (μ θ : ℝ) : ℝ :=
  (betaGammaGammaPhase μ (betaGammaHankelPoint μ θ)).re + Real.betaGammaPhaseConstant μ

/-- The Hankel level does not exceed the initial beta level. -/
private theorem hankelPhaseLevel_le {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    hankelPhaseLevel μ θ ≤ betaContourLevel μ 0 := by
  rw [betaContourLevel_zero hμ]
  by_cases hz : θ = 0
  · rw [hankelPhaseLevel, hz, hankelPoint_zero]
  · exact add_le_add_left ((hankelPhase_real_lt hμ hθ hz).2.le) _

/-- The full gamma phase level on the Hankel contour is real. -/
theorem hankelPhase_eq {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    betaGammaGammaPhase μ (betaGammaHankelPoint μ θ) + Real.betaGammaPhaseConstant μ =
      (hankelPhaseLevel μ θ : ℂ) := by
  apply Complex.ext
  · simp only [add_re, ofReal_re, hankelPhaseLevel]
  · simp only [add_im, ofReal_im, add_zero]
    by_cases hz : θ = 0
    · rw [hz, hankelPoint_zero, betaGammaGammaPhase, ← ofReal_log hμ.le, ← ofReal_mul,
        ← ofReal_sub, ofReal_im]
    · exact (hankelPhase_real_lt hμ hθ hz).1

/-- The beta point obtained by matching the Hankel level on the lower branch. -/
private def betaMappedHankelPositive (μ θ : ℝ) : ℂ :=
  betaContourPoint μ (betaContourParameter μ (hankelPhaseLevel μ θ))

/-- At angle zero the level matching returns the real saddle. -/
private theorem betaMappedHankelPositive_zero {μ : ℝ} (hμ : 0 < μ) :
    betaMappedHankelPositive μ 0 = (1 / (1 + μ) : ℂ) := by
  have hL : hankelPhaseLevel μ 0 = betaContourLevel μ 0 := by
    rw [hankelPhaseLevel, hankelPoint_zero, betaContourLevel_zero hμ]
  obtain ⟨hψ, hP⟩ := betaContourParameter_spec hμ hL.le
  have hz : (0 : ℝ) ∈ Ico 0 (π / (1 + μ)) := ⟨le_rfl, by positivity⟩
  have h₀ := (strictAntiOn_betaContourLevel hμ).injOn hψ hz (hP.trans hL)
  rw [betaMappedHankelPositive, h₀, betaContour_zero]

/-- Nonzero Hankel angles give lower-half-plane points with the matching beta phase. -/
private theorem betaMappedHankelPositive_spec {μ θ : ℝ} (hμ : 0 < μ)
    (hθ : θ ∈ Ioo (-π) π) (hθ₀ : θ ≠ 0) :
    (betaMappedHankelPositive μ θ).im < 0 ∧
      betaGammaBetaPhase μ (betaMappedHankelPositive μ θ) =
        betaGammaGammaPhase μ (betaGammaHankelPoint μ θ) + Real.betaGammaPhaseConstant μ := by
  have hd : hankelPhaseLevel μ θ < betaContourLevel μ 0 := by
    rw [hankelPhaseLevel, betaContourLevel_zero hμ]
    exact add_lt_add_left (hankelPhase_real_lt hμ hθ hθ₀).2 _
  obtain ⟨hψ, hP⟩ := betaContourParameter_spec hμ hd.le
  have hψ₀ : 0 < betaContourParameter μ (hankelPhaseLevel μ θ) :=
    lt_of_le_of_ne hψ.1 (fun hz => hd.ne (by rw [← hz] at hP; exact hP.symm))
  refine ⟨betaContour_im hμ ⟨hψ₀, hψ.2⟩, ?_⟩
  rw [betaMappedHankelPositive, betaContour_phase hμ hψ, hP, hankelPhase_eq hμ hθ]

/-- The lower-branch level matching varies continuously for angles between minus π and π. -/
private theorem continuousOn_betaMappedHankelPositive {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaMappedHankelPositive μ) (Ioo (-π) π) := by
  have H : ContinuousOn (hankelPhaseLevel μ) (Ioo (-π) π) := by
    have hφ : ContinuousOn (betaGammaGammaPhase μ) slitPlane := fun z hz =>
      ((betaGammaGammaPhase_derivatives hz).1.continuousAt).continuousWithinAt
    have h := hφ.comp (continuousOn_hankelPoint μ) (fun _ hθ => hankelPoint_slitPlane hμ hθ)
    exact (Complex.continuous_re.comp_continuousOn h).add continuousOn_const
  have hp := (continuousOn_betaContourParameter hμ).comp H
    (fun _ hθ => hankelPhaseLevel_le hμ hθ)
  exact (continuousOn_betaContourPoint hμ).comp hp
    (fun _ hθ => (betaContourParameter_spec hμ (hankelPhaseLevel_le hμ hθ)).1)

/-- Beta points matching the gamma phase along the Hankel contour. -/
def betaMappedHankel (μ θ : ℝ) : ℂ :=
  if θ < 0 then conj (betaMappedHankelPositive μ (-θ)) else betaMappedHankelPositive μ θ

/-- The central matched beta point is the beta saddle. -/
theorem betaMappedHankel_zero {μ : ℝ} (hμ : 0 < μ) :
    betaMappedHankel μ 0 = (1 / (1 + μ) : ℂ) := by
  rw [betaMappedHankel, ite_eq_right (lt_irrefl _), betaMappedHankelPositive_zero hμ]

/-- The matched beta contour is continuous through its saddle. -/
theorem continuousOn_betaMappedHankel {μ : ℝ} (hμ : 0 < μ) :
    ContinuousOn (betaMappedHankel μ) (Ioo (-π) π) := by
  have hC := continuousOn_betaMappedHankelPositive hμ
  have hNC := hC.comp continuous_neg.continuousOn
    (fun θ (hθ : θ ∈ Ioo (-π) π) => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  apply ContinuousOn.if
  · intro θ hθ
    have he : θ = 0 := by
      have hh : θ ∈ frontier (Iio (0 : ℝ)) := hθ.2
      simpa only [frontier_Iio, mem_singleton_iff] using hh
    subst θ
    rw [neg_zero, betaMappedHankelPositive_zero hμ]
    simp
  · exact (Complex.continuous_conj.comp_continuousOn hNC).mono inter_subset_left
  · exact hC.mono inter_subset_left

/-- The matched beta point lies off both cuts and satisfies the phase equation. -/
theorem betaMappedHankel_spec {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    betaMappedHankel μ θ ∈ slitPlane ∧ 1 - betaMappedHankel μ θ ∈ slitPlane ∧
      betaGammaBetaPhase μ (betaMappedHankel μ θ) =
        betaGammaGammaPhase μ (betaGammaHankelPoint μ θ) + Real.betaGammaPhaseConstant μ := by
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · have hθ' : -θ ∈ Ioo (-π) π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    obtain ⟨hIm, hEq⟩ := betaMappedHankelPositive_spec hμ hθ' (neg_ne_zero.mpr hneg.ne)
    have hA : betaMappedHankelPositive μ (-θ) ∈ slitPlane := Or.inr hIm.ne
    have hB : 1 - betaMappedHankelPositive μ (-θ) ∈ slitPlane := Or.inr (by simpa only
      [sub_im, one_im, zero_sub, neg_ne_zero] using hIm.ne)
    rw [betaMappedHankel, ite_eq_left hneg]
    refine ⟨Or.inr (by simpa only [conj_im, neg_ne_zero] using hIm.ne),
      Or.inr (by simpa only [conj_im, sub_im, one_im, zero_sub, neg_ne_zero] using hIm.ne), ?_⟩
    rw [betaGammaBetaPhase_conj hA hB, hEq, map_add, conj_ofReal, ← betaGammaGammaPhase_conj
      (hankelPoint_slitPlane hμ hθ'), ← hankelPoint_conj, neg_neg]
  · have h₀ : (0 : ℝ) ∈ Ico 0 (π / (1 + μ)) := ⟨le_rfl, by positivity⟩
    rw [betaMappedHankel_zero hμ]
    have he : (1 / (1 + μ) : ℂ) = ((1 / (1 + μ) : ℝ) : ℂ) := by
      simp only [ofReal_div, ofReal_one, ofReal_add]
    have ha : 0 < (1 : ℝ) / (1 + μ) := by positivity
    have hb : (1 : ℝ) / (1 + μ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨he ▸ ofReal_mem_slitPlane.mpr ha, ?_, ?_⟩
    · rw [he, ← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hb)
    · rw [← betaContour_zero μ, betaContour_phase hμ h₀, hankelPhase_eq hμ hθ,
        hankelPhaseLevel, hankelPoint_zero, betaContourLevel_zero hμ]
  · rw [betaMappedHankel, ite_eq_right hpos.not_gt]
    obtain ⟨hIm, hEq⟩ := betaMappedHankelPositive_spec hμ hθ hpos.ne'
    exact ⟨Or.inr hIm.ne, Or.inr (by simpa only [sub_im, one_im, zero_sub, neg_ne_zero]
      using hIm.ne), hEq⟩

/-- The matched beta point lies on the opposite side of the real axis. -/
theorem betaMappedHankel_im_sign {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ ∈ Ioo (-π) π) :
    (0 < θ → (betaMappedHankel μ θ).im < 0) ∧ (θ < 0 → 0 < (betaMappedHankel μ θ).im) := by
  constructor
  · intro ht
    rw [betaMappedHankel, ite_eq_right ht.not_gt]
    exact (betaMappedHankelPositive_spec hμ hθ ht.ne').1
  · intro ht
    have hθ' : -θ ∈ Ioo (-π) π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [betaMappedHankel, ite_eq_left ht, conj_im, neg_pos]
    exact (betaMappedHankelPositive_spec hμ hθ' (neg_ne_zero.mpr ht.ne)).1

end DLMF.Statistical.BetaGammaDeformation
