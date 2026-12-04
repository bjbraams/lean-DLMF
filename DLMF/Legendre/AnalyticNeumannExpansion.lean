/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Sums
public import DLMFMathlib.Analysis.Complex.Joukowski
import DLMF.Legendre.IntegerSecondKind
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Legendre
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Analytic Heine and Neumann expansions in confocal ellipses

Integer-degree `Q_n` has its full branch outside the focal segment, including
the negative real exterior. Integer-degree parity extends the slit-plane Heine estimate,
including the degenerate inner ellipse. The ellipse path is the affine transform of the
existing canonical Joukowski parametrization. Source: Olver, *Asymptotics and
Special Functions*, Chapter 12, Exercises 13.1–13.2, p. 473.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace DLMF.Legendre

/-- The positively oriented confocal ellipse with foci `-1,1`, parametrized over
`0<=t<=2*pi`, with outer radius `R>1`. Olver, Chapter 12, Exercise 13.2, p. 473. -/
@[expose]
def ellipsePath (R t : ℝ) : ℂ := 2 * Complex.Joukowski.ellipseParametrization R t - 1

/-- The defining affine Joukowski ellipse. -/
theorem ellipsePath_def (R t : ℝ) : ellipsePath R t =
    2 * Complex.Joukowski.ellipseParametrization R t - 1 := rfl

/-- The Legendre coefficient of an analytic function, normalized for the
unweighted interval `[-1,1]`. Olver, Chapter 12, Exercise 13.2, p. 473. -/
@[expose]
def analyticLegendreCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1 / 2) * ∫ x : ℝ in (-1)..1,
    f x * DLMF.OrthogonalPolynomials.legendrePolynomialP n x

/-- The defining interval coefficient. -/
theorem analyticLegendreCoefficient_def (f : ℂ → ℂ) (n : ℕ) :
    analyticLegendreCoefficient f n = ((n : ℂ) + 1 / 2) * ∫ x : ℝ in (-1)..1,
      f x * DLMF.OrthogonalPolynomials.legendrePolynomialP n x := rfl

/-- Heine's expansion on the full exterior branch of integer-degree `Q`,
uniformly on separated closed confocal ellipses. The exterior set is unbounded.
Olver, Chapter 12, Exercise 13.1, p. 473. -/
theorem legendre_heine_uniform_full_exterior {R S : ℝ} (hR : 1 ≤ R) (hRS : R < S) :
    TendstoUniformlyOn (fun N : ℕ => fun p : ℂ × ℂ => ∑ n ∈ Finset.range N,
      (2 * n + 1 : ℂ) * DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1 *
        associatedQ n 0 p.2) (fun p => (p.2 - p.1)⁻¹) atTop
      {p | legendreEllipseRadius p.1 ≤ R + R⁻¹ ∧ S + S⁻¹ ≤ legendreEllipseRadius p.2} := by
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have hinner : 2 ≤ R + R⁻¹ := by
    have he : R + R⁻¹ - 2 = (R - 1) ^ 2 / R := by field_simp; ring
    have hp : 0 ≤ (R - 1) ^ 2 / R := div_nonneg (sq_nonneg _) hR0.le
    linarith
  have hsep : R + R⁻¹ < S + S⁻¹ := by
    have hp : 1 < R * S := by nlinarith
    have hi := inv_lt_one_of_one_lt₀ hp
    have he : S + S⁻¹ - (R + R⁻¹) = (S - R) * (1 - (R * S)⁻¹) := by field_simp; ring
    have hh := mul_pos (sub_pos.mpr hRS) (sub_pos.mpr hi)
    linarith
  let M := ((R + R⁻¹) + (S + S⁻¹)) / 2
  have hM : 2 < M := by dsimp only [M]; linarith
  have hRM : R + R⁻¹ ≤ M := by dsimp only [M]; linarith
  have hMS : M < S + S⁻¹ := by dsimp only [M]; linarith
  have hu := legendre_heine_uniform (R₁ := S + S⁻¹) hM hMS
  have hnegE (z : ℂ) : legendreEllipseRadius (-z) = legendreEllipseRadius z := by
    dsimp only [legendreEllipseRadius]
    rw [show -z - 1 = -(z + 1) by ring, show -z + 1 = -(z - 1) by ring,
      norm_neg, norm_neg]
    exact add_comm _ _
  have hP (n : ℕ) (z : ℂ) :
      DLMF.OrthogonalPolynomials.legendrePolynomialP n (-z) = (-1 : ℂ) ^ n *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n z := by
    simpa only [DLMF.OrthogonalPolynomials.legendrePolynomialP] using
      DLMF.OrthogonalPolynomials.jacobi_reflection (by norm_num) (by norm_num) n z
  have hQ (n : ℕ) (z : ℂ) : associatedQ n 0 (-z) = (-1 : ℂ) ^ (n + 1) * associatedQ n 0 z := by
    simp only [associatedQ_zero_order, legendreQ_nat_neg]
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with N hN p hp
  by_cases hs : p.2 - 1 ∈ slitPlane
  · have ht := hN (p.2, p.1) ⟨hs, hp.2, hp.1.trans hRM⟩
    simpa only [Prod.fst, Prod.snd, one_div, mul_comm, mul_left_comm, mul_assoc] using ht
  · have hneg : -p.2 - 1 ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hs
      push Not at hs
      left
      have hylt : p.2.re < -1 := by
        by_contra hn
        have he : (p.2.re : ℂ) = p.2 := by apply Complex.ext <;> simp [hs.2]
        have hE : legendreEllipseRadius p.2 = 2 := by
          rw [← he]
          dsimp only [legendreEllipseRadius]
          rw [show (p.2.re : ℂ) - 1 = ((p.2.re - 1 : ℝ) : ℂ) from
            (Complex.ofReal_sub _ _).symm,
            show (p.2.re : ℂ) + 1 = ((p.2.re + 1 : ℝ) : ℂ) from
              (Complex.ofReal_add _ _).symm,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonpos (by linarith : p.2.re - 1 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ p.2.re + 1)]
          ring
        linarith [hp.2]
      simp only [sub_re, neg_re, one_re]
      linarith
    have ht := hN (-p.2, -p.1) ⟨hneg, by simpa only [hnegE] using hp.2,
      by simpa only [hnegE] using hp.1.trans hRM⟩
    have hsum : (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) * associatedQ n 0 (-p.2) *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n (-p.1)) =
        -(∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
          DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1 * associatedQ n 0 p.2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [hQ, hP, pow_succ]
      have hpw : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination -((2 * n + 1 : ℂ) * associatedQ n 0 p.2 *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n p.1) * hpw
    have hkernel : (1 : ℂ) / (-p.2 - -p.1) = -(p.2 - p.1)⁻¹ := by
      rw [show -p.2 - -p.1 = -(p.2 - p.1) by ring, one_div, inv_neg]
    dsimp only [Prod.fst, Prod.snd] at ht
    rw [hsum, hkernel, dist_neg_neg] at ht
    exact ht

open MeasureTheory TauCeti TauCeti.Contour

/-- The sum of the signed axis radii increases for radii at least one. -/
private theorem legendreEllipse_sum_lt {r s : ℝ} (hr : 1 ≤ r) (hrs : r < s) :
    r + r⁻¹ < s + s⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := hr0.trans hrs
  have hp : 1 < r * s := by nlinarith
  have hi := inv_lt_one_of_one_lt₀ hp
  have h : s + s⁻¹ - (r + r⁻¹) = (s - r) * (1 - (r * s)⁻¹) := by
    field_simp
    ring
  linarith [mul_pos (sub_pos.mpr hrs) (sub_pos.mpr hi)]

/-- The sum of the distances to the foci defines a convex sublevel set. -/
private theorem convex_legendreEllipse_sublevel (s : ℝ) :
    Convex ℝ {z : ℂ | legendreEllipseRadius z < s} := by
  have hc (c : ℂ) : ConvexOn ℝ (univ : Set ℂ) (fun z : ℂ => ‖z + c‖) := by
    simpa only [preimage_univ, Function.comp_def]
      using (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℂ))).translate_left c
  simpa only [mem_univ, true_and, Pi.add_apply, legendreEllipseRadius, sub_eq_add_neg]
    using ((hc (-1)).add (hc 1)).convex_lt s

/-- The confocal ellipse as the sum of two oppositely rotating circles. -/
private theorem ellipsePath_exp (r t : ℝ) :
    ellipsePath r t = -(r : ℂ) / 2 * exp ((t : ℂ) * I) -
      (r : ℂ)⁻¹ / 2 * exp (-(t : ℂ) * I) := by
  rw [ellipsePath_def, Complex.Joukowski.ellipseParametrization_def, ofReal_inv]
  ring

/-- The ellipse path has constant sum of distances to the foci. -/
private theorem legendreEllipseRadius_ellipsePath {r t : ℝ} (hr : 1 < r)
    (ht : t ∈ Icc 0 (2 * π)) :
    legendreEllipseRadius (ellipsePath r t) = r + r⁻¹ := by
  let w := Complex.Joukowski.ellipseParametrization r t
  have h := (Complex.Joukowski.exists_ellipseParametrization_iff hr w).mp ⟨t, ht, rfl⟩
  rw [ellipsePath_def]
  change ‖2 * w - 1 - 1‖ + ‖2 * w - 1 + 1‖ = _
  rw [show (2 : ℂ) * w - 1 - 1 = 2 * (w - 1) by ring, sub_add_cancel,
    norm_mul, norm_mul]
  norm_num
  linarith

/-- Shrink the negative-frequency component of the confocal ellipse to zero. -/
private def ellipsePathDeformation (r u t : ℝ) : ℂ :=
  -(r : ℂ) / 2 * exp ((t : ℂ) * I) - (u : ℂ) * ((r : ℂ)⁻¹ / 2) * exp (-(t : ℂ) * I)

/-- Each contour in the ellipse deformation is smooth. -/
private theorem contDiff_ellipsePathDeformation (r u : ℝ) :
    ContDiff ℝ ⊤ (ellipsePathDeformation r u) := by
  have hc : ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ ⊤ (fun _ : ℝ => I) := contDiff_const
  exact (contDiff_const.mul (hc.mul hi).cexp).sub
    (contDiff_const.mul (hc.neg.mul hi).cexp)

/-- The confocal ellipse path is smooth. -/
private theorem contDiff_ellipsePath (r : ℝ) : ContDiff ℝ ⊤ (ellipsePath r) := by
  have he : ellipsePath r = ellipsePathDeformation r 1 := by
    funext t
    rw [ellipsePath_exp, ellipsePathDeformation, ofReal_one, one_mul]
  rw [he]
  exact contDiff_ellipsePathDeformation r 1

/-- The confocal ellipse closes after a full turn. -/
private theorem ellipsePath_closed (r : ℝ) : ellipsePath r 0 = ellipsePath r (2 * π) := by
  rw [ellipsePath_exp, ellipsePath_exp]
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, ofReal_mul, ofReal_ofNat, neg_mul,
    exp_neg, exp_two_pi_mul_I, inv_one]

/-- The ellipse winds once about the origin by deformation to a circle. -/
private theorem windingNumber_ellipsePath_center {r : ℝ} (hr : 1 < r) :
    windingNumber (ellipsePath r) 0 (2 * π) 0 = 1 := by
  have hr0 : 0 < r := by linarith
  let H := ellipsePathDeformation r
  have hc : ContinuousOn (Function.uncurry H) ((Icc 0 1) ×ˢ uIcc 0 (2 * π)) := by
    change ContinuousOn (fun p : ℝ × ℝ =>
      -(r : ℂ) / 2 * exp ((p.2 : ℂ) * I) -
        (p.1 : ℂ) * ((r : ℂ)⁻¹ / 2) * exp (-(p.2 : ℂ) * I)) _
    fun_prop
  have hpw (u : ℝ) : IsPiecewiseC1On (H u) 0 (2 * π) :=
    .of_contDiffOn ((contDiff_ellipsePathDeformation r u).of_le le_top).contDiffOn
  have hcl (u : ℝ) : H u 0 = H u (2 * π) := by
    simp only [H, ellipsePathDeformation, ofReal_zero, zero_mul, exp_zero, ofReal_mul, ofReal_ofNat,
      neg_mul, exp_neg, exp_two_pi_mul_I, inv_one]
  have hav (u : ℝ) (hu : u ∈ Icc 0 1) (t : ℝ) : H u t ≠ 0 := by
    intro ht
    have Hnorm := congrArg norm (sub_eq_zero.mp ht)
    simp only [norm_mul, norm_div, norm_neg, norm_inv, norm_exp_ofReal_mul_I, mul_one,
      neg_mul, exp_neg, norm_inv, inv_one, norm_real, Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg hu.1, norm_ofNat] at Hnorm
    have hu' := mul_le_mul_of_nonneg_right hu.2 (inv_nonneg.mpr hr0.le)
    linarith [inv_lt_one_of_one_lt₀ hr]
  have he := windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc hc
    (fun u _ => hpw u) (fun u _ => hcl u) (fun u hu t _ => hav u hu t)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have h1 : H 1 = ellipsePath r := by
    funext t
    simp only [H, ellipsePathDeformation, ellipsePath_exp, ofReal_one, one_mul]
  have h0 : H 0 = circleMap 0 (-r / 2) := by
    funext t
    simp only [H, ellipsePathDeformation, ofReal_zero, zero_mul, sub_zero, circleMap,
      zero_add, ofReal_div, ofReal_neg, ofReal_ofNat]
  rw [h1, h0, windingNumber_circleMap_center_eq_one
    (div_ne_zero (neg_ne_zero.mpr hr0.ne') two_ne_zero)] at he
  exact he

/-- The ellipse winds once about each point of its convex interior. -/
private theorem windingNumber_ellipsePath {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : legendreEllipseRadius z < r + r⁻¹) :
    windingNumber (ellipsePath r) 0 (2 * π) z = 1 := by
  have hT : 0 ≤ 2 * π := by positivity
  let U := {z : ℂ | legendreEllipseRadius z < r + r⁻¹}
  have hU : IsPreconnected U := (convex_legendreEllipse_sublevel _).isPreconnected
  have hsub : U ⊆ (ellipsePath r '' uIcc 0 (2 * π))ᶜ := by
    rintro z hz ⟨t, ht, rfl⟩
    rw [uIcc_of_le hT] at ht
    exact (ne_of_lt hz) (legendreEllipseRadius_ellipsePath hr ht)
  have h0 : (0 : ℂ) ∈ U := by
    have h := legendreEllipse_sum_lt (r := 1) le_rfl hr
    simpa [U, legendreEllipseRadius] using h
  have hC : IsPiecewiseC1On (ellipsePath r) 0 (2 * π) :=
    .of_contDiffOn ((contDiff_ellipsePath r).of_le le_top).contDiffOn
  exact (hC.windingNumber_eq_of_mem_connectedComponentIn (ellipsePath_closed r)
    (hU.subset_connectedComponentIn h0 hsub hz)).trans (windingNumber_ellipsePath_center hr)

/-- Cauchy’s integral formula along an intermediate confocal ellipse. -/
private theorem cauchy_integral_ellipsePath {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) {z : ℂ}
    (hz : legendreEllipseRadius z < r + r⁻¹) :
    ∫ t : ℝ in 0..(2 * π),
        deriv (ellipsePath r) t * (f (ellipsePath r t) / (ellipsePath r t - z)) =
      2 * π * I * f z := by
  let U := {z : ℂ | legendreEllipseRadius z < R + R⁻¹}
  have hcv : Convex ℝ U := convex_legendreEllipse_sublevel _
  have hcont : Continuous legendreEllipseRadius := by
    rw [show legendreEllipseRadius = fun z : ℂ => ‖z - 1‖ + ‖z + 1‖ from
      funext legendreEllipseRadius_def]
    fun_prop
  have hopen : IsOpen U := isOpen_lt hcont continuous_const
  have hT : 0 ≤ 2 * π := by positivity
  have hC : IsPiecewiseC1On (ellipsePath r) 0 (2 * π) :=
    .of_contDiffOn ((contDiff_ellipsePath r).of_le le_top).contDiffOn
  have hγ (t : ℝ) (ht : t ∈ uIcc 0 (2 * π)) :
      legendreEllipseRadius (ellipsePath r t) = r + r⁻¹ := by
    rw [uIcc_of_le hT] at ht
    exact legendreEllipseRadius_ellipsePath hr ht
  have hU (t : ℝ) (ht : t ∈ uIcc 0 (2 * π)) : ellipsePath r t ∈ U :=
    (hγ t ht).trans_lt (legendreEllipse_sum_lt hr.le hrR)
  have havoid (t : ℝ) (ht : t ∈ uIcc 0 (2 * π)) : ellipsePath r t ≠ z := by
    intro he
    exact (ne_of_lt hz) (he ▸ hγ t ht)
  have h0 : (0 : ℂ) ∈ U := by
    have h := legendreEllipse_sum_lt (r := 1) le_rfl hR
    simpa [U, legendreEllipseRadius] using h
  have H := cauchyIntegralFormula_starConvex (hcv.starConvex h0) hopen
    hf.differentiableOn hC hU (ellipsePath_closed r) havoid
  simpa only [smul_eq_mul, windingNumber_ellipsePath hr hz, mul_one] using H

/-- The sum of the two focal distances is two on the focal segment. -/
private theorem legendreEllipseRadius_ofReal {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    legendreEllipseRadius (x : ℂ) = 2 := by
  rw [legendreEllipseRadius_def,
    show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (by linarith [hx.1])]
  ring

/-- A nondegenerate confocal ellipse avoids the entire focal segment. -/
private theorem ellipsePath_ne_ofReal {r t x : ℝ} (hr : 1 < r)
    (ht : t ∈ Icc 0 (2 * π)) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ellipsePath r t ≠ (x : ℂ) := by
  have h2 : (2 : ℝ) < r + r⁻¹ := by
    simpa only [inv_one, one_add_one_eq_two] using legendreEllipse_sum_lt (r := 1) le_rfl hr
  intro he
  have H := legendreEllipseRadius_ellipsePath hr ht
  rw [he, legendreEllipseRadius_ofReal hx] at H
  exact h2.ne H

/-- Fubini applies to the weighted Neumann kernel on the compact product. -/
private theorem integral_neumann_kernel_swap {f : ℂ → ℂ} {R r : ℝ}
    (hr : 1 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) (n : ℕ) :
    let F (t x : ℝ) := f (ellipsePath r t) *
      DLMF.OrthogonalPolynomials.legendrePolynomialP n x / (ellipsePath r t - (x : ℂ)) *
      deriv (ellipsePath r) t
    (∫ t in (0 : ℝ)..(2 * π), ∫ x in (-1 : ℝ)..1, F t x) =
      ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..(2 * π), F t x := by
  let T := 2 * π
  let γ := ellipsePath r
  let P (x : ℝ) := DLMF.OrthogonalPolynomials.legendrePolynomialP n x
  let K := Icc (0 : ℝ) T
  let J := Icc (-1 : ℝ) 1
  let U := {z : ℂ | legendreEllipseRadius z < R + R⁻¹}
  let F (t x : ℝ) := f (γ t) * P x / (γ t - (x : ℂ)) * deriv γ t
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγU : MapsTo γ K U :=
    fun t ht => (legendreEllipseRadius_ellipsePath hr ht).trans_lt
      (legendreEllipse_sum_lt hr.le hrR)
  have hγc := (contDiff_ellipsePath r).continuous
  have hfg : ContinuousOn (fun t => f (γ t)) K := hf.continuousOn.comp hγc.continuousOn hγU
  have hP := DLMF.OrthogonalPolynomials.continuous_legendrePolynomialP_ofReal n
  have hdγ := (contDiff_ellipsePath r).continuous_deriv le_top
  have hprod : ContinuousOn (Function.uncurry F) (K ×ˢ J) := by
    dsimp only [F, Function.uncurry]
    have hp : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (K ×ˢ J) K := fun _ hz => hz.1
    refine (((hfg.comp continuous_fst.continuousOn hp).mul
      (hP.comp continuous_snd).continuousOn).div ?_ ?_).mul
      (hdγ.comp continuous_fst).continuousOn
    · exact ((hγc.comp continuous_fst).sub (continuous_ofReal.comp continuous_snd)).continuousOn
    · intro p hp
      exact sub_ne_zero.mpr (ellipsePath_ne_ofReal hr hp.1 hp.2)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hprod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  dsimp only
  change (∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x) =
    ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x
  simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_integral_swap hi

/-- Cauchy’s formula computes the inner contour integral of the Neumann kernel. -/
private theorem integral_neumann_kernel {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹})
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    let γ := ellipsePath r
    let P := DLMF.OrthogonalPolynomials.legendrePolynomialP n x
    (∫ t in (0 : ℝ)..(2 * π), f (γ t) * P / (γ t - (x : ℂ)) * deriv γ t) =
      (2 * π * I) * (f x * P) := by
  let γ := ellipsePath r
  let P := DLMF.OrthogonalPolynomials.legendrePolynomialP n x
  have h2 : (2 : ℝ) < r + r⁻¹ := by
    simpa only [inv_one, one_add_one_eq_two] using legendreEllipse_sum_lt (r := 1) le_rfl hr
  have H := cauchy_integral_ellipsePath hR hr hrR hf
    (show legendreEllipseRadius (x : ℂ) < r + r⁻¹ from
      (legendreEllipseRadius_ofReal hx).trans_lt h2)
  calc
    _ = (∫ t in (0 : ℝ)..(2 * π), deriv γ t * (f (γ t) / (γ t - (x : ℂ)))) * P := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ => by ring
    _ = _ := by rw [H]; ring

/-- The real interval coefficient equals the positively oriented contour
coefficient on every intermediate ellipse. The contour stays inside the analytic
region and outside the focal segment. Olver, Chapter 12, Exercise 13.2, p. 473. -/
theorem analyticLegendreCoefficient_eq_contour {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) (n : ℕ) :
    analyticLegendreCoefficient f n = (2 * n + 1 : ℂ) / (2 * Real.pi * I) *
      ∫ t : ℝ in 0..(2 * Real.pi), f (ellipsePath r t) * associatedQ n 0 (ellipsePath r t) *
        deriv (ellipsePath r) t := by
  let T := 2 * π
  let γ := ellipsePath r
  let P (x : ℝ) := DLMF.OrthogonalPolynomials.legendrePolynomialP n x
  let K := Icc (0 : ℝ) T
  let F (t x : ℝ) := f (γ t) * P x / (γ t - (x : ℂ)) * deriv γ t
  let c : ℂ := 2 * π * I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have houter (t : ℝ) (ht : t ∈ K) :
      f (γ t) * associatedQ n 0 (γ t) * deriv γ t =
        (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1, F t x := by
    have H : γ t ∉ ofReal '' Icc (-1 : ℝ) 1 := by
      rintro ⟨x, hx, he⟩
      exact ellipsePath_ne_ofReal hr ht hx he.symm
    rw [associatedQ_zero_order, legendreQ_nat_eq_neumann_integral n H]
    calc
      _ = (1 / 2 : ℂ) * (f (γ t) *
          (∫ x in (-1 : ℝ)..1, P x / (γ t - (x : ℂ))) * deriv γ t) := by ring
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        exact congrArg (fun w : ℂ => 1 / 2 * w)
          (intervalIntegral.integral_congr fun x _ => by dsimp only [F]; ring)
  have htotal : (∫ t in (0 : ℝ)..T, f (γ t) * associatedQ n 0 (γ t) * deriv γ t) =
       (1 / 2 : ℂ) * (c * ∫ x in (-1 : ℝ)..1, f x * P x) := by
    calc
      _ = (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => houter t ?_
        rwa [uIcc_of_le hT] at ht
      _ = _ := by
        have hI : (∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x) =
            ∫ x in (-1 : ℝ)..1, c * (f x * P x) := by
          refine intervalIntegral.integral_congr fun x hx =>
            integral_neumann_kernel hR hr hrR hf n ?_
          rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hswap : (∫ t in (0 : ℝ)..T, ∫ x in (-1 : ℝ)..1, F t x) =
          ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..T, F t x :=
          integral_neumann_kernel_swap hr hrR hf n
        rw [hswap, hI, intervalIntegral.integral_const_mul]
  rw [analyticLegendreCoefficient_def]
  change ((n : ℂ) + 1 / 2) * (∫ x in (-1 : ℝ)..1, f x * P x) =
    (2 * n + 1 : ℂ) / c *
      (∫ t in (0 : ℝ)..T, f (γ t) * associatedQ n 0 (γ t) * deriv γ t)
  rw [htotal]
  generalize (∫ x in (-1 : ℝ)..1, f x * P x) = Jval
  field_simp [hc]

/-- Integer-degree parity extends continuity of Q to the full exterior of the segment. -/
private theorem continuousAt_associatedQ_nat_zero {w : ℂ}
    (hw : w ∉ ofReal '' Icc (-1 : ℝ) 1) (n : ℕ) :
    ContinuousAt (associatedQ n 0) w := by
  have hc (z : ℂ) (hz : z - 1 ∈ slitPlane) : ContinuousAt (associatedQ n 0) z := by
    have H : ContinuousAt (olverQ (n : ℂ) 0) z := ((olverQ_analytic n 0) z hz).continuousAt
    change ContinuousAt (fun x : ℂ => (exp (0 * π * I) * Gamma ((n : ℂ) + 0 + 1)) *
      olverQ (n : ℂ) 0 x) z
    exact H.const_mul _
  by_cases hs : w - 1 ∈ slitPlane
  · exact hc w hs
  have hs' : -w - 1 ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    simp only [sub_re, sub_im, one_re, one_im, sub_zero] at hs
    push Not at hs
    left
    have hzlt : w.re < -1 := by
      by_contra hn
      have he : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hs.2]
      exact hw ⟨w.re, ⟨by linarith, by linarith [hs.1]⟩, he⟩
    simp only [sub_re, neg_re, one_re]
    linarith
  have he : (fun z : ℂ => (-1 : ℂ) ^ (n + 1) * associatedQ n 0 (-z)) = associatedQ n 0 := by
    funext z
    rw [associatedQ_zero_order, associatedQ_zero_order, legendreQ_nat_neg, ← mul_assoc, ← mul_pow]
    norm_num
  rw [← he]
  exact ((hc (-w) hs').comp' (f := fun z : ℂ => -z) (x := w)
    continuous_neg.continuousAt).const_mul _

/-- The finite Legendre expansion is an integral of the truncated Heine kernel. -/
private theorem analyticLegendrePartialSum_eq_contour {f : ℂ → ℂ} {R s : ℝ}
    (hR : 1 < R) (hs : 1 < s) (hsR : s < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) (N : ℕ) (z : ℂ)
    (hW : ContinuousOn (fun t => f (ellipsePath s t) * deriv (ellipsePath s) t)
      (Icc 0 (2 * π))) :
    let W (t : ℝ) := f (ellipsePath s t) * deriv (ellipsePath s) t
    let A (t : ℝ) := ∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
      DLMF.OrthogonalPolynomials.legendrePolynomialP n z * associatedQ n 0 (ellipsePath s t)
    IntervalIntegrable (fun t => A t * W t) volume 0 (2 * π) ∧
      (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n z) =
        (2 * (π : ℂ) * I)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), A t * W t := by
  let T := 2 * π
  let γ := ellipsePath s
  let P := DLMF.OrthogonalPolynomials.legendrePolynomialP
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  let Q (n : ℕ) (t : ℝ) := (2 * n + 1 : ℂ) * P n z * associatedQ n 0 (γ t)
  let A (t : ℝ) := ∑ n ∈ Finset.range N, Q n t
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγc : Continuous γ := (contDiff_ellipsePath s).continuous
  have hγQ (n : ℕ) : ContinuousOn (fun t => associatedQ n 0 (γ t)) K := by
    intro t ht
    have hne : γ t ∉ ofReal '' Icc (-1 : ℝ) 1 := by
      rintro ⟨x, hx, he⟩
      exact ellipsePath_ne_ofReal hs ht hx he.symm
    exact ((continuousAt_associatedQ_nat_zero hne n).comp'
      (f := γ) (x := t) hγc.continuousAt).continuousWithinAt
  have hQ (n : ℕ) : ContinuousOn (fun t => Q n t * W t) K :=
    (continuousOn_const.mul (hγQ n)).mul hW
  have hAint : IntervalIntegrable (fun t => A t * W t) volume 0 T := by
    have hi (n : ℕ) : IntervalIntegrable (fun t => Q n t * W t) volume 0 T :=
      (hQ n).intervalIntegrable_of_Icc hT
    have H := IntervalIntegrable.sum (Finset.range N) (fun n _ => hi n)
    have hsum : (fun t => A t * W t) = ∑ n ∈ Finset.range N, (fun t => Q n t * W t) := by
      funext t
      simp only [A, Finset.sum_mul, Finset.sum_apply]
    rw [hsum]
    exact H
  refine ⟨hAint, ?_⟩
  change (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n * P n z) =
    c⁻¹ * ∫ t in (0 : ℝ)..T, A t * W t
  simp only [A, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => (hQ n).intervalIntegrable_of_Icc hT), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [analyticLegendreCoefficient_eq_contour hR hs hsR hf n,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [Q, W, c, T, γ]
  ring

/-- A uniform error bound for Heine’s kernel bounds the integrated partial sum. -/
private theorem dist_analyticLegendrePartialSum_le {f : ℂ → ℂ} {R s : ℝ}
    (hR : 1 < R) (hs : 1 < s) (hsR : s < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) (N : ℕ)
    {z : ℂ} (hz : legendreEllipseRadius z < s + s⁻¹) {δ M : ℝ} (hδ : 0 ≤ δ)
    (hW : ContinuousOn (fun t => f (ellipsePath s t) * deriv (ellipsePath s) t)
      (Icc 0 (2 * π)))
    (hB : ∀ t ∈ Icc 0 (2 * π), ‖f (ellipsePath s t) * deriv (ellipsePath s) t‖ ≤ M)
    (herror : ∀ t ∈ Icc 0 (2 * π), dist
      (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) *
        DLMF.OrthogonalPolynomials.legendrePolynomialP n z * associatedQ n 0 (ellipsePath s t))
      (ellipsePath s t - z)⁻¹ ≤ δ) :
    dist (f z) (∑ n ∈ Finset.range N, analyticLegendreCoefficient f n *
      DLMF.OrthogonalPolynomials.legendrePolynomialP n z) ≤
        ‖(2 * (π : ℂ) * I)⁻¹‖ * (δ * M * (2 * π)) := by
  let T := 2 * π
  let γ := ellipsePath s
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  let Q (n : ℕ) (t : ℝ) := (2 * n + 1 : ℂ) *
    DLMF.OrthogonalPolynomials.legendrePolynomialP n z * associatedQ n 0 (γ t)
  let A (t : ℝ) := ∑ n ∈ Finset.range N, Q n t
  let L (t : ℝ) := (γ t - z)⁻¹
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hγc : Continuous γ := (contDiff_ellipsePath s).continuous
  obtain ⟨hAint, hAP⟩ := analyticLegendrePartialSum_eq_contour hR hs hsR hf N z hW
  have hne (t : ℝ) (ht : t ∈ K) : γ t - z ≠ 0 := by
    intro he
    have H : legendreEllipseRadius (γ t) = s + s⁻¹ := legendreEllipseRadius_ellipsePath hs ht
    rw [sub_eq_zero.mp he] at H
    exact (ne_of_lt hz) H
  have hLint : IntervalIntegrable (fun t => L t * W t) volume 0 T :=
    (((hγc.continuousOn.sub continuousOn_const).inv₀ hne).mul hW).intervalIntegrable_of_Icc hT
  have hLP : f z = c⁻¹ * ∫ t in (0 : ℝ)..T, L t * W t := by
    have H := cauchy_integral_ellipsePath hR hs hsR hf hz
    have hI : (∫ t in (0 : ℝ)..T, L t * W t) = c * f z := by
      refine Eq.trans (intervalIntegral.integral_congr (fun t _ => ?_)) H
      dsimp only [L, W, γ]
      ring
    rw [hI, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hE (t : ℝ) (ht : t ∈ K) : ‖(A t - L t) * W t‖ ≤ δ * M := by
    rw [norm_mul]
    exact mul_le_mul (by simpa only [dist_eq_norm] using herror t ht)
      (hB t ht) (norm_nonneg _) hδ
  have hbound : ‖∫ t in (0 : ℝ)..T, (A t - L t) * W t‖ ≤ (δ * M) * T := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := T) (f := fun t => (A t - L t) * W t)
      (fun t ht => hE t (by rw [uIoc_of_le hT] at ht; exact Ioc_subset_Icc_self ht))
    rwa [sub_zero, abs_of_nonneg hT] at H
  rw [dist_comm (f z), dist_eq_norm, hAP, hLP, ← mul_sub,
    ← intervalIntegral.integral_sub hAint hLint, norm_mul]
  change ‖c⁻¹‖ * ‖∫ t in (0 : ℝ)..T, A t * W t - L t * W t‖ ≤ ‖c⁻¹‖ * (δ * M * T)
  simpa only [sub_mul] using mul_le_mul_of_nonneg_left hbound (norm_nonneg (c⁻¹))

/-- Neumann's expansion `f = ∑ aₙ Pₙ` of a function analytic inside the ellipse with foci `±1`
and radius `R > 1` converges uniformly on every closed confocal ellipse of radius `r < R`
(Olver, *Asymptotics and Special Functions*, Chapter 12, Exercise 13.2, p. 473). Olver also
assumes continuity on the closed outer ellipse; analyticity in the open ellipse suffices,
since every ellipse of radius `r < R` lies inside one of radius `r' ∈ (r, R)`. -/
theorem tendstoUniformlyOn_analyticLegendre_expansion {f : ℂ → ℂ} {R r : ℝ}
    (hR : 1 < R) (hr : 1 ≤ r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f {z | legendreEllipseRadius z < R + R⁻¹}) :
    TendstoUniformlyOn (fun N : ℕ => fun z => ∑ n ∈ Finset.range N,
      analyticLegendreCoefficient f n * DLMF.OrthogonalPolynomials.legendrePolynomialP n z)
      f atTop {z | legendreEllipseRadius z ≤ r + r⁻¹} := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 1 < s := hr.trans_lt hrs
  let T := 2 * π
  let γ := ellipsePath s
  let P := DLMF.OrthogonalPolynomials.legendrePolynomialP
  let W (t : ℝ) := f (γ t) * deriv γ t
  let K := Icc (0 : ℝ) T
  let c : ℂ := 2 * π * I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hT : 0 < T := by dsimp [T]; positivity
  have hγU : MapsTo γ K {z | legendreEllipseRadius z < R + R⁻¹} :=
    fun t ht => (legendreEllipseRadius_ellipsePath hs ht).trans_lt
      (legendreEllipse_sum_lt hs.le hsR)
  have hγc : Continuous γ := (contDiff_ellipsePath s).continuous
  have hW : ContinuousOn W K := (hf.continuousOn.comp hγc.continuousOn hγU).mul
    ((contDiff_ellipsePath s).continuous_deriv le_top).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hB' (t : ℝ) (ht : t ∈ K) : ‖W t‖ ≤ M := (hB t ht).trans (le_max_left _ _)
  have hH := Metric.tendstoUniformlyOn_iff.mp (legendre_heine_uniform_full_exterior hr hrs)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2 * ‖c⁻¹‖ * M * T)
  have hcn : 0 < ‖c⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hc)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hH δ hδ] with N hN z hz
  have herror (t : ℝ) (ht : t ∈ K) : dist
      (∑ n ∈ Finset.range N, (2 * n + 1 : ℂ) * P n z * associatedQ n 0 (γ t))
      (γ t - z)⁻¹ ≤ δ := by
    rw [dist_comm]
    exact (hN (z, γ t) ⟨hz, (legendreEllipseRadius_ellipsePath hs ht).ge⟩).le
  have H := dist_analyticLegendrePartialSum_le hR hs hsR hf N
    (hz.trans_lt (legendreEllipse_sum_lt hr hrs)) hδ.le hW hB' herror
  refine H.trans_lt ?_
  have h0 : ‖c⁻¹‖ * (δ * M * T) = ε / 2 := by
    dsimp only [δ]
    field_simp [hcn.ne', hM.ne', hT.ne']
    exact div_self (by simpa only [one_div] using hcn.ne')
  rw [h0]
  linarith

end DLMF.Legendre
