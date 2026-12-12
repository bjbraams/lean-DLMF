/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaSymmetricSaddleData
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import DLMF.IncompleteGamma.Beta
import DLMF.IncompleteGamma.BetaBarnes
import DLMF.ErrorFunctions.Integrals.ShiftedGaussianPole
import DLMFMathlib.Analysis.Calculus.DSlope
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Contour.Primitive

/-!
# Contour deformation at the symmetric beta saddle

The normalized Mellin–Barnes integral of DLMF 8.17.10 is deformed through a
local quadratic chart. A small negative imaginary displacement keeps the contour
to the right of the pole when the saddle and pole coincide. The shifted Gaussian
pole gives the complementary error function. The remaining analytic amplitude
can be integrated on a real segment, with exponentially small errors on the
connecting segments and the exterior tails.

## Main result

* `betaSaddle_poleSubtractedIntegral` gives the pole-subtracted local integral and its
  error at fixed interior parameters.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace DLMF.Statistical

/-! ## The normalized vertical integral -/

/-- Write the exponential of the symmetric phase as a product of complex powers. -/
private theorem betaSymmetricPhase_exp_eq_cpow {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {z : ℂ} (hz : 0 < z.re) (hz1 : z.re < 1) :
    exp ((t : ℂ) * betaSymmetricPhase s z) =
      ((s : ℂ) ^ ((t * s : ℝ) : ℂ) * (1 - (s : ℂ)) ^ ((t * (1 - s) : ℝ) : ℂ)) *
      (z ^ (-((t * s : ℝ) : ℂ)) * (1 - z) ^ (-((t * (1 - s) : ℝ) : ℂ))) := by
  have hzs : z ≠ 0 := by intro h; simp [h] at hz
  have hz1s : 1 - z ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re] at H
    linarith
  have hss : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hs1s : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hs1).ne'
  have hl (w : ℂ) (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
      log (w / (r : ℂ)) = log w - log (r : ℂ) := by
    rw [div_eq_mul_inv, ← ofReal_inv, log_mul_ofReal _ (inv_pos.mpr hr) _ hw,
      Real.log_inv, ofReal_neg, ofReal_log hr.le]
    ring
  have hl1 : log ((1 - z) / (1 - (s : ℂ))) = log (1 - z) - log (1 - s) := by
    simpa only [ofReal_sub, ofReal_one] using hl (1 - z) hz1s (sub_pos.mpr hs1)
  rw [cpow_def_of_ne_zero hss, cpow_def_of_ne_zero hs1s, cpow_def_of_ne_zero hzs,
    cpow_def_of_ne_zero hz1s, ← exp_add, ← exp_add, ← exp_add,
    betaSymmetricPhase_def, hl z hzs hs, hl1]
  congr 1
  push_cast
  ring

/-- Vertical contour representation of the regularized incomplete beta function. -/
private theorem betaSymmetricSaddleVertical {s t x c : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (hx : 0 < x) (hxc : x < c) (hc1 : c < 1) :
    let F (y : ℝ) := let z : ℂ := c + y * I
      exp ((t : ℂ) * betaSymmetricPhase s z) / (z - x)
    Integrable F ∧ (∫ y, F y) =
      2 * π * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
        (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) := by
  dsimp only
  let a := t * s
  let b := t * (1 - s)
  let K := ((s : ℂ) ^ (a : ℂ) * (1 - (s : ℂ)) ^ (b : ℂ))
  have ha : 0 < a := mul_pos ht hs
  have hb : 0 < b := mul_pos ht (sub_pos.mpr hs1)
  have hc : 0 < c := hx.trans hxc
  have hx1 : x < 1 := hxc.trans hc1
  have hbarnes := DLMF.Confluent.IncompleteBetaBarnes.integral_vertical ha hb hx hxc hc1
  have hvertical := regularizedIncompleteBeta_mellinBarnes ha hb hx hxc hc1
  let F (y : ℝ) := let z : ℂ := c + y * I
    z ^ (-(a : ℂ)) * (1 - z) ^ (-(b : ℂ)) / (z - x)
  have he (y : ℝ) : exp ((t : ℂ) * betaSymmetricPhase s ((c : ℂ) + y * I)) /
      ((c : ℂ) + y * I - x) = K * F y := by
    have hz : ((c : ℂ) + y * I).re = c := by simp [mul_re]
    dsimp only [F]
    rw [betaSymmetricPhase_exp_eq_cpow (t := t) hs hs1 (by rwa [hz]) (by rwa [hz]),
      mul_div_assoc]
  simp_rw [he]
  refine ⟨hbarnes.1.const_mul K, ?_⟩
  have hI : (∫ y, F y) =
      2 * π * regularizedIncompleteBeta a b x / ((x : ℂ) ^ (a : ℂ) * (1 - (x : ℂ)) ^ (b : ℂ)) := by
    obtain ⟨u, w, hu, hw, huv⟩ := hvertical
    have huv' := (DLMF.Core.hasIntegralWholeLine_of_integrable hbarnes.1)
    obtain ⟨u', w', hu', hw', huv'⟩ := huv'
    rw [← huv', ← huv, tendsto_nhds_unique hu.tendsto hu'.tendsto,
      tendsto_nhds_unique hw.tendsto hw'.tendsto]
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.le, hx1.le⟩
  have ha' : 0 < (a : ℂ).re := ha
  have hb' : 0 < (b : ℂ).re := hb
  have he' : exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) =
      K / ((x : ℂ) ^ (a : ℂ) * (1 - (x : ℂ)) ^ (b : ℂ)) := by
    have hz : 0 < (x : ℂ).re := hx
    have hz1 : (x : ℂ).re < 1 := hx1
    have H := betaSymmetricPhase_exp_eq_cpow (t := t) hs hs1 hz hz1
    rw [betaSymmetricPhase_ofReal hs hs1 hx hx1, ← ofReal_mul] at H
    rw [show t * (Real.betaEta s x ^ 2 / 2) = t * Real.betaEta s x ^ 2 / 2 by ring] at H
    rw [H, cpow_neg, cpow_neg, ← mul_inv, ← div_eq_mul_inv]
  rw [MeasureTheory.integral_const_mul, hI, regularizedIncompleteBeta_ofReal ha' hb' hxI,
    Real.regularizedIncompleteBeta_ofReal ha hb hxI, he']
  dsimp only [a, b]
  ring

/-! ## The local quadratic contour -/

/-- Relative error bound for the quadratic approximation to the saddle phase. -/
private theorem betaSymmetricPhase_quadratic_bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    let α := Real.sqrt (s * (1 - s))
    ∀ᶠ z : ℂ in 𝓝 (s : ℂ),
      ‖betaSymmetricPhase s z - (z - s) ^ 2 / (2 * (α : ℂ) ^ 2)‖ ≤
        ‖z - s‖ ^ 2 / (32 * α ^ 2) := by
  let α := Real.sqrt (s * (1 - s))
  let Φ := betaSymmetricPhase s
  let D := dslope (dslope Φ s) s
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  have hα2 : α ^ 2 = s * (1 - s) := Real.sq_sqrt (mul_pos hs (sub_pos.mpr hs1)).le
  have hΦ := analyticAt_betaSymmetricPhase hs hs1
  obtain ⟨hd₁, hd₂⟩ := betaSymmetricPhase_derivatives hs hs1
  have hD : AnalyticAt ℂ D s := (hΦ.dslope s).dslope s
  have hDs : D s = 1 / (2 * (α : ℂ) ^ 2) := by
    have H := hΦ.two_smul_deriv_dslope_same
    rw [smul_eq_mul] at H
    dsimp only [D, Φ]
    rw [dslope_same]
    have hα2C : (α : ℂ) ^ 2 = (s : ℂ) * (1 - s) := by exact_mod_cast hα2
    rw [hd₂] at H
    rw [hα2C]
    have he : deriv (dslope Φ s) s = (1 / ((s : ℂ) * (1 - s))) / 2 :=
      (eq_div_iff (by norm_num)).2 (by simpa only [mul_comm] using H)
    rw [he]
    rw [div_div, mul_comm ((s : ℂ) * (1 - s))]
  have he (z : ℂ) : Φ z = (z - s) ^ 2 * D z := by
    have h := sub_smul_dslope (dslope Φ s) s z
    rw [smul_eq_mul, dslope_same, hd₁, sub_zero] at h
    rw [pow_two, mul_assoc, ← show dslope Φ s z = (z - s) * D z from h.symm]
    simpa only [Φ, smul_eq_mul, betaSymmetricPhase_self hs hs1, sub_zero] using
      (sub_smul_dslope Φ s z).symm
  have ht : ∀ᶠ z in 𝓝 (s : ℂ), D z ∈ Metric.ball (D s) (1 / (32 * α ^ 2)) :=
    hD.continuousAt.eventually (Metric.ball_mem_nhds _
      (div_pos zero_lt_one (mul_pos (by norm_num : 0 < (32 : ℝ)) (sq_pos_of_pos hα))))
  filter_upwards [ht] with z hz
  have h : ‖D z - D s‖ ≤ 1 / (32 * α ^ 2) := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz).le
  change ‖Φ z - _‖ ≤ _
  rw [he, div_eq_mul_one_div, ← hDs, ← mul_sub, norm_mul, norm_pow, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Relative error bound for the linear approximation to the inverse phase. -/
private theorem betaSymmetricSaddleInverse_linear_bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    let α := Real.sqrt (s * (1 - s))
    ∀ᶠ u : ℂ in 𝓝 (0 : ℂ),
      ‖betaSymmetricSaddleInverse s u - s - I * (α : ℂ) * u‖ ≤ (α / 32) * ‖u‖ := by
  let α := Real.sqrt (s * (1 - s))
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hd := hg.analyticAt.differentiableAt.hasDerivAt
  rw [hg.derivative] at hd
  have hError := Asymptotics.isLittleO_iff.mp hd.isLittleO (div_pos hα (by norm_num : 0 < (32 : ℝ)))
  filter_upwards [hError] with u h
  simpa only [sub_zero, hg.value, smul_eq_mul, mul_comm u _] using h

/-- Local upper bound for the real part of the symmetric phase. -/
private theorem betaSymmetricPhase_re_bound {s α r : ℝ} {z : ℂ}
    (hα : 0 < α) (hr : 0 < r)
    (hRe : |z.re - s| ≤ 5 * α * r / 16)
    (hIm : 15 * α * r / 16 ≤ |z.im|)
    (hIm' : |z.im| ≤ 17 * α * r / 16)
    (hquad : ‖betaSymmetricPhase s z - (z - s) ^ 2 / (2 * (α : ℂ) ^ 2)‖ ≤
        ‖z - s‖ ^ 2 / (32 * α ^ 2)) :
    (betaSymmetricPhase s z).re ≤ -(r ^ 2 / 8) := by
  have hαsq : 0 < α ^ 2 := sq_pos_of_pos hα
  have hn : ‖z - s‖ ≤ 2 * α * r := by
    have H := norm_le_abs_re_add_abs_im (z - (s : ℂ))
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at H
    linarith
  have hquad' : ‖betaSymmetricPhase s z - (z - s) ^ 2 / (2 * (α : ℂ) ^ 2)‖ ≤ r ^ 2 / 8 := by
    refine hquad.trans ?_
    have H := pow_le_pow_left₀ (norm_nonneg _) hn 2
    apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (32 : ℝ)) hαsq)).2
    linarith
  have hquad_re := le_trans (le_abs_self _) (le_trans (abs_re_le_norm _) hquad')
  simp only [sub_re] at hquad_re
  have hmain : (((z - s) ^ 2 / (2 * (α : ℂ) ^ 2))).re =
      ((z.re - s) ^ 2 - z.im ^ 2) / (2 * α ^ 2) := by
    rw [show (2 : ℂ) * (α : ℂ) ^ 2 = ((2 * α ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.div_ofReal_re, pow_two]
    simp [mul_re, sub_re, sub_im, pow_two]
  rw [hmain] at hquad_re
  have Hre := pow_le_pow_left₀ (abs_nonneg _) hRe 2
  have Him := pow_le_pow_left₀ (show 0 ≤ 15 * α * r / 16 by positivity) hIm 2
  rw [sq_abs] at Hre Him
  have H : ((z.re - s) ^ 2 - z.im ^ 2) / (2 * α ^ 2) ≤ -(r ^ 2 / 4) := by
    apply (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) hαsq)).2
    linarith [sq_nonneg (α * r)]
  linarith

/-- Translate the integration line down by one quarter of the radius. -/
private def betaSaddleShift (r v : ℝ) : ℂ := (v : ℂ) - I * (r / 4 : ℝ)

/-- Norm estimate for the translated saddle coordinate. -/
private theorem norm_betaSaddleShift_le {r v : ℝ} (hr : 0 < r) (hv : v ∈ Icc (-r) r) :
    ‖betaSaddleShift r v‖ ≤ 5 * r / 4 := by
  have H := norm_sub_le (v : ℂ) (I * (r / 4 : ℝ))
  rw [norm_mul, norm_I, one_mul, norm_real, norm_real,
    Real.norm_of_nonneg (show 0 ≤ r / 4 by positivity)] at H
  simp only [betaSaddleShift]
  rw [Real.norm_eq_abs] at H
  linarith [(abs_le.2 hv : |v| ≤ r)]

/-- Bounds on the components of the translated coordinate. -/
private theorem betaSaddleShift_re_im_bounds {s r α v : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hv : v ∈ Icc (-r) r) (g : ℂ → ℂ)
    (hg : ‖g (betaSaddleShift r v) - s - I * (α : ℂ) * betaSaddleShift r v‖ ≤
      (α / 32) * ‖betaSaddleShift r v‖) :
    |(g (betaSaddleShift r v)).re - (s + α * r / 4)| ≤ α * r / 16 ∧
      |(g (betaSaddleShift r v)).im - α * v| ≤ α * r / 16 := by
  let e := g (betaSaddleShift r v) - s - I * (α : ℂ) * betaSaddleShift r v
  have he : ‖e‖ ≤ α * r / 16 := by
    refine hg.trans ?_
    have H := mul_le_mul_of_nonneg_left (norm_betaSaddleShift_le hr hv)
      (div_nonneg hα.le (by norm_num : 0 ≤ (32 : ℝ)))
    have han := mul_pos hα hr
    linarith
  have hre : e.re = (g (betaSaddleShift r v)).re - (s + α * r / 4) := by
    dsimp only [e]
    simp [betaSaddleShift, mul_re, mul_im]
    ring
  have him : e.im = (g (betaSaddleShift r v)).im - α * v := by
    dsimp only [e]
    simp [betaSaddleShift, mul_re, mul_im]
  exact ⟨hre ▸ (abs_re_le_norm e).trans he, him ▸ (abs_im_le_norm e).trans he⟩

/-- Bound the imaginary displacement of the shifted line. -/
private theorem abs_im_betaSaddleShift_bound {r α v : ℝ} (hα : 0 < α)
    (hv : |v| = r) (g : ℂ → ℂ)
    (hg : |(g (betaSaddleShift r v)).im - α * v| ≤ α * r / 16) :
    15 * α * r / 16 ≤ |(g (betaSaddleShift r v)).im| ∧
      |(g (betaSaddleShift r v)).im| ≤ 17 * α * r / 16 := by
  have H := abs_abs_sub_abs_le_abs_sub (g (betaSaddleShift r v)).im (α * v)
  rw [abs_mul, abs_of_pos hα, hv] at H
  exact ⟨by linarith [(abs_le.mp (H.trans hg)).1], by linarith [(abs_le.mp (H.trans hg)).2]⟩

/-- Collect the local estimates for the saddle phase and its inverse. -/
private theorem betaSaddlePhase_local_data {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    ∃ r > (0 : ℝ),
      let α := Real.sqrt (s * (1 - s))
      let g := betaSymmetricSaddleInverse s
      let A := betaSymmetricSaddleAmplitude s x
      let c := s + α * r / 4
      let U := Metric.ball (0 : ℂ) (2 * r)
      AnalyticOnNhd ℂ g U ∧ AnalyticOnNhd ℂ A U ∧
      (∀ u ∈ U, betaSymmetricPhase s (g u) = -u ^ 2 / 2) ∧ c ∈ Ioo s 1 ∧
      (∀ v ∈ Icc (-r) r, (g (betaSaddleShift r v)).re ∈ Ioo s 1) ∧
      (g (betaSaddleShift r (-r))).im < 0 ∧ 0 < (g (betaSaddleShift r r)).im ∧
      (∀ v ∈ ({-r, r} : Set ℝ), ∀ q ∈ uIcc c (g (betaSaddleShift r v)).re,
        q ∈ Ioo s 1 ∧
          (betaSymmetricPhase s ((q : ℂ) + (g (betaSaddleShift r v)).im * I)).re ≤
            -(r ^ 2 / 8)) := by
  let α := Real.sqrt (s * (1 - s))
  let g := betaSymmetricSaddleInverse s
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos hs (sub_pos.mpr hs1))
  have hg := betaSymmetricSaddleInverse_spec hs hs1
  have hA := analyticAt_betaSymmetricSaddleAmplitude hs hs1 hx hx1
  have hp : ∀ᶠ u in 𝓝 (0 : ℂ), betaSymmetricPhase s (g u) = -u ^ 2 / 2 := by
    simpa [g, betaSymmetricPhase_self hs hs1] using hg.phase
  obtain ⟨R, hR, hU⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg.analyticAt.eventually_analyticAt.and (hA.eventually_analyticAt.and
      (hp.and (betaSymmetricSaddleInverse_linear_bound hs hs1))))
  obtain ⟨δ, hδ, hQ⟩ := Metric.eventually_nhds_iff_ball.mp
    (betaSymmetricPhase_quadratic_bound hs hs1)
  let r := min (R / 4) (min (δ / (4 * α)) ((1 - s) / (4 * α)))
  have hr : 0 < r := by
    exact lt_min (div_pos hR (by norm_num)) (lt_min
      (div_pos hδ (mul_pos (by norm_num) hα))
      (div_pos (sub_pos.mpr hs1) (mul_pos (by norm_num) hα)))
  have hrR : 2 * r < R := by linarith [min_le_left (R / 4) (min (δ / (4 * α)) ((1 - s) / (4 * α)))]
  have hrδ : 2 * α * r < δ := by
    have H : r ≤ δ / (4 * α) := (min_le_right _ _).trans (min_le_left _ _)
    have H' := (le_div_iff₀ (mul_pos (by norm_num : 0 < (4 : ℝ)) hα)).1 H
    linarith
  have hrs : 2 * α * r < 1 - s := by
    have H : r ≤ (1 - s) / (4 * α) := (min_le_right _ _).trans (min_le_right _ _)
    have H' := (le_div_iff₀ (mul_pos (by norm_num : 0 < (4 : ℝ)) hα)).1 H
    linarith
  let c := s + α * r / 4
  have hc : c ∈ Ioo s 1 := by
    change s < c ∧ c < 1
    dsimp only [c]
    constructor <;> linarith [mul_pos hα hr]
  have hw (v : ℝ) (hv : v ∈ Icc (-r) r) : betaSaddleShift r v ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_betaSaddleShift_le hr hv]
  have hb (v : ℝ) (hv : v ∈ Icc (-r) r) :=
    betaSaddleShift_re_im_bounds hα hr hv g (hU _ (hw v hv)).2.2.2
  have hgstrip (v : ℝ) (hv : v ∈ Icc (-r) r) : (g (betaSaddleShift r v)).re ∈ Ioo s 1 := by
    change s < _ ∧ _ < 1
    have H := abs_le.mp (hb v hv).1
    constructor <;> linarith [mul_pos hα hr]
  have hrr : -r ≤ r := by linarith
  have hm := abs_le.mp (hb (-r) (left_mem_Icc.mpr hrr)).2
  have hM := abs_le.mp (hb r (right_mem_Icc.mpr hrr)).2
  refine ⟨r, hr, ?_, ?_, ?_, hc, hgstrip,
    by linarith [mul_pos hα hr, hm.2], by linarith [mul_pos hα hr, hM.1], ?_⟩
  · intro u hu
    exact (hU _ (Metric.ball_subset_ball hrR.le hu)).1
  · intro u hu
    exact (hU _ (Metric.ball_subset_ball hrR.le hu)).2.1
  · intro u hu
    exact (hU _ (Metric.ball_subset_ball hrR.le hu)).2.2.1
  · intro v hv q hq
    have hv' : v = -r ∨ v = r := by simpa only [mem_insert_iff, mem_singleton_iff] using hv
    have hvI : v ∈ Icc (-r) r := by rcases hv' with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hva : |v| = r := by rcases hv' with rfl | rfl <;> simp [abs_of_pos hr]
    have hh := (abs_le.mp (hb v hvI).1).2
    have hqstrip : q ∈ Ioo s 1 := by
      rcases mem_uIcc.mp hq with H | H
      · exact ⟨hc.1.trans_le H.1, H.2.trans_lt (hgstrip _ hvI).2⟩
      · exact ⟨(hgstrip _ hvI).1.trans_le H.1, H.2.trans_lt hc.2⟩
    refine ⟨hqstrip, ?_⟩
    let y := (g (betaSaddleShift r v)).im
    let z : ℂ := (q : ℂ) + y * I
    have hzre : z.re = q := by simp [z, mul_re]
    have hzim : z.im = y := by simp [z, mul_im]
    obtain ⟨hIm, hIm'⟩ := abs_im_betaSaddleShift_bound hα hva g (hb v hvI).2
    have hRe : |z.re - s| ≤ 5 * α * r / 16 := by
      rw [hzre, abs_of_pos (sub_pos.mpr hqstrip.1)]
      rcases mem_uIcc.mp hq with H | H <;> dsimp only [c] at * <;> linarith [H.2]
    have hz : z ∈ Metric.ball (s : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have H := norm_le_abs_re_add_abs_im (z - (s : ℂ))
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, hzim] at H
      change |y| ≤ _ at hIm'
      linarith
    change (betaSymmetricPhase s z).re ≤ -(r ^ 2 / 8)
    exact betaSymmetricPhase_re_bound hα hr hRe (hzim.symm ▸ hIm) (hzim.symm ▸ hIm') (hQ _ hz)

/-! ## Bounds for the vertical line and connecting segments -/

/-- Vertical line through the real abscissa c. -/
private def betaSaddleVertical (c y : ℝ) : ℂ := (c : ℂ) + y * I

/-- The vertical line has constant real part c. -/
@[simp] private theorem betaSaddleVertical_re (c y : ℝ) : (betaSaddleVertical c y).re = c := by
  simp [betaSaddleVertical, mul_re]

/-- The imaginary part of the vertical line equals its height. -/
@[simp] private theorem betaSaddleVertical_im (c y : ℝ) : (betaSaddleVertical c y).im = y := by
  simp [betaSaddleVertical, mul_im]

/-- Express a point using its real and imaginary coordinates. -/
private theorem betaSaddleVertical_re_im (z : ℂ) : betaSaddleVertical z.re z.im = z := by
  apply Complex.ext <;> simp only [betaSaddleVertical_re, betaSaddleVertical_im]

/-- The real phase decreases with height along the vertical line. -/
private theorem antitone_betaSymmetricPhase_re_vertical {s c y₁ y₂ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hc : 0 < c) (hc1 : c < 1)
    (hy : |y₁| ≤ |y₂|) :
    (betaSymmetricPhase s (betaSaddleVertical c y₂)).re ≤
      (betaSymmetricPhase s (betaSaddleVertical c y₁)).re := by
  have H := pow_le_pow_left₀ (abs_nonneg y₁) hy 2
  rw [sq_abs, sq_abs] at H
  have hnorm (c' : ℝ) : ‖betaSaddleVertical c' y₁‖ ≤ ‖betaSaddleVertical c' y₂‖ := by
    simp only [Complex.norm_eq_sqrt_sq_add_sq, betaSaddleVertical_re, betaSaddleVertical_im]
    exact Real.sqrt_le_sqrt (add_le_add_right H _)
  have he (y : ℝ) : 1 - betaSaddleVertical c y = betaSaddleVertical (1 - c) (-y) := by
    simp only [betaSaddleVertical]
    push_cast
    ring
  have h₁ : ‖betaSaddleVertical c y₁ / s‖ ≤ ‖betaSaddleVertical c y₂ / s‖ := by
    simp only [norm_div]
    exact div_le_div_of_nonneg_right (hnorm c) (norm_nonneg _)
  have h₂ : ‖(1 - betaSaddleVertical c y₁) / (1 - s : ℂ)‖ ≤
      ‖(1 - betaSaddleVertical c y₂) / (1 - s : ℂ)‖ := by
    simp only [norm_div, he]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simp only [Complex.norm_eq_sqrt_sq_add_sq, betaSaddleVertical_re, betaSaddleVertical_im, neg_sq]
    exact Real.sqrt_le_sqrt (add_le_add_right H _)
  have hp₁ : 0 < ‖betaSaddleVertical c y₁ / s‖ := by
    rw [norm_div]
    have hcn : c ≤ ‖betaSaddleVertical c y₁‖ := by
      simpa only [betaSaddleVertical_re] using re_le_norm (betaSaddleVertical c y₁)
    exact div_pos (hc.trans_le hcn)
      (by simpa only [norm_real, Real.norm_of_nonneg hs.le] using hs)
  have hp₂ : 0 < ‖(1 - betaSaddleVertical c y₁) / (1 - s : ℂ)‖ := by
    rw [norm_div, he, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hs1).le]
    exact div_pos (lt_of_lt_of_le (sub_pos.mpr hc1) (by simpa only [betaSaddleVertical_re] using
      (re_le_norm (betaSaddleVertical (1 - c) (-y₁))))) (sub_pos.mpr hs1)
  have hL₁ := mul_le_mul_of_nonneg_left (Real.log_le_log hp₁ h₁) hs.le
  have hL₂ := mul_le_mul_of_nonneg_left (Real.log_le_log hp₂ h₂) (sub_pos.mpr hs1).le
  simp only [betaSymmetricPhase_def, sub_re, mul_re, neg_re, ofReal_re, log_re, neg_im,
    ofReal_im, neg_zero, zero_mul, sub_zero, one_re, sub_im, one_im, sub_self]
  linarith

/-- Exponential saddle kernel with a simple pole at x. -/
private def betaSaddleKernel (s x t : ℝ) (z : ℂ) : ℂ :=
  exp ((t : ℂ) * betaSymmetricPhase s z) / (z - x)

/-- Analyticity of the saddle kernel away from the pole and branch cuts. -/
private theorem analyticAt_betaSaddleKernel {s x t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) {z : ℂ} (hz : z.re ∈ Ioo x 1) :
    AnalyticAt ℂ (betaSaddleKernel s x t) z := by
  have hz0 : 0 < z.re := hx.trans hz.1
  have H₁ : z / (s : ℂ) ∈ slitPlane := by
    left
    rw [div_ofReal_re]
    exact div_pos hz0 hs
  have H₂ : (1 - z) / (1 - (s : ℂ)) ∈ slitPlane := by
    left
    rw [← ofReal_one, ← ofReal_sub, div_ofReal_re, sub_re, ofReal_re]
    exact div_pos (sub_pos.mpr hz.2) (sub_pos.mpr hs1)
  have h₁ : AnalyticAt ℂ (fun w : ℂ => log (w / (s : ℂ))) z := by
    apply analyticAt_id.div_const.clog
    exact H₁
  have h₂ : AnalyticAt ℂ (fun w : ℂ => log ((1 - w) / (1 - (s : ℂ)))) z := by
    apply (analyticAt_const.sub analyticAt_id).div_const.clog
    exact H₂
  have hΦ : AnalyticAt ℂ (betaSymmetricPhase s) z :=
    (analyticAt_const.mul h₁).sub (analyticAt_const.mul h₂)
  have hne : z - x ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    simp only [sub_re, ofReal_re, zero_re] at H
    exact (sub_pos.mpr hz.1).ne' H
  exact ((analyticAt_const.mul hΦ).cexp').div (analyticAt_id.sub analyticAt_const) hne

/-- Existence of a primitive of the saddle kernel on the deformation region. -/
private theorem isExactOn_betaSaddleKernel {s x t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) :
    IsExactOn (betaSaddleKernel s x t) (Complex.re ⁻¹' Ioo x 1) := by
  have hconv : Convex ℝ (Complex.re ⁻¹' Ioo x 1) :=
    (convex_Ioo x 1).linear_preimage Complex.reCLM.toLinearMap
  have hmem : (((x + 1) / 2 : ℝ) : ℂ) ∈ Complex.re ⁻¹' Ioo x 1 := by
    change x < _ ∧ _ < 1
    simp only [ofReal_re]
    constructor <;> linarith
  exact TauCeti.Contour.isExactOn_of_starConvex (isOpen_Ioo.preimage Complex.continuous_re)
    (hconv.starConvex hmem) (fun z hz =>
      (analyticAt_betaSaddleKernel (t := t) hs hs1 hx hz).differentiableAt.differentiableWithinAt)

/-- Derivative of the vertical parametrization with respect to height. -/
private theorem hasDerivAt_betaSaddleVertical_y (c y : ℝ) :
    HasDerivAt (betaSaddleVertical c) I y := by
  have H := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (c : ℂ)
  simpa only [betaSaddleVertical, ofRealCLM_apply, ofReal_one, one_mul] using! H

/-- Derivative of the vertical parametrization with respect to abscissa. -/
private theorem hasDerivAt_betaSaddleVertical_c (c y : ℝ) :
    HasDerivAt (fun q : ℝ => betaSaddleVertical q y) (1 : ℂ) c := by
  have H := (Complex.ofRealCLM.hasDerivAt (x := c)).add_const ((y : ℂ) * I)
  simpa only [betaSaddleVertical, ofRealCLM_apply, ofReal_one] using H

/-- Tail estimate for the saddle kernel. -/
private theorem betaSaddleKernel_tail_bound {s x c l h d : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hxc : x < c) (hc1 : c < 1) (hl : l < 0) (hh : 0 < h)
    (hd₁ : (betaSymmetricPhase s (betaSaddleVertical c l)).re ≤ -d)
    (hd₂ : (betaSymmetricPhase s (betaSaddleVertical c h)).re ≤ -d)
    (hint : ∀ t ≥ 1, Integrable (fun y : ℝ => betaSaddleKernel s x t (betaSaddleVertical c y))) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 1, ‖∫ y in (Ioc l h)ᶜ, betaSaddleKernel s x t (betaSaddleVertical c y)‖ ≤
      C * Real.exp (-d * t) := by
  let g (t y : ℝ) := betaSaddleKernel s x t (betaSaddleVertical c y)
  let C := (∫ y in (Ioc l h)ᶜ, ‖g 1 y‖) * Real.exp d
  have hC : 0 ≤ C :=
    mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (Real.exp_pos _).le
  refine ⟨C, hC, fun t ht => ?_⟩
  have hd (y : ℝ) (hy : y ∈ (Ioc l h)ᶜ) :
      (betaSymmetricPhase s (betaSaddleVertical c y)).re ≤ -d := by
    by_cases hyl : y ≤ l
    · refine (antitone_betaSymmetricPhase_re_vertical hs hs1 (hx.trans hxc) hc1 ?_).trans hd₁
      rw [abs_of_neg hl, abs_of_neg (hyl.trans_lt hl)]
      exact neg_le_neg hyl
    · have hhy : h < y := lt_of_not_ge (fun H => hy ⟨lt_of_not_ge hyl, H⟩)
      refine (antitone_betaSymmetricPhase_re_vertical hs hs1 (hx.trans hxc) hc1 ?_).trans hd₂
      rw [abs_of_pos hh, abs_of_pos (hh.trans hhy)]
      exact hhy.le
  have hb (y : ℝ) (hy : y ∈ (Ioc l h)ᶜ) :
      ‖g t y‖ ≤ ‖g 1 y‖ * Real.exp (-d * (t - 1)) := by
    dsimp only [g, betaSaddleKernel]
    simp only [norm_div, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, ofReal_one, one_mul]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have H := mul_le_mul_of_nonneg_left (hd y hy) (sub_nonneg.mpr ht)
    linarith
  calc
    ‖∫ y in (Ioc l h)ᶜ, g t y‖ ≤ ∫ y in (Ioc l h)ᶜ, ‖g t y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Ioc l h)ᶜ, ‖g 1 y‖ * Real.exp (-d * (t - 1)) :=
      integral_mono_ae (hint t ht).norm.integrableOn ((hint 1 le_rfl).norm.mul_const _).integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioc.compl hb)
    _ = C * Real.exp (-d * t) := by
      rw [MeasureTheory.integral_mul_const]
      dsimp only [C]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-! ## Deformation into the saddle coordinate -/

/-- The eta coordinate is nonpositive to the left of the saddle. -/
private theorem betaEta_nonpos_of_le {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≤ s) : Real.betaEta s x ≤ 0 := by
  rcases hxs.lt_or_eq with h | rfl
  · have H := (Real.betaEta_equation hs hs1 hx hx1).2 h.ne
    rcases div_pos_iff.mp H with H' | H'
    · linarith [H'.2]
    · exact H'.1.le
  · simp [Real.betaEta, hs.ne', (sub_pos.mpr hs1).ne']

/-- Imaginary part of the shifted coordinate relative to the pole. -/
private theorem betaSaddleShift_add_pole_im (r v η : ℝ) :
    (betaSaddleShift r v + I * (η : ℂ)).im = η - r / 4 := by
  simp [betaSaddleShift, mul_im]
  ring

/-- The translated contour avoids the pole. -/
private theorem betaSaddleShift_add_pole_ne_zero {r η : ℝ} (hr : 0 < r) (hη : η ≤ 0) (v : ℝ) :
    betaSaddleShift r v + I * (η : ℂ) ≠ 0 := by
  intro h
  have H := congrArg Complex.im h
  rw [betaSaddleShift_add_pole_im, zero_im] at H
  linarith

/-- Separate the pole term from the shifted saddle amplitude. -/
private theorem betaSaddleAmplitude_of_shift {s x r : ℝ} (hr : 0 < r)
    (hη : Real.betaEta s x ≤ 0) (v : ℝ) :
    let u := betaSaddleShift r v
    deriv (betaSymmetricSaddleInverse s) u / (betaSymmetricSaddleInverse s u - x) =
      betaSymmetricSaddleAmplitude s x u + (u + I * (Real.betaEta s x : ℂ))⁻¹ := by
  dsimp only
  have h := betaSaddleShift_add_pole_ne_zero hr hη v
  have hu : betaSaddleShift r v ≠ -I * (Real.betaEta s x : ℂ) := by
    intro he
    exact h (by rw [he, neg_mul, neg_add_cancel])
  rw [betaSymmetricSaddleAmplitude_def, ite_eq_right hu, sub_add_cancel]

/-- The translated coordinate has unit derivative. -/
private theorem hasDerivAt_betaSaddleShift (r v : ℝ) :
    HasDerivAt (betaSaddleShift r) (1 : ℂ) v := by
  have H := (Complex.ofRealCLM.hasDerivAt (x := v)).sub_const (I * (r / 4 : ℝ))
  simpa only [betaSaddleShift, ofRealCLM_apply, ofReal_one] using! H

/-- Exponential estimate for horizontal connecting integrals. -/
private theorem betaSaddleKernel_horizontal_bound {s x t a b y d : ℝ}
    (ht : 0 ≤ t) (ha : x < a) (hb : x < b)
    (hphi : ∀ q ∈ uIcc a b, (betaSymmetricPhase s (betaSaddleVertical q y)).re ≤ -d) :
    ‖∫ q in a..b, betaSaddleKernel s x t (betaSaddleVertical q y)‖ ≤
      (|b - a| / (min a b - x)) * Real.exp (-d * t) := by
  have hp : 0 < min a b - x := sub_pos.mpr (lt_min ha hb)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-d * t) / (min a b - x)) ?_).trans_eq ?_
  · intro q hq
    have hu : q ∈ uIcc a b := uIoc_subset_uIcc hq
    have hq' : min a b ≤ q := hu.1
    have hn : min a b - x ≤ ‖betaSaddleVertical q y - (x : ℂ)‖ := by
      exact (sub_le_sub_right hq' x).trans
        (by simpa only [sub_re, betaSaddleVertical_re, ofReal_re] using
          re_le_norm (betaSaddleVertical q y - (x : ℂ)))
    dsimp only [betaSaddleKernel]
    simp only [norm_div, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le hp hn |>.trans'
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    calc
      t * (betaSymmetricPhase s (betaSaddleVertical q y)).re ≤ t * (-d) :=
        mul_le_mul_of_nonneg_left (hphi q hu) ht
      _ = -d * t := mul_comm _ _
  · ring

/-- The Gaussian factor in the normalized symmetric beta coordinate. -/
@[expose]
def betaSaddleGaussian (t : ℝ) (u : ℂ) : ℂ := exp (-(t : ℂ) * u ^ 2 / 2)

/-- Factor the transformed kernel into the Gaussian and a meromorphic amplitude. -/
private theorem betaSaddleGaussian_mul_eq {s x r : ℝ}
    (hr : 0 < r) (hη : Real.betaEta s x ≤ 0) (t v : ℝ)
    (hphase : betaSymmetricPhase s (betaSymmetricSaddleInverse s (betaSaddleShift r v)) =
      -(betaSaddleShift r v) ^ 2 / 2) :
    let u := betaSaddleShift r v
    let g := betaSymmetricSaddleInverse s
    betaSaddleKernel s x t (g u) * deriv g u =
      betaSaddleGaussian t u *
        (betaSymmetricSaddleAmplitude s x u + (u + I * (Real.betaEta s x : ℂ))⁻¹) := by
  dsimp only [betaSaddleKernel, betaSaddleGaussian]
  have H := betaSaddleAmplitude_of_shift hr hη v
  dsimp only at H
  rw [hphase, ← H, show (t : ℂ) * (-(betaSaddleShift r v) ^ 2 / 2) =
    -(t : ℂ) * (betaSaddleShift r v) ^ 2 / 2 by ring]
  simp only [div_eq_mul_inv]
  ring

/-- Deform the original contour to the shifted segment with exponentially small error. -/
private theorem betaSaddleInitialDeformation {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≤ s) :
    ∃ r > (0 : ℝ), AnalyticOnNhd ℂ (betaSymmetricSaddleAmplitude s x) (Metric.ball 0 (2 * r)) ∧
      ∃ C ≥ (0 : ℝ), ∀ t ≥ 1,
        ‖(2 * π * I * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
            (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ)) -
          ∫ v in -r..r, betaSaddleGaussian t (betaSaddleShift r v) *
            (betaSymmetricSaddleAmplitude s x (betaSaddleShift r v) +
              (betaSaddleShift r v + I * (Real.betaEta s x : ℂ))⁻¹)‖ ≤
          C * Real.exp (-(r ^ 2 / 8) * t) := by
  obtain ⟨r, hr, hg, hA, hphi, hc, hgs, hl, hh, hconn⟩ :=
    betaSaddlePhase_local_data hs hs1 hx hx1
  let α := Real.sqrt (s * (1 - s))
  let c := s + α * r / 4
  let g := betaSymmetricSaddleInverse s
  let w := betaSaddleShift r
  let U := Metric.ball (0 : ℂ) (2 * r)
  let d := r ^ 2 / 8
  let l := (g (w (-r))).im
  let h := (g (w r)).im
  let a := (g (w (-r))).re
  let b := (g (w r)).re
  let S := Complex.re ⁻¹' Ioo x 1
  have hxc : x < c := hxs.trans_lt hc.1
  have hη := betaEta_nonpos_of_le hs hs1 hx hx1 hxs
  have hI (t : ℝ) (ht : 0 < t) :=
    betaSymmetricSaddleVertical (c := c) hs hs1 ht hx hxc hc.2
  have hcontour l₀ (hl₀ : l₀ ∈ ({-r, r} : Set ℝ)) q
      (hq : q ∈ uIcc c (g (w l₀)).re) :
      q ∈ Ioo x 1 ∧ (betaSymmetricPhase s (betaSaddleVertical q (g (w l₀)).im)).re ≤ -d := by
    have H := hconn l₀ hl₀ q hq
    exact ⟨⟨hxs.trans_lt H.1.1, H.1.2⟩, H.2⟩
  have hL : -r ∈ ({-r, r} : Set ℝ) := mem_insert _ _
  have hH : r ∈ ({-r, r} : Set ℝ) := mem_insert_of_mem _ (mem_singleton _)
  have han := hcontour (-r) hL a right_mem_uIcc
  have hbn := hcontour r hH b right_mem_uIcc
  obtain ⟨C₀, hC₀, htail⟩ := betaSaddleKernel_tail_bound hs hs1 hx hxc hc.2 hl hh
    (hcontour (-r) hL c left_mem_uIcc).2 (hcontour r hH c left_mem_uIcc).2
    (fun t ht => (hI t (zero_lt_one.trans_le ht)).1)
  let CL := |a - c| / (min c a - x)
  let CH := |b - c| / (min c b - x)
  refine ⟨r, hr, hA, CL + CH + C₀, ?_, ?_⟩
  · have hlc : 0 ≤ CL := div_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_min hxc.le han.1.1.le))
    have hhc : 0 ≤ CH := div_nonneg (abs_nonneg _) (sub_nonneg.mpr (le_min hxc.le hbn.1.1.le))
    linarith
  intro t ht
  change ‖_ - _‖ ≤ (CL + CH + C₀) * Real.exp (-d * t)
  have htpos : 0 < t := zero_lt_one.trans_le ht
  let K := betaSaddleKernel s x t
  obtain ⟨P, hP⟩ := isExactOn_betaSaddleKernel (t := t) hs hs1 hx hx1
  have hK : ContinuousOn K S := fun z hz =>
    (analyticAt_betaSaddleKernel (t := t) hs hs1 hx hz).continuousAt.continuousWithinAt
  have hvPrim : (∫ y in l..h, K (betaSaddleVertical c y) * I) =
      P (betaSaddleVertical c h) - P (betaSaddleVertical c l) :=
    integral_mul_deriv_path_eq_sub hP hK
      (fun y _ => by
        change (betaSaddleVertical c y).re ∈ Ioo x 1
        rw [betaSaddleVertical_re]
        exact ⟨hxc, hc.2⟩)
      (fun y _ => hasDerivAt_betaSaddleVertical_y c y) continuousOn_const
  have hPconn (v : ℝ) (hv : v ∈ ({-r, r} : Set ℝ)) :
      (∫ q in c..(g (w v)).re, K (betaSaddleVertical q (g (w v)).im)) =
        P (g (w v)) - P (betaSaddleVertical c (g (w v)).im) := by
    rw [← betaSaddleVertical_re_im (g (w v))]
    have H := integral_mul_deriv_path_eq_sub hP hK
      (γ := fun q : ℝ => betaSaddleVertical q (g (w v)).im)
      (a := c) (b := (g (w v)).re)
      (fun q hq => by
        change (betaSaddleVertical q (g (w v)).im).re ∈ Ioo x 1
        rw [betaSaddleVertical_re]
        exact (hcontour v hv q hq).1)
      (fun q _ => hasDerivAt_betaSaddleVertical_c q (g (w v)).im) continuousOn_const
    simpa only [mul_one, betaSaddleVertical_re, betaSaddleVertical_im] using H
  have hπ : ∀ v ∈ uIcc (-r) r, w v ∈ U := by
    have hrr : -r ≤ r := by linarith
    intro v hv
    rw [uIcc_of_le hrr] at hv
    change w v ∈ Metric.ball (0 : ℂ) (2 * r)
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_betaSaddleShift_le hr hv]
  have hpCurve : (∫ v in -r..r, K (g (w v)) * deriv g (w v)) =
      P (g (w r)) - P (g (w (-r))) := by
    refine integral_mul_deriv_path_eq_sub hP hK (γ := fun v => g (w v)) ?_ ?_ ?_
    · intro v hv
      have H : -r ≤ r := by linarith
      rw [uIcc_of_le H] at hv
      exact ⟨hxs.trans_lt (hgs _ hv).1, (hgs _ hv).2⟩
    · intro v hv
      have H := ((hg _ (hπ v hv)).differentiableAt.hasDerivAt).scomp v
        (hasDerivAt_betaSaddleShift r v)
      simpa only [Function.comp_def, one_smul] using H
    · have hcont : ContinuousOn (deriv g) U := fun z hz =>
        (hg z hz).deriv.continuousAt.continuousWithinAt
      exact hcont.comp (HasDerivAt.continuousOn (fun v _ => hasDerivAt_betaSaddleShift r v)) hπ
  have hKcurve : (∫ v in -r..r, K (g (w v)) * deriv g (w v)) =
      ∫ v in -r..r, betaSaddleGaussian t (w v) *
        (betaSymmetricSaddleAmplitude s x (w v) + (w v + I * (Real.betaEta s x : ℂ))⁻¹) := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact betaSaddleGaussian_mul_eq hr hη t v (hphi _ (hπ v hv))
  have hKvert : (∫ y, K (betaSaddleVertical c y) * I) =
      2 * π * I * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
        (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) := by
    rw [MeasureTheory.integral_mul_const]
    change (∫ y : ℝ, exp ((t : ℂ) * betaSymmetricPhase s ((c : ℂ) + y * I)) /
      ((c : ℂ) + y * I - x)) * I = _
    rw [(hI t htpos).2]
    ring
  have hsplit : (∫ y, K (betaSaddleVertical c y) * I) =
      (∫ y in l..h, K (betaSaddleVertical c y) * I) +
        (∫ y in (Ioc l h)ᶜ, K (betaSaddleVertical c y)) * I := by
    rw [intervalIntegral.integral_of_le (hl.trans hh).le, ← MeasureTheory.integral_mul_const]
    exact (integral_add_compl (s := Ioc l h) measurableSet_Ioc ((hI t htpos).1.mul_const I)).symm
  have he : (∫ y, K (betaSaddleVertical c y) * I) -
      (∫ v in -r..r, K (g (w v)) * deriv g (w v)) =
      (∫ q in c..a, K (betaSaddleVertical q l)) - (∫ q in c..b, K (betaSaddleVertical q h)) +
        (∫ y in (Ioc l h)ᶜ, K (betaSaddleVertical c y)) * I := by
    rw [hsplit, hvPrim, hpCurve]
    dsimp only [a, b, l, h]
    rw [hPconn (-r) hL, hPconn r hH]
    ring
  rw [← hKvert, ← hKcurve, he]
  calc
    _ ≤ ‖(∫ q in c..a, K (betaSaddleVertical q l)) -
        (∫ q in c..b, K (betaSaddleVertical q h))‖ +
        ‖(∫ y in (Ioc l h)ᶜ, K (betaSaddleVertical c y)) * I‖ := norm_add_le _ _
    _ ≤ CL * Real.exp (-d * t) + CH * Real.exp (-d * t) + C₀ * Real.exp (-d * t) := by
      rw [norm_mul, norm_I, mul_one]
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (htail t ht)
      · exact betaSaddleKernel_horizontal_bound htpos.le hxc han.1.1
          (fun q hq => (hcontour (-r) hL q hq).2)
      · exact betaSaddleKernel_horizontal_bound htpos.le hxc hbn.1.1
          (fun q hq => (hcontour r hH q hq).2)
    _ = _ := by ring

/-! ## Pole subtraction and return to the real segment -/

/-- The translated saddle coordinate has height −r/4. -/
private theorem betaSaddleShift_eq_vertical (r v : ℝ) :
    betaSaddleShift r v = betaSaddleVertical v (-r / 4) := by
  simp only [betaSaddleShift, betaSaddleVertical, neg_div, ofReal_neg]
  ring

/-- At height zero the vertical coordinate equals its abscissa. -/
private theorem betaSaddleVertical_zero (v : ℝ) :
    betaSaddleVertical v 0 = (v : ℂ) := by simp [betaSaddleVertical]

/-- Bound the vertical point norm by the sum of absolute coordinates. -/
private theorem norm_betaSaddleVertical_le (v y : ℝ) :
    ‖betaSaddleVertical v y‖ ≤ |v| + |y| := by
  have H := norm_add_le (v : ℂ) ((y : ℂ) * I)
  simpa only [betaSaddleVertical, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] using H

/-- Norm of the Gaussian at a complex point in vertical coordinates. -/
private theorem norm_betaSaddleGaussian_vertical (t v y : ℝ) :
    ‖betaSaddleGaussian t (betaSaddleVertical v y)‖ = Real.exp (t * (y ^ 2 - v ^ 2) / 2) := by
  rw [betaSaddleGaussian, norm_exp]
  congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, pow_two]
  simp [mul_re, mul_im, pow_two]
  ring

/-- The saddle Gaussian is entire. -/
private theorem analyticAt_betaSaddleGaussian (t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (betaSaddleGaussian t) z := by
  change AnalyticAt ℂ (fun u : ℂ => exp (-(t : ℂ) * u ^ 2 / 2)) z
  fun_prop

/-- Continuity of the saddle Gaussian. -/
private theorem continuous_betaSaddleGaussian (t : ℝ) : Continuous (betaSaddleGaussian t) :=
  continuous_iff_continuousAt.mpr fun z => (analyticAt_betaSaddleGaussian t z).continuousAt

/-- Continuity of the translated coordinate. -/
private theorem continuous_betaSaddleShift (r : ℝ) : Continuous (betaSaddleShift r) :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_betaSaddleShift r v).continuousAt

/-- Move the analytic amplitude integral back to the real segment. -/
private theorem betaSaddleDeformAmplitude {A : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hA : AnalyticOnNhd ℂ A (Metric.ball 0 (2 * r))) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖(∫ v in -r..r, betaSaddleGaussian t (betaSaddleShift r v) * A (betaSaddleShift r v)) -
        (∫ v in -r..r, betaSaddleGaussian t v * A v)‖ ≤
        C * Real.exp (-(r ^ 2 / 8) * t) := by
  let U := Metric.ball (0 : ℂ) (2 * r)
  let K := Metric.closedBall (0 : ℂ) (3 * r / 2)
  have hKU : K ⊆ U := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (3 * r / 2)).exists_bound_of_continuousOn
    (hA.continuousOn.mono hKU)
  have hM₀ : 0 ≤ M :=
    (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by linarith)))
  let C := (r / 2) * M
  refine ⟨C, mul_nonneg (by positivity) hM₀, fun t ht => ?_⟩
  let F (z : ℂ) := betaSaddleGaussian t z * A z
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    exact (analyticAt_betaSaddleGaussian t z).mul (hA z hz)
  obtain ⟨P, hP⟩ := TauCeti.Contour.isExactOn_of_starConvex Metric.isOpen_ball
    ((convex_ball (0 : ℂ) (2 * r)).starConvex (Metric.mem_ball_self (by linarith)))
    hF.differentiableOn
  have hrr : -r ≤ r := by linarith
  have hre : MapsTo (fun v : ℝ => (v : ℂ)) (uIcc (-r) r) U := by
    intro v hv
    rw [uIcc_of_le hrr] at hv
    change (v : ℂ) ∈ Metric.ball 0 (2 * r)
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hv).trans_lt (by linarith)
  have hshift : MapsTo (betaSaddleShift r) (uIcc (-r) r) U := by
    intro v hv
    rw [uIcc_of_le hrr] at hv
    change betaSaddleShift r v ∈ Metric.ball 0 (2 * r)
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_betaSaddleShift_le hr hv]
  have hFcont : ContinuousOn F U := hF.continuousOn
  have hFreal :
      (∫ v in -r..r, F v) = P r - P (-r : ℝ) := by
    have H := integral_mul_deriv_path_eq_sub hP hFcont hre
      (fun v _ => by simpa only [ofRealCLM_apply, ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := v))) continuousOn_const
    simpa only [mul_one] using H
  have hFshift :
      (∫ v in -r..r, F (betaSaddleShift r v)) =
        P (betaSaddleShift r r) - P (betaSaddleShift r (-r)) := by
    have H := integral_mul_deriv_path_eq_sub hP hFcont hshift
      (fun v _ => hasDerivAt_betaSaddleShift r v) continuousOn_const
    simpa only [mul_one] using H
  have he : -r / 4 ≤ (0 : ℝ) := by linarith
  have hJoinK (v : ℝ) (hv : |v| = r) : MapsTo (betaSaddleVertical v) (uIcc (-r / 4) 0) K := by
    intro y hy
    rw [uIcc_of_le he] at hy
    change betaSaddleVertical v y ∈ Metric.closedBall 0 (3 * r / 2)
    rw [Metric.mem_closedBall, dist_zero_right]
    have H := norm_betaSaddleVertical_le v y
    rw [hv, abs_of_nonpos hy.2] at H
    linarith [hy.1]
  have hJ (v : ℝ) (hv : |v| = r) :
      (∫ y in -r / 4..0, F (betaSaddleVertical v y) * I) = P v - P (betaSaddleShift r v) := by
    have H := integral_mul_deriv_path_eq_sub hP hFcont
      (fun y hy => hKU (hJoinK v hv hy)) (fun y _ => hasDerivAt_betaSaddleVertical_y v y)
      continuousOn_const
    simpa only [betaSaddleVertical_zero, ← betaSaddleShift_eq_vertical] using H
  have hb (v : ℝ) (hv : |v| = r) :
      ‖∫ y in -r / 4..0, F (betaSaddleVertical v y) * I‖ ≤
        (r / 4 * M) * Real.exp (-(r ^ 2 / 8) * t) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M * Real.exp (-(r ^ 2 / 8) * t)) ?_).trans_eq ?_
    · intro y hy
      have hyK := hJoinK v hv (uIoc_subset_uIcc hy)
      have hyI : y ∈ Icc (-r / 4) 0 := by
        simpa only [uIcc_of_le he] using (uIoc_subset_uIcc hy)
      have hy' : |y| ≤ r / 4 := by rw [abs_of_nonpos hyI.2]; linarith [hyI.1]
      have hY := pow_le_pow_left₀ (abs_nonneg y) hy' 2
      have hV := congrArg (fun z : ℝ => z ^ 2) hv
      simp only [sq_abs] at hY hV
      dsimp only [F]
      rw [norm_mul, norm_I, mul_one, norm_mul, norm_betaSaddleGaussian_vertical, mul_comm M]
      refine mul_le_mul ?_ (hM _ hyK) (norm_nonneg _) (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      have hY' : (y ^ 2 - v ^ 2) / 2 ≤ -(r ^ 2 / 8) := by linarith [sq_nonneg r]
      linarith [mul_le_mul_of_nonneg_left hY' (zero_le_one.trans ht)]
    · rw [zero_sub, abs_neg, abs_of_nonpos he]
      ring
  have hpr : |r| = r := abs_of_pos hr
  have hnr : |-r| = r := (abs_neg r).trans hpr
  have hdiff : (∫ v in -r..r, F (betaSaddleShift r v)) - (∫ v in -r..r, F v) =
      (∫ y in -r / 4..0, F (betaSaddleVertical (-r) y) * I) -
        (∫ y in -r / 4..0, F (betaSaddleVertical r y) * I) := by
    rw [hFshift, hFreal, hJ (-r) hnr, hJ r hpr]
    push_cast
    ring
  change ‖(∫ v in -r..r, F (betaSaddleShift r v)) - (∫ v in -r..r, F v)‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (r / 4 * M) * Real.exp (-(r ^ 2 / 8) * t) +
        (r / 4 * M) * Real.exp (-(r ^ 2 / 8) * t) := add_le_add (hb (-r) hnr) (hb r hpr)
    _ = _ := by dsimp only [C]; ring

/-- Gaussian times the simple pole factor on the shifted contour. -/
private def betaSaddlePole (r η t v : ℝ) : ℂ :=
  betaSaddleGaussian t (betaSaddleShift r v) * (betaSaddleShift r v + I * (η : ℂ))⁻¹

/-- Gaussian norm bound for the shifted pole term. -/
private theorem betaSaddlePole_norm_le {r η : ℝ} (hr : 0 < r) (hη : η ≤ 0) (t v : ℝ) :
    ‖betaSaddlePole r η t v‖ ≤ Real.exp (t * ((r / 4) ^ 2 - v ^ 2) / 2) / (r / 4) := by
  have h₀ : 0 < r / 4 := div_pos hr (by norm_num)
  have hden : r / 4 ≤ ‖betaSaddleShift r v + I * (η : ℂ)‖ := by
    apply le_trans _ (abs_im_le_norm _)
    rw [betaSaddleShift_add_pole_im, abs_of_nonpos (by linarith)]
    linarith
  rw [betaSaddlePole, norm_mul, norm_inv, betaSaddleShift_eq_vertical,
    norm_betaSaddleGaussian_vertical, neg_div, neg_sq, ← div_eq_mul_inv]
  rw [betaSaddleShift_eq_vertical, neg_div] at hden
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le h₀ hden

/-- Integrability of the shifted pole term. -/
private theorem integrable_betaSaddlePole {r η t : ℝ} (hr : 0 < r) (hη : η ≤ 0) (ht : 0 < t) :
    Integrable (betaSaddlePole r η t) := by
  have H := ((integrable_exp_neg_mul_sq (show 0 < t / 2 by positivity)).const_mul
    (Real.exp (t * (r / 4) ^ 2 / 2))).div_const (r / 4)
  have hcont : Continuous (betaSaddlePole r η t) :=
    ((continuous_betaSaddleGaussian t).comp (continuous_betaSaddleShift r)).mul
      (((continuous_betaSaddleShift r).add continuous_const).inv₀
        (betaSaddleShift_add_pole_ne_zero hr hη))
  refine H.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v => (betaSaddlePole_norm_le hr hη t v).trans_eq ?_)
  rw [← Real.exp_add]
  congr 2
  ring

/-- Exponential error bound for truncating the pole integral. -/
private theorem betaSaddlePole_tail {r η : ℝ} (hr : 0 < r) (hη : η ≤ 0) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 1,
      ‖(∫ v : ℝ, betaSaddlePole r η t v) - (∫ v in -r..r, betaSaddlePole r η t v)‖ ≤
        C * Real.exp (-(r ^ 2 / 8) * t) := by
  let G (v : ℝ) := Real.exp (-(1 / 4 : ℝ) * v ^ 2) / (r / 4)
  let U := (Ioc (-r) r)ᶜ
  let C := ∫ v in U, G v
  have hG : Integrable G :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).div_const (r / 4)
  have hc : 0 ≤ C := integral_nonneg (fun _ => by dsimp only [G]; positivity)
  have hr' : -r ≤ r := by linarith
  refine ⟨C, hc, fun t ht => ?_⟩
  have hF := integrable_betaSaddlePole hr hη (zero_lt_one.trans_le ht)
  rw [intervalIntegral.integral_of_le hr',
    ← integral_add_compl (s := Ioc (-r) r) measurableSet_Ioc hF, add_sub_cancel_left]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show C * Real.exp (-(r ^ 2 / 8) * t) =
    ∫ v in U, G v * Real.exp (-(r ^ 2 / 8) * t) by rw [MeasureTheory.integral_mul_const]]
  refine integral_mono_ae hF.norm.integrableOn (hG.mul_const _).integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioc.compl fun v hv => ?_)
  have hv' : r ≤ |v| := by
    by_cases hm : v ≤ -r
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have hvr : r < v := lt_of_not_ge (fun H => hv ⟨lt_of_not_ge hm, H⟩)
      exact hvr.le.trans (le_abs_self _)
  have hv₂ := pow_le_pow_left₀ hr.le hv' 2
  rw [sq_abs] at hv₂
  refine (betaSaddlePole_norm_le hr hη t v).trans ?_
  dsimp only [G]
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h₁ : 0 ≤ v ^ 2 - r ^ 2 := sub_nonneg.mpr hv₂
  have h₂ : 0 ≤ (t - 1) * (v ^ 2 - r ^ 2) := mul_nonneg (sub_nonneg.mpr ht) h₁
  have h₃ : 0 ≤ (t - 1) * r ^ 2 := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg r)
  nlinarith only [h₁, h₂, h₃, sq_nonneg r]

/-- Evaluate the full shifted Gaussian pole integral. -/
private theorem betaSaddlePole_whole {r t η : ℝ} (hr : 0 < r) (ht : 0 < t) (hη : η ≤ 0) :
    (∫ v : ℝ, betaSaddlePole r η t v) =
      (π : ℂ) * I * exp (((t * η ^ 2 / 2 : ℝ) : ℂ)) *
        (TauCeti.Real.erfc (-η * Real.sqrt (t / 2)) : ℂ) := by
  have H := DLMF.Confluent.integral_gaussian_shifted_pole (a := t / 2) (ε := r / 4)
    (by positivity) (by positivity) hη
  rw [show t / 2 * η ^ 2 = t * η ^ 2 / 2 by ring] at H
  convert H using 1
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  rw [betaSaddlePole, betaSaddleGaussian, betaSaddleShift, ← div_eq_mul_inv]
  congr 2
  push_cast
  ring

/-- A finite real Gaussian integral of the analytic beta amplitude gives the normalized
incomplete beta remainder up to exponential error, for fixed `x ≤ s`.
Temme (11.45)–(11.46). -/
theorem betaSaddle_poleSubtractedIntegral {s x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≤ s) :
    ∃ r > (0 : ℝ), AnalyticOnNhd ℂ (betaSymmetricSaddleAmplitude s x) (Metric.ball 0 (2 * r)) ∧
      ∃ C ≥ (0 : ℝ), ∀ t ≥ 1,
        ‖(2 * π * I * exp (((t * Real.betaEta s x ^ 2 / 2 : ℝ) : ℂ)) *
            ((TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) -
              (TauCeti.Real.erfc (-Real.betaEta s x * Real.sqrt (t / 2)) : ℂ) / 2)) -
          ∫ v in -r..r, betaSaddleGaussian t v * betaSymmetricSaddleAmplitude s x v‖ ≤
          C * Real.exp (-(r ^ 2 / 8) * t) := by
  obtain ⟨r, hr, hA, C₁, hC₁, h₁⟩ := betaSaddleInitialDeformation hs hs1 hx hx1 hxs
  obtain ⟨C₂, hC₂, h₂⟩ := betaSaddleDeformAmplitude hr hA
  have hη := betaEta_nonpos_of_le hs hs1 hx hx1 hxs
  obtain ⟨C₃, hC₃, h₃⟩ := betaSaddlePole_tail hr hη
  refine ⟨r, hr, hA, C₁ + C₂ + C₃, by linarith, fun t ht => ?_⟩
  let A := betaSymmetricSaddleAmplitude s x
  let η := Real.betaEta s x
  let w := betaSaddleShift r
  let E := Real.exp (-(r ^ 2 / 8) * t)
  let X := 2 * π * I * exp (((t * η ^ 2 / 2 : ℝ) : ℂ)) *
    (TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ)
  let Ac := ∫ v in -r..r, betaSaddleGaussian t (w v) * A (w v)
  let Ar := ∫ v in -r..r, betaSaddleGaussian t v * A v
  let Pc := ∫ v in -r..r, betaSaddlePole r η t v
  let Pw := ∫ v : ℝ, betaSaddlePole r η t v
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hsplit :
      (∫ v in -r..r, betaSaddleGaussian t (w v) * (A (w v) + (w v + I * (η : ℂ))⁻¹)) =
        Ac + Pc := by
    simp_rw [mul_add]
    refine intervalIntegral.integral_add ?_ (integrable_betaSaddlePole hr hη ht').intervalIntegrable
    have hmap : MapsTo w (uIcc (-r) r) (Metric.ball 0 (2 * r)) := by
      intro v hv
      rw [uIcc_of_le (by linarith : -r ≤ r)] at hv
      rw [Metric.mem_ball, dist_zero_right]
      linarith [norm_betaSaddleShift_le hr hv]
    have hw : Continuous w := continuous_betaSaddleShift r
    have hG : Continuous (betaSaddleGaussian t) := continuous_betaSaddleGaussian t
    exact ((hG.comp hw).continuousOn.mul
      (hA.continuousOn.comp hw.continuousOn hmap)).intervalIntegrable
  have H₁ : ‖X - (Ac + Pc)‖ ≤ C₁ * E := by
    have H := h₁ t ht
    change ‖X - ∫ v in -r..r, betaSaddleGaussian t (w v) * (A (w v) + (w v + I * (η : ℂ))⁻¹)‖ ≤
      C₁ * E at H
    rwa [hsplit] at H
  have H₂ : ‖Ac - Ar‖ ≤ C₂ * E := h₂ t ht
  have H₃ : ‖Pc - Pw‖ ≤ C₃ * E := by
    rw [← norm_neg, neg_sub]
    exact h₃ t ht
  have hX :
      (2 * π * I * exp (((t * η ^ 2 / 2 : ℝ) : ℂ)) *
        ((TauCeti.regularizedIncompleteBeta (t * s) (t * (1 - s)) x : ℂ) -
          (TauCeti.Real.erfc (-η * Real.sqrt (t / 2)) : ℂ) / 2)) = X - Pw := by
    dsimp only [X, Pw]
    rw [betaSaddlePole_whole hr ht' hη]
    ring
  change ‖_ - Ar‖ ≤ (C₁ + C₂ + C₃) * E
  rw [hX, show X - Pw - Ar = (X - (Ac + Pc)) + (Ac - Ar) + (Pc - Pw) by ring]
  have H₁₂ := (norm_add_le (X - (Ac + Pc)) (Ac - Ar)).trans (add_le_add H₁ H₂)
  exact ((norm_add_le _ _).trans (add_le_add H₁₂ H₃)).trans_eq (by ring)

end DLMF.Statistical
