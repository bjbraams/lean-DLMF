/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import DLMF.IncompleteGamma.Asymptotics.UniformCoordinates
import DLMF.Elementary.Basic.LambertWLogMap
import DLMF.IncompleteGamma.Asymptotics.PositiveRatioInverse
import DLMF.IncompleteGamma.Asymptotics.FixedRatioKernel
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PathConnected

/-!
# Analytic saddle inverse for the diagonal incomplete Gamma function

The inverse of the phase `v - log v - 1 = η²/2` starts with `v = 1 + η + O(η²)`.
It continues through the sector `|arg η| < 3π/4` by the two shifted Wright omega
formulas on either side of the positive real axis. On the portion of a disk
within this sector it agrees with the canonical Gamma transition coordinate.
-/

public noncomputable section

open Complex Filter Set DLMF.Elementary
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaAsymptotics

/-- The open sector of the diagonal saddle inverse, with the origin removed. -/
@[expose] def diagonalSaddleSector : Set ℂ := {η | 0 < η.re + |η.im|}

/-- The two shifts of the Wright omega formula in the upper and lower halves of the sector. -/
private def diagonalOmegaArg (η : ℂ) (upper : Bool) : ℂ :=
  -(1 + η ^ 2 / 2) + (if upper then -(π : ℂ) else π) * I

/-- The diagonal saddle inverse analytically continued along the stated sector. -/
@[irreducible] def diagonalSaddleInverse (η : ℂ) : ℂ :=
  if 0 < η.im then -lambertLogMapInv (diagonalOmegaArg η true)
  else if η.im < 0 then -lambertLogMapInv (diagonalOmegaArg η false)
  else positiveRatioInverse (1 + η ^ 2 / 2)

/-- Imaginary part of the diagonal saddle phase. -/
private theorem diagonalPhase_im (η : ℂ) : (1 + η ^ 2 / 2).im = η.re * η.im := by
  rw [pow_two]
  simp [div_ofNat_im, mul_im]
  ring

/-- Real part of the diagonal saddle phase. -/
private theorem diagonalPhase_re (η : ℂ) :
    (1 + η ^ 2 / 2).re = 1 + (η.re ^ 2 - η.im ^ 2) / 2 := by
  rw [pow_two]
  simp [div_ofNat_re, mul_re, pow_two]

/-- The diagonal saddle sector is open. -/
private theorem isOpen_diagonalSaddleSector : IsOpen diagonalSaddleSector :=
  isOpen_lt continuous_const (continuous_re.add continuous_im.abs)

/-- The transformed argument belongs to the domain of the omega function. -/
private theorem diagonalOmegaArg_mem {η : ℂ} (hη : η ∈ diagonalSaddleSector)
    (upper : Bool) (hi : if upper then 0 < η.im else η.im < 0) :
    diagonalOmegaArg η upper ∈ lambertOmegaDomain := by
  change 0 < η.re + |η.im| at hη
  rw [mem_lambertOmegaDomain]
  rcases le_or_gt η.re 0 with hr | hr
  · have hh := mul_pos hη (show 0 < |η.im| - η.re by linarith)
    rw [show (η.re + |η.im|) * (|η.im| - η.re) = |η.im| ^ 2 - η.re ^ 2 by ring, sq_abs] at hh
    have hphase : (1 + η ^ 2 / 2).re < 1 := by rw [diagonalPhase_re]; linarith
    rcases upper with _ | _ <;> left <;>
      rw [diagonalOmegaArg, add_re, neg_re] <;> simpa [mul_re] using hphase
  · rcases upper with _ | _
    · change η.im < 0 at hi
      right
      have hh : π < (diagonalOmegaArg η false).im := by
        rw [diagonalOmegaArg, add_im, neg_im, diagonalPhase_im]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_im, I_re, I_im, mul_one, mul_zero,
          add_zero, ofReal_re]
        linarith [mul_neg_of_pos_of_neg hr hi]
      rw [abs_of_pos (Real.pi_pos.trans hh)]
      exact hh.ne'
    · change 0 < η.im at hi
      right
      have hh : (diagonalOmegaArg η true).im < -π := by
        rw [diagonalOmegaArg, add_im, neg_im, diagonalPhase_im]
        simp only [↓reduceIte, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, neg_re,
          ofReal_re]
        linarith [mul_pos hr hi]
      rw [abs_of_neg (hh.trans (neg_lt_zero.mpr Real.pi_pos))]
      linarith

/-- Identify the saddle inverse with the positive ratio inverse. -/
private theorem diagonalSaddleInverse_eq_positiveRatioInverse {η : ℂ} (hr : 0 < η.re) :
    diagonalSaddleInverse η = positiveRatioInverse (1 + η ^ 2 / 2) := by
  unfold diagonalSaddleInverse
  split_ifs with h h
  · have hh : 0 < (1 + η ^ 2 / 2).im := by
      rw [diagonalPhase_im]
      exact mul_pos hr h
    simpa [diagonalOmegaArg, neg_mul, sub_eq_add_neg] using
      (positiveRatioInverse_eq_neg_omega_of_im_pos hh).symm
  · have hh : (1 + η ^ 2 / 2).im < 0 := by
      rw [diagonalPhase_im]
      exact mul_neg_of_pos_of_neg hr h
    simpa [diagonalOmegaArg] using (positiveRatioInverse_eq_neg_omega_of_im_neg hh).symm
  · rfl

/-- Differentiability of the diagonal inverse phase. -/
private theorem differentiableAt_diagonalSaddleInverse {η : ℂ}
    (hη : η ∈ diagonalSaddleSector) : DifferentiableAt ℂ diagonalSaddleInverse η := by
  have hp : Differentiable ℂ (fun u : ℂ => 1 + u ^ 2 / 2) := by fun_prop
  by_cases hr : 0 < η.re
  · have hs : (1 + η ^ 2 / 2) - 1 ∈ slitPlane := by
      rw [add_sub_cancel_left, mem_slitPlane_iff]
      rcases eq_or_ne η.im 0 with hi | hi
      · left
        have h : 0 < (1 + η ^ 2 / 2).re - 1 := by
          rw [diagonalPhase_re, hi]
          nlinarith [sq_pos_of_pos hr]
        simpa [diagonalPhase_re] using h
      · right
        have h : (1 + η ^ 2 / 2).im ≠ 0 := by rw [diagonalPhase_im]; exact mul_ne_zero hr.ne' hi
        simpa using h
    have hh := (hasDerivAt_positiveRatioInverse hs).differentiableAt.comp η (hp η)
    apply hh.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hr] with u hu
    exact diagonalSaddleInverse_eq_positiveRatioInverse hu
  · change 0 < η.re + |η.im| at hη
    rcases lt_or_gt_of_ne (show η.im ≠ 0 by intro h; rw [h, abs_zero, add_zero] at hη; exact hr hη)
      with hi | hi
    · have hq : Differentiable ℂ (fun u => diagonalOmegaArg u false) := by
        unfold diagonalOmegaArg
        fun_prop
      have hh := ((differentiableAt_lambertLogMapInv (diagonalOmegaArg_mem hη false hi)).comp
        η (hq η)).neg
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hi] with u hu
      simp only [diagonalSaddleInverse, ite_eq_right (not_lt.mpr hu.le), ite_eq_left hu,
        Pi.neg_apply, Function.comp_apply]
    · have hq : Differentiable ℂ (fun u => diagonalOmegaArg u true) := by
        unfold diagonalOmegaArg
        fun_prop
      have hh := ((differentiableAt_lambertLogMapInv (diagonalOmegaArg_mem hη true hi)).comp
        η (hq η)).neg
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hi] with u hu
      simp only [diagonalSaddleInverse, ite_eq_left hu, Pi.neg_apply, Function.comp_apply]

/-- The inverse phase avoids one off the saddle. -/
private theorem diagonalSaddleInverse_ne_one {η : ℂ} (hη : η ∈ diagonalSaddleSector) :
    diagonalSaddleInverse η ≠ 1 := by
  unfold diagonalSaddleInverse
  have homega {upper : Bool} (hi : if upper then 0 < η.im else η.im < 0) :
      -lambertLogMapInv (diagonalOmegaArg η upper) ≠ 1 := by
    have h := (lambertLogMapInv_spec (diagonalOmegaArg_mem hη upper hi)).1
    intro he
    have hn : lambertLogMapInv (diagonalOmegaArg η upper) = -1 := by linear_combination -he
    rw [hn, mem_slitPlane_iff] at h
    norm_num at h
  split_ifs with hi hj
  · exact homega (upper := true) hi
  · exact homega (upper := false) hj
  · have hi0 : η.im = 0 := le_antisymm (not_lt.mp hi) (not_lt.mp hj)
    have hph : 1 < (1 + η ^ 2 / 2).re := by
      change 0 < η.re + |η.im| at hη
      rw [hi0, abs_zero, add_zero] at hη
      rw [diagonalPhase_re, hi0]
      nlinarith [sq_pos_of_pos hη]
    have hroot := positiveRatioInverse_spec (ζ := 1 + η ^ 2 / 2) (Or.inl (by simpa using hph))
    have hz : (1 + η ^ 2 / 2).im = 0 := by rw [diagonalPhase_im, hi0, mul_zero]
    intro he
    rw [he] at hroot
    rcases hroot.2 with h | h | h <;> simp_all

/-- Evaluate the inverse on real phase values. -/
private theorem diagonalSaddleInverse_ofReal_phase {x r : ℝ} (hx : 1 < x)
    (hr : 0 < r) (hphase : x - Real.log x = 1 + r ^ 2 / 2) :
    diagonalSaddleInverse (r : ℂ) = x := by
  rw [diagonalSaddleInverse_eq_positiveRatioInverse (by simpa using hr)]
  have he : (↑(x - Real.log x) : ℂ) = 1 + (r : ℂ) ^ 2 / 2 := by exact_mod_cast hphase
  rw [← he, positiveRatioInverse_ofReal_phase hx]

/-- Identify the real inverse near the saddle by the local inverse logarithm. -/
private theorem diagonalSaddleInverse_eventually_eq_exp_gammaUniformInverseLog_real :
    ∀ᶠ (r : ℝ) in 𝓝 0, 0 < r →
      diagonalSaddleInverse (r : ℂ) = exp (gammaUniformInverseLog r) := by
  let f := gammaUniformInverseLog
  have hf0 : f 0 = 0 := gammaUniformInverseLog_spec.1
  have hrad : 0 < 2 * Real.sqrt π := by positivity
  have hf : HasDerivAt f 1 0 :=
    gammaUniformInverseLog_spec.2.1 ▸
      (gammaUniformInverseLog_spec.2.2 0 (by simpa using hrad)).1.hasDerivAt
  have ht := hf.tendsto_slope_zero.comp ((Complex.tendsto_ofReal_nhdsNE 0).mono_left
    (nhdsGT_le_nhdsNE 0))
  have hre : Tendsto (fun r : ℝ => r⁻¹ * (f r).re) (𝓝[>] 0) (𝓝 1) := by
    have hh := (continuous_re.tendsto (1 : ℂ)).comp ht
    simpa only [Function.comp_def, zero_add, hf0, sub_zero, smul_eq_mul, ← ofReal_inv,
      re_ofReal_mul, one_re] using hh
  have hrepos : ∀ᶠ (r : ℝ) in 𝓝[>] 0, 0 < (f r).re := by
    filter_upwards [hre.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with r hr hpos
    exact pos_of_mul_pos_right hr (inv_nonneg.mpr (le_of_lt (show 0 < r from hpos)))
  have hc : ContinuousAt (fun r : ℝ => f (r : ℂ)) 0 := by
    exact ContinuousAt.comp (g := f) (f := ofReal) (x := (0 : ℝ))
      (by simpa using hf.continuousAt) continuous_ofReal.continuousAt
  have him : ∀ᶠ (r : ℝ) in 𝓝 0, |(f r).im| < π / 2 :=
    (continuous_im.continuousAt.comp hc).abs.eventually_lt_const
      (by simp [hf0, Real.pi_pos])
  have hb : ∀ᶠ (r : ℝ) in 𝓝 0, ‖(r : ℂ)‖ < 2 * Real.sqrt π :=
    continuous_ofReal.continuousAt.norm.eventually_lt_const (by simpa using hrad)
  apply (eventually_nhdsWithin_iff (s := Ioi (0 : ℝ))).mp
  filter_upwards [hrepos, nhdsWithin_le_nhds him, nhdsWithin_le_nhds hb, self_mem_nhdsWithin]
    with r hr hI hb' hr'
  let w := f (r : ℂ)
  obtain ⟨_, hw, he⟩ := gammaUniformInverseLog_spec.2.2 (r : ℂ) hb'
  have hphase := gammaUniformEta_equation hw
  have hcast : (↑(r ^ 2 / 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 / 2 := by push_cast; rfl
  rw [he, ← hcast] at hphase
  change (↑(r ^ 2 / 2 : ℝ) : ℂ) = exp w - 1 - w at hphase
  have hR : r ^ 2 / 2 = Real.exp w.re * Real.cos w.im - 1 - w.re := by
    simpa only [ofReal_re, sub_re, exp_re, one_re] using congrArg Complex.re hphase
  have hi : Real.exp w.re * Real.sin w.im = w.im := by
    have h := congrArg Complex.im hphase
    simp only [ofReal_im, sub_im, exp_im, one_im, sub_zero] at h
    linarith
  have hwim : w.im = 0 := by
    by_contra hn
    have hp : 0 < |w.im| := abs_pos.mpr hn
    have hcos := Real.cos_pos_of_mem_Ioo
      (show |w.im| ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [Real.pi_pos], hI⟩)
    have htan := Real.lt_tan hp (show |w.im| < π / 2 from hI)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    have habs : Real.exp w.re * Real.sin |w.im| = |w.im| := by
      have hh := congrArg abs hi
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [show |w.im| < π / 2 from hI,
          Real.pi_pos])] at hh
      exact hh
    have hc' : Real.exp w.re * Real.cos |w.im| < 1 := by
      apply (mul_lt_mul_iff_of_pos_left hp).mp
      calc
        _ = Real.exp w.re * (|w.im| * Real.cos |w.im|) := by ring
        _ < Real.exp w.re * Real.sin |w.im| := mul_lt_mul_of_pos_left htan (Real.exp_pos _)
        _ = _ := by rw [habs, mul_one]
    rw [Real.cos_abs] at hc'
    linarith [show 0 < w.re from hr, sq_nonneg r]
  have hwr : (w.re : ℂ) = w := by
    apply Complex.ext <;> simp [hwim]
  change diagonalSaddleInverse (r : ℂ) = exp w
  rw [← hwr, ← ofReal_exp]
  apply diagonalSaddleInverse_ofReal_phase (Real.one_lt_exp_iff.mpr hr) hr'
  rw [Real.log_exp]
  rw [hwim, Real.cos_zero, mul_one] at hR
  linarith

/-- Star convexity of the diagonal saddle sector. -/
private theorem starConvex_diagonalSaddleSector {r : ℝ} (hr : 0 < r) :
    StarConvex ℝ (r : ℂ) diagonalSaddleSector := by
  intro z hz a b ha hb hab
  change 0 < z.re + |z.im| at hz
  change 0 < (a • (r : ℂ) + b • z).re + |(a • (r : ℂ) + b • z).im|
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, ofReal_re, ofReal_im,
    mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with ha | ha
  · have hb' : b = 1 := by linarith
    simp [← ha, hb', hz]
  · nlinarith [mul_pos ha hr, mul_nonneg hb hz.le]

/-- Identify the complex saddle inverse locally by the inverse logarithm. -/
private theorem diagonalSaddleInverse_eventually_eq_exp_gammaUniformInverseLog :
    ∀ᶠ η in 𝓝 (0 : ℂ), η ∈ diagonalSaddleSector →
      diagonalSaddleInverse η = exp (gammaUniformInverseLog η) := by
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp
    diagonalSaddleInverse_eventually_eq_exp_gammaUniformInverseLog_real
  let R : ℝ := min r (2 * Real.sqrt π)
  have hRp : 0 < R := lt_min hr (by positivity)
  have hRr : R ≤ r := min_le_left _ _
  have hRπ : R ≤ 2 * Real.sqrt π := min_le_right _ _
  let U := diagonalSaddleSector ∩ Metric.ball 0 R
  let x : ℝ := R / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hxb : (x : ℂ) ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg hx.le]
    dsimp [x]
    linarith
  have hxU : (x : ℂ) ∈ U := ⟨by simpa [diagonalSaddleSector] using hx, hxb⟩
  have hUopen : IsOpen U := isOpen_diagonalSaddleSector.inter Metric.isOpen_ball
  have hUstar : StarConvex ℝ (x : ℂ) U :=
    (starConvex_diagonalSaddleSector hx).inter ((convex_ball (0 : ℂ) R).starConvex hxb)
  have hV : AnalyticOnNhd ℂ diagonalSaddleInverse U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_diagonalSaddleInverse hz.1).differentiableWithinAt) hUopen
  have hF : AnalyticOnNhd ℂ (fun z => exp (gammaUniformInverseLog z)) U := by
    intro z hz
    exact (IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog z
      (Metric.ball_subset_ball hRπ hz.2)).cexp
  have hxcl : (x : ℂ) ∈ closure (ofReal '' Ioo (0 : ℝ) x) := by
    apply image_closure_subset_closure_image continuous_ofReal
    exact mem_image_of_mem ofReal (by rw [closure_Ioo hx.ne]; exact ⟨hx.le, le_rfl⟩)
  have hs : ofReal '' Ioo (0 : ℝ) x ⊆
      {z : ℂ | diagonalSaddleInverse z = exp (gammaUniformInverseLog z)} \ {(x : ℂ)} := by
    rintro z ⟨t, ht, rfl⟩
    refine ⟨?_, fun he => ht.2.ne (ofReal_injective he)⟩
    have htr : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      dsimp [x] at ht
      linarith [ht.2]
    exact hR htr ht.1
  have hUconn := (IsPathConnected.isConnected (hUstar.isPathConnected hxU)).isPreconnected
  have he := hV.eqOn_of_preconnected_of_mem_closure hF hUconn hxU (closure_mono hs hxcl)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRp] with η hη hsη
  exact he ⟨hsη, hη⟩

/-- The diagonal saddle phase density, expressed in the square-root coordinate. -/
@[expose] def diagonalSaddleDensity (η : ℂ) : ℂ := 1 / (diagonalSaddleInverse η - 1)

/-- The saddle phase density is holomorphic throughout the open saddle sector. -/
theorem differentiableAt_diagonalSaddleDensity {η : ℂ} (hη : η ∈ diagonalSaddleSector) :
    DifferentiableAt ℂ diagonalSaddleDensity η :=
  (differentiableAt_const (c := (1 : ℂ))).div
    ((differentiableAt_diagonalSaddleInverse hη).sub_const 1)
    (sub_ne_zero.mpr (diagonalSaddleInverse_ne_one hη))

/-- The density on the positive real axis is the reciprocal of the phase Jacobian. -/
theorem diagonalSaddleDensity_ofReal_phase {x r : ℝ} (hx : 1 < x)
    (hr : 0 < r) (hphase : x - Real.log x = 1 + r ^ 2 / 2) :
    diagonalSaddleDensity (r : ℂ) = 1 / ↑(x - 1) := by
  rw [diagonalSaddleDensity, diagonalSaddleInverse_ofReal_phase hx hr hphase,
    ofReal_sub, ofReal_one]

/-- Multiplication by the saddle coordinate removes the density's simple pole. -/
theorem diagonalSaddleDensity_mul_eventuallyEq :
    ∀ᶠ η in 𝓝 (0 : ℂ), η ∈ diagonalSaddleSector →
      η * diagonalSaddleDensity η = deriv gammaUniformInverseLog η := by
  filter_upwards [diagonalSaddleInverse_eventually_eq_exp_gammaUniformInverseLog,
    Metric.ball_mem_nhds (0 : ℂ) (show 0 < 2 * Real.sqrt π by positivity)]
    with η he hη hsec
  have hη' : ‖η‖ < 2 * Real.sqrt π := by simpa using hη
  have hne := sub_ne_zero.mpr (diagonalSaddleInverse_ne_one hsec)
  have hd := deriv_exp_gammaUniformInverseLog_mul_sub_one hη'
  rw [((gammaUniformInverseLog_spec.2.2 η hη').1.hasDerivAt.cexp).deriv] at hd
  rw [diagonalSaddleDensity, mul_one_div, div_eq_iff hne, he hsec]
  apply mul_left_cancel₀ (exp_ne_zero (gammaUniformInverseLog η))
  linear_combination -hd

/-- The diagonal saddle phase density is bounded uniformly at large phase modulus. -/
theorem norm_diagonalSaddleDensity_le {η : ℂ} (hη : η ∈ diagonalSaddleSector)
    (hR : 5 + 2 * π ≤ ‖η ^ 2 / 2‖) : ‖diagonalSaddleDensity η‖ ≤ 2 := by
  have hω {upper : Bool} (hi : if upper then 0 < η.im else η.im < 0) :
      ‖1 / (-lambertLogMapInv (diagonalOmegaArg η upper) - 1)‖ ≤ 2 := by
    let v := lambertLogMapInv (diagonalOmegaArg η upper)
    have h := (lambertLogMapInv_spec (diagonalOmegaArg_mem hη upper hi)).2
    have hv : v + log v = -(1 + η ^ 2 / 2) + (if upper then -(π : ℂ) else π) * I := h
    have hup : ‖η ^ 2 / 2‖ ≤ ‖v‖ + ‖log v‖ + (1 + π) := by
      let S : ℂ := (if upper then -(π : ℂ) else π) * I
      have hSn : ‖S‖ = π := by
        rcases upper with _ | _ <;> simp [S]
      have he : η ^ 2 / 2 = -(v + log v) + (S - 1) := by
        calc
          _ = -(-(1 + η ^ 2 / 2) + S) + (S - 1) := by ring
          _ = _ := by rw [← hv]
      rw [he]
      calc
        _ ≤ ‖v + log v‖ + ‖S - 1‖ := by
          simpa only [norm_neg] using norm_add_le (-(v + log v)) (S - 1)
        _ ≤ _ := by linarith [norm_add_le v (log v), norm_sub_le S (1 : ℂ), norm_one (α := ℂ)]
    have hb := norm_inv_sub_le_of_large_phase (s := (-1 : ℂ)) (by simp) hup (by linarith)
    change ‖1 / (-v - 1)‖ ≤ 2
    rw [show -v - 1 = -(v - -1) by ring, norm_div, norm_neg, ← norm_div]
    exact hb
  unfold diagonalSaddleDensity diagonalSaddleInverse
  split_ifs with hi hj
  · exact hω (upper := true) hi
  · exact hω (upper := false) hj
  · have hi0 : η.im = 0 := le_antisymm (not_lt.mp hi) (not_lt.mp hj)
    change 0 < η.re + |η.im| at hη
    rw [hi0, abs_zero, add_zero] at hη
    have hph : 1 < (1 + η ^ 2 / 2).re := by
      rw [diagonalPhase_re, hi0]
      nlinarith [sq_pos_of_pos hη]
    have hroot := (positiveRatioInverse_spec (ζ := 1 + η ^ 2 / 2)
      (Or.inl (by simpa using hph))).1
    let v := positiveRatioInverse (1 + η ^ 2 / 2)
    have he : η ^ 2 / 2 = v - log v - 1 := by
      change v - log v = 1 + η ^ 2 / 2 at hroot
      linear_combination -hroot
    have hup : ‖η ^ 2 / 2‖ ≤ ‖v‖ + ‖log v‖ + (1 + π) := by
      rw [he]
      linarith [norm_sub_le v (log v), norm_sub_le (v - log v) (1 : ℂ), norm_one (α := ℂ),
        Real.pi_pos]
    exact norm_inv_sub_le_of_large_phase (s := (1 : ℂ)) (by simp) hup (by linarith)

end DLMF.Confluent.IncompleteGammaAsymptotics
