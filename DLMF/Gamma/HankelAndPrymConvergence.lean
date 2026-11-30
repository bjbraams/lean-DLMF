/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.IntegralRepresentations.PrymAndOscillatory
public import DLMF.IncompleteGamma.Basic.Definitions

import DLMF.IncompleteGamma.RealIntegrals
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties

/-!
# Fixed-radius Hankel contours and normal convergence of Prym's series

Temme, *Special Functions* (1996), §§3.2–3.3, pp. 43–49,
synopses TEM-03-02 and TEM-03-04. The two banks of the negative cut
are correlated through the same logarithmic integrand. The normal convergence of Prym's
series uses Mathlib's uniform convergence theorem for an eventually summable majorant.
The small circular arc has norm bounded by a constant times `ρ^(1 - Re a)` near zero.
The fixed-radius identity uses the all-parameter upper-incomplete-gamma jump DLMF 8.2.10;
this retains the contributions at integer Gamma parameters.
-/

public noncomputable section
open Complex Filter MeasureTheory Set DLMF.Confluent
open scoped Real Topology
namespace DLMF.Gamma

/-- Prym's totalized series is locally uniformly convergent on the entire complex plane.
On any bounded set only finitely many summands can have a pole, and these summands
are already present in every sufficiently long partial sum. -/
theorem tendstoLocallyUniformly_prymSeries :
    TendstoLocallyUniformly
      (fun N z => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((z + n) * n.factorial))
      prymSeries atTop := by
  apply tendstoLocallyUniformly_of_forall_exists_nhds
  intro z
  refine ⟨Metric.ball 0 (‖z‖ + 1), ?_, ?_⟩
  · exact Metric.isOpen_ball.mem_nhds (by simp)
  · apply tendstoUniformlyOn_tsum_nat_eventually (Real.summable_pow_div_factorial 1)
    filter_upwards [eventually_ge_atTop (⌈‖z‖ + 1⌉₊ + 1)] with n hn w hw
    have hw' : ‖w‖ < ‖z‖ + 1 := by simpa using hw
    have hn' : ‖z‖ + 1 + 1 ≤ (n : ℝ) := by
      have hc := Nat.le_ceil (‖z‖ + 1)
      have he : ((⌈‖z‖ + 1⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at he
      linarith
    have hd : 1 ≤ ‖w + n‖ := by
      have he := norm_sub_norm_le (n : ℂ) (-w)
      rw [norm_neg, Complex.norm_natCast, sub_neg_eq_add, add_comm] at he
      linarith
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, div_le_div_iff₀ (by positivity) hf]
    nlinarith

/-- Prym's meromorphic partial sums converge locally uniformly away from their poles,
Temme §3.2.1, pp. 43–44. -/
theorem tendstoLocallyUniformlyOn_prymSeries :
    TendstoLocallyUniformlyOn
      (fun N z => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((z + n) * n.factorial))
      prymSeries atTop {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} :=
  tendstoLocallyUniformly_prymSeries.tendstoLocallyUniformlyOn

namespace HankelContour

set_option backward.isDefEq.respectTransparency false

/-- The lower-bank-minus-upper-bank jump factors into its constant monodromy factor
and the positive-ray incomplete-gamma kernel. -/
theorem exp_mul_sub_eq_cpow_mul (a : ℂ) {t : ℝ} (ht : 0 < t) :
    exp (-t) * (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
        exp (-a * ((Real.log t : ℂ) + Real.pi * I))) =
      (exp (Real.pi * I * a) - exp (-Real.pi * I * a)) *
        ((t : ℂ) ^ (-a) * Real.exp (-t)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← ofReal_log ht.le]
  have h₁ : -a * ((Real.log t : ℂ) - Real.pi * I) =
      (Real.log t : ℂ) * (-a) + Real.pi * I * a := by ring
  have h₂ : -a * ((Real.log t : ℂ) + Real.pi * I) =
      (Real.log t : ℂ) * (-a) + -Real.pi * I * a := by ring
  rw [h₁, h₂, exp_add, exp_add, ofReal_exp]
  push_cast
  ring

/-- A primitive for the circular Hankel integrand on its inherited logarithmic sheet,
valid for every complex Gamma parameter. -/
theorem hasDerivAt_upperIncompleteGammaOnLog_circle (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    HasDerivAt (fun u : ℝ => -exp (-Real.pi * I * (1 - a)) *
      upperIncompleteGammaOnLog (1 - a) ((Real.log ρ : ℂ) + u * I + Real.pi * I))
      (exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        (I * ρ * exp (θ * I))) θ := by
  have hw : HasDerivAt (fun u : ℂ => (Real.log ρ : ℂ) + u * I + Real.pi * I) I θ := by
    simpa only [zero_add, one_mul, Pi.add_apply, id_eq] using
      ((hasDerivAt_const (θ : ℂ) (Real.log ρ : ℂ)).add
        ((hasDerivAt_id (θ : ℂ)).mul_const I)).add_const (Real.pi * I)
  have hd := ((hasDerivAt_upperIncompleteGammaOnLog (1 - a)
    ((Real.log ρ : ℂ) + θ * I + Real.pi * I)).comp (θ : ℂ) hw).const_mul
      (-exp (-Real.pi * I * (1 - a)))
  have hρe : exp (Real.log ρ : ℂ) = (ρ : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hρ]
  have hwexp : exp ((Real.log ρ : ℂ) + θ * I + Real.pi * I) =
      -(ρ : ℂ) * exp (θ * I) := by
    rw [exp_add, exp_pi_mul_I, exp_add, hρe]
    ring
  have hdR := hd.comp_ofReal
  dsimp only [Function.comp_def] at hdR
  refine hdR.congr_deriv ?_
  rw [hwexp]
  simp only [mul_neg, neg_mul, neg_neg, sub_neg_eq_add]
  have he : exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
      (I * ρ * exp (θ * I)) =
      exp ((1 - a) * ((Real.log ρ : ℂ) + θ * I) + ρ * exp (θ * I)) * I := by
    rw [show I * (ρ : ℂ) * exp (θ * I) = I * exp ((Real.log ρ : ℂ) + θ * I) by
      rw [exp_add, hρe]; ring]
    rw [show exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
      (I * exp ((Real.log ρ : ℂ) + θ * I)) =
      (exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        exp ((Real.log ρ : ℂ) + θ * I)) * I by ring,
      ← exp_add, ← exp_add]
    congr 2
    ring
  simp only [neg_mul] at he
  rw [he, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- The circular part of the fixed-radius Hankel contour is the difference of its
logarithmic-plane upper-incomplete-gamma primitives. -/
theorem integral_circle_eq_upperIncompleteGammaOnLog (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ θ : ℝ in -Real.pi..Real.pi,
      exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        (I * ρ * exp (θ * I))) =
      -exp (-Real.pi * I * (1 - a)) *
        (upperIncompleteGammaOnLog (1 - a) ((Real.log ρ : ℂ) + 2 * Real.pi * I) -
          upperIncompleteGammaOnLog (1 - a) (Real.log ρ)) := by
  have hi : IntervalIntegrable (fun θ : ℝ =>
      exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        (I * ρ * exp (θ * I))) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_upperIncompleteGammaOnLog_circle a hρ θ) hi
  rw [he]
  push_cast
  rw [show (Real.log ρ : ℂ) + Real.pi * I + Real.pi * I =
      (Real.log ρ : ℂ) + 2 * Real.pi * I by ring,
    show (Real.log ρ : ℂ) + -(Real.pi : ℂ) * I + Real.pi * I = (Real.log ρ : ℂ) by ring]
  ring

end HankelContour

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-radius Hankel formula is valid for every complex Gamma parameter,
Temme (3.6), pp. 48–49. Both banks and the circular arc
are absolutely integrable at every fixed positive radius. -/
theorem inv_Gamma_eq_hankel_fixed_radius (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun t : ℝ => exp (-t) *
      (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
        exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) (Ioi ρ) ∧
    IntervalIntegrable (fun θ : ℝ => exp (ρ * exp (θ * I)) *
      exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I)))
        volume (-Real.pi) Real.pi ∧
    (Complex.Gamma a)⁻¹ =
      ((∫ t : ℝ in Ioi ρ, exp (-t) *
        (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) +
        ∫ θ : ℝ in -Real.pi..Real.pi, exp (ρ * exp (θ * I)) *
          exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I))) /
        (2 * Real.pi * I) := by
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a) * Real.exp (-t)) (Ioi ρ) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-a.re) * Real.exp (-t)) (Ioi ρ) := by
      rcases le_or_gt (1 - a.re) 1 with h | h
      · simpa only [sub_sub_cancel_left] using
          IncompleteGammaRealIntegrals.integrableOn_rpow_exp_of_le_one (a := 1 - a.re) h hρ
      · simpa only [sub_sub_cancel_left] using
          IncompleteGammaRealIntegrals.integrableOn_rpow_exp_of_pos (a := 1 - a.re) (by linarith) hρ
    refine hr.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := hρ.trans ht
      exact ((continuousAt_ofReal_cpow_const t (-a) (Or.inr ht0.ne')).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt))
        |>.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hρ.trans ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, neg_re, norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hib : IntegrableOn (fun t : ℝ => exp (-t) *
      (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
        exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) (Ioi ρ) := by
    refine IntegrableOn.congr_fun
      (hi.const_mul (exp (Real.pi * I * a) - exp (-Real.pi * I * a)))
      (fun t ht => ?_) measurableSet_Ioi
    exact (HankelContour.exp_mul_sub_eq_cpow_mul a (hρ.trans ht)).symm
  have hic : IntervalIntegrable (fun θ : ℝ => exp (ρ * exp (θ * I)) *
      exp (-a * ((Real.log ρ : ℂ) + θ * I)) * (I * ρ * exp (θ * I)))
      volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  refine ⟨hib, hic, ?_⟩
  have hbank : (∫ t : ℝ in Ioi ρ, exp (-t) *
      (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
        exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) =
      (exp (Real.pi * I * a) - exp (-Real.pi * I * a)) *
        upperIncompleteGamma (1 - a) ρ := by
    have he : (∫ t : ℝ in Ioi ρ, exp (-t) *
        (exp (-a * ((Real.log t : ℂ) - Real.pi * I)) -
          exp (-a * ((Real.log t : ℂ) + Real.pi * I)))) =
        ∫ t : ℝ in Ioi ρ, (exp (Real.pi * I * a) - exp (-Real.pi * I * a)) *
          ((t : ℂ) ^ (-a) * Real.exp (-t)) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        HankelContour.exp_mul_sub_eq_cpow_mul a (hρ.trans ht)
    have hΓ : upperIncompleteGamma (1 - a) ρ =
        ∫ t : ℝ in Ioi ρ, (t : ℂ) ^ (-a) * Real.exp (-t) := by
      refine tendsto_nhds_unique (upperIncompleteGamma_horizontal_integral (1 - a)
        (ofReal_mem_slitPlane.2 hρ)).2 ((intervalIntegral_tendsto_integral_Ioi ρ hi
          (tendsto_atTop_add_const_left atTop ρ tendsto_id)).congr fun R => ?_)
      have hshift := intervalIntegral.integral_comp_add_left
        (fun t : ℝ => (t : ℂ) ^ (-a) * Real.exp (-t)) ρ (a := 0) (b := R)
      rw [add_zero] at hshift
      rw [id, ← hshift]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [sub_sub_cancel_left]
      push_cast
      rfl
    rw [he, integral_const_mul, ← hΓ]
  have hupper : upperIncompleteGammaOnLog (1 - a) (Real.log ρ) =
      upperIncompleteGamma (1 - a) ρ := by
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma (1 - a)
      (by simpa only [ofReal_im] using neg_lt_zero.mpr Real.pi_pos)
      (by simpa only [ofReal_im] using Real.pi_pos.le),
      ← ofReal_exp, Real.exp_log hρ]
  rw [hbank, HankelContour.integral_circle_eq_upperIncompleteGammaOnLog a hρ, ← hupper]
  have hj := upperIncompleteGammaOnLog_jump (1 - a)
    ((Real.log ρ : ℂ) + Real.pi * I)
  rw [show (Real.log ρ : ℂ) + Real.pi * I + Real.pi * I =
      (Real.log ρ : ℂ) + 2 * Real.pi * I by ring,
    add_sub_cancel_right, show (1 : ℂ) - (1 - a) = a by ring] at hj
  have he₁ : exp (Real.pi * I * a) = -exp (-Real.pi * I * (1 - a)) := by
    rw [show Real.pi * I * a = Real.pi * I + -Real.pi * I * (1 - a) by ring, exp_add]
    simp
  have he₂ : exp (-Real.pi * I * a) = -exp (Real.pi * I * (1 - a)) := by
    rw [show -Real.pi * I * a = -Real.pi * I + Real.pi * I * (1 - a) by ring, exp_add]
    simp
  rw [he₁, he₂]
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply (eq_div_iff hπ).mpr
  rw [div_eq_mul_inv] at hj
  linear_combination (norm := ring_nf) hj

/-- The small circular arc vanishes in the unregularized Hankel limit for `Re(a)<1`,
Temme (3.6), pp. 48–49. -/
theorem tendsto_hankel_small_arc {a : ℂ} (ha : a.re < 1) :
    Tendsto (fun ρ : ℝ => ∫ θ : ℝ in -Real.pi..Real.pi,
      exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        (I * ρ * exp (θ * I))) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1 - a.re := sub_pos.mpr ha
  have hlim : Tendsto (fun ρ : ℝ =>
      (2 * Real.pi * Real.exp 1 * Real.exp (|a.im| * Real.pi)) * ρ ^ (1 - a.re))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      ht.const_mul (2 * Real.pi * Real.exp 1 * Real.exp (|a.im| * Real.pi))
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ρ hρ hρ1
  have hρ0 : 0 < ρ := hρ
  have hb (θ : ℝ) (hθ : θ ∈ uIoc (-Real.pi) Real.pi) :
      ‖exp (ρ * exp (θ * I)) * exp (-a * ((Real.log ρ : ℂ) + θ * I)) *
        (I * ρ * exp (θ * I))‖ ≤
      Real.exp 1 * Real.exp (|a.im| * Real.pi) * ρ ^ (1 - a.re) := by
    have hθ' : θ ∈ Ioc (-Real.pi) Real.pi := by
      simpa only [uIoc_of_le
        (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] using hθ
    have hphase : ‖exp (-a * ((Real.log ρ : ℂ) + θ * I))‖ =
        ρ ^ (-a.re) * Real.exp (a.im * θ) := by
      rw [norm_exp, Real.rpow_def_of_pos hρ0, ← Real.exp_add]
      congr 1
      simp only [mul_re, neg_re, neg_im, add_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
      ring
    have he : ‖exp (ρ * exp (θ * I))‖ ≤ Real.exp 1 := by
      rw [norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ‖(ρ : ℂ) * exp (θ * I)‖ := re_le_norm _
        _ = ρ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le,
          norm_exp_ofReal_mul_I, mul_one]
        _ ≤ 1 := hρ1.le
    have hθb : a.im * θ ≤ |a.im| * Real.pi := by
      calc
        a.im * θ ≤ |a.im * θ| := le_abs_self _
        _ = |a.im| * |θ| := abs_mul _ _
        _ ≤ |a.im| * Real.pi := mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨hθ'.1.le, hθ'.2⟩) (abs_nonneg _)
    rw [norm_mul, norm_mul, hphase, norm_mul, norm_mul, norm_I, norm_real,
      Real.norm_of_nonneg hρ0.le, norm_exp_ofReal_mul_I, one_mul, mul_one]
    calc
      _ ≤ Real.exp 1 * (ρ ^ (-a.re) * Real.exp (|a.im| * Real.pi)) * ρ := by
        gcongr
      _ = Real.exp 1 * Real.exp (|a.im| * Real.pi) * ρ ^ (1 - a.re) := by
        rw [show 1 - a.re = -a.re + 1 by ring, Real.rpow_add hρ0, Real.rpow_one]
        ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)] at hi
  nlinarith only [hi]

end DLMF.Gamma
