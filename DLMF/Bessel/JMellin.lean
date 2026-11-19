/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Bessel.Asymptotics
import DLMF.Bessel.LaplaceTransform
import DLMF.Hypergeometric.Boundary
import DLMFMathlib.Analysis.Integral.ImproperFourier
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The ordinary Mellin transform of the first-kind Bessel function

Temme, *Special Functions* (1996), Chapter 9, Exercises 9.9–9.10,
pp. 251–252, synopsis TEM-09-17. The full strip includes conditional convergence;
the upper-endpoint limit is therefore stated using finite-interval integrals.
The principal-power factorization on negative finite intervals uses
`TauCeti.ofReal_mul_cpow` from `TauCeti.Analysis.SpecialFunctions.Pow.Complex`.
-/

public noncomputable section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace DLMF.Bessel
open DLMF.Hypergeometric

/-- Integrability of the Mellin kernel on every finite real interval, including
negative endpoints on the principal branch. -/
theorem intervalIntegrable_besselJ_mellin' {ν s : ℂ} (hzero : 0 < (ν + s).re)
    (R : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t)
      volume 0 R := by
  have hp : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (ν + s - 1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_cpow' (by
      simp only [sub_re, one_re]
      linarith)
  have hc : Continuous (fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {ν + 1}
      (-((t : ℂ) ^ 2 / 4))) := by
    apply Continuous.comp (g := fun z : ℂ => regularizedHGFun (∅ : Multiset ℂ) {ν + 1} z)
    · exact continuous_iff_continuousAt.mpr fun z =>
        (analyticAt_regularized0F1 (ν + 1) z).continuousAt
    · fun_prop
  have hi := (hp.mul_continuousOn hc.continuousOn).div_const ((2 : ℂ) ^ ν)
  apply hi.congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
  have he : (t : ℂ) ^ (ν + s - 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ν := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht)]
    congr 1
    ring
  have hdiv : ((t : ℂ) / 2) ^ ν = (t : ℂ) ^ ν / (2 : ℂ) ^ ν := by
    -- TauCeti splits a nonnegative real factor on the principal complex branch.
    have h := TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) ((t : ℂ) / 2) ν
    norm_num only [Complex.ofReal_ofNat] at h
    have hbase : (2 : ℂ) * ((t : ℂ) / 2) = (t : ℂ) := by ring
    rw [hbase] at h
    apply (eq_div_iff (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))).mpr
    rw [h]
    ring
  rw [besselJ_eq_regularized, hdiv, he]
  ring



-- Preserve the positive-endpoint hypothesis in the established local-integrability API.
set_option linter.unusedVariables false in
/-- Local integrability of the Mellin kernel at zero. Temme Chapter 9,
Exercises 9.9–9.10, synopsis TEM-09-17. -/
theorem intervalIntegrable_besselJ_mellin {ν s : ℂ} (hzero : 0 < (ν + s).re)
    {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t)
      volume 0 R := by
  exact intervalIntegrable_besselJ_mellin' hzero R

namespace MellinTransform

/-- Ordinary convergence of the Mellin kernel follows from the first oscillatory term
and its absolutely integrable remainder. -/
private lemma exists_tendsto_integral {ν s : ℂ}
    (hzero : 0 < (ν + s).re) (hinfty : s.re < 3 / 2) :
    ∃ L, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      (t : ℂ) ^ (s - 1) * besselJ ν t) atTop (𝓝 L) := by
  let a := s - (1 / 2 : ℂ)
  let phase := ν * Real.pi / 2 + Real.pi / 4
  let C : ℂ := 2 * Real.sqrt Real.pi / Real.pi * (2 : ℂ) ^ (-(1 / 2 : ℂ))
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (s - 1) * besselJ ν t
  let g : ℝ → ℂ := fun t => C * (t : ℂ) ^ (a - 1) * cos (t - phase)
  let r := f - g
  have hp : (fun t : ℝ => (t : ℂ) ^ (s - 1)) =O[atTop]
      (fun t : ℝ => t ^ (s.re - 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul]
  have hgpoint (t : ℝ) (ht : 0 < t) :
      (t : ℂ) ^ (s - 1) * (Real.sqrt (2 / (Real.pi * t)) : ℂ) *
        cos (t - ν * Real.pi / 2 - Real.pi / 4) = g t := by
    have hscale : (2 * (t : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (2 : ℂ) ^ (-(1 / 2 : ℂ)) * (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
      simpa only [Complex.ofReal_ofNat] using
        mul_cpow_ofReal_nonneg (a := 2) (by norm_num) ht.le (-(1 / 2 : ℂ))
    rw [sqrt_two_div_pi_mul ht, Complex.ofReal_mul, Complex.ofReal_ofNat, hscale]
    have hpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) =
        (t : ℂ) ^ (a - 1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
      congr 1
      dsimp only [a]
      ring
    dsimp only [g, C, phase]
    rw [show (t : ℂ) - ν * Real.pi / 2 - Real.pi / 4 =
      t - (ν * Real.pi / 2 + Real.pi / 4) by ring]
    linear_combination 2 * (Real.sqrt Real.pi : ℂ) / Real.pi *
      (2 : ℂ) ^ (-(1 / 2 : ℂ)) * cos ((t : ℂ) - (ν * Real.pi / 2 + Real.pi / 4)) * hpow
  have hR : r =O[atTop] (fun t : ℝ => t ^ (s.re - 5 / 2)) := by
    apply (hp.mul (besselJ_sub_cos_isBigO ν)).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [r, Pi.sub_apply, f]
      rw [← hgpoint t ht]
      ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]
      congr 1
      ring
  have hcf (t : ℝ) (ht : 0 < t) : ContinuousAt f t := by
    have hpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (s - 1)) t :=
      continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr ht)
    exact hpow.mul ((hasDerivAt_besselJ (ν := ν) (z := (t : ℂ))
      (ofReal_mem_slitPlane.mpr ht)).continuousAt.comp
      continuous_ofReal.continuousAt)
  have hcg (t : ℝ) (ht : 0 < t) : ContinuousAt g t := by
    have hpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (a - 1)) t :=
      continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr ht)
    exact (continuousAt_const.mul hpow).mul (by fun_prop)
  have hri : IntegrableOn r (Ioi 1) := by
    apply hR.integrableOn_Ioi_of_rpow (by norm_num : (0 : ℝ) < 1) ?_
      (by linarith : s.re - 5 / 2 < -1)
    intro X hX
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hX] at ht
    exact ((hcf t (by linarith [ht.1])).sub (hcg t (by linarith [ht.1])))
      |>.continuousWithinAt
  have ha : a.re < 1 := by dsimp only [a]; simp only [sub_re, div_ofNat_re, one_re]; linarith
  obtain ⟨Lp, hLp⟩ := Complex.exists_tendsto_integral_cpow_mul_exp_Ioi_of_re_eq_zero
    (s := a) (a := -I) ha (by norm_num) (by simp) (b := 1) one_pos
  obtain ⟨Lm, hLm⟩ := Complex.exists_tendsto_integral_cpow_mul_exp_Ioi_of_re_eq_zero
    (s := a) (a := I) ha (by norm_num) I_ne_zero (b := 1) one_pos
  let A := C / 2 * exp (-(phase * I))
  let B := C / 2 * exp (phase * I)
  have hgexp (t : ℝ) : g t =
      A * ((t : ℂ) ^ (a - 1) * exp (-(-I * t))) +
        B * ((t : ℂ) ^ (a - 1) * exp (-(I * t))) := by
    dsimp only [g, A, B]
    rw [Complex.cos]
    have hp : exp (((t : ℂ) - phase) * I) = exp (-(phase * I)) * exp (-(-I * t)) := by
      rw [← exp_add]
      congr 1
      ring
    have hm : exp (-((t : ℂ) - phase) * I) = exp (phase * I) * exp (-(I * t)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hp, hm]
    ring
  have hwave (b : ℂ) (X : ℝ) (hX : 1 ≤ X) : IntervalIntegrable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * exp (-(b * t))) volume 1 X := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hX] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.mpr ht0)).mul (by fun_prop) |>.continuousWithinAt
  have hG : Tendsto (fun X : ℝ => ∫ t in (1 : ℝ)..X, g t) atTop (𝓝 (A * Lp + B * Lm)) := by
    have h := (hLp.const_mul A).add (hLm.const_mul B)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    rw [show g = fun t : ℝ => A * ((t : ℂ) ^ (a - 1) * exp (-(-I * t))) +
      B * ((t : ℂ) ^ (a - 1) * exp (-(I * t))) by funext t; exact hgexp t,
      intervalIntegral.integral_add ((hwave (-I) X hX).const_mul A)
        ((hwave I X hX).const_mul B), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hriX (X : ℝ) (hX : 1 ≤ X) : IntervalIntegrable r volume 1 X := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hX] at ht
    exact ((hcf t (by linarith [ht.1])).sub (hcg t (by linarith [ht.1])))
      |>.continuousWithinAt
  have hgiX (X : ℝ) (hX : 1 ≤ X) : IntervalIntegrable g volume 1 X := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hX] at ht
    exact (hcg t (by linarith [ht.1])).continuousWithinAt
  have hi := intervalIntegrable_besselJ_mellin hzero (by norm_num : (0 : ℝ) < 1)
  have htotal := ((tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, f t)).add
    (intervalIntegral_tendsto_integral_Ioi 1 hri tendsto_id)).add hG
  refine ⟨_, htotal.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [id_eq, add_assoc, ← intervalIntegral.integral_add (hriX X hX) (hgiX X hX),
    show (fun t => r t + g t) = f by funext t; dsimp only [r, Pi.sub_apply]; ring]
  have hfx : IntervalIntegrable f volume 1 X := by
    apply ((hriX X hX).add (hgiX X hX)).congr
    intro t _
    dsimp only [r, Pi.sub_apply]
    ring
  exact intervalIntegral.integral_add_adjacent_intervals hi hfx

/-- The Abel-regularized Mellin values approach their Gamma quotient throughout
the full origin strip, retaining exceptional denominator parameters. -/
private lemma tendsto_laplace_value {ν s : ℂ} (hzero : 0 < (ν + s).re) :
    Tendsto (fun ε : ℝ => (1 / 2 : ℂ) ^ ν * Gamma (ν + s) *
      (ε : ℂ) ^ (-(ν + s)) *
        regularizedGaussHypergeometric ((ν + s) / 2) ((ν + s + 1) / 2) (ν + 1)
          (-1 / (ε : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 ((2 : ℂ) ^ (s - 1) * Gamma ((ν + s) / 2) / Gamma ((ν - s + 2) / 2))) := by
  have hPfaff {ε : ℝ} (hε : 0 < ε) :
      (ε : ℂ) ^ (-(ν + s)) *
        regularizedGaussHypergeometric ((ν + s) / 2) ((ν + s + 1) / 2) (ν + 1)
          (-1 / (ε : ℂ) ^ 2) =
      (((1 + ε ^ 2 : ℝ) : ℂ)) ^ (-((ν + s) / 2)) *
        regularizedGaussHypergeometric ((ν + s) / 2) ((ν - s + 1) / 2) (ν + 1)
          ((1 / (1 + ε ^ 2) : ℝ) : ℂ) := by
    have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
    have hq : -1 / (ε : ℂ) ^ 2 ∈ cutPlane := by
      simpa only [ofReal_one, one_pow] using besselLaplace_argument_mem_cutPlane
        (s := (ε : ℂ)) (by simpa using hε) (w := 1) one_pos
    have harg : (-1 / (ε : ℂ) ^ 2) / (-1 / (ε : ℂ) ^ 2 - 1) =
        ((1 / (1 + ε ^ 2) : ℝ) : ℂ) := by
      push_cast
      field_simp
      simp only [sub_eq_add_neg, ← neg_add, div_neg, neg_neg]
    have hbase : 1 - (-1 / (ε : ℂ) ^ 2) = (((1 + ε ^ 2) / ε ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    have hpow : (((ε ^ 2 : ℝ) : ℂ)) ^ (-((ν + s) / 2)) =
        (ε : ℂ) ^ (-(ν + s)) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 hε.ne')),
        cpow_def_of_ne_zero hε0, ← ofReal_log (sq_nonneg ε),
        ← ofReal_log hε.le, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [regularizedGaussHypergeometric_pfaff _ _ _ hq, harg, hbase, Complex.ofReal_div,
      div_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 1 + ε ^ 2) (sq_nonneg ε), hpow,
      show (ν + 1) - (ν + s + 1) / 2 = (ν - s + 1) / 2 by ring]
    have hεpow : (ε : ℂ) ^ (-(ν + s)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hε0)
    field_simp [hεpow]

  let A := (ν + s) / 2
  let D := (ν - s + 1) / 2
  let c := ν + 1
  have hexcess : c - A - D = (1 / 2 : ℂ) := by dsimp only [c, A, D]; ring
  have hGauss := tendsto_regularizedGaussHypergeometric_left_one
    (a := A) (b := D) (c := c) (by rw [hexcess]; norm_num)
  have hArg : Tendsto (fun ε : ℝ => 1 / (1 + ε ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : ContinuousAt (fun ε : ℝ => 1 / (1 + ε ^ 2)) 0 := by fun_prop (disch := norm_num)
      simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, div_one] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply (div_lt_one (by positivity : (0 : ℝ) < 1 + ε ^ 2)).mpr
      nlinarith [sq_pos_of_pos hε]
  have hArgPow : Tendsto (fun ε : ℝ => ((1 + ε ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ => ((1 + ε ^ 2 : ℝ) : ℂ)) 0 := by fun_prop
    simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, ofReal_one] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hPow : Tendsto (fun ε : ℝ => ((1 + ε ^ 2 : ℝ) : ℂ) ^ (-A)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ => z ^ (-A)) 1 :=
      (analyticAt_id.cpow analyticAt_const (by norm_num : (1 : ℂ) ∈ slitPlane)).continuousAt
    simpa only [one_cpow, Function.comp_def] using hc.tendsto.comp hArgPow
  have hlim := (hPow.mul (hGauss.comp hArg)).const_mul ((1 / 2 : ℂ) ^ ν * Gamma (ν + s))
  have hident : (1 / 2 : ℂ) ^ ν * Gamma (ν + s) *
      (1 * (Gamma (c - A - D) / (Gamma (c - A) * Gamma (c - D)))) =
      (2 : ℂ) ^ (s - 1) * Gamma ((ν + s) / 2) / Gamma ((ν - s + 2) / 2) := by
    have hB : Gamma ((ν + s) / 2 + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [add_re, div_ofNat_re, one_re]
      have hz : 0 < ν.re + s.re := by simpa only [add_re] using hzero
      linarith [hz])
    have hdup := Gamma_mul_Gamma_add_half ((ν + s) / 2)
    rw [show 2 * ((ν + s) / 2) = ν + s by ring,
      show 1 - (ν + s) = 1 - ν - s by ring] at hdup
    rw [hexcess, Complex.Gamma_one_half_eq, one_mul,
      show c - A = (ν - s + 2) / 2 by dsimp only [c, A]; ring,
      show c - D = (ν + s) / 2 + 1 / 2 by dsimp only [c, D]; ring]
    have hroot : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        ← Real.sqrt_eq_rpow] using (Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)).symm
    rw [hroot]
    have htwo : (1 / 2 : ℂ) ^ ν = (2 : ℂ) ^ (-ν) := by
      rw [one_div, inv_cpow _ _ (by simpa using Real.pi_ne_zero.symm), cpow_neg]
    rw [htwo]
    have hcoef : (2 : ℂ) ^ (-ν) = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (1 - ν - s) := by
      rw [← cpow_add _ _ two_ne_zero]
      congr 1
      ring
    have hcoefficient : (2 : ℂ) ^ (-ν) * Gamma (ν + s) * Real.sqrt Real.pi =
        (2 : ℂ) ^ (s - 1) * Gamma ((ν + s) / 2) *
          Gamma ((ν + s) / 2 + 1 / 2) := by
      rw [mul_assoc ((2 : ℂ) ^ (s - 1)), hdup, hcoef]
      ring
    calc
      _ = ((2 : ℂ) ^ (-ν) * Gamma (ν + s) * Real.sqrt Real.pi /
          Gamma ((ν + s) / 2 + 1 / 2)) / Gamma ((ν - s + 2) / 2) := by ring
      _ = _ := by rw [(div_eq_iff hB).mpr hcoefficient]
  rw [hident] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [A, D, c, Function.comp_def]
  rw [← hPfaff hε]
  ring

end MellinTransform

/-- The Mellin integral of `J_ν` converges in its full ordinary strip.
Temme Chapter 9, Exercises 9.9–9.10, synopsis TEM-09-17. The conclusion retains
natural increasing truncation even when absolute integrability fails. -/
theorem tendsto_integral_besselJ_mellin {ν s : ℂ}
    (hzero : 0 < (ν + s).re) (hinfty : s.re < 3 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      (t : ℂ) ^ (s - 1) * besselJ ν t) atTop
      (𝓝 ((2 : ℂ) ^ (s - 1) * Gamma ((ν + s) / 2) /
        Gamma ((ν - s + 2) / 2))) := by
  obtain ⟨L, hL⟩ := MellinTransform.exists_tendsto_integral hzero hinfty
  have hcf : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t) (Ioi 0) := by
    intro t ht
    have hpow : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (s - 1)) t :=
      continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.mpr ht)
    exact (hpow.mul ((hasDerivAt_besselJ (ν := ν) (z := (t : ℂ))
      (ofReal_mem_slitPlane.mpr ht)).continuousAt.comp
      continuous_ofReal.continuousAt)).continuousWithinAt
  have hsum : 0 < (s + ν).re := by simpa only [add_comm] using hzero
  have hreg (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        Real.exp (-(ε * t)) • ((t : ℂ) ^ (s - 1) * besselJ ν t)) atTop
        (𝓝 ((1 / 2 : ℂ) ^ ν * Gamma (ν + s) * (ε : ℂ) ^ (-(ν + s)) *
          regularizedGaussHypergeometric ((ν + s) / 2) ((ν + s + 1) / 2) (ν + 1)
            (-1 / (ε : ℂ) ^ 2))) := by
    have hεc : 0 < (ε : ℂ).re := by simpa using hε
    have hi := besselJ_laplace_integrable (μ := s) (ν := ν) hsum hεc (w := 1) one_pos
    have heq : (fun t : ℝ => Real.exp (-(ε * t)) •
        ((t : ℂ) ^ (s - 1) * besselJ ν t)) =
        (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-(ε : ℂ) * t) * besselJ ν (1 * t)) := by
      funext t
      rw [Complex.real_smul, Complex.ofReal_exp]
      push_cast
      ring_nf
    rw [heq]
    have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
    rw [besselJ_laplace_integral hsum hεc (w := 1) one_pos] at h
    simpa only [Function.comp_def, id_eq, ofReal_one, one_mul, one_pow, add_comm s ν] using h
  have hvalue := MeasureTheory.eq_of_tendsto_abel hcf
    (fun R => intervalIntegrable_besselJ_mellin' hzero R) hL hreg
    (MellinTransform.tendsto_laplace_value hzero)
  rw [← hvalue]
  exact hL
/-- Absolute convergence on the narrower Mellin strip, Temme Chapter 9,
Exercises 9.9–9.10, synopsis TEM-09-17. Exceptional integral orders can enlarge
the lower strip; the stated condition is uniform in the complex order. -/
theorem integrableOn_besselJ_mellin {ν s : ℂ}
    (hzero : 0 < (ν + s).re) (hinfty : s.re < 1 / 2) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t) (Ioi 0) := by
  have hp : (fun t : ℝ => (t : ℂ) ^ (s - 1)) =O[atTop]
      (fun t : ℝ => t ^ (s.re - 1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul]
  have hprod := hp.mul (besselJ_isBigO_rpow_atTop ν)
  have hb : (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t) =O[atTop]
      (fun t : ℝ => t ^ (s.re - 3 / 2)) := by
    apply hprod.congr' EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hc (t : ℝ) (ht : 0 < t) :
      ContinuousAt (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t) t := by
    have hs : (t : ℂ) ∈ slitPlane := Or.inl ht
    have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ (s - 1)) (t : ℂ) :=
      analyticAt_id.cpow analyticAt_const hs
    exact (hpow.continuousAt.comp continuous_ofReal.continuousAt).mul
      ((hasDerivAt_besselJ (ν := ν) hs).continuousAt.comp continuous_ofReal.continuousAt)
  have htail : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * besselJ ν t) (Ioi 1) := by
    apply Asymptotics.IsBigO.integrableOn_Ioi_of_rpow (by norm_num : 0 < (1 : ℝ)) ?_ hb
      (by linarith : s.re - 3 / 2 < -1)
    intro b hb
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    intro t ht
    exact (hc t (by linarith [ht.1])).continuousWithinAt
  have hsmall := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
    (intervalIntegrable_besselJ_mellin hzero (by norm_num : 0 < (1 : ℝ)))
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht : t ≤ 1
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [← hunion]
  exact hsmall.union htail

end DLMF.Bessel
