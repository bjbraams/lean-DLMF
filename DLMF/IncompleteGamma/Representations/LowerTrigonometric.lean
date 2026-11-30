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
import DLMF.IncompleteGamma.IncrementSeries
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

/-!
# Real and loop integrals of the incomplete Gamma functions (DLMF 8.6.1–8.6.8)

Trigonometric, Bessel and logarithmic integral representations of `γ(a, z)` and `Γ(a, z)`, the
loop integral of `γ(a, z)`, and the principal value underlying the indented contour of 8.6.9.

## Main definitions

* `upperGammaIndentPV`: the symmetric principal value underlying the indented contour of
  DLMF 8.6.9.

## Main results

* `lowerIncompleteGamma_trigonometric_integral`, `lowerIncompleteGamma_besselJ_integral`,
  `lowerIncompleteGamma_logarithmic_integral`: DLMF 8.6.1–8.6.3.
* `upperIncompleteGamma_stieltjes_integral`, `upperIncompleteGamma_laplace_integral_complex`,
  `upperIncompleteGamma_besselK_integral`, `upperIncompleteGamma_logarithmic_integral`: DLMF
  8.6.4–8.6.7.
* `lowerIncompleteGamma_circle_integral`: the loop integral DLMF 8.6.8.
* `upperGammaIndentPV_converges`: convergence of the principal value of DLMF 8.6.9.

-/

public noncomputable section

open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- Termwise evaluation of `∫_{-π}^{π} e^{iaθ + z e^{iθ}} dθ`. -/
theorem hasSum_integral_exp_circle {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    HasSum (fun n : ℕ => 2*sin (π*a)*((-z)^n/((n.factorial : ℂ)*(a+n))))
      (∫ θ : ℝ in (-π)..π, exp (a*I*θ+z*exp (I*θ))) := by
  set F : ℕ → ℝ → ℂ := fun n θ => exp (a*I*θ)*((z*exp (I*θ))^n/(n.factorial : ℂ))
  have hF : ∀ n, Continuous (F n) := fun n => by fun_prop
  have hnorm : ∀ n θ, ‖F n θ‖ = ‖exp (a*I*θ)‖*(‖z‖^n/(n.factorial : ℝ)) := by
    intro n θ
    simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    rw [show I*(θ:ℂ) = (θ:ℂ)*I by ring, norm_exp_ofReal_mul_I, mul_one]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F) (f := fun θ : ℝ => exp (a*I*θ+z*exp (I*θ)))
    (fun n θ => ‖exp (a*I*θ)‖*(‖z‖^n/(n.factorial : ℝ)))
    (fun n => (hF n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun θ _ => (hnorm n θ).le)
    (Eventually.of_forall fun θ _ => (Real.summable_pow_div_factorial ‖z‖).mul_left _)
    (by
      have : (fun t : ℝ => ∑' n : ℕ, ‖exp (a*I*t)‖*(‖z‖^n/(n.factorial : ℝ))) =
          fun t : ℝ => ‖exp (a*I*(t:ℂ))‖*Real.exp ‖z‖ := by
        funext t
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, ← NormedSpace.expSeries_div_hasSum_exp ‖z‖ |>.tsum_eq]
      rw [this]
      exact (by fun_prop : Continuous fun t : ℝ =>
                  ‖exp (a*I*(t:ℂ))‖*Real.exp ‖z‖).intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ => by
      have h : HasSum (fun n : ℕ => (z*exp (I*θ))^n/(n.factorial : ℂ)) (exp (z*exp (I*θ))) := by
        simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z*exp (I*θ))
      simpa only [F, Complex.exp_add] using h.mul_left (exp (a*I*θ)))
  refine hsum.congr_fun fun n => ?_
  have han : a + n ≠ 0 := fun h => ha n (by linear_combination h)
  have hc : I*(a+n) ≠ 0 := mul_ne_zero I_ne_zero han
  have hint : (∫ θ : ℝ in (-π)..π, F n θ) =
      z^n/(n.factorial : ℂ) * ∫ θ : ℝ in (-π)..π, exp (I*(a+n)*θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [F]
    rw [mul_pow, ← Complex.exp_nat_mul, show I*(a+n)*(θ:ℂ) = a*I*θ + n*(I*θ) by ring,
      Complex.exp_add]
    ring
  rw [hint, integral_exp_mul_complex hc]
  have hs : sin (π*(a+n)) = (-1)^n*sin (π*a) := by
    rw [mul_add, show (π:ℂ)*n = n*π by ring, Complex.sin_antiperiodic.add_nat_mul_eq n]
  have hsin : exp (I*(a+n)*π) - exp (I*(a+n)*(-π:ℝ)) = 2*I*sin (π*(a+n)) := by
    rw [Complex.sin, ofReal_neg]
    ring_nf
    rw [I_sq]
    ring_nf
  rw [hsin, hs, neg_pow]
  field_simp

/-- DLMF 8.6.1: for non-integral `a` and every `z`,
`γ(a, z) = (z^a/sin πa) ∫₀^π e^{z cos t} cos(at + z sin t) dt`, with the principal power. -/
@[dlmf 8.6.E1]
theorem lowerIncompleteGamma_trigonometric_integral {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (z : ℂ) :
    lowerIncompleteGamma a z=z^a/sin
        (π*a)*(∫ t : ℝ in 0..π, exp (z*Real.cos t)*cos (a*t+z*Real.sin t)) := by
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => ha (-n) (by push_cast; exact h)
  have hsin : sin (π*a) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    exact ha k (by
      have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp at hk
      linear_combination hk)
  set G : ℝ → ℂ := fun θ => exp (a*I*θ+z*exp (I*θ))
  have hGc : Continuous G := by fun_prop
  have heq : (∫ t : ℝ in 0..π, exp (z*Real.cos t)*cos (a*t+z*Real.sin t)) =
      (1/2) * ∫ θ : ℝ in (-π)..π, G θ := by
    have h1 : (∫ t : ℝ in 0..π, exp (z*Real.cos t)*cos (a*t+z*Real.sin t)) =
        ∫ t : ℝ in 0..π, (1/2)*(G t + G (-t)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hp : exp (I*(t:ℂ)) = Real.cos t + Real.sin t * I := by
        rw [show I*(t:ℂ) = t*I by ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      have hn : exp (I*((-t:ℝ):ℂ)) = Real.cos t - Real.sin t * I := by
        rw [show I*((-t:ℝ):ℂ) = ((-t:ℝ):ℂ)*I by ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
          Real.cos_neg, Real.sin_neg, ofReal_neg]
        ring
      have e1 : G t = exp (z*Real.cos t) * exp ((a*t+z*Real.sin t)*I) := by
        simp only [G, hp]; rw [← Complex.exp_add]; congr 1; ring
      have e2 : G (-t) = exp (z*Real.cos t) * exp (-((a*t+z*Real.sin t)*I)) := by
        simp only [G, hn]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1, e2, Complex.cos]
      ring
    have hGi : ∀ c d : ℝ, IntervalIntegrable G volume c d := fun c d => hGc.intervalIntegrable c d
    have hGn : IntervalIntegrable (fun x => G (-x)) volume 0 π :=
      (hGc.comp continuous_neg).intervalIntegrable 0 π
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hGi 0 π) hGn,
      intervalIntegral.integral_comp_neg,
      neg_zero, add_comm, intervalIntegral.integral_add_adjacent_intervals (hGi _ _) (hGi _ _)]
  rw [heq, ← (hasSum_integral_exp_circle ha' z).tsum_eq, tsum_mul_left,
    lowerIncompleteGamma_eq_regularized ha', regularizedConfluent_self_succ_neg,
    ← (tricomiIncompleteGamma_hasSum_alternating ha' z).tsum_eq]
  have hG := Gamma_ne_zero ha'
  have hT : (∑' k : ℕ, (-z)^k/(Gamma a*(k.factorial : ℂ)*(a+k))) =
      (∑' k : ℕ, (-z)^k/((k.factorial : ℂ)*(a+k)))/Gamma a := by
    rw [← tsum_div_const]
    congr 1; funext k; field_simp
  rw [hT]
  set T := ∑' k : ℕ, (-z)^k/((k.factorial : ℂ)*(a+k))
  field_simp

/-- `(t z)^w = t^w z^w` for real `t > 0` and `z ≠ 0`. -/
theorem lgJ_ofReal_mul_cpow {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((t : ℂ) * z) ^ w = (t : ℂ) ^ w * z ^ w := by
  have htz : (t : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') hz
  rw [cpow_def_of_ne_zero htz, cpow_def_of_ne_zero (by exact_mod_cast ht.ne'),
    cpow_def_of_ne_zero hz, log_ofReal_mul ht hz, ← Complex.exp_add, ofReal_log ht.le]
  ring_nf

/-- `‖Γ(a+1)‖ Γ(σ+1+k) ≤ ‖Γ(a+1+k)‖ Γ(σ+1)` for `σ = Re a > 0`. -/
theorem lgJ_norm_Gamma_ge {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    ‖Gamma (a + 1)‖ * Real.Gamma (a.re + 1 + k) ≤ ‖Gamma (a + 1 + k)‖ * Real.Gamma (a.re + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : a + 1 + k ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hpos : 0 < a.re + 1 + k := by positivity
    rw [show a + 1 + ((k + 1 : ℕ) : ℂ) = (a + 1 + k) + 1 by push_cast; ring, Gamma_add_one _ hne,
      show a.re + 1 + ((k + 1 : ℕ) : ℝ) = (a.re + 1 + k) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', norm_mul]
    have hre : a.re + 1 + k ≤ ‖a + 1 + k‖ := by
      have := re_le_norm (a + 1 + k); simpa using this
    have hG : 0 ≤ Real.Gamma (a.re + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
    calc ‖Gamma (a + 1)‖ * ((a.re + 1 + k) * Real.Gamma (a.re + 1 + k))
        = (a.re + 1 + k) * (‖Gamma (a + 1)‖ * Real.Gamma (a.re + 1 + k)) := by ring
      _ ≤ (a.re + 1 + k) * (‖Gamma (a + 1 + k)‖ * Real.Gamma (a.re + 1)) :=
          mul_le_mul_of_nonneg_left ih hpos.le
      _ ≤ ‖a + 1 + k‖ * (‖Gamma (a + 1 + k)‖ * Real.Gamma (a.re + 1)) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
      _ = _ := by ring

/-- DLMF 8.6.2: for `Re a > 0` and `z` in the slit plane,
`γ(a, z) = z^{a/2} ∫₀^∞ e^{-t} t^{a/2-1} J_a(2√(zt)) dt`, with principal powers. -/
@[dlmf 8.6.E2]
theorem lowerIncompleteGamma_besselJ_integral {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    lowerIncompleteGamma a z=z^(a/2)*(∫ t : ℝ in Ioi 0,
        exp (-t : ℂ)*(t : ℂ)^(a/2-1)*besselJ a (2*(z*t)^(1/2 : ℂ))) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set c : ℕ → ℂ := fun k => regularizedHGFunCoeff 0 {a + 1} k with hc
  have hck : ∀ k : ℕ, c k = 1 / (k ! * Gamma (a + 1 + k)) := fun k => by
    simp [hc, regularizedHGFunCoeff]
  set F : ℕ → ℝ → ℂ := fun k t => z ^ (a / 2) * (c k * (-z) ^ k) *
    (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (a + k - 1)) with hF
  -- pointwise expansion
  have hpt : ∀ t : ℝ, 0 < t → exp (-t : ℂ)*(t : ℂ)^(a/2-1)*besselJ a (2*(z*t)^(1/2 : ℂ)) =
      ∑' k : ℕ, F k t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    set u : ℂ := (z * t) ^ (1 / 2 : ℂ) with hu
    have hu2 : u ^ 2 = z * t := by
      rw [hu, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
      exact cpow_nat_inv_pow _ (by norm_num)
    have hzt : z * t ≠ 0 := mul_ne_zero hz0 ht0
    have hua : u ^ a = (t : ℂ) ^ (a / 2) * z ^ (a / 2) := by
      have harg1 := neg_pi_lt_arg (z * t)
      have harg2 := arg_le_pi (z * t)
      have him : (log (z * t) * (1 / 2 : ℂ)).im = arg (z * t) / 2 := by
        simp [log_im]; ring
      rw [hu, ← cpow_mul _ (by rw [him]; linarith [Real.pi_pos])
        (by rw [him]; linarith [Real.pi_pos]), mul_comm z, lgJ_ofReal_mul_cpow ht hz0]
      ring_nf
    have hJ : besselJ a (2 * u) = u ^ a * ∑' k : ℕ, c k * (-(z * t)) ^ k := by
      rw [besselJ, show 2 * u / 2 = u by ring, regularizedHGFun_eq_tsum, hu2]
    have hpow : (t : ℂ) ^ (a / 2 - 1) * (t : ℂ) ^ (a / 2) = (t : ℂ) ^ (a - 1) := by
      rw [← cpow_add _ _ ht0]; ring_nf
    have hpowk : ∀ k : ℕ, (t : ℂ) ^ (a + k - 1) = (t : ℂ) ^ (a - 1) * (t : ℂ) ^ k := by
      intro k
      rw [show a + k - 1 = (a - 1) + k by ring, cpow_add _ _ ht0, cpow_natCast]
    rw [hJ, hua, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hF, hpowk, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [← hpow]
    ring
  set σ : ℝ := a.re
  have hre : ∀ k : ℕ, 0 < (a + k).re := fun k => by
    simp only [add_re, natCast_re]; positivity
  have hint : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi 0)) := fun k => by
    have := (GammaIntegral_convergent (hre k)).const_mul (z ^ (a / 2) * (c k * (-z) ^ k))
    simpa [hF] using this
  have hnorm : ∀ k : ℕ, (∫ t in Ioi 0, ‖F k t‖) =
      ‖z ^ (a / 2) * (c k * (-z) ^ k)‖ * Real.Gamma (σ + k) := by
    intro k
    have hσk : 0 < σ + k := by have := hre k; simpa using this
    rw [Real.Gamma_eq_integral hσk, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp [σ]
  have hGa : 0 < ‖Gamma (a + 1)‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_re]; linarith))
  set M : ℝ := ‖z ^ (a / 2)‖ * Real.Gamma (σ + 1) / (‖Gamma (a + 1)‖ * σ)
  have hbound : ∀ k : ℕ, ‖z ^ (a / 2) * (c k * (-z) ^ k)‖ * Real.Gamma (σ + k) ≤
      M * (‖z‖ ^ k / k !) := by
    intro k
    have hGk : 0 < ‖Gamma (a + 1 + k)‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by
      simp only [add_re, one_re, natCast_re]; positivity))
    have hσk : 0 < σ + k := by have := hre k; simpa using this
    have hGσ : 0 < Real.Gamma (σ + k) := Real.Gamma_pos_of_pos hσk
    have h1 := lgJ_norm_Gamma_ge ha k
    rw [show σ + 1 + (k : ℝ) = (σ + k) + 1 by ring, Real.Gamma_add_one hσk.ne'] at h1
    have h2 : ‖Gamma (a + 1)‖ * σ * Real.Gamma (σ + k) ≤
        ‖Gamma (a + 1 + k)‖ * Real.Gamma (σ + 1) := by
      refine le_trans ?_ h1
      have : σ ≤ σ + k := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have := mul_le_mul_of_nonneg_left this (le_of_lt hGa)
      nlinarith
    rw [norm_mul, norm_mul, hck, norm_div, norm_one, norm_mul, norm_pow, norm_neg,
      Complex.norm_natCast]
    have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    simp only [M]
    rw [div_mul_div_comm, mul_comm (‖Gamma (a + 1)‖ * σ)]
    rw [show ‖z ^ (a / 2)‖ * (1 / (↑k ! * ‖Gamma (a + 1 + ↑k)‖) * ‖z‖ ^ k) * Real.Gamma (σ + k)
        = ‖z ^ (a / 2)‖ * ‖z‖ ^ k * Real.Gamma (σ + k) / (↑k ! * ‖Gamma (a + 1 + ↑k)‖) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hzn : 0 ≤ ‖z ^ (a / 2)‖ * ‖z‖ ^ k := by positivity
    calc ‖z ^ (a / 2)‖ * ‖z‖ ^ k * Real.Gamma (σ + k) * (↑k ! * (‖Gamma (a + 1)‖ * σ))
        = ‖z ^ (a / 2)‖ * ‖z‖ ^ k * ↑k ! * (‖Gamma (a + 1)‖ * σ * Real.Gamma (σ + k)) := by ring
      _ ≤ ‖z ^ (a / 2)‖ * ‖z‖ ^ k * ↑k ! * (‖Gamma (a + 1 + k)‖ * Real.Gamma (σ + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hsum : Summable fun k : ℕ => ∫ t in Ioi 0, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
      (fun k => (hnorm k).trans_le (hbound k)) ((Real.summable_pow_div_factorial ‖z‖).mul_left M)
  have key := integral_tsum_of_summable_integral_norm hint hsum
  have hFk : ∀ k : ℕ, (∫ t in Ioi 0, F k t) = z ^ (a / 2) * ((-z) ^ k / (k ! * (a + k))) := by
    intro k
    have hne : a + k ≠ 0 := fun h => by have := hre k; rw [h] at this; simp at this
    simp only [hF]
    rw [integral_const_mul, ← GammaIntegral, ← Gamma_eq_integral (hre k), hck,
      show a + 1 + (k : ℂ) = (a + k) + 1 by ring, Gamma_add_one _ hne]
    have hG := Complex.Gamma_ne_zero_of_re_pos (hre k)
    have hf : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  have hI : (∫ t : ℝ in Ioi 0, exp (-t : ℂ)*(t : ℂ)^(a/2-1)*besselJ a (2*(z*t)^(1/2 : ℂ))) =
      ∫ t : ℝ in Ioi 0, ∑' k : ℕ, F k t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => hpt t ht
  rw [hI, ← key, tsum_congr hFk, tsum_mul_left, ← mul_assoc, ← cpow_add _ _ hz0, add_halves,
    lowerIncompleteGamma_eq_regularized ha', regularizedConfluent_self_succ_neg,
    ← (tricomiIncompleteGamma_hasSum_alternating ha' z).tsum_eq]
  have hG := Gamma_ne_zero ha'
  have hT : (∑' k : ℕ, (-z)^k/(Gamma a*(k ! : ℂ)*(a+k))) =
      (∑' k : ℕ, (-z)^k/((k ! : ℂ)*(a+k)))/Gamma a := by
    rw [← tsum_div_const]
    congr 1; funext k; field_simp
  rw [hT]
  field_simp

/-- DLMF 8.6.3: for `Re a > 0` and every `z`, `γ(a, z) = z^a ∫₀^∞ exp(-at - z e^{-t}) dt`. -/
@[dlmf 8.6.E3]
theorem lowerIncompleteGamma_logarithmic_integral {a : ℂ} (ha : 0 < a.re) {z : ℂ} :
    lowerIncompleteGamma a z=z^a*(∫ t : ℝ in Ioi 0, exp (-a*t-z*Real.exp (-t))) := by
  have ha' : ∀ k : ℕ, a ≠ -k := fun k hk => by
    have := congrArg Complex.re hk
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk := regularizedConfluent_kummer_transform a (a+1) (-z)
  rw [show a+1-a=1 by ring, neg_neg] at hk
  have hsc : regularizedHGFun {a} {a+1} (-z) = tricomiIncompleteGamma a z := by
    rw [hk, tricomiIncompleteGamma]
  rw [lowerIncompleteGamma_eq_regularized ha', hsc, tricomiIncompleteGamma_integral ha]
  have hG := Gamma_ne_zero ha'
  rw [show Gamma a * z^a * (1/Gamma a * ∫ t : ℝ in 0..1, (t : ℂ)^(a-1)*exp (-z*t)) =
    z^a * ∫ t : ℝ in 0..1, (t : ℂ)^(a-1)*exp (-z*t) by field_simp]
  congr 1
  set g : ℝ → ℂ := fun s => (s : ℂ)^(a-1)*exp (-z*s)
  have hneg := integral_comp_neg_Ioi 0 (fun x : ℝ => Real.exp x • g (Real.exp x))
  have himg := integral_image_eq_integral_abs_deriv_smul (s := Iio (0:ℝ)) (f := Real.exp)
    measurableSet_Iio (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [Real.image_exp_Iio, Real.exp_zero] at himg
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, himg,
    ← integral_Iic_eq_integral_Iio]
  simp_rw [abs_of_pos (Real.exp_pos _)]
  rw [neg_zero] at hneg
  rw [← hneg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [g, Complex.real_smul]
  rw [TauCeti.ofReal_exp_cpow, ofReal_exp, ← Complex.exp_add]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

/-- DLMF 8.6.4: for `Re a < 1` and `z` in the slit plane,
`Γ(a, z) = (z^a e^{-z}/Γ(1-a)) ∫₀^∞ t^{-a} e^{-t}/(z + t) dt`. -/
@[dlmf 8.6.E4]
theorem upperIncompleteGamma_stieltjes_integral {a : ℂ} (ha : a.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    upperIncompleteGamma a z=z^a*exp (-z)/Gamma
        (1-a)*(∫ t : ℝ in Ioi 0, (t : ℂ)^(-a)*exp (-t : ℂ)/(z+t)) := by
  -- Tricomi's Stieltjes representation 13.4.5 at `a = b = 1 - a`, where `U(0,b,t) = 1`.
  have h := kummerU_stieltjes (a := 1 - a) (b := 1 - a) hz (by simp) (by simp; linarith)
  rw [upperIncompleteGamma, h, show 1 - (1 - a) = a by ring, show (1 : ℂ) + (1 - a) -
                                                         (1 - a) = 1 by ring,
    show (1 - a) - (1 - a) = (0 : ℂ) by ring, show (1 - a) - 1 = -a by ring, Gamma_one, mul_one]
  have hi : (∫ t : ℝ in Ioi 0, kummerU 0 (1 - a) t * exp (-(t : ℂ)) * (t : ℂ) ^ (-a) /
      ((t : ℂ) + z)) = ∫ t : ℝ in Ioi 0, (t : ℂ)^(-a)*exp (-t : ℂ)/(z+t) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [kummerU_zero, add_comm (t : ℂ) z]; ring
  rw [hi]; ring

/-- DLMF 8.6.5: for every complex `a` and `Re z > 0`,
`Γ(a, z) = z^a e^{-z} ∫₀^∞ e^{-zt} (1+t)^{a-1} dt`. -/
@[dlmf 8.6.E5]
theorem upperIncompleteGamma_laplace_integral_complex (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z=z^a*exp (-z)*(∫ t : ℝ in Ioi 0, exp (-z*t)*(1+(t : ℂ))^(a-1)) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  rw [upperIncompleteGamma_eq_cpow_mul_kummerU a hz0, kummerU_laplace (by norm_num) hz, Gamma_one,
    div_one, one_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [sub_self, cpow_zero, mul_one, show a+1-1-1 = a-1 by ring]

/-- DLMF 8.6.6: for `Re a < 1` and `z` in the slit plane,
`Γ(a, z) = (2 z^{a/2} e^{-z}/Γ(1-a)) ∫₀^∞ e^{-t} t^{-a/2} K_a(2√(zt)) dt`. -/
@[dlmf 8.6.E6]
theorem upperIncompleteGamma_besselK_integral {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    upperIncompleteGamma a z=2*z^(a/2)*exp (-z)/Gamma
        (1-a)*(∫ t : ℝ in Ioi 0,
        exp (-t : ℂ)*(t : ℂ)^(-a/2)*DLMF.Bessel.besselK a (2*(z*t)^(1/2 : ℂ))) := by
  -- DLMF 13.4.7 at `a = b = 1 - a`, with `K_{-a} = K_a`.
  have h := kummerU_eq_integral_besselK (a := 1 - a) (b := 1 - a) hz (by simp) (by simp; linarith)
  rw [show (1 - (1 - a)) / 2 = a / 2 by ring, show 1 - a - (1 - a) + 1 = (1 : ℂ) by ring,
    show 1 - a - (1 - a) / 2 - 1 / 2 = -a / 2 by ring, show 1 - a - 1 = -a by ring,
    Gamma_one, mul_one] at h
  have hi : (∫ t : ℝ in Ioi 0, exp (-(t : ℂ)) * (t : ℂ) ^ (-a / 2) *
      DLMF.Bessel.besselK (-a) (2 * (z * t) ^ (1 / 2 : ℂ))) =
      ∫ t : ℝ in Ioi 0, exp (-t : ℂ)*(t : ℂ)^(-a/2)*DLMF.Bessel.besselK a (2*(z*t)^(1/2 : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [DLMF.Bessel.besselK_neg a (two_mul_cpow_half_mem_slitPlane hz ht)]
  rw [upperIncompleteGamma, h, hi]
  ring

/-- DLMF 8.6.7: for every complex `a` and `Re z > 0`, `Γ(a, z) = z^a ∫₀^∞ exp(at - z e^t) dt`. -/
@[dlmf 8.6.E7]
theorem upperIncompleteGamma_logarithmic_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma a z=z^a*(∫ t : ℝ in Ioi 0, exp (a*t-z*Real.exp t)) := by
  rw [upperIncompleteGamma_laplace_integral_complex a hz, mul_assoc]
  congr 1
  have hshift := setIntegral_Ioi_comp_add_right
    (fun s : ℝ => exp (-z*(s-1))*(s:ℂ)^(a-1)) 0 1
  simp only [zero_add] at hshift
  have h1 : (∫ t : ℝ in Ioi 0, exp (-z*t)*(1+(t : ℂ))^(a-1)) =
      ∫ s : ℝ in Ioi 1, exp (-z*((s:ℂ)-1))*(s:ℂ)^(a-1) := by
    rw [← hshift]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; ring_nf
  have h2 := integral_comp_exp_Ioi (fun s : ℝ => exp (-z*((s:ℂ)-1))*(s:ℂ)^(a-1)) 0
  rw [Real.exp_zero] at h2
  rw [h1, ← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Complex.real_smul]
  rw [TauCeti.ofReal_exp_cpow, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- DLMF 8.6.8: for non-integral `a` and every `z`,
`γ(a, z) = -i z^a/(2 sin πa) ∫_{-π}^{π} i e^{iaθ + z e^{iθ}} dθ`, the contour integral over the
unit circle written in the angle `θ`. -/
@[dlmf 8.6.E8]
theorem lowerIncompleteGamma_circle_integral {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) {z : ℂ} :
    lowerIncompleteGamma a z =
        -I*z^a/(2*sin (π*a))*(∫ θ : ℝ in (-π)..π, I*exp (a*I*θ+z*exp (I*θ))) := by
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => ha (-n) (by push_cast; exact h)
  have hsin : sin (π*a) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    exact ha k (by
      have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp at hk
      linear_combination hk)
  rw [intervalIntegral.integral_const_mul, ← (hasSum_integral_exp_circle ha' z).tsum_eq,
    tsum_mul_left, lowerIncompleteGamma_eq_regularized ha', regularizedConfluent_self_succ_neg,
    ← (tricomiIncompleteGamma_hasSum_alternating ha' z).tsum_eq]
  have hG := Gamma_ne_zero ha'
  have hT : (∑' k : ℕ, (-z)^k/(Gamma a*(k.factorial : ℂ)*(a+k))) =
      (∑' k : ℕ, (-z)^k/((k.factorial : ℂ)*(a+k)))/Gamma a := by
    rw [← tsum_div_const]
    congr 1; funext k; field_simp
  rw [hT]
  set T := ∑' k : ℕ, (-z)^k/((k.factorial : ℂ)*(a+k))
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Symmetric principal value underlying the indented contour of 8.6.9. -/
@[expose]
def upperGammaIndentPV (a z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ))
      (fun ε => (∫ t : ℝ in 0..(1-ε), (t : ℂ)^a*exp (-z*t)/(t-1)) +
      improperAtTop (fun t : ℝ => (t : ℂ)^a*exp (-z*t)/(t-1)) (1+ε))

/-- The principal value in DLMF 8.6.9 exists: for `Re a > -1` and `Re z > 0`, the integral
`⨍₀^∞ t^a e^{-zt}/(t - 1) dt`, principal value at `t = 1`, converges to `upperGammaIndentPV a z`. -/
@[dlmf 8.6.E9]
theorem upperGammaIndentPV_converges {a z : ℂ} (ha : -1 < a.re) (hz : 0 < z.re) :
    HasPrincipalValueIoi (fun t : ℝ => (t : ℂ)^a*exp (-z*t)/(t-1)) 0 1
        (upperGammaIndentPV a z) := by
  set g : ℝ → ℂ := fun t => (t : ℂ)^a*exp (-z*t)
  have hgi : IntegrableOn g (Icc 0 2) := by
    have h1 := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 2) ha
    have h2 : IntervalIntegrable g volume 0 2 :=
      h1.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp h2
  have hgd : DifferentiableAt ℝ g 1 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)^a) 1 := by
      have h := (hasDerivAt_id ((1 : ℝ) : ℂ)).cpow_const (c := a) (by simp)
      exact (h.comp_ofReal (z := 1)).differentiableAt
    exact h1.mul (by fun_prop)
  have hsub : IntegrableOn (fun t : ℝ => (t : ℂ)^a*exp (-z*t)/(t-1) - g 1 / (t - 1))
      (Icc 0 2) := pv_integrableOn_sub_of_differentiableAt (c := 1) hgi hgd
  have htail : ∀ d : ℝ, 1 < d → IntegrableOn (fun t : ℝ => (t : ℂ)^a*exp (-z*t)/(t-1)) (Ioi d) := by
    intro d hd
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha (by norm_num) hz
    have hb' : IntegrableOn (fun t : ℝ => t ^ a.re * Real.exp (-z.re * t) / (d - 1)) (Ioi d) :=
      IntegrableOn.congr_fun ((hb.mono_set (Ioi_subset_Ioi (by linarith))).div_const (d - 1))
        (fun t _ => by simp [Real.rpow_one]) measurableSet_Ioi
    refine hb'.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ (by fun_prop) ?_)
      · refine ContinuousAt.mul ?_ (by fun_prop)
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne'))
      · intro h; have := congrArg re h; simp at this; linarith [mem_Ioi.mp ht]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      have ht1 : d - 1 ≤ t - 1 := by linarith [mem_Ioi.mp ht]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
        show ((t : ℂ) - 1) = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) ht1
  have h := hasPrincipalValueIoi_of_integrableOn_sub (g 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    hsub htail
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have hl := h.2.2.2
  have hv : upperGammaIndentPV a z = limUnder (𝓝[>] (0:ℝ)) (fun ε =>
      (∫ t in (0:ℝ)..1-ε, (t : ℂ)^a*exp (-z*t)/(t-1)) +
        improperAtTop (fun t : ℝ => (t : ℂ)^a*exp (-z*t)/(t-1)) (1+ε)) := rfl
  rw [hv, hl.limUnder_eq]
  exact hl

namespace UpperGammaPrincipalValue

open Metric

/-- The difference quotient of the Gamma density is integrable across its pole. -/
theorem integrableOn_compactIntegrand {a : ℂ} (ha : -1 < a.re) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)-exp (-z)/((t:ℂ)-1))
      (Icc 0 2) := by
  have hgi : IntegrableOn (fun t : ℝ => (t:ℂ)^a*exp (-z*t)) (Icc 0 2) := by
    have h1 := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 2) ha
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
      (h1.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
  have hgd : DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^a*exp (-z*t)) 1 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^a) 1 := by
      have h := (hasDerivAt_id ((1:ℝ):ℂ)).cpow_const (c := a) (by simp)
      exact (h.comp_ofReal (z := 1)).differentiableAt
    exact h1.mul (by fun_prop)
  simpa only [ofReal_one, one_cpow, mul_one, one_mul] using
    (pv_integrableOn_sub_of_differentiableAt (c := 1) hgi hgd)

/-- The compact regularized Gamma integral is entire in its Laplace parameter. -/
theorem differentiable_compactIntegral {a : ℂ} (ha : -1 < a.re) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0:ℝ)..2,
      ((t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)-exp (-z)/((t:ℂ)-1))) := by
  have hw : IntegrableOn (fun t : ℝ => (t:ℂ)^a) (Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 2) ha)
  have hb : IntegrableOn (fun t : ℝ => ((t:ℂ)^a-1)/((t:ℂ)-1)) (Ioc 0 2) := by
    have h := (integrableOn_compactIntegrand ha 0).mono_set Ioc_subset_Icc_self
    simpa only [neg_zero, zero_mul, exp_zero, mul_one, ← sub_div] using h
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioc (0:ℝ) 2,
      ((t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)-exp (-z)/((t:ℂ)-1))) univ := by
    refine Complex.differentiableOn_integral_of_locally_dominated isOpen_univ
      (fun z _ =>
        ((integrableOn_compactIntegrand ha z).mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (ae_of_all _ fun t => by intro z _; fun_prop) ?_
    intro z₀ _
    obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall z₀ 1).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 2))).exists_bound_of_continuousOn
      continuous_exponentialDifferenceQuotient.continuousOn
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
      (by fun_prop : ContinuousOn (fun z : ℂ => exp (-z)) (closedBall z₀ 1))
    let C := max (max C₀ C₁) 0
    have hC0 : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC1 : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨ball z₀ 1, ball_mem_nhds _ (by norm_num),
      fun t => C*(‖((t:ℂ)^a-1)/((t:ℂ)-1)‖+‖(t:ℂ)^a‖),
      (hb.norm.add hw.norm).const_mul C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro z hz
    by_cases ht1 : t = 1
    · subst t
      simp only [ofReal_one, sub_self, div_zero, sub_self, norm_zero]
      exact mul_nonneg (le_max_right _ _) (by positivity)
    have hsplit : (t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)-exp (-z)/((t:ℂ)-1) =
        exp (-z)*(((t:ℂ)^a-1)/((t:ℂ)-1))+(t:ℂ)^a*exponentialDifferenceQuotient z t := by
      rw [exponentialDifferenceQuotient_eq ht1]
      ring
    have hK : ‖exponentialDifferenceQuotient z t‖ ≤ C :=
      (hC₀ (z,t) ⟨ball_subset_closedBall hz, ht.1.le, ht.2⟩).trans hC0
    have hE : ‖exp (-z)‖ ≤ C := (hC₁ z (ball_subset_closedBall hz)).trans hC1
    rw [hsplit]
    calc
      _ ≤ ‖exp (-z)*(((t:ℂ)^a-1)/((t:ℂ)-1))‖+
          ‖(t:ℂ)^a*exponentialDifferenceQuotient z t‖ := norm_add_le _ _
      _ ≤ C*‖((t:ℂ)^a-1)/((t:ℂ)-1)‖+‖(t:ℂ)^a‖*C := by
        rw [norm_mul, norm_mul]
        gcongr
      _ = _ := by ring
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)] using
    differentiableOn_univ.mp hdiff

/-- The Gamma principal-value tail is absolutely integrable beyond the pole. -/
theorem integrableOn_tailIntegrand {a z : ℂ} (ha : -1 < a.re) (hz : 0 < z.re)
    {d : ℝ} (hd : 1 < d) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)) (Ioi d) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha (by norm_num) hz
  have hb' : IntegrableOn (fun t : ℝ => t ^ a.re * Real.exp (-z.re*t)/(d-1)) (Ioi d) :=
    IntegrableOn.congr_fun ((hb.mono_set (Ioi_subset_Ioi (by linarith))).div_const (d-1))
      (fun t _ => by simp [Real.rpow_one]) measurableSet_Ioi
  refine hb'.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ (by fun_prop) ?_)
    · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')).mul (by fun_prop)
    · intro h; have := congrArg re h; simp at this; linarith [mem_Ioi.mp ht]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have ht1 : d-1 ≤ t-1 := by linarith [mem_Ioi.mp ht]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
      show ((t:ℂ)-1) = ((t-1:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) ht1

/-- The Gamma principal-value tail integral is holomorphic in the right half-plane. -/
theorem differentiableOn_tailIntegral {a : ℂ} (ha : -1 < a.re) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioi (2:ℝ),
      (t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)) {z : ℂ | 0 < z.re} := by
  refine Complex.differentiableOn_integral_Ioi_of_locally_dominated
    (isOpen_lt continuous_const continuous_re) 2
    (fun z hz => (integrableOn_tailIntegrand ha hz (by norm_num)).aestronglyMeasurable)
    (ae_of_all _ fun t => by intro z _; fun_prop) ?_
  intro z₀ hz₀
  change 0 < z₀.re at hz₀
  let δ := z₀.re/2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos hz₀
  have hV : {z : ℂ | δ < z.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp [δ]; linarith)
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha (by norm_num) hδ
  have hbi : IntegrableOn (fun t : ℝ => t^a.re*Real.exp (-δ*t)) (Ioi 2) :=
    IntegrableOn.congr_fun (hb.mono_set (Ioi_subset_Ioi (by norm_num)))
      (fun t _ => by simp [Real.rpow_one]) measurableSet_Ioi
  refine ⟨_, hV, _, hbi, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro z hz
  have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
  have ht1 : 1 ≤ t-1 := by linarith [mem_Ioi.mp ht]
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
    show ((t:ℂ)-1) = ((t-1:ℝ):ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ t^a.re*Real.exp (-(z.re*t)) := div_le_self (by positivity) ht1
    _ ≤ _ := by gcongr

end UpperGammaPrincipalValue

open UpperGammaPrincipalValue in
/-- The indented Gamma principal value equals its compact regular part plus its tail. -/
theorem upperGammaIndentPV_eq_compact_add_tail {a z : ℂ} (ha : -1 < a.re) (hz : 0 < z.re) :
    upperGammaIndentPV a z =
      (∫ t in (0:ℝ)..2,
        ((t:ℂ)^a*exp (-z*t)/((t:ℂ)-1)-exp (-z)/((t:ℂ)-1)))+
      ∫ t in Ioi (2:ℝ), (t:ℂ)^a*exp (-z*t)/((t:ℂ)-1) := by
  have h := hasPrincipalValueIoi_of_integrableOn_sub (exp (-z)) (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<2) (integrableOn_compactIntegrand ha z)
    (fun d hd => integrableOn_tailIntegrand ha hz hd)
  have hh := tendsto_nhds_unique (upperGammaIndentPV_converges ha hz).2.2.2 h.2.2.2
  norm_num at hh
  simpa only [neg_mul] using hh

open UpperGammaPrincipalValue in
/-- The indented Gamma principal value is holomorphic when the Laplace parameter has
positive real part. -/
theorem differentiableOn_upperGammaIndentPV {a : ℂ} (ha : -1 < a.re) :
    DifferentiableOn ℂ (upperGammaIndentPV a) {z : ℂ | 0 < z.re} := by
  exact ((differentiable_compactIntegral ha).differentiableOn.add
    (differentiableOn_tailIntegral ha)).congr fun z hz =>
      upperGammaIndentPV_eq_compact_add_tail ha hz

namespace UpperGammaPrincipalValue

/-- The real positive indented Gamma formula follows from its signed Cauchy boundary limit. -/
theorem upperIncompleteGammaOnLog_eq_of_tendsto {a : ℂ} (ha : -1<a.re)
    {x ε : ℝ} (hx : 0<x) (hε : ε=1 ∨ ε = -1)
    (hJ : Tendsto (fun η : ℝ => ∫ t : ℝ in Ioi 0,
      (t:ℂ)^a*exp (-(x:ℂ)*t)/((t:ℂ)-1+(ε*η:ℝ)*I)) (𝓝[>] (0:ℝ))
      (𝓝 (upperGammaIndentPV a x-(ε:ℂ)*π*I*exp (-(x:ℂ))))) :
    upperIncompleteGammaOnLog (-a) (log (x:ℂ)+(ε:ℂ)*π*I) =
      exp (x:ℂ)*exp (-(ε:ℂ)*π*I*a)/Gamma (1+a)*
        (upperGammaIndentPV a x-(ε:ℂ)*π*I*exp (-(x:ℂ))) := by
  let q := negativeAxisApproach x ε
  let w : ℂ := log (x:ℂ)+(ε:ℂ)*π*I
  have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (-(x:ℂ))) := tendsto_negativeAxisApproach x ε
  have hl : Tendsto (fun η => log (q η)) (𝓝[>] (0:ℝ)) (𝓝 w) :=
    tendsto_log_negativeAxisApproach hx hε
  have hleft := (hasDerivAt_upperIncompleteGammaOnLog (-a) w).continuousAt.tendsto.comp hl
  have hfactor := (((hl.const_mul (-a)).sub hq).cexp.div_const (Gamma (1+a))).mul_const
    ((x:ℂ)^a)
  have hright := hfactor.mul hJ
  have heq : (fun η : ℝ => upperIncompleteGammaOnLog (-a) (log (q η))) =ᶠ[𝓝[>] (0:ℝ)]
      fun η => (exp (-a*log (q η)-q η)/Gamma (1+a)*(x:ℂ)^a)*
        (∫ t : ℝ in Ioi 0, (t:ℂ)^a*exp (-(x:ℂ)*t)/((t:ℂ)-1+(ε*η:ℝ)*I)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0<η := hη
    have hqs : q η ∈ slitPlane := negativeAxisApproach_mem_slitPlane hx hε hη
    have hqn : q η ≠ 0 := slitPlane_ne_zero hqs
    rw [upperIncompleteGammaOnLog_eq_upperIncompleteGamma (-a)
      (by simpa only [log_im] using neg_pi_lt_arg (q η))
      (by simpa only [log_im] using arg_le_pi (q η)),
      Complex.exp_log hqn, upperIncompleteGamma_stieltjes_integral
        (a := -a) (by simp; linarith) hqs]
    simp only [neg_neg, show (1:ℂ)-(-a)=1+a by ring]
    rw [integral_cpow_mul_exp_neg_div_negativeAxisApproach a hx ε η,
      Complex.cpow_def_of_ne_zero hqn]
    have he : exp (log (q η)*(-a))*exp (-(q η)) = exp (-a*log (q η)-q η) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    linear_combination ((x:ℂ)^a/Gamma (1+a)*
      (∫ t : ℝ in Ioi 0, (t:ℂ)^a*exp (-(x:ℂ)*t)/((t:ℂ)-1+(ε*η:ℝ)*I)))*he
  have hlim := tendsto_nhds_unique hleft (hright.congr' heq.symm)
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : exp (-a*w+(x:ℂ))*(x:ℂ)^a = exp (x:ℂ)*exp (-(ε:ℂ)*π*I*a) := by
    rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [w]
    ring
  calc
    _ = (exp (-a*w+(x:ℂ))/Gamma (1+a)*(x:ℂ)^a)*
        (upperGammaIndentPV a x-(ε:ℂ)*π*I*exp (-(x:ℂ))) := by
      simpa only [sub_neg_eq_add] using hlim
    _ = _ := by rw [div_mul_eq_mul_div, hp]

end UpperGammaPrincipalValue

end DLMF.Confluent
end
