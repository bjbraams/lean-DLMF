/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Hypergeometric.Basic.CutPlane
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Hypergeometric.ConnectionFormulas
import DLMFMathlib.Analysis.Complex.SlitDisc
import DLMFMathlib.Analysis.Complex.LogLimits
import DLMF.Hypergeometric.Solutions.Logarithmic
import DLMF.Hypergeometric.Solutions.LogarithmicOperator
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# The zero-balanced logarithmic connection on the full slit disk

The `m = 0` case of DLMF 15.8.10 converges whenever the endpoint coordinate lies in
`|w| < 1` on the principal slit plane. The lower parameter `a + b` may be exceptional;
only the upper parameters avoid nonpositive integers, so that the displayed digamma
values are regular. Analytic continuation from the intersection of the two Gauss disks
gives the regularized function at `1 - w`, including points outside that intersection.
The same series determines the full complex logarithmic endpoint coefficient: its regular
analytic part is recovered using finite-dimensional absolute summability and the power-series
radius criterion.

The proof reuses the proved logarithmic connection formula, the Gauss-coefficient radius
criterion and the linear digamma bound in `Solutions.Logarithmic`. Mathlib’s star-convexity
of the slit plane and its analytic identity theorem give continuation on the slit disk.

## Main results

* `hasSum_regularizedGaussHypergeometric_zero_balanced_one_sub`: The zero-balanced logarithmic
  connection series converges on the entire principal slit disk, including exceptional lower
  parameters
-/

public noncomputable section

open Complex Filter FormalMultilinearSeries
open scoped Real Topology ENNReal

namespace DLMF.Hypergeometric

/-- The zero-balanced logarithmic connection series converges on the entire principal slit
disk, including exceptional lower parameters. This is DLMF 15.8.10 with `m = 0`. -/
@[dlmf 15.8.E10 "special case: m = 0, on the full principal slit disk"]
theorem hasSum_regularizedGaussHypergeometric_zero_balanced_one_sub {a b w : ℂ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (hb : ∀ k : ℕ, b ≠ -(k : ℂ))
    (hw : ‖w‖ < 1) (hs : w ∈ slitPlane) :
    HasSum (fun n : ℕ =>
      (Gamma a * Gamma b)⁻¹ * pochhammer a n * pochhammer b n /
        (n.factorial : ℂ) ^ 2 *
          (2 * digamma (n + 1) - digamma (a + n) - digamma (b + n) - log w) * w ^ n)
      (regularizedGaussHypergeometric a b (a + b) (1 - w)) := by
  let d (k : ℕ) := -digamma (k + 1) - digamma (k + 1) + digamma (a + k) + digamma (b + k)
  let q (k : ℕ) := gaussHypergeometricCoeff a b 1 k
  let h (k : ℕ) := q k * d k
  obtain ⟨Ca, hCa⟩ := exists_norm_digamma_add_nat_le ha
  obtain ⟨Cb, hCb⟩ := exists_norm_digamma_add_nat_le hb
  obtain ⟨C1, hC1⟩ := exists_norm_digamma_add_nat_le (x := 1) (fun m hm => by
    have ht := congrArg Complex.re hm
    simp at ht
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hbound (k : ℕ) : ‖d k‖ ≤ (Ca + Cb + C1 + C1) * (k + 1) := by
    dsimp only [d]
    rw [show (k : ℂ) + 1 = 1 + k by ring]
    rw [show -digamma (1 + k) - digamma (1 + k) + digamma (a + k) + digamma (b + k) =
      (digamma (a + k) + digamma (b + k)) - (digamma (1 + k) + digamma (1 + k)) by ring]
    calc
      _ ≤ ‖digamma (a + k)‖ + ‖digamma (b + k)‖ +
          (‖digamma (1 + k)‖ + ‖digamma (1 + k)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ Ca * (k + 1) + Cb * (k + 1) + (C1 * (k + 1) + C1 * (k + 1)) := by
        gcongr
        · exact hCa k
        · exact hCb k
        · exact hC1 k
        · exact hC1 k
      _ = _ := by ring
  have hr : 1 ≤ (ofScalars ℂ h).radius := by
    refine one_le_radius_of_le_gaussHypergeometricCoeff a b 1
      (C := Ca + Cb + C1 + C1) 0 fun k _ => ?_
    dsimp only [h, q]
    rw [norm_mul]
    calc
      _ ≤ ‖gaussHypergeometricCoeff a b 1 k‖ * ((Ca + Cb + C1 + C1) * (k + 1)) :=
        mul_le_mul_of_nonneg_left (hbound k) (norm_nonneg _)
      _ = _ := by ring
  have hH := hasFPowerSeriesOnBall_ofScalars_sum hr
  let H := (ofScalars ℂ h).sum
  let G (z : ℂ) := -(Gamma a * Gamma b)⁻¹ *
    (H z + log z * ordinaryHypergeometric a b 1 z)
  have hsum (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n : ℕ =>
        (Gamma a * Gamma b)⁻¹ * pochhammer a n * pochhammer b n /
          (n.factorial : ℂ) ^ 2 *
          (2 * digamma (n + 1) - digamma (a + n) - digamma (b + n) - log z) * z ^ n)
        (G z) := by
    have hF := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b 1).hasSum_mul_pow
      (mem_eball_one_of_norm_lt_one hz)
    have hHs := hH.hasSum_mul_pow (mem_eball_one_of_norm_lt_one hz)
    have hseries := (hHs.add (hF.mul_left (log z))).mul_left (-(Gamma a * Gamma b)⁻¹)
    convert hseries using 1
    funext n
    dsimp only [h, q, d]
    rw [gaussHypergeometricCoeff, pochhammer_nat_one]
    ring
  let U := Metric.ball (0 : ℂ) 1 ∩ slitPlane
  have hUpre : IsPreconnected U :=
    (Complex.isPathConnected_ball_inter_slitPlane (by norm_num : (0 : ℝ) < 1)).isConnected
      |>.isPreconnected
  have hUhalf : (1 / 2 : ℂ) ∈ U := by norm_num [U, mem_slitPlane_iff]
  have hUa : AnalyticOnNhd ℂ G U := by
    intro z hz
    have hzn : ‖z‖ < 1 := by simpa using hz.1
    have hHanalytic := hH.analyticAt_of_mem (mem_eball_one_of_norm_lt_one hzn)
    have hFan := analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := 1) hzn
    dsimp only [G]
    exact analyticAt_const.fun_mul
      (hHanalytic.fun_add ((analyticAt_clog hz.2).fun_mul hFan))
  have hFa : AnalyticOnNhd ℂ (fun z => regularizedGaussHypergeometric a b (a + b) (1 - z)) U := by
    intro z hz
    have hc : 1 - z ∈ cutPlane := by rw [mem_cutPlane, sub_sub_cancel]; exact hz.2
    exact (analyticAt_regularizedGaussHypergeometric a b (a + b) hc).comp_of_eq
      (by fun_prop) rfl
  have hlens (z : ℂ) (hz : ‖z‖ < 1) (ht : ‖1 - z‖ < 1) :
      G z = regularizedGaussHypergeometric a b (a + b) (1 - z) := by
    have hconn := logarithmic_connection_one_sub (a := a) (b := b) (z := 1 - z) 0 ha hb ht
      (by simpa only [sub_sub_cancel] using hz)
    rw [← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ ht] at hconn
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      pow_zero, one_div, zero_sub, sub_sub_cancel] at hconn
    rw [← (hsum z hz).tsum_eq]
    rw [hconn, ← tsum_mul_left, ← tsum_neg]
    apply tsum_congr
    intro n
    ring
  have hevent : G =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun z => regularizedGaussHypergeometric a b (a + b) (1 - z) := by
    have hN1 : ∀ᶠ z : ℂ in 𝓝 (1 / 2 : ℂ), ‖z‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    have hN2 : ∀ᶠ z : ℂ in 𝓝 (1 / 2 : ℂ), ‖1 - z‖ < 1 :=
      (isOpen_lt (by fun_prop : Continuous fun z : ℂ => ‖1 - z‖) continuous_const).mem_nhds
        (by norm_num)
    filter_upwards [hN1, hN2] with z hz ht
    exact hlens z hz ht
  have heq := hUa.eqOn_of_preconnected_of_eventuallyEq hFa
    hUpre hUhalf hevent
  have hmem : w ∈ U := ⟨by simpa using hw, hs⟩
  convert hsum w hw using 1
  exact (heq hmem).symm

/-- The zero-balanced regularized Gauss function has logarithmic coefficient
`-1/(Γ(a)Γ(b))` along the full principal slit approach to one. The lower parameter
`a + b` may be exceptional; both upper parameters avoid nonpositive integers. -/
theorem tendsto_regularizedGaussHypergeometric_div_log_one_sub {a b : ℂ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) (hb : ∀ k : ℕ, b ≠ -(k : ℂ)) :
    Tendsto (fun w : ℂ => regularizedGaussHypergeometric a b (a + b) (1 - w) / log w)
      (𝓝[slitPlane] 0) (𝓝 (-(Gamma a * Gamma b)⁻¹)) := by
  let d (k : ℕ) := -digamma (k + 1) - digamma (k + 1) + digamma (a + k) + digamma (b + k)
  let q (k : ℕ) := gaussHypergeometricCoeff a b 1 k
  let h (k : ℕ) := q k * d k
  have haux (w : ℂ) (hw : ‖w‖ < 1) (hs : w ∈ slitPlane) :
      HasSum (fun k : ℕ => h k * w ^ k)
        (-(Gamma a * Gamma b) * regularizedGaussHypergeometric a b (a + b) (1 - w) -
          log w * ordinaryHypergeometric a b 1 w) := by
    have hfull := (hasSum_regularizedGaussHypergeometric_zero_balanced_one_sub ha hb hw
      hs).mul_left (-(Gamma a * Gamma b))
    have hF := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b 1).hasSum_mul_pow
      (mem_eball_one_of_norm_lt_one hw)
    convert hfull.sub (hF.mul_left (log w)) using 1
    funext k
    dsimp only [h, q, d]
    rw [gaussHypergeometricCoeff, pochhammer_nat_one]
    field_simp [Gamma_ne_zero ha, Gamma_ne_zero hb,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    ring
  have hr : 1 ≤ (ofScalars ℂ h).radius := by
    apply one_le_radius_ofScalars
    intro r hr0 hr1
    by_cases hrz : r = 0
    · subst r
      apply (summable_nat_add_iff 1).mp
      simp
    have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hh := (haux (r : ℂ) (by simpa only [Complex.norm_real, Real.norm_of_nonneg hr0]
      using hr1) (Complex.ofReal_mem_slitPlane.mpr hrp)).summable.norm
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0] using hh
  have hH := hasFPowerSeriesOnBall_ofScalars_sum hr
  let H := (ofScalars ℂ h).sum
  have hrep (w : ℂ) (hw : ‖w‖ < 1) (hs : w ∈ slitPlane) :
      regularizedGaussHypergeometric a b (a + b) (1 - w) =
        -(Gamma a * Gamma b)⁻¹ * (H w + log w * ordinaryHypergeometric a b 1 w) := by
    have hh := (hH.hasSum_mul_pow (mem_eball_one_of_norm_lt_one hw)).unique (haux w hw hs)
    dsimp only [H]
    rw [hh]
    field_simp [Gamma_ne_zero ha, Gamma_ne_zero hb]
    ring
  have hcH : ContinuousAt H 0 :=
    (hH.analyticAt_of_mem (by simp)).continuousAt
  have hlimH := hcH.tendsto.mul continuousAt_inv_log_zero.tendsto
  have hlimF := (analyticAt_ordinaryHypergeometric (a := a) (b := b) (c := 1)
    (z := 0) (by simp)).continuousAt.tendsto
  have hlim := ((hlimH.add hlimF).const_mul (-(Gamma a * Gamma b)⁻¹)).mono_left
    (show 𝓝[slitPlane] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simp only [log_zero, inv_zero, mul_zero, ordinaryHypergeometric_zero, zero_add, mul_one] at hlim
  have hgp : Tendsto (id : ℂ → ℂ) (𝓝[slitPlane] (0 : ℂ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact slitPlane_ne_zero hw⟩
  have hln := (tendsto_norm_log_nhdsNE_zero.comp hgp).eventually (eventually_gt_atTop 0)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hln,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))] with w hw hn hb
  have hlog0 : log w ≠ 0 := norm_pos_iff.mp hn
  rw [hrep w (by simpa using hb) hw]
  field_simp [hlog0]

end DLMF.Hypergeometric
