/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Polylog.Trilog
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.NumberTheory.Real.GoldenRatio
public import DLMF.Zeta.Basic.AlternatingHurwitz
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.Constants.Basic
import DLMF.Zeta.Basic.LerchProperties
import DLMF.Zeta.Basic.PolylogProperties
import DLMF.Zeta.AlternatingHurwitz
import DLMF.Zeta.Polylog.Properties
import DLMF.Constants.Dirichlet
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.Analysis.Complex.AbelLimit

/-!
# Polylogarithm identities from Duverney

This file supplements the canonical complex polylogarithm with its real inverse
polytangent, Clausen composition and logarithmic integrals. Sources:
Duverney, *An Introduction to Hypergeometric Functions*, Chapter 8 and Appendix C.
The complex polylogarithm uses the principal continuation on `ℂ \ [1,∞)`.
Conjugation follows by the identity theorem on that domain. The inverse polytangent
recursion uses the argument derivative and its removable divided slope at zero.
The same argument derivative gives the Clausen derivative on the open period.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset DLMF.Hypergeometric
open scoped Topology Real ComplexConjugate

namespace DLMF.Polylog

/-- Conjugation of principal polylogarithms at natural orders.
Duverney (8.38). -/
theorem polylog_natCast_conj (n : ℕ) {z : ℂ} (hz : z ∈ DLMF.Zeta.slitOne) :
    DLMF.Zeta.polylog n (conj z) = conj (DLMF.Zeta.polylog n z) := by
  let F : ℂ → ℂ := fun w => conj (DLMF.Zeta.polylog n (conj w))
  have hconj (w : ℂ) (hw : w ∈ DLMF.Zeta.slitOne) : conj w ∈ DLMF.Zeta.slitOne := by
    simpa [DLMF.Zeta.slitOne] using hw
  have hF : AnalyticOnNhd ℂ F DLMF.Zeta.slitOne := by
    intro w hw
    have h := DLMF.Zeta.analyticOnNhd_polylog n (conj w) (hconj w hw)
    simpa only [F, Complex.star_def, Function.comp_def, conj_conj] using h.star_star
  have he := DLMF.Zeta.eqOn_slitOne_of_eq_on_ball hF (DLMF.Zeta.analyticOnNhd_polylog n)
    (fun w hw => ?_) (hconj z hz)
  · simpa only [F, conj_conj] using he.symm
  · have hc : ‖conj w‖ < 1 := by simpa using hw
    dsimp only [F]
    rw [← (DLMF.Zeta.hasSum_polylog (s := (n : ℂ)) hc).tsum_eq,
      ← (DLMF.Zeta.hasSum_polylog (s := (n : ℂ)) hw).tsum_eq]
    simp only [conj_tsum, map_div₀, map_pow, map_add, conj_conj, conj_natCast, map_one,
      Complex.cpow_natCast]

/-- The real inverse polytangent, the imaginary part of the principal polylogarithm
on the imaginary axis. Duverney (8.50)–(8.57). -/
@[expose]
def Real.inversePolytangent (n : ℕ) (x : ℝ) : ℝ :=
  (DLMF.Zeta.polylog n (x * I)).im

/-- Defining identity of the inverse polytangent. Duverney (8.57), DU-8.13. -/
theorem Real.inversePolytangent_def (n : ℕ) (x : ℝ) :
    Real.inversePolytangent n x = (DLMF.Zeta.polylog n (x * I)).im := rfl

/-- The imaginary axis lies in the principal argument domain. -/
private theorem imaginary_mem_slitOne (x : ℝ) : (x : ℂ) * I ∈ DLMF.Zeta.slitOne := by
  right
  simp [Complex.mul_re]

/-- The derivative of the imaginary part of a complex function along the imaginary axis. -/
private theorem hasDerivAt_polylog_im_mul_I {s v : ℂ} {x : ℝ}
    (hf : HasDerivAt (DLMF.Zeta.polylog s) v ((x : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => (DLMF.Zeta.polylog s ((t : ℂ) * I)).im) (v * I).im x := by
  have hi : HasDerivAt (fun t : ℂ => t * I) I (x : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id' (x : ℂ)).mul_const I
  have hc : HasDerivAt (DLMF.Zeta.polylog s ∘ fun t : ℂ => t * I) (v * I) (x : ℂ) :=
    hf.comp (x : ℂ) hi
  have hr : HasDerivAt (fun t : ℝ => DLMF.Zeta.polylog s ((t : ℂ) * I)) (v * I) x :=
    hc.comp_ofReal
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hr

/-- All natural orders of the principal polylogarithm have first coefficient one at zero. -/
private theorem hasDerivAt_polylog_zero (n : ℕ) :
    HasDerivAt (DLMF.Zeta.polylog n) 1 0 := by
  have hP : DLMF.Zeta.LerchParamAdmissible (n : ℂ) 1 :=
    DLMF.Zeta.lerchParamAdmissible_of_re_pos (by norm_num) (n : ℂ)
  have hzero : (0 : ℂ) ∈ DLMF.Zeta.slitOne := by simp [DLMF.Zeta.slitOne]
  have hsum := (DLMF.Zeta.hasSum_lerchPhi hP (z := 0) (by simp)).tsum_eq
  have hL : DLMF.Zeta.lerchPhi 0 n 1 = 1 := by
    have he : (∑' m : ℕ, (0 : ℂ) ^ m / (1 + m) ^ (n : ℂ)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro m hm
        simp [zero_pow hm]
    exact hsum.symm.trans he
  have hd := (DLMF.Zeta.analyticOnNhd_lerchPhi hP 0 hzero).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun z : ℂ => z * DLMF.Zeta.lerchPhi z n 1) 1 0 := by
    simpa only [Pi.mul_def, hL, zero_mul, add_zero, one_mul] using
      (hasDerivAt_id' (0 : ℂ)).mul hd
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [DLMF.Zeta.isOpen_slitOne.mem_nhds hzero] with z hz
  exact DLMF.Zeta.polylog_eq_mul_lerchPhi_of_mem_slitOne _ hz

/-- Inverse polytangents vanish at the origin. -/
private theorem inversePolytangent_at_zero (n : ℕ) : Real.inversePolytangent n 0 = 0 := by
  simp [Real.inversePolytangent_def]

/-- The first derivative of every inverse polytangent at zero is one. -/
private theorem hasDerivAt_inversePolytangent_zero (n : ℕ) :
    HasDerivAt (Real.inversePolytangent n) 1 0 := by
  have h := hasDerivAt_polylog_zero n
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) * I by simp] at h
  unfold Real.inversePolytangent
  simpa only [one_mul, Complex.I_im] using hasDerivAt_polylog_im_mul_I h

/-- The rational initial inverse polytangent. Duverney (8.50). -/
theorem Real.inversePolytangent_zero (x : ℝ) :
    Real.inversePolytangent 0 x = x / (1 + x ^ 2) := by
  rw [Real.inversePolytangent_def, Nat.cast_zero,
    DLMF.Zeta.polylog_zero_order (imaginary_mem_slitOne x)]
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_self, sub_zero,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

/-- Inverse polytangents are odd. Duverney (8.51). -/
theorem Real.inversePolytangent_neg (n : ℕ) (x : ℝ) :
    Real.inversePolytangent n (-x) = -Real.inversePolytangent n x := by
  rw [Real.inversePolytangent_def, Real.inversePolytangent_def]
  have h : conj ((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I := by
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, ofReal_neg, neg_mul]
  rw [← h, polylog_natCast_conj n (imaginary_mem_slitOne x), Complex.conj_im]

/-- The derivative recursion for inverse polytangents.
Duverney (8.51). -/
theorem Real.hasDerivAt_inversePolytangent_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (Real.inversePolytangent (n + 1))
      (dslope (Real.inversePolytangent n) 0 x) x := by
  by_cases h0 : x = 0
  · subst x
    rw [dslope_same, (hasDerivAt_inversePolytangent_zero n).deriv]
    exact hasDerivAt_inversePolytangent_zero (n + 1)
  · have hz0 : (x : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr h0) I_ne_zero
    have h := DLMF.Zeta.hasDerivAt_polylog (((n + 1 : ℕ) : ℂ)) (imaginary_mem_slitOne x) hz0
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    have hd := hasDerivAt_polylog_im_mul_I h
    rw [dslope_of_ne _ h0, slope_def_field, inversePolytangent_at_zero, sub_zero, sub_zero]
    have he (a : ℂ) : a / ((x : ℂ) * I) * I = a / (x : ℂ) := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ I_ne_zero]
    rw [he, Complex.div_ofReal_im] at hd
    unfold Real.inversePolytangent
    simpa only [Nat.cast_add, Nat.cast_one] using hd

/-- Integral recursion, with the removable quotient defined by `dslope`.
Duverney (8.51). -/
theorem Real.inversePolytangent_succ (n : ℕ) (x : ℝ) :
    Real.inversePolytangent (n + 1) x =
      ∫ t in (0 : ℝ)..x, dslope (Real.inversePolytangent n) 0 t := by
  have hcont : Continuous (dslope (Real.inversePolytangent n) 0) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr (hasDerivAt_inversePolytangent_zero n).differentiableAt
    · apply (continuousAt_dslope_of_ne ht).mpr
      have h := (DLMF.Zeta.analyticOnNhd_polylog n ((t : ℂ) * I)
        (imaginary_mem_slitOne t)).differentiableAt.hasDerivAt
      exact (hasDerivAt_polylog_im_mul_I h).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_inversePolytangent_succ n t) (hcont.intervalIntegrable 0 x)
  rwa [inversePolytangent_at_zero, sub_zero, eq_comm] at h

/-- The first inverse polytangent is arctangent. Duverney (8.52), DU-8.13. -/
theorem Real.inversePolytangent_one (x : ℝ) :
    Real.inversePolytangent 1 x = Real.arctan x := by
  have hq (t : ℝ) : dslope (Real.inversePolytangent 0) 0 t = (1 + t ^ 2)⁻¹ := by
    by_cases ht : t = 0
    · subst t
      rw [dslope_same, (hasDerivAt_inversePolytangent_zero 0).deriv]
      norm_num
    · rw [dslope_of_ne _ ht, slope_def_field, inversePolytangent_at_zero, sub_zero, sub_zero,
        Real.inversePolytangent_zero]
      field_simp [ht, show 1 + t ^ 2 ≠ 0 by positivity]
  rw [show (1 : ℕ) = 0 + 1 by rfl, Real.inversePolytangent_succ, show _ = _ from funext hq]
  have hcont : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_arctan' t)
    ((hcont.inv₀ (fun t => by positivity)).intervalIntegrable 0 x)
  simpa only [Real.arctan_zero, sub_zero] using h

/-- The nontrivial geometric sums are bounded throughout the closed unit disk. -/
private lemma norm_sum_polylog_power_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖∑ k ∈ range N, z ^ (k + 1)‖ ≤ 2 / ‖1 - z‖ := by
  have h : (∑ k ∈ range N, z ^ (k + 1)) * (1 - z) = z * (1 - z ^ N) := by
    simp_rw [pow_succ', ← mul_sum]
    rw [mul_assoc]
    have h := geom_sum_mul z N
    linear_combination -z * h
  have hn : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  apply (le_div_iff₀ hn).2
  rw [← norm_mul, h, norm_mul]
  have hpow : ‖z ^ N‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  calc
    ‖z‖ * ‖1 - z ^ N‖ ≤ 1 * (‖(1 : ℂ)‖ + ‖z ^ N‖) := by
      exact mul_le_mul hz (norm_sub_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 2 := by simp only [one_mul, norm_one]; linarith

/-- The ordered closed-disk series, including the conditionally convergent order-one case.
Duverney Theorem 8.5, equation (8.39). -/
theorem tendsto_sum_polylog_natCast_closed_disk {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, z ^ (k + 1) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n z)) := by
  let a (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ n
  let f (k : ℕ) : ℂ := z ^ (k + 1) / ((k : ℂ) + 1) ^ n
  have hpos (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have hant : Antitone (fun k => (a k)⁻¹) := by
    intro i j hij
    apply inv_anti₀ (hpos i)
    dsimp only [a]
    gcongr
  have ha0 : Tendsto (fun k => (a k)⁻¹) atTop (𝓝 0) := by
    have hpow := tendsto_rpow_atTop (show 0 < (n : ℝ) by exact_mod_cast (by omega : 0 < n))
    have ht := tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have h := (hpow.comp ht).inv_tendsto_atTop
    change Tendsto (fun k : ℕ => (((k : ℝ) + 1) ^ (n : ℝ))⁻¹) atTop (𝓝 0) at h
    simpa only [a, Real.rpow_natCast] using h
  have hD := hant.cauchySeq_series_mul_of_tendsto_zero_of_bounded ha0
    (norm_sum_polylog_power_le hz hz1)
  have he (k : ℕ) : (a k)⁻¹ • (z ^ (k + 1)) = f k := by
    rw [Complex.real_smul, ofReal_inv]
    simp only [f, div_eq_mul_inv, a, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one]
    ring
  simp_rw [he] at hD
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hD
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL
  rw [tendsto_map'_iff] at hAbel
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  have hAbel' := hr.mul hAbel
  have heq : Tendsto (fun r : ℝ => DLMF.Zeta.polylog n ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 L) := by
    rw [one_mul] at hAbel'
    refine hAbel'.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr'
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr'.1.le]
      exact (mul_le_of_le_one_right hr'.1.le hz).trans_lt hr'.2
    simp only [Function.comp_apply]
    rw [DLMF.Zeta.polylog_eq_polylogSeries_of_norm_lt_one (n : ℂ) hnorm,
      DLMF.Zeta.polylogSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [Complex.cpow_natCast, mul_pow, pow_succ' (r : ℂ)]
    dsimp only [f]
    ring
  have hzs := DLMF.Zeta.mem_slitOne_of_norm_le_one hz hz1
  have hcont : ContinuousAt (fun r : ℝ => DLMF.Zeta.polylog n ((r : ℂ) * z)) 1 :=
    ((DLMF.Zeta.analyticOnNhd_polylog (n : ℂ) z hzs).continuousAt).comp_of_eq
      (continuous_ofReal.continuousAt.mul continuousAt_const) (by simp)
  have heq' := tendsto_nhds_unique heq hcont.continuousWithinAt
  have hL' : L = DLMF.Zeta.polylog n z := by simpa using heq'
  rw [hL'] at hL
  exact hL

/-- Pair an even partial sum into its even and odd terms. -/
private lemma sum_range_polylog_pairs (f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ n ∈ range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.mul_succ, sum_range_succ f (2 * N + 1), sum_range_succ f (2 * N), ih,
        sum_range_succ (fun n => f (2 * n) + f (2 * n + 1)) N, add_assoc]

/-- The odd powers on the imaginary axis contribute the inverse-polytangent coefficient. -/
private lemma polylog_pair_odd (n k : ℕ) (x : ℝ) :
    ((x : ℂ) * I) ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ n =
      ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ n : ℝ) * I := by
  rw [mul_pow, pow_succ I, pow_mul I 2 k, I_sq]
  simp only [Nat.cast_mul, Nat.cast_ofNat, ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_one, ofReal_add, ofReal_ofNat, ofReal_natCast]
  ring

/-- The even powers on the imaginary axis contribute only a real value. -/
private lemma polylog_pair_even (n k : ℕ) (x : ℝ) :
    ((x : ℂ) * I) ^ ((2 * k + 1) + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ n =
      ((-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1)) ^ n : ℝ) := by
  have hp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  have hden : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hden, hp, mul_pow, pow_mul I 2 (k + 1), I_sq]
  simp only [ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, mul_comm]

/-- Extract the odd part of any ordered polylogarithm series on the imaginary axis. -/
private lemma tendsto_sum_inversePolytangent_of_polylog (n : ℕ) (x : ℝ)
    (h : Tendsto (fun N : ℕ => ∑ k ∈ range N,
      ((x : ℂ) * I) ^ (k + 1) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n (x * I)))) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ n)
      atTop (𝓝 (DLMF.Polylog.Real.inversePolytangent n x)) := by
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simp only [id_eq]; omega) tendsto_id
  rw [DLMF.Polylog.Real.inversePolytangent_def]
  refine ((continuous_im.tendsto _).comp (h.comp hdouble)).congr fun N => ?_
  simp only [Function.comp_apply, sum_range_polylog_pairs]
  change Complex.imCLM (∑ n' ∈ range N, _) = _
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.imCLM_apply, polylog_pair_odd, polylog_pair_even]
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, add_zero]

/-- The ordered sum on the open unit disk follows directly from the defining series. -/
private lemma tendsto_sum_polylog_natCast_open_disk (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, z ^ (k + 1) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n z)) := by
  have h := (DLMF.Zeta.summable_polylogSeries_of_norm_lt_one (n : ℂ) hz).hasSum
  rw [← DLMF.Zeta.polylogSeries, ← DLMF.Zeta.polylog_eq_polylogSeries_of_norm_lt_one _ hz] at h
  simpa only [Complex.cpow_natCast] using h.tendsto_sum_nat

/-- Ordered inverse-polytangent series. Duverney (8.53), DU-8.13. -/
theorem Real.hasSum_inversePolytangent (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      (2 * (k : ℝ) + 1) ^ n) (Real.inversePolytangent n x) := by
  have hnorm : ‖(x : ℂ) * I‖ < 1 := by simpa [norm_mul, Real.norm_eq_abs] using hx
  have h := tendsto_sum_inversePolytangent_of_polylog n x
    (tendsto_sum_polylog_natCast_open_disk n hnorm)
  have hg := summable_geometric_of_lt_one (r := |x| ^ 2) (by positivity)
    (pow_lt_one₀ (abs_nonneg _) hx (by decide))
  have hs : Summable (fun k : ℕ => ‖(-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      (2 * (k : ℝ) + 1) ^ n‖) := by
    refine (hg.mul_left |x|).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have hden : 1 ≤ (2 * (k : ℝ) + 1) ^ n := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (2 * (k : ℝ) + 1) by positivity),
      pow_succ' |x| (2 * k), pow_mul |x| 2 k]
    exact div_le_self (by positivity) hden
  have hS := hs.of_norm.hasSum
  rw [tendsto_nhds_unique hS.tendsto_sum_nat h] at hS
  exact hS

/-- Values of inverse polytangents at one. Duverney (8.55), DU-8.13. -/
theorem Real.inversePolytangent_one_arg {n : ℕ} (hn : 1 ≤ n) :
    Real.inversePolytangent n 1 = DLMF.Zeta.Real.dirichletBeta n := by
  have hI : I ≠ (1 : ℂ) := by
    intro h
    simpa using congrArg Complex.im h
  have h := tendsto_sum_inversePolytangent_of_polylog n 1
    (by simpa using tendsto_sum_polylog_natCast_closed_disk hn (z := I) (by simp) hI)
  have hβ := DLMF.Zeta.Real.tendsto_sum_dirichletBeta
    (show 0 < (n : ℝ) by exact_mod_cast (by omega : 0 < n))
  exact tendsto_nhds_unique (by simpa only [one_pow, mul_one] using h)
    (by simpa only [Real.rpow_natCast] using hβ)

/-- No interior point of the open period maps to one. -/
private lemma exp_mul_I_ne_one_of_mem_open_period {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    cexp ((θ : ℂ) * I) ≠ 1 := by
  intro h
  have hθim : 0 ≤ (((θ : ℂ) * I)).im := by simpa using hθ.1.le
  obtain ⟨j, hj⟩ := (exp_eq_one_iff_of_im_nonneg hθim).mp h
  have hval : θ = (j : ℝ) * (2 * π) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hj
  cases j with
  | zero => simp at hval; linarith [hθ.1]
  | succ j =>
    have hj' : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') Real.pi_pos.le, hθ.2]

/-- Duverney's complex Clausen composition has the polylogarithmic Fourier series.
Duverney (8.42)–(8.45). -/
theorem tendsto_sum_polylog_exp_mul_I {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N,
      exp ((k + 1) * θ * I) / ((k : ℂ) + 1) ^ n)
      atTop (𝓝 (DLMF.Zeta.polylog n (exp (θ * I)))) := by
  have hz : ‖cexp ((θ : ℂ) * I)‖ ≤ 1 := by simp [norm_exp, mul_re]
  refine (tendsto_sum_polylog_natCast_closed_disk hn hz
    (exp_mul_I_ne_one_of_mem_open_period hθ)).congr fun N => ?_
  refine sum_congr rfl fun k _ => ?_
  rw [← exp_nat_mul]
  push_cast
  ring_nf

/-- Quarter-period values of the complex Clausen composition.
Duverney (8.46). -/
theorem polylog_natCast_I {n : ℕ} (hn : 1 ≤ n) :
    DLMF.Zeta.polylog n I = -(2 : ℂ) ^ (-(n : ℤ)) *
      DLMF.Zeta.Real.alternatingHurwitzZeta n 1 + I * DLMF.Zeta.Real.dirichletBeta n := by
  have hz1 : I ≠ (1 : ℂ) := by intro h; simpa using congrArg Complex.im h
  have h := tendsto_sum_polylog_natCast_closed_disk hn (z := I) (by simp) hz1
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simp only [id_eq]; omega) tendsto_id
  have hR : Tendsto (fun N : ℕ => ∑ k ∈ range N,
      -((2 : ℝ) ^ n)⁻¹ * ((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ n))
      atTop (𝓝 (DLMF.Zeta.polylog n I).re) := by
    refine ((continuous_re.tendsto _).comp (h.comp hdouble)).congr fun N => ?_
    simp only [Function.comp_apply, sum_range_polylog_pairs]
    change Complex.reCLM (∑ k ∈ range N, _) = _
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    have ho := polylog_pair_odd n k 1
    have he := polylog_pair_even n k 1
    simp only [ofReal_one, one_mul, one_pow, mul_one] at ho he
    rw [Complex.reCLM_apply, ho, he]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_self,
      zero_add, pow_succ (-1 : ℝ), mul_pow]
    ring
  have hη := DLMF.Zeta.Real.tendsto_sum_alternatingHurwitzZeta
    (show 0 < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (a := 1) zero_lt_one
  have hη' := hη.const_mul (-((2 : ℝ) ^ n)⁻¹)
  have he := tendsto_nhds_unique hR (by simpa only [Real.rpow_natCast, mul_sum] using hη')
  have hib := Real.inversePolytangent_one_arg hn
  rw [DLMF.Polylog.Real.inversePolytangent_def, ofReal_one, one_mul] at hib
  have hcast : ((2 : ℂ) ^ (-(n : ℤ))) = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    simp only [zpow_neg, zpow_natCast, ofReal_inv, ofReal_pow, ofReal_ofNat]
  rw [hcast, ← ofReal_neg, ← ofReal_mul]
  apply Complex.ext
  · simpa only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, mul_one,
      one_mul, sub_zero, add_zero] using he
  · simpa only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul,
      zero_add] using hib

/-- The order-two quarter-period value. Duverney (8.48). -/
theorem polylog_two_I :
    DLMF.Zeta.polylog 2 I = -(π : ℂ) ^ 2 / 48 + I * DLMF.Constants.catalanConstant := by
  have hη : (DLMF.Zeta.Real.alternatingHurwitzZeta 2 1 : ℂ) = (π : ℂ) ^ 2 / 12 := by
    rw [DLMF.Zeta.Real.alternatingHurwitzZeta_one (by norm_num),
      DLMF.Constants.dirichletEta_eq (by norm_num)]
    norm_num only [ofReal_ofNat]
    rw [riemannZeta_two]
    have hpow : (2 : ℂ) ^ (-(1 : ℂ)) = 1 / 2 := by
      rw [cpow_neg, cpow_one, one_div]
    rw [hpow]
    ring
  have h := polylog_natCast_I (n := 2) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [h, hη, DLMF.Zeta.Real.dirichletBeta_two]
  norm_num [zpow_neg]
  ring

/-- The real trilogarithm agrees with the principal complex polylogarithm on `x < 1`.
Duverney (8.1), (8.36) and DU-8.08. -/
theorem polylog_three_ofReal_eq_trilog {x : ℝ} (hx : x < 1) :
    DLMF.Zeta.polylog 3 x = (Real.trilog x : ℂ) := by
  let F := fun t : ℝ => DLMF.Zeta.polylog 3 t
  let G := fun t : ℝ => (DLMF.Polylog.Real.trilog t : ℂ)
  have hF (y : ℝ) (hy : y ∈ Iio (1 : ℝ)) :
      HasDerivAt F (DLMF.Polylog.trilogKernel y : ℂ) y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa only [F, DLMF.Polylog.trilogKernel_zero, ofReal_one, Nat.cast_ofNat] using
        (hasDerivAt_polylog_zero 3).comp_ofReal
    · have hzs : (y : ℂ) ∈ DLMF.Zeta.slitOne := by
        simpa [DLMF.Zeta.slitOne] using hy
      have h := (DLMF.Zeta.hasDerivAt_polylog 3 hzs (ofReal_ne_zero.mpr hy0)).comp_ofReal
      rwa [show (3 : ℂ) - 1 = 2 by norm_num, DLMF.Zeta.polylog_two_ofReal_eq_dilog hy,
        ← ofReal_div, ← DLMF.Polylog.trilogKernel_of_ne hy0] at h
  have hG (y : ℝ) (hy : y ∈ Iio (1 : ℝ)) :
      HasDerivAt G (DLMF.Polylog.trilogKernel y : ℂ) y :=
    (DLMF.Polylog.Real.hasDerivAt_trilog hy).ofReal_comp
  have he := isOpen_Iio.eqOn_of_deriv_eq (convex_Iio (1 : ℝ)).isPreconnected
    (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hG y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hF y hy).deriv.trans (hG y hy).deriv.symm)
    (x := 0) (by norm_num)
    (by simp [F, G, DLMF.Zeta.polylog_zero_arg, DLMF.Polylog.Real.trilog_zero])
  exact he hx

/-- Pairing the positive and negative argument series gives the trilogarithm duplication. -/
private lemma trilog_duplication {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (DLMF.Polylog.Real.trilog u : ℂ) + (DLMF.Polylog.Real.trilog (-u) : ℂ) =
      (DLMF.Polylog.Real.trilog (u ^ 2) : ℂ) / 4 := by
  let F (z : ℂ) (N : ℕ) := ∑ k ∈ range N, z ^ (k + 1) / ((k : ℂ) + 1) ^ (3 : ℕ)
  have hu2 : u ^ 2 < 1 := pow_lt_one₀ hu.le hu' (by decide)
  have hlim (x : ℝ) (hx : |x| < 1) :
      Tendsto (F (x : ℂ)) atTop (𝓝 (DLMF.Polylog.Real.trilog x : ℂ)) := by
    have h := tendsto_sum_polylog_natCast_open_disk 3 (z := (x : ℂ))
      (by simpa only [norm_real, Real.norm_eq_abs] using hx)
    simpa only [F, Nat.cast_ofNat, polylog_three_ofReal_eq_trilog ((le_abs_self x).trans_lt hx)]
      using h
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by simp only [id_eq]; omega) tendsto_id
  have hpos := hlim u (by simpa [abs_of_pos hu] using hu')
  have hneg := hlim (-u) (by simpa [abs_of_pos hu] using hu')
  have htwo := hlim (u ^ 2) (by simpa [abs_of_nonneg (sq_nonneg u)] using hu2)
  have he (N : ℕ) : F (u : ℂ) (2 * N) + F ((-u : ℝ) : ℂ) (2 * N) =
      F ((u ^ 2 : ℝ) : ℂ) N / 4 := by
    dsimp only [F]
    rw [← sum_add_distrib, sum_range_polylog_pairs, sum_div]
    refine sum_congr rfl fun k _ => ?_
    have hodd : (-(u : ℂ)) ^ (2 * k + 1) = -(u : ℂ) ^ (2 * k + 1) := by
      rw [pow_succ (-(u : ℂ)), pow_mul (-(u : ℂ)) 2, neg_sq, ← pow_mul, mul_neg,
        ← pow_succ]
    have heven : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [ofReal_neg, hodd, ← add_div, add_neg_cancel, zero_div, zero_add]
    rw [heven, pow_mul _ 2 (k + 1), pow_mul (-(u : ℂ)) 2 (k + 1), neg_sq,
      ← add_div, ofReal_pow]
    push_cast
    rw [show (2 : ℂ) * k + 1 + 1 = 2 * ((k : ℂ) + 1) by ring, mul_pow]
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    field_simp [hk]
    ring
  have hsum := (hpos.comp hdouble).add (hneg.comp hdouble)
  have hsum' := hsum.congr he
  exact tendsto_nhds_unique hsum' (htwo.div_const 4)

open scoped goldenRatio in
/-- Golden-ratio trilogarithm. Duverney (8.35). -/
theorem Real.trilog_goldenRatio_inv_sq :
    (Real.trilog (φ⁻¹ ^ 2) : ℂ) = 4 / 5 * riemannZeta 3 -
      2 * π ^ 2 * Real.log φ / 15 + 2 * (Real.log φ : ℂ) ^ 3 / 3 := by
  have hp := Real.goldenRatio_pos
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hu : 0 < φ⁻¹ := inv_pos.mpr hp
  have hu' : φ⁻¹ < 1 := by rw [inv_lt_one₀ hp]; exact hφ
  have hinv : φ⁻¹ = φ - 1 := by
    rw [← one_div]
    apply (div_eq_iff hp.ne').2
    nlinarith [Real.goldenRatio_sq]
  have hcomp : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
    rw [hinv]
    nlinarith [Real.goldenRatio_sq]
  have hneg : 1 - (φ⁻¹)⁻¹ = -φ⁻¹ := by
    rw [inv_inv, hinv]
    ring
  have hL := DLMF.Polylog.Real.trilog_landen (x := φ⁻¹) ⟨hu, hu'⟩
  rw [hcomp, hneg, Real.log_pow, Real.log_inv] at hL
  have hLC := congrArg (fun x : ℝ => (x : ℂ)) hL
  push_cast at hLC
  rw [DLMF.Polylog.Real.trilog_one] at hLC
  have hD := trilog_duplication hu hu'
  linear_combination (4 / 5 : ℂ) * (hLC - hD)

/-- A repeated positive-real lower parameter meets hypergeometric regularity. -/
private lemma repeatedLower_regular (n : ℕ) {a : ℂ} (ha : 0 < a.re) :
    LowerParametersRegular (Multiset.replicate n a) := by
  intro b hb k he
  rw [Multiset.eq_of_mem_replicate hb] at he
  have hre := congrArg Complex.re he
  simp only [neg_re, natCast_re] at hre
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The parameter-one rising factorial is the factorial. -/
private lemma polylog_pochhammer_one (k : ℕ) : pochhammer (1 : ℂ) k = k.factorial := by
  simp [pochhammer, ascPochhammer_eval_one]

/-- The shifted rising factorial supplies the factor k + 1. -/
private lemma polylog_pochhammer_two (k : ℕ) :
    pochhammer (2 : ℂ) k = (k.factorial : ℂ) * (k + 1) := by
  calc
    _ = pochhammer (1 : ℂ) (k + 1) := by
      simpa only [show (1 : ℂ) + 1 = 2 by norm_num, one_mul] using
        (pochhammer_succ_left (1 : ℂ) k).symm
    _ = _ := by rw [pochhammer_succ, polylog_pochhammer_one, add_comm (1 : ℂ)]

/-- Repeated parameters contribute powers to the hypergeometric coefficient. -/
private lemma polylog_pochhammer_replicate (a : ℂ) (n k : ℕ) :
    pochhammerProduct (Multiset.replicate n a) k = pochhammer a k ^ n := by
  simp [pochhammerProduct, Multiset.map_replicate]

/-- The natural-order hypergeometric coefficients are the polylogarithm coefficients. -/
private lemma polylog_generalizedCoeff (n k : ℕ) :
    generalizedHypergeometricCoeff (Multiset.replicate (n + 1) (1 : ℂ))
      (Multiset.replicate n (2 : ℂ)) k = (((k : ℂ) + 1) ^ n)⁻¹ := by
  rw [generalizedHypergeometricCoeff, polylog_pochhammer_replicate,
    polylog_pochhammer_replicate, polylog_pochhammer_one, polylog_pochhammer_two,
    pow_succ, mul_pow]
  have h : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  field_simp [h, hk]

/-- Natural-order polylogarithms as generalized hypergeometric functions.
Duverney (8.5). -/
theorem polylog_natCast_eq_hypergeometric (n : ℕ) {x : ℝ} (hx : x < 1) :
    DLMF.Zeta.polylog n x = x *
      DLMF.Hypergeometric.generalizedHypergeometric
        (Multiset.replicate (n + 1) (1 : ℂ)) (Multiset.replicate n (2 : ℂ)) x := by
  let a := Multiset.replicate (n + 1) (1 : ℂ)
  let b := Multiset.replicate n (2 : ℂ)
  have hc : a.card = b.card + 1 := by simp [a, b]
  have hb : LowerParametersRegular b := repeatedLower_regular n (by norm_num)
  have hCut : DLMF.Zeta.slitOne ⊆ cutPlane := by
    intro w hw
    simp only [cutPlane, mem_ofPred_eq, mem_slitPlane_iff, sub_re, sub_im, one_re, one_im, zero_sub,
      sub_pos, neg_ne_zero]
    simpa only [DLMF.Zeta.slitOne, mem_ofPred_eq, or_comm] using hw
  have hF : AnalyticOnNhd ℂ (fun w : ℂ => w * generalizedHypergeometric a b w)
      DLMF.Zeta.slitOne :=
    analyticOnNhd_id.mul ((generalizedHypergeometric_principal_analytic hc).mono hCut)
  refine DLMF.Zeta.eqOn_slitOne_of_eq_on_ball (DLMF.Zeta.analyticOnNhd_polylog _) hF
    (fun z hz => ?_) (by simp [DLMF.Zeta.slitOne, hx])
  have hs := (DLMF.Zeta.summable_polylogSeries_of_norm_lt_one (n : ℂ) hz).hasSum
  rw [← DLMF.Zeta.polylogSeries, ← DLMF.Zeta.polylog_eq_polylogSeries_of_norm_lt_one _ hz] at hs
  refine hs.unique (((generalizedHypergeometric_hasSum_disk hc.le hb hz).mul_left z).congr_fun
    fun k => ?_)
  dsimp only [a, b]
  rw [polylog_generalizedCoeff, cpow_natCast, pow_succ', div_eq_mul_inv]
  ring

/-- The half-integer parameter pair contributes an odd denominator. -/
private lemma inversePolytangent_generalizedCoeff (n k : ℕ) :
    generalizedHypergeometricCoeff (Multiset.replicate n (1 / 2 : ℂ) + {1})
      (Multiset.replicate n (3 / 2 : ℂ)) k = (((2 : ℂ) * k + 1) ^ n)⁻¹ := by
  have hp : pochhammer (3 / 2 : ℂ) k =
      (2 * (k : ℂ) + 1) * pochhammer (1 / 2 : ℂ) k := by
    have h := pochhammer_succ_left (1 / 2 : ℂ) k
    rw [pochhammer_succ, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
    linear_combination -2 * h
  have hprod :
      pochhammerProduct (Multiset.replicate n (1 / 2 : ℂ) + {1}) k =
        pochhammer (1 / 2 : ℂ) k ^ n * (k.factorial : ℂ) := by
    simp [pochhammerProduct, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate]
  rw [generalizedHypergeometricCoeff, hprod, polylog_pochhammer_replicate, hp, mul_pow]
  have hh : pochhammer (1 / 2 : ℂ) k ≠ 0 := pochhammer_ne_zero_of_re_pos (by norm_num) k
  have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk : (2 : ℂ) * k + 1 ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  field_simp [hh, hfact, hk]

/-- Hypergeometric representation of the inverse polytangent.
Duverney (8.54). -/
theorem Real.inversePolytangent_eq_hypergeometric (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (Real.inversePolytangent n x : ℂ) = x *
      DLMF.Hypergeometric.generalizedHypergeometric
        ((Multiset.replicate n (1 / 2 : ℂ)) + {1})
        (Multiset.replicate n (3 / 2 : ℂ)) (-(x : ℂ) ^ 2) := by
  let a := Multiset.replicate n (1 / 2 : ℂ) + {1}
  let b := Multiset.replicate n (3 / 2 : ℂ)
  have hc : a.card = b.card + 1 := by simp [a, b]
  have hb : LowerParametersRegular b := repeatedLower_regular n (by norm_num)
  have hz : ‖-(x : ℂ) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow, norm_real, Real.norm_eq_abs]
    exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
  have h := Complex.ofRealCLM.hasSum (Real.hasSum_inversePolytangent n hx)
  have hs := (generalizedHypergeometric_hasSum_disk hc.le hb hz).mul_left (x : ℂ)
  refine h.unique (hs.congr_fun fun k => ?_)
  dsimp only [a, b]
  simp only [inversePolytangent_generalizedCoeff, Complex.ofRealCLM_apply, ofReal_div,
    ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_add, ofReal_ofNat, ofReal_natCast]
  rw [neg_eq_neg_one_mul ((x : ℂ) ^ 2), mul_pow (-1 : ℂ), ← pow_mul (x : ℂ) 2 k,
    pow_succ (x : ℂ) (2 * k)]
  ring

/-- For natural order the Mellin exponent and gamma factor become a power and factorial. -/
private lemma polylog_natCast_eq_mellin {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ DLMF.Zeta.slitOne) :
    DLMF.Zeta.polylog n z = z / ((n - 1).factorial : ℂ) *
      ∫ u : ℝ in Ioi 0, (u : ℂ) ^ (n - 1) / (Real.exp u - z) := by
  have hnC : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hn).symm
  have hpow : (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) := by rw [hnC, add_sub_cancel_right]
  have hΓ : Gamma (n : ℂ) = ((n - 1).factorial : ℂ) := by
    conv_lhs => rw [hnC]
    exact Complex.Gamma_nat_eq_factorial (n - 1)
  have hnR : 0 < (n : ℂ).re := by
    simp only [natCast_re]
    exact_mod_cast (by omega : 0 < n)
  rw [DLMF.Zeta.polylog_eq_integral (Or.inl ⟨hnR, hz⟩), hΓ]
  simp only [hpow, cpow_natCast]

/-- The logarithmic unit-interval integral for natural-order polylogarithms.
Duverney (8.41). -/
theorem polylog_natCast_eq_unit_integral {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ DLMF.Zeta.slitOne) :
    DLMF.Zeta.polylog n z = (-1 : ℂ) ^ (n - 1) / (n - 1).factorial *
      ∫ t in (0 : ℝ)..1, z * (Real.log t : ℂ) ^ (n - 1) / (1 - z * t) := by
  let m := n - 1
  let G (t : ℝ) : ℂ := z * (Real.log t : ℂ) ^ m / (1 - z * t)
  let F (u : ℝ) : ℂ := (u : ℂ) ^ m / (Real.exp u - z)
  have hsub := integral_comp_exp_neg_Ioi G 0
  rw [neg_zero, Real.exp_zero] at hsub
  have he (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      Real.exp (-u) • G (Real.exp (-u)) = ((-1 : ℂ) ^ m * z) * F u := by
    have hg : (1 : ℂ) - z * cexp (-(u : ℂ)) = (cexp (u : ℂ) - z) / cexp (u : ℂ) := by
      rw [exp_neg, sub_div, div_self (exp_ne_zero _), div_eq_mul_inv]
    simp only [G, F, Complex.real_smul, ofReal_exp, ofReal_neg, Real.log_exp]
    rw [hg, div_div_eq_mul_div, exp_neg, neg_eq_neg_one_mul (u : ℂ), mul_pow]
    simp only [div_eq_mul_inv]
    have hc : cexp (u : ℂ) ≠ 0 := exp_ne_zero _
    calc
      _ = ((cexp (u : ℂ))⁻¹ * cexp (u : ℂ)) *
          ((-1 : ℂ) ^ m * z * ((u : ℂ) ^ m * (cexp (u : ℂ) - z)⁻¹)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul] at hsub
  have hI : (∫ t in (0 : ℝ)..1, G t) = ∫ t : ℝ in Ioo 0 1, G t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [polylog_natCast_eq_mellin hn hz]
  change z / (m.factorial : ℂ) * (∫ u : ℝ in Ioi 0, F u) =
    (-1 : ℂ) ^ m / (m.factorial : ℂ) * (∫ t in (0 : ℝ)..1, G t)
  rw [hI, ← hsub]
  have hm : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
        (z / (m.factorial : ℂ) * (∫ u : ℝ in Ioi 0, F u)) := by rw [hm, one_mul]
    _ = _ := by ring

/-- Mellin integral for inverse polytangents. Duverney (8.56). -/
theorem Real.inversePolytangent_eq_integral {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.inversePolytangent n x = x / (n - 1).factorial *
      ∫ t in Ioi (0 : ℝ), Real.exp t * t ^ (n - 1) / (Real.exp (2 * t) + x ^ 2) := by
  let m := n - 1
  let F (u : ℝ) : ℂ := (u : ℂ) ^ m / (Real.exp u - (x : ℂ) * I)
  have hz : ((x : ℂ) * I) ∈ DLMF.Zeta.slitOne := by
    simp [DLMF.Zeta.slitOne, mul_re]
  have hden (u : ℝ) : ((Real.exp u : ℝ) : ℂ) - (x : ℂ) * I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, zero_re] at hr
    exact (Real.exp_pos u).ne' hr
  have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    have hc : Continuous F :=
      (continuous_ofReal.pow m).div
        ((continuous_ofReal.comp Real.continuous_exp).sub continuous_const) hden
    exact hc.aestronglyMeasurable
  have hF : IntegrableOn F (Ioi 0) := by
    have hi : IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Ioi 0) := by
      simpa only [Real.rpow_natCast, Real.rpow_one, one_mul, neg_one_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := 1)
          (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) one_pos one_pos
    refine hi.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hl : Real.exp u ≤ ‖((Real.exp u : ℝ) : ℂ) - (x : ℂ) * I‖ := by
      simpa only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
        sub_zero] using re_le_norm (((Real.exp u : ℝ) : ℂ) - (x : ℂ) * I)
    dsimp only [F]
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hu0.le, Real.exp_neg]
    exact (div_le_div_of_nonneg_left (pow_nonneg hu0.le m) (Real.exp_pos _) hl).trans_eq
      (div_eq_mul_inv _ _)
  have hR (u : ℝ) :
      (F u).re = Real.exp u * u ^ m / (Real.exp (2 * u) + x ^ 2) := by
    simp only [F, div_re, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    rw [show ((u : ℂ) ^ m) = ((u ^ m : ℝ) : ℂ) by push_cast; rfl]
    simp only [ofReal_re, ofReal_im, zero_mul]
    rw [show (2 : ℝ) * u = u + u by ring, Real.exp_add, pow_two]
    ring_nf
  rw [DLMF.Polylog.Real.inversePolytangent_def, polylog_natCast_eq_mellin hn hz]
  change (((x : ℂ) * I / (m.factorial : ℂ)) * (∫ u : ℝ in Ioi 0, F u)).im = _
  have hx : (x : ℂ) * I / (m.factorial : ℂ) = ((x / m.factorial : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hx, mul_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero]
  have he := integral_re (𝕜 := ℂ) hF
  change (∫ u : ℝ in Ioi 0, (F u).re) = (∫ u : ℝ in Ioi 0, F u).re at he
  rw [← he, setIntegral_congr_fun measurableSet_Ioi (fun u _ => hR u)]

/-- For an argument to the left of the cut, scaling by a point of the unit interval keeps
the argument to the left of the cut. -/
private lemma dilog_unit_mul_lt_one {x u : ℝ} (hx : x < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    x * u < 1 := by
  by_cases h : 0 ≤ x
  · exact (mul_le_of_le_one_right h hu.2).trans_lt hx
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hu.1).trans_lt zero_lt_one

/-- On the real cut domain, integrating the elementary resolvent over the unit interval
gives the dilogarithm kernel. -/
private lemma dilogKernel_eq_interval_integral {y : ℝ} (hy : y < 1) :
    DLMF.Polylog.dilogKernel y =
      ∫ u in (0 : ℝ)..1, (1 - y * u)⁻¹ := by
  by_cases hy0 : y = 0
  · subst y
    simp [DLMF.Polylog.dilogKernel_zero]
  have hden (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < 1 - y * u := by
    exact sub_pos.mpr (dilog_unit_mul_lt_one hy
      (by simpa only [Set.uIcc_of_le zero_le_one] using hu))
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v : ℝ => -Real.log (1 - y * v) / y) (1 - y * u)⁻¹ u := by
    have hline := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul y)
    have hlog := (Real.hasDerivAt_log (hden u hu).ne').comp u hline
    have H := hlog.neg.div_const y
    apply H.congr_deriv
    field_simp [hy0, (hden u hu).ne']
    ring
  have hc : ContinuousOn (fun u : ℝ => (1 - y * u)⁻¹) (uIcc 0 1) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun u hu => (hden u hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    DLMF.Polylog.dilogKernel_of_ne hy0]
  simp

/-- Double-integral representation of the real dilogarithm.
Duverney (8.14). -/
theorem Real.dilog_eq_double_integral {x : ℝ} (hx : x < 1) :
    Real.dilog x = x * ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (1 - x * t * u)⁻¹ := by
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (f := DLMF.Polylog.dilogKernel) (a := (0 : ℝ)) (b := 1) x
  simp only [smul_eq_mul, mul_zero, mul_one] at hscale
  rw [DLMF.Polylog.Real.dilog_def, ← hscale]
  refine congrArg (x * ·) (intervalIntegral.integral_congr fun t ht => ?_)
  exact dilogKernel_eq_interval_integral
    (dilog_unit_mul_lt_one hx (by simpa only [Set.uIcc_of_le zero_le_one] using ht))

/-- A polylogarithmic expression of the inverse polytangent valid on the entire real axis.
Duverney (8.57). -/
theorem Real.inversePolytangent_eq_polylog (n : ℕ) (x : ℝ) :
    (Real.inversePolytangent n x : ℂ) =
      (DLMF.Zeta.polylog n (x * I) - DLMF.Zeta.polylog n (-x * I)) / (2 * I) := by
  rw [Real.inversePolytangent_def]
  have h : conj ((x : ℂ) * I) = -(x : ℂ) * I := by simp
  rw [← h, polylog_natCast_conj n (imaginary_mem_slitOne x)]
  apply (eq_div_iff (mul_ne_zero (by norm_num) I_ne_zero)).2
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

/-- The derivative of Duverney's complex Clausen composition.
Duverney Theorem 8.10, equation (8.49). -/
theorem hasDerivAt_polylog_exp_mul_I (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * π)) :
    HasDerivAt (fun t : ℝ => DLMF.Zeta.polylog (n + 1) (exp (t * I)))
      (I * DLMF.Zeta.polylog n (exp (θ * I))) θ := by
  let w := exp ((θ : ℂ) * I)
  have hw0 : w ≠ 0 := exp_ne_zero _
  have hw1 : w ≠ 1 := by
    intro h
    have hθim : 0 ≤ (((θ : ℂ) * I)).im := by simpa using hθ.1.le
    obtain ⟨j, hj⟩ := (exp_eq_one_iff_of_im_nonneg hθim).mp h
    have hval : θ = (j : ℝ) * (2 * π) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hj
    cases j with
    | zero => simp at hval; linarith [hθ.1]
    | succ j =>
      have hj' : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      nlinarith [mul_nonneg (sub_nonneg.mpr hj') Real.pi_pos.le, hθ.2]
  have hnorm : ‖w‖ = 1 := by simp [w, Complex.norm_exp, Complex.mul_re]
  have hcut := DLMF.Zeta.mem_slitOne_of_norm_le_one hnorm.le hw1
  have h := DLMF.Zeta.hasDerivAt_polylog (n + 1 : ℂ) hcut hw0
  rw [add_sub_cancel_right] at h
  have hi : HasDerivAt (fun t : ℂ => t * I) I (θ : ℂ) := by
    simpa only [one_mul] using (hasDerivAt_id' (θ : ℂ)).mul_const I
  have hc : HasDerivAt (fun t : ℂ => exp (t * I)) (w * I) (θ : ℂ) :=
    (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp (θ : ℂ) hi
  have hd := (h.comp (θ : ℂ) hc).comp_ofReal
  simp only [Function.comp_apply] at hd
  convert hd using 1
  rw [← mul_assoc, div_mul_cancel₀ _ hw0]
  exact mul_comm _ _

/-- The order-one quarter-period value. Duverney (8.47). -/
theorem polylog_one_I : DLMF.Zeta.polylog 1 I = -Real.log 2 / 2 + I * π / 4 := by
  have hRe : 0 < (1 - I : ℂ).re := by simp
  have hne : 1 - I ≠ 0 := fun h => by simp [h] at hRe
  have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.2 (Or.inl hRe))
  have hlog := Complex.log_mul hne hne (show (1 - I).arg + (1 - I).arg ∈ Ioc (-π) π from
    ⟨by linarith [harg.1], by linarith [harg.2]⟩)
  rw [show (1 - I) * (1 - I) = ((2 : ℝ) : ℂ) * (-I) by
      push_cast
      linear_combination Complex.I_mul_I,
    log_ofReal_mul (r := 2) (by norm_num) (neg_ne_zero.mpr I_ne_zero), log_neg_I] at hlog
  rw [DLMF.Zeta.polylog_one_eq_neg_log (by simp [DLMF.Zeta.slitOne])]
  linear_combination (1 / 2 : ℂ) * hlog

end DLMF.Polylog
