/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Polylog.BookSeries
import DLMF.Polylog.Basic.Series
import DLMF.Polylog.Dilog
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import DLMF.Zeta.Basic.PolylogProperties
import DLMF.Zeta.Polylog.Properties
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Cotangent moments and polylogarithms

Finite polylogarithm primitives give the polynomially weighted cotangent and hyperbolic
cotangent integrals in Duverney, *An Introduction to Hypergeometric Functions*, Chapter 8.
The origin values come from the closed-disk series and the weighted order-one logarithm.
-/

public noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Real Topology

namespace DLMF.Polylog

/-- An exponential composition lowers the polylogarithm order by one on the cut plane. -/
private lemma hasDerivAt_polylog_exponential (c : ℂ) (n : ℕ) {x : ℝ}
    (hz : cexp (c * (x : ℂ)) ∈ DLMF.Zeta.slitOne) :
    HasDerivAt (fun t : ℝ => DLMF.Zeta.polylog ((n : ℂ) + 1) (cexp (c * t)))
      (c * DLMF.Zeta.polylog n (cexp (c * x))) x := by
  let z := cexp (c * (x : ℂ))
  have hz0 : z ≠ 0 := exp_ne_zero _
  have hline := (hasDerivAt_id' (x : ℂ)).const_mul c
  simp only [mul_one] at hline
  have hexp : HasDerivAt (fun t : ℂ => cexp (c * t)) (z * c) (x : ℂ) :=
    (Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ) hline
  have hpoly := DLMF.Zeta.hasDerivAt_polylog ((n : ℂ) + 1) hz hz0
  rw [add_sub_cancel_right] at hpoly
  have h := (hpoly.comp (x : ℂ) hexp).comp_ofReal
  apply h.congr_deriv
  change DLMF.Zeta.polylog n z / z * (z * c) = c * DLMF.Zeta.polylog n z
  rw [← mul_assoc, div_mul_cancel₀ _ hz0, mul_comm]

/-- Polynomial weight in the iterated primitive of the exponential polylogarithm. -/
private def polylogMomentWeight (c : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  (-c * (u : ℂ)) ^ k / (k.factorial : ℂ)

/-- Derivative of the nonconstant polynomial weight lowers its index. -/
private lemma hasDerivAt_polylogMomentWeight_succ (c : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt (polylogMomentWeight c (k + 1)) (-c * polylogMomentWeight c k x) x := by
  have hline : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) x := by
    have H := ((hasDerivAt_id' (x : ℂ)).const_mul (-c)).comp_ofReal
    simpa only [mul_one] using H
  have h := (hline.pow (k + 1)).div_const ((k + 1).factorial : ℂ)
  apply h.congr_deriv
  simp only [polylogMomentWeight, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk, hf]

/-- The finite polylogarithm sum whose derivative is a polynomial times the order-zero function. -/
private def polylogMomentPrimitive (p : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ range (p + 1), polylogMomentWeight c j x *
    DLMF.Zeta.polylog ((p - j : ℕ) + 1 : ℂ) (cexp (c * x))

/-- The derivatives of neighbouring terms cancel in the polylogarithm moment primitive. -/
private lemma hasDerivAt_polylogMomentPrimitive (p : ℕ) (c : ℂ) {x : ℝ}
    (hz : cexp (c * (x : ℂ)) ∈ DLMF.Zeta.slitOne) :
    HasDerivAt (polylogMomentPrimitive p c)
      (c * polylogMomentWeight c p x * DLMF.Zeta.polylog 0 (cexp (c * x))) x := by
  let H (j : ℕ) (t : ℝ) := polylogMomentWeight c j t *
    DLMF.Zeta.polylog ((p - j : ℕ) + 1 : ℂ) (cexp (c * t))
  let E (j : ℕ) := c * polylogMomentWeight c j x *
    DLMF.Zeta.polylog (p - j : ℕ) (cexp (c * x))
  have h0 : HasDerivAt (H 0) (E 0) x := by
    simpa only [H, E, Nat.sub_zero, polylogMomentWeight, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, one_mul] using hasDerivAt_polylog_exponential c p hz
  have h' (j : ℕ) (hj : j ∈ range p) :
      HasDerivAt (H (j + 1)) (E (j + 1) - E j) x := by
    have hp : p - (j + 1) + 1 = p - j := by have := mem_range.mp hj; omega
    have h := (hasDerivAt_polylogMomentWeight_succ c j x).mul
      (hasDerivAt_polylog_exponential c (p - (j + 1)) hz)
    apply h.congr_deriv
    have he : (((p - (j + 1) : ℕ) : ℂ) + 1) = ((p - j : ℕ) : ℂ) := by exact_mod_cast hp
    simp only [E, he]
    ring
  have hsum : polylogMomentPrimitive p c = fun t => (∑ j ∈ range p, H (j + 1) t) + H 0 t := by
    funext t
    exact sum_range_succ' (fun j => H j t) p
  rw [hsum]
  apply ((HasDerivAt.fun_sum h').add h0).congr_deriv
  rw [sum_range_sub, sub_add_cancel]
  simp only [E, Nat.sub_self, Nat.cast_zero]

/-- Dominated convergence of the defining series gives continuity on the closed unit disk
for natural orders at least two. -/
private lemma continuousOn_polylog_natCast_closedDisk {n : ℕ} (hn : 1 < n) :
    ContinuousOn (DLMF.Zeta.polylog n) {z : ℂ | ‖z‖ ≤ 1} := by
  let f (k : ℕ) (z : ℂ) := z ^ (k + 1) / ((k : ℂ) + 1) ^ n
  have hS : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ n) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 (n : ℝ)).mpr
        (by exact_mod_cast hn)).congr fun k => ?_
    rw [abs_of_nonneg (by positivity), Real.rpow_natCast]
  have hc : ContinuousOn (fun z : ℂ => ∑' k, f k z) {z : ℂ | ‖z‖ ≤ 1} := by
    refine continuousOn_tsum (fun k => ?_) hS (fun k z hz => ?_)
    · exact ((continuous_id.pow _).div_const _).continuousOn
    · have hp : ‖z‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have hk : 0 ≤ (k : ℝ) + 1 := by positivity
      have hcast : ((k : ℂ) + 1) = ((k : ℝ) + 1 : ℝ) := by push_cast; rfl
      dsimp only [f]
      rw [norm_div, norm_pow, hcast, norm_pow, norm_real, Real.norm_of_nonneg hk]
      exact div_le_div_of_nonneg_right hp (by positivity)
  refine hc.congr fun z hz => ?_
  rcases (show ‖z‖ ≤ 1 from hz).lt_or_eq with h | h
  · rw [DLMF.Zeta.polylog_eq_polylogSeries_of_norm_lt_one _ h, DLMF.Zeta.polylogSeries]
    simp only [f, cpow_natCast]
  · have hnR : 1 < (n : ℂ).re := by simp only [natCast_re]; exact_mod_cast hn
    have H := (DLMF.Zeta.hasSum_polylog_of_norm_eq_one hnR h).tsum_eq
    simpa only [f, cpow_natCast] using H.symm

/-- The order-one logarithmic singularity is killed by any positive integer weight. -/
private lemma tendsto_pow_mul_log_one_sub_cexp {c : ℂ} (hc : c ≠ 0) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ p * log (1 - cexp (c * t))) (𝓝[>] 0) (𝓝 0) := by
  let f (t : ℝ) := 1 - cexp (c * (t : ℂ))
  have hf : HasDerivAt f (-c) 0 := by
    have h := (Complex.hasDerivAt_exp (c * (0 : ℂ))).comp 0
      ((hasDerivAt_id' (0 : ℂ)).const_mul c)
    have hF := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub h.comp_ofReal
    change HasDerivAt f (0 - cexp (c * (0 : ℂ)) * (c * 1)) 0 at hF
    simpa only [mul_zero, exp_zero, one_mul, mul_one, zero_sub] using hF
  have hs : Tendsto (fun t : ℝ => f t / (t : ℂ)) (𝓝[>] 0) (𝓝 (-c)) := by
    refine (hf.tendsto_slope.mono_left (nhdsWithin_mono _ ?_)).congr' ?_
    · exact fun _ ht => (show (0 : ℝ) < _ from ht).ne'
    · apply Eventually.of_forall
      intro t
      simp only [slope_def_module, sub_zero, f, ofReal_zero, mul_zero, exp_zero, sub_self,
        Complex.real_smul, ofReal_inv, div_eq_mul_inv]
      ring
  have hn := hs.norm
  rw [norm_neg] at hn
  have hlog : Tendsto (fun t : ℝ => Real.log ‖f t / (t : ℂ)‖) (𝓝[>] 0)
      (𝓝 (Real.log ‖c‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hc)).tendsto.comp hn
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.log ‖f t‖ =
      Real.log t + Real.log ‖f t / (t : ℂ)‖ := by
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ‖f t / (t : ℂ)‖ :=
      hn.eventually (Ioi_mem_nhds (norm_pos_iff.mpr hc))
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht ht'
    have h : ‖f t‖ = t * ‖f t / (t : ℂ)‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (show 0 ≤ t from le_of_lt ht)]
      field_simp [show t ≠ 0 from (show 0 < t from ht).ne']
    rw [h, Real.log_mul (show t ≠ 0 from (show 0 < t from ht).ne') ht'.ne']
  have htPow : Tendsto (fun t : ℝ => t ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => t ^ p) 0 := by fun_prop
    simpa only [zero_pow (Nat.ne_of_gt hp)] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlog0 : Tendsto (fun t : ℝ => t ^ p * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < p by exact_mod_cast hp)
    simpa only [Real.rpow_natCast, mul_comm] using h
  have hRe : Tendsto (fun t : ℝ => (t ^ p * (log (f t)).re : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := hlog0.add (htPow.mul hlog)
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [he] with t ht
    rw [log_re, ht, mul_add]
  have hIm : Tendsto (fun t : ℝ => (t ^ p * (log (f t)).im : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := htPow.const_mul π
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : 0 ≤ t := (show 0 < t from ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 p), log_im]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩)
      (pow_nonneg h0 p) |>.trans_eq (mul_comm _ _)
  have h := ((continuous_ofReal.tendsto 0).comp hRe).add
    (((continuous_ofReal.tendsto 0).comp hIm).mul_const I)
  simp only [ofReal_zero, zero_mul, zero_add] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, ofReal_mul, ofReal_pow]
  calc
    _ = (t : ℂ) ^ p * (((log (f t)).re : ℂ) + ((log (f t)).im : ℂ) * I) := by ring
    _ = _ := by rw [re_add_im]

/-- The zeroth weight supplies the origin limit of the finite moment primitive. -/
private lemma tendsto_polylogMomentPrimitive {p : ℕ} (hp : 0 < p) {c : ℂ} (hc : c ≠ 0)
    (hB : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖cexp (c * t)‖ ≤ 1)
    (hS : ∀ᶠ t : ℝ in 𝓝[>] 0, cexp (c * t) ∈ DLMF.Zeta.slitOne) :
    Tendsto (polylogMomentPrimitive p c) (𝓝[>] 0) (𝓝 (riemannZeta ((p : ℂ) + 1))) := by
  let z (t : ℝ) := cexp (c * (t : ℂ))
  let B : Set ℂ := {w | ‖w‖ ≤ 1}
  have hz : Tendsto z (𝓝[>] 0) (𝓝[B] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hB⟩
    have hc : ContinuousAt z 0 := by unfold z; fun_prop
    simpa only [z, ofReal_zero, mul_zero, exp_zero] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  let H (j : ℕ) (t : ℝ) := polylogMomentWeight c j t *
    DLMF.Zeta.polylog ((p - j : ℕ) + 1 : ℂ) (z t)
  let L (j : ℕ) := if j = 0 then riemannZeta ((p : ℂ) + 1) else 0
  have hH (j : ℕ) (hj : j ∈ range (p + 1)) :
      Tendsto (H j) (𝓝[>] 0) (𝓝 (L j)) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · have hcont := continuousOn_polylog_natCast_closedDisk (n := p + 1) (by omega)
        1 (by simp : ‖(1 : ℂ)‖ ≤ 1)
      have h := hcont.tendsto.comp hz
      have hq : 1 < (((p : ℂ) + 1)).re := by
        simp only [add_re, natCast_re, one_re, lt_add_iff_pos_left]
        exact_mod_cast hp
      change Tendsto (fun t => DLMF.Zeta.polylog ((p + 1 : ℕ) : ℂ) (z t)) _ _ at h
      simpa only [H, L, ↓reduceIte, Nat.sub_zero, polylogMomentWeight, Nat.cast_add, Nat.cast_one,
        pow_zero, Nat.factorial_zero, div_one, one_mul,
        DLMF.Zeta.polylog_one hq] using h
    · have hjp : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
      by_cases hEq : j = p
      · subst j
        have h := (tendsto_pow_mul_log_one_sub_cexp hc hp).const_mul
          (-((-c) ^ p / (p.factorial : ℂ)))
        rw [mul_zero] at h
        rw [show L p = 0 by simp [L, hj0]]
        refine h.congr' ?_
        filter_upwards [hS] with t ht
        simp only [H, polylogMomentWeight, Nat.sub_self, Nat.cast_zero, zero_add, z,
          DLMF.Zeta.polylog_one_eq_neg_log ht, mul_pow]
        ring
      · have hk : 1 < p - j + 1 := by omega
        have ha := continuousOn_polylog_natCast_closedDisk hk 1 (by simp : ‖(1 : ℂ)‖ ≤ 1)
        have h := ha.tendsto.comp hz
        have hW : ContinuousAt (polylogMomentWeight c j) 0 := by
          unfold polylogMomentWeight
          fun_prop
        have hW' : Tendsto (polylogMomentWeight c j) (𝓝[>] 0) (𝓝 0) := by
          simpa only [polylogMomentWeight, ofReal_zero, mul_zero, zero_pow hj0, zero_div] using
            hW.tendsto.mono_left nhdsWithin_le_nhds
        rw [show L j = 0 by simp [L, hj0]]
        simpa only [H, Function.comp_apply, Nat.cast_add, Nat.cast_one, zero_mul] using hW'.mul h
  have hsum := tendsto_finsetSum (range (p + 1)) hH
  have hL : ∑ j ∈ range (p + 1), L j = riemannZeta ((p : ℂ) + 1) := by
    rw [sum_eq_single 0]
    · simp [L]
    · intro j _ hj
      simp [L, hj]
    · simp
  change Tendsto (fun t => polylogMomentPrimitive p c t) _ _
  simpa only [H, z, polylogMomentPrimitive, hL] using hsum

/-- A positive integer power makes the ratio integrable at the simple zero of its denominator. -/
private lemma intervalIntegrable_weighted_ratio {S C : ℝ → ℝ} (hS : Continuous S)
    (hC : Continuous C) (hS0 : S 0 = 0) (hd : HasDerivAt S 1 0) {p : ℕ} (hp : 0 < p)
    {x : ℝ} (hx : 0 < x) (hpos : ∀ t ∈ Ioc 0 x, 0 < S t) :
    IntervalIntegrable (fun t : ℝ => t ^ p * (C t / S t)) volume 0 x := by
  have hs : Continuous (dslope S 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨hS.continuousOn, hd.differentiableAt⟩
  have hslope (t : ℝ) (ht : t ≠ 0) : dslope S 0 t = S t / t := by
    rw [dslope_of_ne _ ht, slope_def_field, sub_zero, hS0, sub_zero]
  have hne (t : ℝ) (ht : t ∈ uIcc 0 x) : dslope S 0 t ≠ 0 := by
    rw [uIcc_of_le hx.le] at ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hd.deriv]
    · rw [hslope t ht0]
      exact div_ne_zero (hpos t ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩).ne' ht0
  have hc : ContinuousOn (fun t => t ^ (p - 1) * C t / dslope S 0 t) (uIcc 0 x) :=
    ((continuous_pow _).mul hC).continuousOn.div hs.continuousOn hne
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
    hc.intervalIntegrable).congr_fun ?_ measurableSet_Ioc
  intro t ht
  have ht0 : t ≠ 0 := ht.1.ne'
  change t ^ (p - 1) * C t / dslope S 0 t = t ^ p * (C t / S t)
  rw [hslope t ht0, div_div_eq_mul_div]
  have htp : t ^ p = t ^ (p - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [htp]
  ring

/-- Integration of the finite primitive with its one-sided origin value. -/
private lemma integral_weighted_polylogRatio {R : ℝ → ℝ} {a c A : ℂ}
    {p : ℕ} (hp : 0 < p) (hc : c ≠ 0) {x : ℝ} (hx : 0 < x)
    (hB : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖cexp (c * t)‖ ≤ 1)
    (hS : ∀ t ∈ Ioc 0 x, cexp (c * t) ∈ DLMF.Zeta.slitOne)
    (hR : ∀ t ∈ Ioc 0 x, (R t : ℂ) =
      a + A * c * (-c) ^ p / (p.factorial : ℂ) *
        DLMF.Zeta.polylog 0 (cexp (c * t)))
    (hi : IntervalIntegrable (fun t : ℝ => t ^ p * R t) volume 0 x) :
    (∫ t in (0 : ℝ)..x, (t ^ p * R t : ℝ) : ℂ) =
      a * (x : ℂ) ^ (p + 1) / ((p : ℂ) + 1) +
        A * (polylogMomentPrimitive p c x - riemannZeta ((p : ℂ) + 1)) := by
  let F (t : ℝ) := a * (t : ℂ) ^ (p + 1) / ((p : ℂ) + 1) +
    A * polylogMomentPrimitive p c t
  have hp1 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
  have hd (t : ℝ) (ht : t ∈ Ioc 0 x) :
      HasDerivAt F ((t ^ p * R t : ℝ) : ℂ) t := by
    have hu := ((((hasDerivAt_id' (t : ℂ)).pow (p + 1)).const_mul a).div_const
      ((p : ℂ) + 1)).comp_ofReal
    have hV := (hasDerivAt_polylogMomentPrimitive p c (hS t ht)).const_mul A
    have h := hu.add hV
    convert h using 1
    simp only [ofReal_mul, ofReal_pow, hR t ht, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_one, polylogMomentWeight, mul_pow]
    field_simp
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (A * riemannZeta ((p : ℂ) + 1))) := by
    have hz : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), cexp (c * t) ∈ DLMF.Zeta.slitOne := by
      filter_upwards [Ioc_mem_nhdsGT hx] with t ht using hS t ht
    have h0 : ContinuousAt (fun t : ℝ => a * (t : ℂ) ^ (p + 1) / ((p : ℂ) + 1)) 0 := by
      fun_prop
    have h := (h0.tendsto.mono_left nhdsWithin_le_nhds).add
      ((tendsto_polylogMomentPrimitive hp hc hB hz).const_mul A)
    simpa [F] using h
  have hright := (hd x ⟨hx, le_rfl⟩).continuousAt.continuousWithinAt (s := Iio x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx
    (fun t ht => hd t ⟨ht.1, ht.2.le⟩) hi.ofReal hlim hright]
  dsimp only [F]
  ring

/-- The imaginary exponential argument of the polylogarithm avoids the slit. -/
private lemma cexp_two_I_mul_mem_slitOne {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    cexp (2 * I * (t : ℂ)) ∈ DLMF.Zeta.slitOne := by
  rw [show (2 : ℂ) * I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring]
  apply DLMF.Zeta.mem_slitOne_of_norm_le_one (by rw [norm_exp]; simp [mul_re])
  intro h
  have hc : Real.cos (2 * t) = 1 := by
    simpa only [exp_ofReal_mul_I_re, one_re] using congrArg Complex.re h
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2])).mp hc
  linarith [ht.1]

/-- The decaying real exponential argument of the polylogarithm avoids the slit. -/
private lemma cexp_neg_two_mul_mem_slitOne {t : ℝ} (ht : 0 < t) :
    cexp (-2 * (t : ℂ)) ∈ DLMF.Zeta.slitOne := by
  apply DLMF.Zeta.mem_slitOne_of_norm_lt_one
  rw [norm_exp]
  exact Real.exp_lt_one_iff.mpr (by simp; linarith)

/-- Express the cotangent through the polylogarithm of order zero. -/
private lemma cot_eq_polylog_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    (Real.cot t : ℂ) = -I - 2 * I *
      DLMF.Zeta.polylog 0 (cexp (2 * I * (t : ℂ))) := by
  let q := cexp ((t : ℂ) * I)
  let z := cexp (2 * I * (t : ℂ))
  have hq : q ≠ 0 := exp_ne_zero _
  have hqz : q * q = z := by
    unfold q z
    rw [← exp_add]
    congr 1
    ring
  have hz : 1 - z ≠ 0 := by
    intro h
    have hm : z ∈ DLMF.Zeta.slitOne := cexp_two_I_mul_mem_slitOne ht
    rw [← sub_eq_zero.mp h] at hm
    simp [DLMF.Zeta.slitOne] at hm
  have hs : sin (t : ℂ) = (1 - z) * I / (2 * q) := by
    rw [Complex.sin, neg_mul, exp_neg]
    change (q⁻¹ - q) * I / 2 = _
    field_simp
    linear_combination -hqz
  have hc : cos (t : ℂ) = (z + 1) / (2 * q) := by
    rw [Complex.cos, neg_mul, exp_neg]
    change (q + q⁻¹) / 2 = _
    field_simp
    linear_combination hqz
  rw [ofReal_cot, cot_eq_cos_div_sin, hs, hc, DLMF.Zeta.polylog_zero_order
    (cexp_two_I_mul_mem_slitOne ht)]
  change ((z + 1) / (2 * q)) / ((1 - z) * I / (2 * q)) = -I - 2 * I * (z / (1 - z))
  field_simp
  linear_combination (z + 1) * Complex.I_mul_I

/-- Express the hyperbolic cotangent through the polylogarithm of order zero. -/
private lemma coth_eq_polylog_zero {t : ℝ} (ht : 0 < t) :
    ((Real.cosh t / Real.sinh t : ℝ) : ℂ) = 1 + 2 *
      DLMF.Zeta.polylog 0 (cexp (-2 * (t : ℂ))) := by
  let q := cexp (t : ℂ)
  let z := cexp (-2 * (t : ℂ))
  have hq : q ≠ 0 := exp_ne_zero _
  have hqz : q * z = q⁻¹ := by
    unfold q z
    rw [← exp_add, ← exp_neg]
    congr 1
    ring
  have hz : 1 - z ≠ 0 := by
    intro h
    have hm : z ∈ DLMF.Zeta.slitOne := cexp_neg_two_mul_mem_slitOne ht
    rw [← sub_eq_zero.mp h] at hm
    simp [DLMF.Zeta.slitOne] at hm
  rw [ofReal_div, ofReal_cosh, ofReal_sinh, Complex.cosh, Complex.sinh, exp_neg]
  rw [DLMF.Zeta.polylog_zero_order (cexp_neg_two_mul_mem_slitOne ht)]
  change ((q + q⁻¹) / 2) / ((q - q⁻¹) / 2) = 1 + 2 * (z / (1 - z))
  rw [← hqz]
  field_simp
  ring

/-- Reverse the finite sum defining the polylogarithm moment primitive. -/
private lemma polylogMomentPrimitive_reflect (p : ℕ) (c : ℂ) (t : ℝ) :
    polylogMomentPrimitive p c t =
      ∑ k ∈ range (p + 1), (-c * (t : ℂ)) ^ (p - k) / (p - k).factorial *
        DLMF.Zeta.polylog (k + 1) (cexp (c * t)) := by
  rw [polylogMomentPrimitive, ← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have h : p - (p - k) = k := by
    have := mem_range.mp hk
    omega
  simp only [polylogMomentWeight, Nat.add_sub_cancel, h]

/-- The square of an alternating sign is one. -/
private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- The polynomial-weighted cotangent moment in terms of polylogarithms.
Duverney (8.64)–(8.70). -/
theorem integral_pow_mul_cot {p : ℕ} (hp : 1 ≤ p) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) π) :
    (∫ t in (0 : ℝ)..x, (t ^ p * Real.cot t : ℝ) : ℂ) =
      -I * (x : ℂ) ^ (p + 1) / (p + 1) - p.factorial / (2 * I) ^ p *
        ((∑ k ∈ range (p + 1), (-1 : ℂ) ^ k * (2 * I * x) ^ (p - k) /
          (p - k).factorial * DLMF.Zeta.polylog (k + 1) (exp (2 * x * I))) +
          (-1 : ℂ) ^ (p + 1) * riemannZeta (p + 1)) := by
  let c : ℂ := 2 * I
  let A : ℂ := -(p.factorial / c ^ p * (-1 : ℂ) ^ p)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hc' : c ^ p ≠ 0 := pow_ne_zero p hc
  have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have hA : A * c * (-c) ^ p / (p.factorial : ℂ) = -c := by
    rw [show (-c) ^ p = (-1 : ℂ) ^ p * c ^ p by rw [← mul_pow]; simp]
    dsimp only [A]
    calc
      _ = -(c * ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p)) := by field_simp
      _ = _ := by rw [neg_one_pow_sq, mul_one]
  have he : cexp (c * x) = cexp (2 * (x : ℂ) * I) := by
    congr 1
    dsimp only [c]
    ring
  have hP : (-1 : ℂ) ^ p * polylogMomentPrimitive p c x =
      ∑ k ∈ range (p + 1), (-1 : ℂ) ^ k * (2 * I * x) ^ (p - k) /
        (p - k).factorial * DLMF.Zeta.polylog (k + 1) (exp (2 * x * I)) := by
    rw [polylogMomentPrimitive_reflect, mul_sum, he]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ p := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ (p - k) = (-1 : ℂ) ^ k := by
      nth_rw 1 [← Nat.sub_add_cancel hk']
      rw [pow_add]
      calc
        _ = ((-1 : ℂ) ^ (p - k) * (-1 : ℂ) ^ (p - k)) * (-1 : ℂ) ^ k := by ring
        _ = _ := by rw [neg_one_pow_sq, one_mul]
    rw [show -c * (x : ℂ) = (-1 : ℂ) * (2 * I * x) by simp [c], mul_pow, ← hsign]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => t ^ p * Real.cot t) volume 0 x := by
    simpa only [Real.cot_eq_cos_div_sin] using intervalIntegrable_weighted_ratio
      Real.continuous_sin Real.continuous_cos Real.sin_zero
      (by simpa using Real.hasDerivAt_sin 0) hp hx.1
      (fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt ht.2 hx.2))
  have h := integral_weighted_polylogRatio (a := -I) (c := c) (A := A) hp hc hx.1
    (Eventually.of_forall fun t : ℝ => by
      dsimp only [c]
      rw [norm_exp]
      simp [mul_re, mul_im])
    (fun t ht => cexp_two_I_mul_mem_slitOne ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩)
    (fun t ht => by
      rw [hA, neg_mul, ← sub_eq_add_neg]
      exact cot_eq_polylog_zero ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩) hi
  rw [h, ← hP, pow_succ]
  dsimp only [A, c]
  ring

/-- Polynomial-weighted hyperbolic cotangent moments.
Duverney (8.71)–(8.73). -/
theorem integral_pow_mul_coth {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..x, (t ^ p * (Real.cosh t / Real.sinh t) : ℝ) : ℂ) =
      (x : ℂ) ^ (p + 1) / (p + 1) + p.factorial / (2 : ℂ) ^ p *
        (riemannZeta (p + 1) - ∑ k ∈ range (p + 1),
          (2 * (x : ℂ)) ^ (p - k) / (p - k).factorial *
            DLMF.Zeta.polylog (k + 1) (Real.exp (-2 * x))) := by
  let A : ℂ := -(p.factorial / (2 : ℂ) ^ p)
  have hA : A * (-2) * (-(-2 : ℂ)) ^ p / (p.factorial : ℂ) = 2 := by
    have h : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    dsimp only [A]
    simp only [neg_neg]
    field_simp
  have hi := intervalIntegrable_weighted_ratio Real.continuous_sinh Real.continuous_cosh
    Real.sinh_zero (by simpa using Real.hasDerivAt_sinh 0) hp hx
    (fun t ht => Real.sinh_pos_iff.mpr ht.1)
  have hB : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖cexp (-2 * (t : ℂ))‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_exp, Real.exp_le_one_iff]
    have ht' : 0 < t := ht
    simp [mul_re]
    linarith
  have h := integral_weighted_polylogRatio (a := 1) (c := -2) (A := A) hp
    (by norm_num) hx hB (fun t ht => cexp_neg_two_mul_mem_slitOne ht.1)
    (fun t ht => by rw [hA]; exact coth_eq_polylog_zero ht.1) hi
  rw [h, polylogMomentPrimitive_reflect]
  push_cast
  simp only [neg_neg, one_mul]
  dsimp only [A]
  ring

/-- A half-period cotangent moment. Duverney (8.69). -/
theorem integral_mul_cot_pi_div_two :
    ∫ t in (0 : ℝ)..(π / 2), t * Real.cot t = π * Real.log 2 / 2 := by
  have hx : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := integral_pow_mul_cot (p := 1) le_rfl hx
  have hExp : cexp (2 * ((π / 2 : ℝ) : ℂ) * I) = -1 := by
    push_cast
    rw [show (2 : ℂ) * ((π : ℂ) / 2) * I = π * I by ring, exp_pi_mul_I]
  have h1 : DLMF.Zeta.polylog 1 (-1) = -(Real.log 2 : ℂ) := by
    rw [DLMF.Zeta.polylog_one_eq_neg_log (by norm_num [DLMF.Zeta.slitOne])]
    rw [show (1 - (-1) : ℂ) = (2 : ℝ) by norm_num, ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : DLMF.Zeta.polylog 2 (-1) = -(π : ℂ) ^ 2 / 12 := by
    have h := DLMF.Zeta.polylog_natCast_eq_polylogSeries (n := 2) le_rfl
      (z := -1) (by simp)
    simpa using h.trans DLMF.Polylog.polylogSeries_two_neg_one
  apply ofReal_injective
  rw [intervalIntegral.integral_ofReal, hExp, sum_range_succ, sum_range_one] at h
  norm_num at h
  rw [h1, h2, riemannZeta_two] at h
  push_cast
  rw [h]
  linear_combination (-(π : ℂ) * Real.log 2 / 2) * Complex.I_mul_I

/-- A quarter-period cotangent moment. Duverney (8.70). -/
theorem integral_mul_cot_pi_div_four :
    ∫ t in (0 : ℝ)..(π / 4), t * Real.cot t =
      π * Real.log 2 / 8 + DLMF.Constants.catalanConstant / 2 := by
  have hx : π / 4 ∈ Ioo (0 : ℝ) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := integral_pow_mul_cot (p := 1) le_rfl hx
  have hExp : cexp (2 * ((π / 4 : ℝ) : ℂ) * I) = I := by
    push_cast
    rw [show (2 : ℂ) * ((π : ℂ) / 4) * I = π / 2 * I by ring, exp_pi_div_two_mul_I]
  apply ofReal_injective
  rw [intervalIntegral.integral_ofReal, hExp, sum_range_succ, sum_range_one] at h
  norm_num at h
  rw [DLMF.Polylog.polylog_one_I, DLMF.Polylog.polylog_two_I, riemannZeta_two] at h
  push_cast
  rw [h]
  linear_combination (-(π : ℂ) * Real.log 2 / 8 - DLMF.Constants.catalanConstant / 2 +
    I * (π : ℂ) ^ 2 / 16) * Complex.I_mul_I

open scoped goldenRatio in
/-- The inverse-hyperbolic-square integral at the Apéry point.
Duverney (8.77). -/
theorem integral_arsinh_sq_div :
    (∫ t in (0 : ℝ)..(1 / 2), (Real.arsinh t ^ 2 / t : ℝ) : ℂ) =
      riemannZeta 3 / 10 := by
  let L : ℝ := Real.log φ
  have hφ := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hL : 0 < L := Real.log_pos hφ1
  have hinv : φ⁻¹ = φ - 1 := by
    rw [← one_div]
    exact (div_eq_iff hφ.ne').2 (by nlinarith [Real.goldenRatio_sq])
  have hcomp : 1 - φ⁻¹ ^ 2 = φ⁻¹ := by rw [hinv]; nlinarith [Real.goldenRatio_sq]
  have harg : φ⁻¹ ^ 2 < 1 := by linarith [inv_pos.mpr hφ]
  have hSinh : Real.sinh L = 1 / 2 := by
    unfold L
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hφ, hinv]
    ring
  have hExp : Real.exp (-2 * L) = φ⁻¹ ^ 2 := by
    unfold L
    rw [show -(2 : ℝ) * Real.log φ = -(Real.log φ + Real.log φ) by ring, Real.exp_neg,
      Real.exp_add, Real.exp_log hφ, mul_inv, pow_two]
  have hD : Continuous (dslope Real.arsinh 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨Real.continuous_arsinh.continuousOn, Real.differentiable_arsinh 0⟩
  have hCont : Continuous (fun t : ℝ => Real.arsinh t ^ 2 / t) := by
    convert Real.continuous_arsinh.mul hD using 1
    ext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · change Real.arsinh t ^ 2 / t = Real.arsinh t * dslope Real.arsinh 0 t
      rw [dslope_of_ne _ ht, slope_def_field, sub_zero, Real.arsinh_zero, sub_zero, pow_two,
        mul_div_assoc]
  have hSub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := L)
    (fun x _ => Real.hasDerivAt_sinh x) Real.continuous_cosh.continuousOn hCont
  rw [Real.sinh_zero, hSinh] at hSub
  have hReal : (∫ t in (0 : ℝ)..(1 / 2), Real.arsinh t ^ 2 / t) =
      ∫ t in (0 : ℝ)..L, t ^ 2 * (Real.cosh t / Real.sinh t) := by
    rw [← hSub]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [Function.comp_apply]
    rw [Real.arsinh_sinh]
    ring
  have h1 : DLMF.Zeta.polylog 1 ((φ⁻¹ ^ 2 : ℝ) : ℂ) = (L : ℂ) := by
    have hz : ((φ⁻¹ ^ 2 : ℝ) : ℂ) ∈ DLMF.Zeta.slitOne := by
      exact Or.inr (by simpa only [ofReal_re] using harg)
    rw [DLMF.Zeta.polylog_one_eq_neg_log hz, ← ofReal_one, ← ofReal_sub, hcomp,
      ← ofReal_log (inv_pos.mpr hφ).le, Real.log_inv, ofReal_neg, neg_neg]
  have h2 := DLMF.Zeta.polylog_two_ofReal_eq_dilog harg
  rw [DLMF.Polylog.Real.dilog_goldenRatio.2.1] at h2
  have h3 := DLMF.Polylog.polylog_three_ofReal_eq_trilog harg
  rw [DLMF.Polylog.Real.trilog_goldenRatio_inv_sq] at h3
  have h := integral_pow_mul_coth (p := 2) (by decide) hL
  rw [intervalIntegral.integral_ofReal, hExp, sum_range_succ, sum_range_succ, sum_range_one] at h
  norm_num at h h1 h2 h3
  rw [h1, h2, h3] at h
  rw [intervalIntegral.integral_ofReal, hReal, h]
  dsimp only [L]
  ring

end DLMF.Polylog
