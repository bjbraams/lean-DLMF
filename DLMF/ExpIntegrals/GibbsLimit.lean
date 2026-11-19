/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic
import DLMF.ExpIntegrals.ZerosIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DLMFMathlib.Analysis.Fourier.SineKernelBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The exact Gibbs limit for the square-wave Fourier sums

Temme, *Special Functions* (1996), §7.4, pp. 181–183, synopsis TEM-07-10.
The overshoot is described by an exact sine integral and a strict inequality,
without a decimal approximation.
The uniform sine-integral approximation follows by removing the kernel pole with
the reciprocal sinc divided difference and bounding its oscillatory integral by
integration by parts. The rescaled approximation gives the full Gibbs profile.
The finite first-peak proof computes the derivative using a telescoping
trigonometric identity and Mathlib's derivative-sign monotonicity theorems.
-/

public noncomputable section
open Filter Finset Set MeasureTheory
open scoped Real Topology Nat
namespace DLMF.Confluent

/-- The odd-frequency square-wave Fourier partial sum,
Temme pp. 181–183, synopsis TEM-07-10. -/
@[expose]
def Real.squareWaveFourierSum (n : ℕ) (x : ℝ) : ℝ :=
  4 / Real.pi * ∑ k ∈ range n, Real.sin ((2 * k + 1) * x) / (2 * k + 1)

/-- The defining trigonometric sum for the Gibbs limit, Temme §7.4. -/
theorem Real.squareWaveFourierSum_def (n : ℕ) (x : ℝ) : Real.squareWaveFourierSum n x =
    4 / Real.pi * ∑ k ∈ range n, Real.sin ((2 * k + 1) * x) / (2 * k + 1) := rfl

namespace Real

/-- The square-wave Fourier sum is the integral of its finite sine quotient,
on the real interval before the next discontinuity. -/
theorem squareWaveFourierSum_eq_sineKernel_integral (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hxπ : x < _root_.Real.pi) :
    squareWaveFourierSum n x = 2 / _root_.Real.pi *
      ∫ t in (0 : ℝ)..x, _root_.Real.sin (2 * n * t) / _root_.Real.sin t := by
  have hcos (t : ℝ) :
    2 * _root_.Real.sin t * (∑ k ∈ Finset.range n,
      _root_.Real.cos ((2 * k + 1) * t)) = _root_.Real.sin (2 * n * t) := by
    have h := _root_.Real.sin_mul_sum_cos n (2 * t) t
    have harg (k : ℕ) : (2 * t) * k + t = (2 * k + 1) * t := by ring
    simp_rw [harg] at h
    rw [show (2 * t) / 2 = t by ring,
      show (n : ℝ) * (2 * t) / 2 = n * t by ring,
      show ((n : ℝ) - 1) * (2 * t) / 2 + t = n * t by ring] at h
    rw [show (2 : ℝ) * n * t = 2 * (n * t) by ring, _root_.Real.sin_two_mul]
    linear_combination 2 * h
  have hs (k : ℕ) : (∫ t in (0 : ℝ)..x, _root_.Real.cos ((2 * k + 1) * t)) =
      _root_.Real.sin ((2 * k + 1) * x) / (2 * k + 1) := by
    have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left _ hk, integral_cos]
    simp only [mul_zero, _root_.Real.sin_zero, sub_zero, smul_eq_mul]
    ring
  have he : (∫ t in (0 : ℝ)..x, _root_.Real.sin (2 * n * t) / _root_.Real.sin t) =
      2 * ∑ k ∈ Finset.range n,
        _root_.Real.sin ((2 * k + 1) * x) / (2 * k + 1) := by
    calc
      _ = ∫ t in (0 : ℝ)..x, 2 * ∑ k ∈ Finset.range n,
          _root_.Real.cos ((2 * k + 1) * t) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with t hti
        have htI : t ∈ Ioc (0 : ℝ) x := by simpa only [uIoc_of_le hx] using hti
        have hs0 := (_root_.Real.sin_pos_of_pos_of_lt_pi htI.1 (htI.2.trans_lt hxπ)).ne'
        rw [← hcos t]
        field_simp
        simp only [mul_comm t]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun (k : ℕ) _ =>
            (by fun_prop : Continuous (fun t : ℝ =>
              _root_.Real.cos ((2 * (k : ℝ) + 1) * t))).intervalIntegrable _ _)]
        simp_rw [hs]
  rw [he, squareWaveFourierSum]
  ring

/-- Positive or negative real rescaling of the sine-integral kernel, including
zero frequency and the removable point at the origin. -/
theorem integral_sin_mul_div_eq_sinIntegral (ω x : ℝ) :
    (∫ t in (0 : ℝ)..x, _root_.Real.sin (ω * t) / t) = sinIntegral (ω * x) := by
  by_cases hω : ω = 0
  · simp only [hω, zero_mul, _root_.Real.sin_zero, zero_div,
      intervalIntegral.integral_zero, sinIntegral, intervalIntegral.integral_same]
  have he : (∫ t in (0 : ℝ)..x, _root_.Real.sin (ω * t) / t) =
      ∫ t in (0 : ℝ)..x, ω * _root_.Real.sinc (ω * t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht _hti
    rw [_root_.Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
    field_simp
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hω]
  simp only [mul_zero, smul_eq_mul, sinIntegral]
  field_simp

end Real

open DLMF.Confluent.Real

/-- Uniform sine-integral approximation away from the second discontinuity,
Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.squareWaveFourierSum_sinIntegral_uniform {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 1 ≤ A ∧ ∀ n ≥ A,
      ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi - δ),
        |Real.squareWaveFourierSum n x -
          2 / Real.pi * Real.sinIntegral (2 * n * x)| ≤ C / n := by
  clear hδπ
  obtain ⟨C, hC, hbound⟩ := _root_.Real.exists_pos_bound_mul_integral_sin_div_sin_sub_div
    (show _root_.Real.pi - δ < _root_.Real.pi by linarith)
  refine ⟨C / _root_.Real.pi + 1, by positivity, 1, le_rfl, ?_⟩
  intro n hn x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hω : 0 < (2 : ℝ) * n := by positivity
  rw [squareWaveFourierSum_eq_sineKernel_integral n hx.1 (by linarith [hx.2]),
    ← integral_sin_mul_div_eq_sinIntegral (2 * n) x]
  have hb := hbound (2 * n) x hx
  rw [abs_of_pos hω] at hb
  have hsmall : |(∫ t in (0 : ℝ)..x, _root_.Real.sin (2 * n * t) / _root_.Real.sin t) -
      ∫ t in (0 : ℝ)..x, _root_.Real.sin (2 * n * t) / t| ≤ C / (2 * n) := by
    exact (le_div_iff₀ hω).mpr (by nlinarith [hb])
  rw [← mul_sub, abs_mul, abs_of_pos (div_pos (by norm_num) _root_.Real.pi_pos)]
  calc
    _ ≤ (2 / _root_.Real.pi) * (C / (2 * n)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (C / _root_.Real.pi) / n := by field_simp
    _ ≤ (C / _root_.Real.pi + 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn0.le

/-- The scaled Gibbs profile, Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.tendsto_squareWaveFourierSum_scaled {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => Real.squareWaveFourierSum n (c / (2 * n)))
      atTop (𝓝 (2 / Real.pi * Real.sinIntegral c)) := by
  obtain ⟨C, -, A, hA, hb⟩ := squareWaveFourierSum_sinIntegral_uniform
    (show 0 < _root_.Real.pi / 2 by positivity) (by linarith [_root_.Real.pi_pos])
  have hzero : Tendsto (fun n : ℕ => c / (2 * n)) atTop (𝓝 (0 : ℝ)) := by
    convert (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) :
        Tendsto (fun n : ℕ => (c / 2) / n) atTop (𝓝 0)) using 1
    funext n
    ring
  have hsmall : ∀ᶠ n : ℕ in atTop, c / (2 * n) ≤ _root_.Real.pi - _root_.Real.pi / 2 := by
    have hh := hzero.eventually (eventually_lt_nhds (by linarith [_root_.Real.pi_pos] :
      (0 : ℝ) < _root_.Real.pi - _root_.Real.pi / 2))
    exact hh.mono fun n hn => hn.le
  have hbound : ∀ᶠ n : ℕ in atTop, |squareWaveFourierSum n (c / (2 * n)) -
      2 / _root_.Real.pi * sinIntegral c| ≤ C / n := by
    filter_upwards [eventually_ge_atTop A, hsmall] with n hn hs
    have hn1 : 1 ≤ n := hA.trans hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hh := hb n hn (c / (2 * n)) ⟨div_nonneg hc (by positivity), hs⟩
    have he : (2 : ℝ) * n * (c / (2 * n)) = c := by field_simp
    simpa only [he] using hh
  have hc0 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hbound hc0

/-- The first positive Fourier peak occurs at `π/(2n)`, Temme's Gibbs discussion,
pp. 181–183, synopsis TEM-07-10. -/
theorem Real.squareWaveFourierSum_le_first_peak {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / n)) :
    Real.squareWaveFourierSum n x ≤ Real.squareWaveFourierSum n (Real.pi / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos (t : ℝ) :
      2 * _root_.Real.sin t * (∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) =
        _root_.Real.sin (2 * n * t) := by
    rw [mul_sum]
    have he (k : ℕ) :
        2 * _root_.Real.sin t * _root_.Real.cos ((2 * k + 1) * t) =
          _root_.Real.sin (2 * (k + 1) * t) - _root_.Real.sin (2 * k * t) := by
      rw [show 2 * ((k : ℝ) + 1) * t = (2 * k + 1) * t + t by ring,
        show 2 * (k : ℝ) * t = (2 * k + 1) * t - t by ring,
        _root_.Real.sin_add, _root_.Real.sin_sub]
      ring
    simp_rw [he]
    convert sum_range_sub (fun k : ℕ => _root_.Real.sin (2 * k * t)) n using 1 <;>
      simp [Nat.cast_add, Nat.cast_one]
  have hd (t : ℝ) : HasDerivAt (Real.squareWaveFourierSum n)
      (4 / _root_.Real.pi * ∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) t := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro k _hk
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hk] using
      ((((hasDerivAt_id t).const_mul (2 * (k : ℝ) + 1)).sin).div_const
        (2 * (k : ℝ) + 1))
  have hdiff : Differentiable ℝ (Real.squareWaveFourierSum n) := fun t =>
    (hd t).differentiableAt
  have hc := hdiff.continuous
  have hp0 : 0 ≤ _root_.Real.pi / (2 * n) := by positivity
  have hpp : _root_.Real.pi / (2 * n) ≤ _root_.Real.pi / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith [_root_.Real.pi_pos]
  have hnp : _root_.Real.pi / n ≤ _root_.Real.pi := by
    rw [div_le_iff₀ hn0]
    nlinarith [_root_.Real.pi_pos]
  have hm : MonotoneOn (Real.squareWaveFourierSum n)
      (Set.Icc 0 (_root_.Real.pi / (2 * n))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have htπ : t < _root_.Real.pi := lt_of_lt_of_le ht.2 (hpp.trans hnp)
    have hspos := _root_.Real.sin_pos_of_pos_of_lt_pi ht.1 htπ
    have hst : 0 ≤ _root_.Real.sin (2 * n * t) := by
      apply _root_.Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) ht.1.le)
      nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp ht.2]
    have hsum : 0 ≤ ∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t) := by
      nlinarith [hcos t]
    rw [(hd t).deriv]
    exact mul_nonneg (by positivity) hsum
  have ha : AntitoneOn (Real.squareWaveFourierSum n)
      (Set.Icc (_root_.Real.pi / (2 * n)) (_root_.Real.pi / n)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have htpos : 0 < t := lt_of_le_of_lt hp0 ht.1
    have hspos := _root_.Real.sin_pos_of_pos_of_lt_pi htpos (lt_of_lt_of_le ht.2 hnp)
    have hst : _root_.Real.sin (2 * n * t) ≤ 0 := by
      have hlow := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp ht.1
      have hhigh := (lt_div_iff₀ hn0).mp ht.2
      have h := _root_.Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (x := 2 * n * t - 2 * _root_.Real.pi) (by nlinarith) (by nlinarith)
      simpa only [_root_.Real.sin_sub_two_pi] using h
    have hsum : (∑ k ∈ range n, _root_.Real.cos ((2 * k + 1) * t)) ≤ 0 := by
      nlinarith [hcos t]
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  by_cases hxp : x ≤ _root_.Real.pi / (2 * n)
  · exact hm ⟨hx.1, hxp⟩ ⟨hp0, le_rfl⟩ hxp
  · exact ha ⟨le_rfl, hpp⟩ ⟨le_of_not_ge hxp, hx.2⟩ (le_of_not_ge hxp)

/-- The exact first-peak limiting value is larger than the limiting plateau,
Temme pp. 181–183, synopsis TEM-07-10. -/
theorem Real.one_lt_gibbs_peak : 1 < 2 / Real.pi * Real.sinIntegral Real.pi := by
  have hs := ExpIntegralZeros.si_nat_mul_pi (n := 1) (by omega)
  norm_num only [Nat.cast_one, one_mul, pow_one, neg_mul, one_mul] at hs
  rw [div_mul_eq_mul_div, lt_div_iff₀ _root_.Real.pi_pos]
  linarith

end DLMF.Confluent
