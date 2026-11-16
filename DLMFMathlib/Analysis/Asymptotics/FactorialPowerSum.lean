/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Sums of real powers of factorial-scaled monomials

Olver, *Asymptotics and Special Functions*, Chapter 8, §8, pp. 307–309.
The positive-real sum `sum (x^n/n!)^p` has an exponential asymptotic expansion.
For nonintegral `p`, the corresponding entire function has the variable `z=x^p`;
no entireness in complex `x` is asserted for a nonintegral power at zero. The convergence
proofs use Mathlib's ratio test and Weierstrass majorants; the entire function is realized
by Mathlib's scalar formal multilinear series, with infinite radius of convergence.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology Real Asymptotics NNReal ENNReal

namespace Real

/-- Factorial powers dominate every nonnegative geometric factor when the factorial
exponent is positive. -/
theorem summable_pow_div_factorial_rpow {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n / (n.factorial : ℝ) ^ p) := by
  rcases hR.eq_or_lt with hR | hR
  · subst R
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    simp only [zero_pow hn0, zero_div]
  · have hnpos (n : ℕ) : 0 < R ^ n / (n.factorial : ℝ) ^ p := by positivity
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
      (Eventually.of_forall fun n => (hnpos n).ne')
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp).comp
        (by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          hnat.comp (tendsto_add_atTop_nat 1))
    have hlim : Tendsto (fun n : ℕ => R / ((n : ℝ) + 1) ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    apply hlim.congr'
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (hnpos (n + 1)).le, Real.norm_of_nonneg (hnpos n).le,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_rpow (by positivity) (by positivity), pow_succ]
    field_simp

end Real

namespace Complex

/-- The power series with factorial-power denominators converges absolutely and
locally uniformly for positive real `p`. Olver, Chapter 8, §8, p. 307. -/
theorem summableLocallyUniformly_factorial_rpow {p : ℝ} (hp : 0 < p) :
    SummableLocallyUniformly (fun n : ℕ => fun z : ℂ =>
      z ^ n / ((n.factorial : ℝ) ^ p : ℝ)) := by
  refine ⟨fun z => ∑' n : ℕ, z ^ n / ((n.factorial : ℝ) ^ p : ℝ), ?_⟩
  apply hasSumLocallyUniformly_of_of_forall_exists_nhds
  intro z
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨Metric.ball 0 R, ?_, ?_⟩
  · exact Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using
      (show ‖z‖ < R by dsimp only [R]; linarith))
  · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
    apply tendstoUniformlyOn_tsum (Real.summable_pow_div_factorial_rpow hp hR.le)
    intro n w hw
    rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]
    have hwR : ‖w‖ ≤ R := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg w) hwR n) (by positivity)

/-- The factorial-power series is entire in its power-series variable. Its value at
`z=x^p`, for positive `x`, is Olver's factorial-power sum. Olver, Chapter 8, §8,
p. 307. -/
theorem analyticOnNhd_tsum_factorial_rpow {p : ℝ} (hp : 0 < p) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      ∑' n : ℕ, z ^ n / ((n.factorial : ℝ) ^ p : ℝ)) Set.univ := by
  let c (n : ℕ) : ℂ := (((n.factorial : ℝ) ^ p : ℝ) : ℂ)⁻¹
  let P := FormalMultilinearSeries.ofScalars ℂ c
  intro z _
  let R : ℝ≥0 := ‖z‖₊ + 1
  have hc (n : ℕ) : ‖c n‖ = ((n.factorial : ℝ) ^ p)⁻¹ := by
    dsimp only [c]
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
  have hs : Summable (fun n : ℕ => ‖c n‖ * (R : ℝ) ^ n) := by
    simp_rw [hc]
    simpa only [div_eq_mul_inv, mul_comm] using
      Real.summable_pow_div_factorial_rpow hp R.coe_nonneg
  have hR : (R : ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_summable_norm
    simpa only [P, FormalMultilinearSeries.ofScalars_norm] using hs
  have hzR : (‖z‖₊ : ℝ≥0∞) < R := by
    exact_mod_cast (show ‖z‖₊ < R by dsimp only [R]; simp)
  have hpos : 0 < P.radius := lt_of_le_of_lt (by positivity : (0 : ℝ≥0∞) ≤ ‖z‖₊)
    (hzR.trans_le hR)
  have H := (P.hasFPowerSeriesOnBall hpos).analyticOnNhd z
    (by simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using hzR.trans_le hR)
  convert H using 1
  funext w
  simp only [P, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, c, div_eq_mul_inv, mul_comm]

end Complex

namespace Real

/-- Absolute convergence of Olver's positive-real factorial-power sum.
Olver, Chapter 8, §8, p. 307. -/
theorem summable_factorial_rpow {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ => (x ^ n / n.factorial) ^ p) := by
  have h := summable_pow_div_factorial_rpow hp (rpow_nonneg hx p)
  convert h using 1
  funext n
  rw [div_rpow (pow_nonneg hx n) (by positivity), ← rpow_natCast_mul hx,
    mul_comm (n : ℝ) p, rpow_mul hx, rpow_natCast]

/-- The first relative correction and a second-order remainder for the factorial-power
sum, with the source's restriction `p <= 4` retained. Olver, Chapter 8, §8,
pp. 307–309. -/
theorem isBigO_tsum_factorial_rpow {p : ℝ} (hp : 0 < p) (hp₄ : p ≤ 4) :
    (fun x : ℝ =>
      (∑' n : ℕ, (x ^ n / n.factorial) ^ p) /
        (exp (p * x) / (sqrt p * (2 * Real.pi * x) ^ ((p - 1) / 2))) -
      1 - (p ^ 2 - 1) / (24 * p * x)) =O[atTop] (fun x => x ^ (-2 : ℤ)) := by
  sorry

end Real
