/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Combinatorics.Basic.Stirling
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import DLMF.Combinatorics.Stirling.DefinitionsAndSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex exponential generating functions for Stirling numbers

Temme, *Special Functions* (1996), §1.4, (1.30)–(1.31), p. 20.
The logarithm is principal on the disc `‖z‖ < 1`; the second-kind series is entire.
-/

public noncomputable section
open Complex Filter Finset
open scoped Topology
namespace DLMF.Combinatorics

/-- The complex first-kind exponential generating series, Temme (1.30). -/
theorem hasSum_signedStirlingFirst_complex (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (signedStirlingFirst n m : ℂ) * z ^ n / n.factorial)
      (log (1 + z) ^ m / m.factorial) := by
  let c (n : ℕ) : ℂ := (signedStirlingFirst n m : ℂ) / n.factorial
  let F (w : ℂ) := ∑' n : ℕ, c n * w ^ n
  let G (w : ℂ) := log (1 + w) ^ m / (m.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hs (w : ℂ) (hw : ‖w‖ < 1) : Summable fun n => ‖c n * w ^ n‖ := by
    have h := (hasSum_signedStirlingFirst_div_factorial m (x := ‖w‖)
      (by simpa only [abs_of_nonneg (norm_nonneg w)] using hw)).summable.norm
    refine h.congr fun n => ?_
    simp only [c, norm_div, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial), mul_div_right_comm]
  have hball : HasFPowerSeriesOnBall F p 0 1 := by
    refine ⟨le_of_forall_lt fun r hr => ?_, zero_lt_one, ?_⟩
    · obtain ⟨u, hru, hu⟩ := exists_between hr
      have hrtop : u ≠ ⊤ := ne_of_lt (hu.trans ENNReal.one_lt_top)
      have hr' : (u.toNNReal : ℝ) < 1 := by
        have : (u.toNNReal : ENNReal) < (1 : ENNReal) := by
          rw [ENNReal.coe_toNNReal hrtop]
          exact hu
        exact_mod_cast this
      have h := p.le_radius_of_summable_norm (r := u.toNNReal) (by
        simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg u.toNNReal.coe_nonneg]
          using hs ((u.toNNReal : ℝ) : ℂ)
            (by rwa [Complex.norm_real, Real.norm_of_nonneg u.toNNReal.coe_nonneg]))
      exact hru.trans_le (by simpa only [ENNReal.coe_toNNReal hrtop] using h)
    · intro w hw
      have hw' : ‖w‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hw
        exact hw
      simpa only [F, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm,
        zero_add] using (hs w hw').of_norm.hasSum
  have hG : AnalyticOnNhd ℂ G (Metric.eball 0 1) := by
    apply DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_eball
    intro w hw
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hw
    have hcut : 1 + w ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      simp only [add_re, one_re]
      linarith [abs_re_le_norm w, neg_abs_le w.re]
    have hadd : DifferentiableAt ℂ (fun z : ℂ => 1 + z) w := by fun_prop
    exact ((((differentiableAt_log hcut).comp w hadd).pow m).div_const _).differentiableWithinAt
  have hreal (t : ℝ) (ht : |t| < 1) : F t = G t := by
    have h := (Complex.ofRealCLM.hasSum (hasSum_signedStirlingFirst_div_factorial m ht)).tsum_eq
    simpa only [F, G, c, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_natCast,
      Complex.ofReal_log (by linarith [neg_abs_le t] : 0 ≤ 1 + t),
      Complex.ofReal_add, Complex.ofReal_one, mul_div_right_comm] using h
  let seq (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) + 1 : ℝ)
  have hseq : Tendsto seq atTop (𝓝 0) := by
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
  have hacc : (0 : ℂ) ∈ closure ({w | F w = G w} \ {0}) := by
    refine mem_closure_of_tendsto (Complex.continuous_ofReal.continuousAt.tendsto.comp hseq) ?_
    refine Eventually.of_forall fun n => ⟨hreal _ ?_, ?_⟩
    · have hpos : 0 < seq n := by dsimp [seq]; positivity
      rw [abs_of_pos hpos]
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact (div_lt_one (by positivity : (0 : ℝ) < ↑(n + 1 : ℕ) + 1)).mpr (by linarith)
    · have hpos : 0 < seq n := by dsimp [seq]; positivity
      exact fun h => hpos.ne' ((Complex.ofReal_eq_zero).mp (Set.mem_singleton_iff.mp h))
  have heq := hball.analyticOnNhd.eqOn_of_preconnected_of_mem_closure hG
    (convex_eball (0 : ℂ) 1).isPreconnected (Metric.mem_eball_self zero_lt_one) hacc
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hz
  have h : HasSum (fun n => c n * z ^ n) (F z) := (hs z hz).of_norm.hasSum
  rw [heq hz'] at h
  simpa only [c, G, mul_div_right_comm] using h

/-- The entire second-kind exponential generating series, Temme (1.31). -/
theorem hasSum_stirlingSecond_complex (m : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => (n.stirlingSecond m : ℂ) * z ^ n / n.factorial)
      ((exp z - 1) ^ m / m.factorial) := by
  have hc (n : ℕ) : (n.stirlingSecond m : ℂ) = (1 / m.factorial) *
      ∑ j ∈ range (m + 1), (-1 : ℂ) ^ (m - j) * (m.choose j : ℂ) * (j : ℂ) ^ n := by
    have h := congrArg (Rat.cast : ℚ → ℂ) (stirlingSecond_eq_sum n m)
    push_cast at h
    exact h
  have hs := hasSum_sum (s := range (m + 1)) fun j _ =>
    (NormedSpace.expSeries_div_hasSum_exp ((j : ℂ) * z)).mul_left
      ((1 / m.factorial : ℂ) * ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)))
  have hv : ∑ j ∈ range (m + 1), (1 / m.factorial : ℂ) *
      ((-1 : ℂ) ^ (m - j) * (m.choose j : ℂ)) * NormedSpace.exp ((j : ℂ) * z) =
      (exp z - 1) ^ m / m.factorial := by
    rw [sub_eq_add_neg, add_pow, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_nat_mul]
    ring
  rw [hv] at hs
  convert hs using 1
  funext n
  rw [hc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

end DLMF.Combinatorics
