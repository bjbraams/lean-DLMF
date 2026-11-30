/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.BernoulliEuler.Basic.ComplexOrder
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Analytic.Basic

import DLMF.BernoulliEuler.Generalizations.DegenerateAndCharacter
import DLMFMathlib.Analysis.Analytic.ScalarSeries
import DLMFMathlib.Analysis.Complex.ScalarSeries
import TauCeti.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Real.Pi.Bounds
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMFMathlib.Analysis.Complex.ExponentialParameter
import TauCeti.Analysis.Complex.SlitPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.TaylorSeries
import DLMF.BernoulliEuler.Basic.GeneratingFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Generating functions for complex-order Bernoulli and Euler polynomials

Temme, *Special Functions* (1996), §§1.1 and 1.3, (1.1)–(1.3), (1.24).
Natural orders agree with the rational higher-order polynomial families after scalar extension.
Analytic logarithms are normalized at zero on the full disk of convergence.
The Bernoulli series uses the full-disk Nörlund series and its Cauchy product with the exponential.
For Euler polynomials, the principal logarithm of `2/(exp t+1)` is analytic on `|Im t| < π`.
Mathlib’s Taylor-series API, polynomial dependence of exponential derivatives on the order,
and the prescribed-radius scalar-series API identify every complex-order coefficient.
Reflection about the half-order follows from TauCeti’s uniqueness of normalized holomorphic
logarithms and Mathlib’s uniqueness of scalar power-series coefficients.

## Main results

* `bernoulliPolynomial_natCast`: natural orders agree with the existing Bernoulli polynomials of
  higher order, Temme §1.1.
* `eulerPolynomial_natCast`: natural orders agree with the existing Euler polynomials of higher
  order, Temme §1.3.
* `exists_bernoulli_generating_log`: the full-disk complex-order Bernoulli generating function with
  its normalized analytic logarithm, Temme (1.1)–(1.3).
* `exists_euler_generating_log`: the principal logarithm of Euler’s generating kernel, analytic on
  `|Im z| < π` and normalized to vanish at zero.
* `bernoulliPolynomial_eval_sub`: reflection of the normalized Bernoulli generating kernel.
* `bernoulliPolynomial_eval_half_eq_zero`: odd complex-order Bernoulli polynomials vanish at the
  half-order.
-/

public noncomputable section
open Complex Polynomial Finset Filter
open scoped Nat Real Topology
namespace DLMF.BernoulliEuler.ComplexOrder

/-- Natural orders agree with the existing Bernoulli polynomials of higher order,
Temme §1.1. -/
theorem bernoulliPolynomial_natCast (ell n : ℕ) :
    bernoulliPolynomial ell n = (bernoulliOrder ell n).map (algebraMap ℚ ℂ) := by
  simp [bernoulliPolynomial, bernoulliOrder, bernoulliNumberOrder, Polynomial.map_sum]

/-- Natural orders agree with the existing Euler polynomials of higher order,
Temme §1.3. -/
theorem eulerPolynomial_natCast (ell n : ℕ) :
    eulerPolynomial ell n = (eulerOrder ell n).map (algebraMap ℚ ℂ) := by
  simp [eulerPolynomial, eulerOrder, eulerNumberOrder, Polynomial.map_sum, mul_assoc]

/-- The full-disk complex-order Bernoulli generating function with its normalized
analytic logarithm, Temme (1.1)–(1.3). -/
theorem exists_bernoulli_generating_log :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.ball 0 (2 * Real.pi)) ∧ L 0 = 0 ∧
      (∀ t ∈ Metric.ball 0 (2 * Real.pi),
        exp (L t) = if t = 0 then 1 else t / (exp t - 1)) ∧
      ∀ σ x : ℂ, ∀ t ∈ Metric.ball 0 (2 * Real.pi),
        HasSum (fun n : ℕ => (bernoulliPolynomial σ n).eval x * t ^ n / n.factorial)
          (exp (x * t + σ * L t)) := by
  obtain ⟨hL, hL0, he, hs⟩ := bernoulliGenFunLog_spec
  refine ⟨bernoulliGenFunLog, hL, hL0, he, ?_⟩
  intro σ x t ht
  have h := hs σ t ht
  have hprod := hasSum_binomialConv_mul_exp (w := x) h.summable.norm h
  rw [← Complex.exp_add, add_comm (σ * bernoulliGenFunLog t) (x * t)] at hprod
  simpa only [bernoulliPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.aeval_def] using hprod

/-- The principal logarithm of Euler’s generating kernel, analytic on `|Im z| < π`
and normalized to vanish at zero. -/
private def eulerGeneratingLog (z : ℂ) : ℂ := log (2 / (exp z + 1))

/-- Euler’s generating kernel stays in the principal slit plane on `|Im z| < π`. -/
private theorem eulerKernel_mem_slitPlane {z : ℂ} (hz : |z.im| < Real.pi) :
    2 / (exp z + 1) ∈ slitPlane := by
  have harg : arg (exp z) = z.im := by
    rw [← log_im, log_exp (abs_lt.mp hz).1 (abs_lt.mp hz).2.le]
  have he : exp z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨by rw [harg]; exact (abs_lt.mp hz).2.ne, exp_ne_zero _⟩
  have hden : exp z + 1 ∈ slitPlane := by
    simpa only [ofReal_one, add_comm] using
      (TauCeti.ofReal_add_mem_slitPlane he (show (0 : ℝ) ≤ 1 by norm_num))
  simpa only [div_eq_mul_inv, ofReal_ofNat] using
    (TauCeti.ofReal_mul_mem_slitPlane (c := 2) (by norm_num) (inv_mem_slitPlane hden))

/-- The normalized Euler generating logarithm is analytic on the principal strip. -/
private theorem analyticAt_eulerGeneratingLog {z : ℂ} (hz : |z.im| < Real.pi) :
    AnalyticAt ℂ eulerGeneratingLog z := by
  have hden : exp z + 1 ≠ 0 := by
    intro h
    have hh := slitPlane_ne_zero (eulerKernel_mem_slitPlane hz)
    simp [h] at hh
  have hK : AnalyticAt ℂ (fun w : ℂ => 2 / (exp w + 1)) z :=
    analyticAt_const.div (analyticAt_id.cexp.add analyticAt_const) hden
  exact hK.clog (eulerKernel_mem_slitPlane hz)

/-- The normalized Euler generating logarithm vanishes at zero. -/
private theorem eulerGeneratingLog_zero : eulerGeneratingLog 0 = 0 := by
  norm_num [eulerGeneratingLog]

/-- The Euler generating logarithm is analytic throughout the disk of radius `π`. -/
private theorem analyticOnNhd_eulerGeneratingLog :
    AnalyticOnNhd ℂ eulerGeneratingLog (Metric.ball 0 Real.pi) := by
  intro z hz
  exact analyticAt_eulerGeneratingLog
    ((abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))

/-- Exponentiating the normalized Euler logarithm recovers its generating kernel. -/
private theorem exp_eulerGeneratingLog {z : ℂ} (hz : |z.im| < Real.pi) :
    exp (eulerGeneratingLog z) = 2 / (exp z + 1) :=
  exp_log (slitPlane_ne_zero (eulerKernel_mem_slitPlane hz))

/-- At natural order, the Euler generating logarithm has the prescribed higher-order
Euler derivatives at zero. -/
private theorem iteratedDeriv_exp_natCast_mul_eulerGeneratingLog_zero (ell n : ℕ) :
    iteratedDeriv n (fun z => exp ((ell : ℂ) * eulerGeneratingLog z)) 0 =
      (eulerNumberOrder ell n : ℂ) := by
  let c : ℕ → ℂ := fun k => (eulerNumberOrder ell k : ℂ) / (k.factorial : ℂ)
  have h0 (k : ℕ) : aeval (0 : ℂ) (eulerOrder ell k) = (eulerNumberOrder ell k : ℂ) := by
    rw [show (0 : ℂ) = algebraMap ℚ ℂ 0 by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval, eulerOrder_eval_zero]
    rfl
  have hs (z : ℂ) (hz : ‖z‖ < Real.pi) :
      HasSum (fun k => c k * z ^ k) ((2 / (exp z + 1)) ^ ell) := by
    have h := hasSum_eulerOrder ell 0 hz
    simp only [zero_mul, exp_zero, mul_one, h0] at h
    exact h.congr_fun fun k => by dsimp only [c]; ring
  have hp0 := FormalMultilinearSeries.hasFPowerSeriesOnBall_tsum_mul_pow_of_summable_norm
    (a := c) (R := Real.pi) Real.pi_pos (fun r hr hrπ => by
      have hrn : ‖(r : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr]
      have hh := (hs (r : ℂ) (by rwa [hrn])).summable.norm
      simpa only [norm_mul, norm_pow, hrn] using hh)
  have hp : HasFPowerSeriesOnBall (fun z : ℂ => (2 / (exp z + 1)) ^ ell)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal Real.pi) := by
    refine hp0.congr ?_
    intro z hz
    exact (hs z (by simpa only [Metric.eball_ofReal, mem_ball_zero_iff] using hz)).tsum_eq
  have hev : (fun z => exp ((ell : ℂ) * eulerGeneratingLog z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (2 / (exp z + 1)) ^ ell) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
    rw [exp_nat_mul, exp_eulerGeneratingLog
      ((abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 n,
    FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [one_pow, smul_eq_mul, mul_one, nsmul_eq_mul, c]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Polynomial dependence on the order identifies every Euler generating derivative
at zero, including all exceptional complex orders. -/
private theorem iteratedDeriv_exp_mul_eulerGeneratingLog_zero (σ : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => exp (σ * eulerGeneratingLog z)) 0 =
      (n.factorial : ℂ) *
        (binomialSeriesCoeff (eulerPowerSeries - 1) n).eval₂ (algebraMap ℚ ℂ) σ := by
  have hL := analyticOnNhd_eulerGeneratingLog 0
    (Metric.mem_ball_self Real.pi_pos)
  obtain ⟨P, _, hP⟩ := hL.exists_polynomial_iteratedDeriv_cexp_mul n
  have h0 (y : ℂ) : iteratedDeriv n (fun z => exp (y * eulerGeneratingLog z)) 0 =
      P.eval y := by
    simpa only [eulerGeneratingLog_zero, mul_zero, exp_zero, mul_one] using hP y
  let Q : Polynomial ℚ := C (n.factorial : ℚ) * binomialSeriesCoeff (eulerPowerSeries - 1) n
  have hQ : P = Q.map (algebraMap ℚ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun ell : ℕ => (ell : ℂ))
      Nat.cast_injective fun ell => ?_
    simp only [Set.mem_ofPred_eq]
    rw [← h0, iteratedDeriv_exp_natCast_mul_eulerGeneratingLog_zero, eval_map_algebraMap,
      show (ell : ℂ) = algebraMap ℚ ℂ ell by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    simp [Q, eulerNumberOrder]
  rw [h0, hQ, eval_map_algebraMap]
  simp [Q, Polynomial.aeval_def]

/-- The Euler coefficient series converges to the normalized exponential on the full disk. -/
private theorem hasSum_exp_mul_eulerGeneratingLog (σ : ℂ) {t : ℂ}
    (ht : t ∈ Metric.ball 0 Real.pi) :
    HasSum (fun n : ℕ => (n.factorial : ℂ) *
      (binomialSeriesCoeff (eulerPowerSeries - 1) n).eval₂ (algebraMap ℚ ℂ) σ *
        t ^ n / n.factorial) (exp (σ * eulerGeneratingLog t)) := by
  have hd : DifferentiableOn ℂ (fun z => exp (σ * eulerGeneratingLog z))
      (Metric.ball 0 Real.pi) := fun z hz =>
    ((analyticOnNhd_eulerGeneratingLog z hz).differentiableAt.const_mul σ)
      |>.cexp.differentiableWithinAt
  have hs := Complex.hasSum_taylorSeries_on_ball hd ht
  simp only [sub_zero, iteratedDeriv_exp_mul_eulerGeneratingLog_zero, smul_eq_mul] at hs
  exact hs.congr_fun fun n => by ring

/-- The full-disk complex-order Euler generating function with its normalized
analytic logarithm, Temme (1.24). -/
theorem exists_euler_generating_log :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.ball 0 Real.pi) ∧ L 0 = 0 ∧
      (∀ t ∈ Metric.ball 0 Real.pi, exp (L t) = 2 / (exp t + 1)) ∧
      ∀ σ x : ℂ, ∀ t ∈ Metric.ball 0 Real.pi,
        HasSum (fun n : ℕ => (eulerPolynomial σ n).eval x * t ^ n / n.factorial)
          (exp (x * t + σ * L t)) := by
  refine ⟨eulerGeneratingLog, analyticOnNhd_eulerGeneratingLog,
    eulerGeneratingLog_zero, ?_, ?_⟩
  · intro t ht
    exact exp_eulerGeneratingLog
      ((abs_im_le_norm t).trans_lt (mem_ball_zero_iff.mp ht))
  · intro σ x t ht
    have h := hasSum_exp_mul_eulerGeneratingLog σ ht
    have hp := hasSum_binomialConv_mul_exp (w := x) h.summable.norm h
    rw [← Complex.exp_add, add_comm (σ * eulerGeneratingLog t) (x * t)] at hp
    simpa only [eulerPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.aeval_def,
      mul_assoc] using hp

/-- Reflection of the normalized Bernoulli generating kernel. -/
private theorem bernoulliKernel_neg (z : ℂ) :
    (if -z = 0 then 1 else -z / (exp (-z) - 1)) =
      exp z * (if z = 0 then 1 else z / (exp z - 1)) := by
  by_cases hz : z = 0
  · simp [hz]
  simp only [neg_eq_zero, hz, ↓reduceIte, exp_neg]
  by_cases he : exp z = 1
  · simp [he]
  field_simp [exp_ne_zero, he]
  ring

/-- Reflection of every normalized Bernoulli logarithm on its full disk. -/
private theorem bernoulliLog_neg {L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (Metric.ball 0 (2 * Real.pi))) (hL0 : L 0 = 0)
    (he : ∀ z ∈ Metric.ball 0 (2 * Real.pi),
      exp (L z) = if z = 0 then 1 else z / (exp z - 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 (2 * Real.pi)) : L (-z) = L z + z := by
  have hm {w : ℂ} (hw : w ∈ Metric.ball 0 (2 * Real.pi)) :
      -w ∈ Metric.ball 0 (2 * Real.pi) := by simpa only [mem_ball_zero_iff, norm_neg] using hw
  have hd₁ : DifferentiableOn ℂ (fun w => L (-w)) (Metric.ball 0 (2 * Real.pi)) := by
    intro w hw
    exact ((hL (-w) (hm hw)).differentiableAt.comp w differentiableAt_id.neg).differentiableWithinAt
  have hd₂ : DifferentiableOn ℂ (fun w => L w + w) (Metric.ball 0 (2 * Real.pi)) :=
    hL.differentiableOn.add differentiableOn_id
  have he₁ : Set.EqOn (exp ∘ fun w => L (-w))
      (fun w => exp w * (if w = 0 then 1 else w / (exp w - 1)))
      (Metric.ball 0 (2 * Real.pi)) := by
    intro w hw
    rw [Function.comp_apply, he (-w) (hm hw), bernoulliKernel_neg]
  have he₂ : Set.EqOn (exp ∘ fun w => L w + w)
      (fun w => exp w * (if w = 0 then 1 else w / (exp w - 1)))
      (Metric.ball 0 (2 * Real.pi)) := by
    intro w hw
    rw [Function.comp_apply, exp_add, he w hw, mul_comm]
  exact TauCeti.eqOn_of_eqOn_exp_comp Metric.isOpen_ball (convex_ball (0 : ℂ) _).isPreconnected
    hd₁ hd₂ he₁ he₂ (Metric.mem_ball_self (by positivity)) (by simp [hL0]) hz

/-- Complex-order Bernoulli polynomials satisfy reflection about the half-order. -/
theorem bernoulliPolynomial_eval_sub (σ x : ℂ) (n : ℕ) :
    (bernoulliPolynomial σ n).eval (σ - x) = (-1 : ℂ) ^ n *
      (bernoulliPolynomial σ n).eval x := by
  obtain ⟨L, hL, hL0, he, hs⟩ := exists_bernoulli_generating_log
  let c : ℕ → ℂ := fun k => (bernoulliPolynomial σ k).eval (σ - x) / k.factorial
  let d : ℕ → ℂ := fun k => (-1 : ℂ) ^ k *
    (bernoulliPolynomial σ k).eval x / k.factorial
  have hcd : c = d := by
    apply Complex.powerSeries_coefficients_unique (f := fun z => exp ((σ - x) * z + σ * L z))
    · intro z hz
      have hb : z ∈ Metric.ball 0 (2 * Real.pi) := by
        rw [mem_ball_zero_iff]; linarith [Real.pi_gt_three]
      exact (hs σ (σ - x) z hb).congr_fun fun k => by dsimp only [c]; ring
    · intro z hz
      have hb : z ∈ Metric.ball 0 (2 * Real.pi) := by
        rw [mem_ball_zero_iff]; linarith [Real.pi_gt_three]
      have hmb : -z ∈ Metric.ball 0 (2 * Real.pi) := by
        simpa only [mem_ball_zero_iff, norm_neg] using hb
      have h := hs σ x (-z) hmb
      rw [bernoulliLog_neg hL hL0 he hb] at h
      have hex : x * -z + σ * (L z + z) = (σ - x) * z + σ * L z := by ring
      rw [hex] at h
      exact h.congr_fun fun k => by
        dsimp only [d]
        rw [neg_pow]
        ring
  have h := congr_fun hcd n
  dsimp only [c, d] at h
  exact (div_left_inj₀ (by exact_mod_cast Nat.factorial_ne_zero n)).mp h

/-- Odd complex-order Bernoulli polynomials vanish at the half-order. -/
theorem bernoulliPolynomial_eval_half_eq_zero (σ : ℂ) {n : ℕ} (hn : Odd n) :
    (bernoulliPolynomial σ n).eval (σ / 2) = 0 := by
  have h := bernoulliPolynomial_eval_sub σ (σ / 2) n
  rw [show σ - σ / 2 = σ / 2 by ring, hn.neg_one_pow] at h
  linear_combination (norm := ring_nf) (1 / 2 : ℂ) * h

end DLMF.BernoulliEuler.ComplexOrder
