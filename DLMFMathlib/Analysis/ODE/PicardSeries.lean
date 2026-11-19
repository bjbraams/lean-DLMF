/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Picard series for a complex second-order normal equation

Kristensson, *Second Order Differential Equations*, Chapter 2, Theorem 2.2 and
Lemmas 2.3–2.6, pp. 7–9. The kernel is integrated along the straight segment
from the initial point to the argument. This file records the construction and
its quantitative majorants, not merely abstract ordinary-point existence. The exact
segment-kernel derivatives follow from the weighted Euler identities with exponents
zero and one in `DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive`. The factorial
majorant gives uniform convergence, and Mathlib's locally uniform holomorphic limit and
derivative theorems identify the sum, its initial jet, and its second-order equation.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace Complex.PicardSeries

/-- Kristensson, §2.2, pp. 7–9: the successive Picard terms for `u″+q u=0`,
with `u₀(z)=a₀+a₁(z-b)` and `u_{n+1}(z)=∫_[b,z](ζ-z)q(ζ)u_n(ζ)dζ`.
The displayed real integral parametrizes that complex segment. -/
def term (q : ℂ → ℂ) (b a₀ a₁ : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun z => a₀ + a₁ * (z - b)
  | n + 1 => fun z => (z - b) ^ 2 * ∫ s : ℝ in 0..1,
      ((s : ℂ) - 1) * q (b + s * (z - b)) * term q b a₀ a₁ n (b + s * (z - b))

/-- The initial affine Picard term, Kristensson, §2.2. -/
@[simp] theorem term_zero (q : ℂ → ℂ) (b a₀ a₁ z : ℂ) :
    term q b a₀ a₁ 0 z = a₀ + a₁ * (z - b) := rfl

/-- The segment-integral recursion for the Picard terms, Kristensson, §2.2. -/
theorem term_add_one (q : ℂ → ℂ) (b a₀ a₁ : ℂ) (n : ℕ) (z : ℂ) :
    term q b a₀ a₁ (n + 1) z = (z - b) ^ 2 * ∫ s : ℝ in 0..1,
      ((s : ℂ) - 1) * q (b + s * (z - b)) * term q b a₀ a₁ n (b + s * (z - b)) := rfl

/-- Every positive-order Picard term vanishes at the initial point,
Kristensson, Lemmas 2.3–2.4. -/
@[simp] theorem term_add_one_initial (q : ℂ → ℂ) (b a₀ a₁ : ℂ) (n : ℕ) :
    term q b a₀ a₁ (n + 1) b = 0 := by simp [term]

-- Retain the original analytic-disc and positive-radius hypotheses of this public API.
set_option linter.unusedVariables false in
/-- Kristensson, Lemmas 2.3–2.4, pp. 7–8: the factorial Picard majorant on
a closed disc. Both majorant constants are nonnegative. -/
theorem norm_term_le {q : ℂ → ℂ} {b a₀ a₁ : ℂ} {r M μ : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hμ : 0 ≤ μ)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall b r))
    (hbound : ∀ z ∈ Metric.closedBall b r, ‖q z‖ ≤ M)
    (hinit : ∀ z ∈ Metric.closedBall b r, ‖a₀ + a₁ * (z - b)‖ ≤ μ)
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall b r) :
    ‖term q b a₀ a₁ n z‖ ≤ μ * M ^ n * ‖z - b‖ ^ (2 * n) / n.factorial := by
  induction n generalizing z with
  | zero => simpa only [term_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, Nat.mul_zero] using hinit z hz
  | succ n ih =>
    let A := μ * M ^ (n + 1) * ‖z - b‖ ^ (2 * n) / n.factorial
    have hA : 0 ≤ A := by positivity
    have hpath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        b + s * (z - b) ∈ Metric.closedBall b r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
    have hmajorant (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        ‖((s : ℂ) - 1) * q (b + s * (z - b)) *
          term q b a₀ a₁ n (b + s * (z - b))‖ ≤ A * s ^ n := by
      have hpref : ‖(s : ℂ) - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hs.1]
      have hnorm : ‖b + s * (z - b) - b‖ = s * ‖z - b‖ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
      calc
        _ = ‖(s : ℂ) - 1‖ * ‖q (b + s * (z - b))‖ *
            ‖term q b a₀ a₁ n (b + s * (z - b))‖ := by rw [norm_mul, norm_mul]
        _ ≤ 1 * M * (μ * M ^ n * (s * ‖z - b‖) ^ (2 * n) / n.factorial) := by
          apply mul_le_mul
          · exact mul_le_mul hpref (hbound _ (hpath s hs)) (norm_nonneg _) zero_le_one
          · simpa only [hnorm] using ih (hpath s hs)
          · exact norm_nonneg _
          · positivity
        _ = A * s ^ (2 * n) := by dsimp only [A]; rw [mul_pow, pow_succ]; ring
        _ ≤ A * s ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hs.1 hs.2 (by omega)) hA
    have hi : IntervalIntegrable (fun s : ℝ => A * s ^ n) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    have hInt := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs => hmajorant s (Ioc_subset_Icc_self hs)) hi
    have hval : (∫ s : ℝ in 0..1, A * s ^ n) = A / (n + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_one_div]
    rw [hval] at hInt
    rw [term_add_one, norm_mul, norm_pow]
    calc
      _ ≤ ‖z - b‖ ^ 2 * (A / (n + 1)) :=
        mul_le_mul_of_nonneg_left hInt (sq_nonneg _)
      _ = _ := by
        dsimp only [A]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- Kristensson, Lemmas 2.3–2.5, pp. 7–9: each Picard term is analytic inside
the disc where its coefficient is analytic. -/
theorem analyticOnNhd_term {q : ℂ → ℂ} {b : ℂ} {r : ℝ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball b r)) (a₀ a₁ : ℂ) (n : ℕ) :
    AnalyticOnNhd ℂ (term q b a₀ a₁ n) (Metric.ball b r) := by
  induction n with
  | zero => exact fun z _ => analyticAt_const.add (analyticAt_const.mul
      (analyticAt_id.sub analyticAt_const))
  | succ n ih =>
    intro z hz
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz)
    let f := fun w : ℂ => q (b + w) * term q b a₀ a₁ n (b + w)
    have hmem {w : ℂ} (hw : w ∈ Metric.ball 0 r) : b + w ∈ Metric.ball b r := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun w hw =>
      ((hq _ (hmem hw)).comp (analyticAt_const.add analyticAt_id)).mul
        ((ih _ (hmem hw)).comp (analyticAt_const.add analyticAt_id))
    have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 r) :=
      (convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr)
    have hw : z - b ∈ Metric.ball 0 r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
    have h := (Complex.analyticOnNhd_sq_mul_integral_sub_one Metric.isOpen_ball hstar hf _ hw).comp
      (f := fun y : ℂ => y - b)
      (analyticAt_id.sub analyticAt_const)
    apply h.congr
    exact Eventually.of_forall fun y => by simp only [Function.comp_def, term_add_one, f, mul_assoc]

/-- Kristensson, Lemma 2.5, p. 8: differentiating a Picard term removes the
linear kernel, with the prescribed negative sign. -/
theorem deriv_term_add_one {q : ℂ → ℂ} {b a₀ a₁ z : ℂ} {r : ℝ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball b r)) (hz : z ∈ Metric.ball b r) (n : ℕ) :
    deriv (term q b a₀ a₁ (n + 1)) z =
      -(z - b) * ∫ s : ℝ in 0..1,
        q (b + s * (z - b)) * term q b a₀ a₁ n (b + s * (z - b)) := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz)
  let f := fun w : ℂ => q (b + w) * term q b a₀ a₁ n (b + w)
  have hmem {w : ℂ} (hw : w ∈ Metric.ball 0 r) : b + w ∈ Metric.ball b r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun w hw =>
    ((hq _ (hmem hw)).comp (analyticAt_const.add analyticAt_id)).mul
      ((analyticOnNhd_term hq a₀ a₁ n _ (hmem hw)).comp (analyticAt_const.add analyticAt_id))
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 r) :=
    (convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr)
  have hw : z - b ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
  have hd := (Complex.hasDerivAt_sq_mul_integral_sub_one Metric.isOpen_ball hstar hf hw).comp z
    ((hasDerivAt_id z).sub_const b)
  have he : term q b a₀ a₁ (n + 1) = fun x : ℂ => (x - b) ^ 2 *
      ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * (x - b)) := by
    funext x
    simp only [term_add_one, f, mul_assoc]
  rw [he]
  simpa only [Function.comp_def, mul_one, id_eq, f] using hd.deriv

/-- Kristensson, Lemma 2.5, p. 8: the second derivative of the next Picard
term is minus the coefficient times the current term. -/
theorem deriv_deriv_term_add_one {q : ℂ → ℂ} {b a₀ a₁ z : ℂ} {r : ℝ}
    (hq : AnalyticOnNhd ℂ q (Metric.ball b r)) (hz : z ∈ Metric.ball b r) (n : ℕ) :
    deriv (deriv (term q b a₀ a₁ (n + 1))) z = -q z * term q b a₀ a₁ n z := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz)
  let f := fun w : ℂ => q (b + w) * term q b a₀ a₁ n (b + w)
  let K := fun w : ℂ => w ^ 2 * ∫ s : ℝ in 0..1, ((s : ℂ) - 1) * f (s * w)
  have hmem {w : ℂ} (hw : w ∈ Metric.ball 0 r) : b + w ∈ Metric.ball b r := by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun w hw =>
    ((hq _ (hmem hw)).comp (analyticAt_const.add analyticAt_id)).mul
      ((analyticOnNhd_term hq a₀ a₁ n _ (hmem hw)).comp (analyticAt_const.add analyticAt_id))
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 r) :=
    (convex_ball (0 : ℂ) r).starConvex (Metric.mem_ball_self hr)
  have hK : AnalyticOnNhd ℂ K (Metric.ball 0 r) :=
    Complex.analyticOnNhd_sq_mul_integral_sub_one Metric.isOpen_ball hstar hf
  have hw : z - b ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
  have he : term q b a₀ a₁ (n + 1) = fun x : ℂ => K (x - b) := by
    funext x
    simp only [term_add_one, K, f, mul_assoc]
  have he₁ : deriv (term q b a₀ a₁ (n + 1)) =ᶠ[𝓝 z] (fun x => deriv K (x - b)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
    have hx' : x - b ∈ Metric.ball 0 r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx
    rw [he]
    simpa only [Function.comp_def, id_eq, mul_one] using
      (((hK _ hx').differentiableAt.hasDerivAt).comp x ((hasDerivAt_id x).sub_const b)).deriv
  have hd := ((hK _ hw).deriv.differentiableAt.hasDerivAt).comp z
    ((hasDerivAt_id z).sub_const b)
  have hd' : HasDerivAt (fun x => deriv K (x - b)) (-q z * term q b a₀ a₁ n z) z := by
    have hKd := Complex.deriv_deriv_sq_mul_integral_sub_one Metric.isOpen_ball hstar hf hw
    simpa only [Function.comp_def, id_eq, mul_one, K, hKd, f, add_sub_cancel_left,
      add_sub_cancel, neg_mul] using hd
  exact (hd'.congr_of_eventuallyEq he₁).deriv

/-- Kristensson, Theorem 2.2: the Picard series defining the analytic solution.
Its convergence and differential equation are asserted separately. -/
def solution (q : ℂ → ℂ) (b a₀ a₁ z : ℂ) : ℂ := ∑' n, term q b a₀ a₁ n z

/-- The series formula for the Picard solution, Kristensson, Theorem 2.2. -/
theorem solution_def (q : ℂ → ℂ) (b a₀ a₁ z : ℂ) :
    solution q b a₀ a₁ z = ∑' n, term q b a₀ a₁ n z := rfl

/-- Kristensson, Lemma 2.6 and Theorem 2.2, p. 9: uniform convergence of the
Picard series on a closed disc contained in the analytic coefficient domain. -/
theorem tendstoUniformlyOn_sum_range_term {q : ℂ → ℂ} {b : ℂ} {r : ℝ}
    (hr : 0 < r) (hq : AnalyticOnNhd ℂ q (Metric.closedBall b r)) (a₀ a₁ : ℂ) :
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term q b a₀ a₁ n z)
      (solution q b a₀ a₁) atTop (Metric.closedBall b r) := by
  obtain ⟨M, hMb⟩ := (isCompact_closedBall b r).exists_bound_of_continuousOn hq.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hMb b (Metric.mem_closedBall_self hr.le))
  have hc : ContinuousOn (fun z : ℂ => a₀ + a₁ * (z - b)) (Metric.closedBall b r) := by
    fun_prop
  obtain ⟨μ, hinit⟩ := (isCompact_closedBall b r).exists_bound_of_continuousOn hc
  have hμ : 0 ≤ μ := (norm_nonneg _).trans (hinit b (Metric.mem_closedBall_self hr.le))
  have hs : Summable (fun n : ℕ => μ * ((M * r ^ 2) ^ n / n.factorial)) :=
    (Real.summable_pow_div_factorial (M * r ^ 2)).mul_left μ
  apply tendstoUniformlyOn_tsum_nat hs
  intro n z hz
  calc
    _ ≤ μ * M ^ n * ‖z - b‖ ^ (2 * n) / n.factorial :=
      norm_term_le hr hM hμ hq hMb hinit n hz
    _ ≤ μ * M ^ n * r ^ (2 * n) / n.factorial := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- Kristensson, Theorem 2.2, p. 9: the summed Picard series is analytic and
satisfies the normal differential equation with the prescribed initial data. -/
theorem solution_properties {q : ℂ → ℂ} {b : ℂ} {r : ℝ}
    (hr : 0 < r) (hq : AnalyticOnNhd ℂ q (Metric.closedBall b r)) (a₀ a₁ : ℂ) :
    AnalyticOnNhd ℂ (solution q b a₀ a₁) (Metric.ball b r) ∧
      solution q b a₀ a₁ b = a₀ ∧ deriv (solution q b a₀ a₁) b = a₁ ∧
      ∀ z ∈ Metric.ball b r,
        deriv (deriv (solution q b a₀ a₁)) z + q z * solution q b a₀ a₁ z = 0 := by
  let P := fun N z => ∑ n ∈ Finset.range N, term q b a₀ a₁ n z
  have hqo := hq.mono Metric.ball_subset_closedBall
  have hP (N : ℕ) : AnalyticOnNhd ℂ (P N) (Metric.ball b r) := fun z hz =>
    Finset.analyticAt_fun_sum _ (fun n _ => analyticOnNhd_term hqo a₀ a₁ n z hz)
  have hconv : TendstoLocallyUniformlyOn P (solution q b a₀ a₁) atTop (Metric.ball b r) :=
    ((tendstoUniformlyOn_sum_range_term hr hq a₀ a₁).mono
      Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hPD : ∀ᶠ N in atTop, DifferentiableOn ℂ (P N) (Metric.ball b r) :=
    Eventually.of_forall fun N => (hP N).differentiableOn
  have hA := (hconv.differentiableOn hPD Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  have hconvD := hconv.deriv hPD Metric.isOpen_ball
  have hPD₂ : ∀ᶠ N in atTop, DifferentiableOn ℂ (deriv (P N)) (Metric.ball b r) :=
    Eventually.of_forall fun N => (hP N).deriv.differentiableOn
  have hconvDD := hconvD.deriv hPD₂ Metric.isOpen_ball
  have hb : b ∈ Metric.ball b r := Metric.mem_ball_self hr
  have hdP (N : ℕ) (z : ℂ) (hz : z ∈ Metric.ball b r) :
      deriv (P N) z = ∑ n ∈ Finset.range N, deriv (term q b a₀ a₁ n) z :=
    deriv_fun_sum (fun n _ => (analyticOnNhd_term hqo a₀ a₁ n z hz).differentiableAt)
  have hddP (N : ℕ) (z : ℂ) (hz : z ∈ Metric.ball b r) :
      deriv (deriv (P N)) z =
        ∑ n ∈ Finset.range N, deriv (deriv (term q b a₀ a₁ n)) z := by
    have he : deriv (P N) =ᶠ[𝓝 z]
        (fun w => ∑ n ∈ Finset.range N, deriv (term q b a₀ a₁ n) w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hdP N w hw
    rw [he.deriv_eq]
    exact deriv_fun_sum (fun n _ => (analyticOnNhd_term hqo a₀ a₁ n z hz).deriv.differentiableAt)
  have hd₀ : deriv (term q b a₀ a₁ 0) = fun _ => a₁ := by
    funext z
    simpa only [term, Pi.add_def, id_eq, mul_one, zero_add] using
      ((hasDerivAt_const z a₀).add (((hasDerivAt_id z).sub_const b).const_mul a₁)).deriv
  have hP₀ (N : ℕ) : P (N + 1) b = a₀ := by
    dsimp only [P]
    rw [Finset.sum_range_succ']
    simp only [term_add_one_initial, Finset.sum_const_zero, term_zero, sub_self,
      mul_zero, add_zero, zero_add]
  have hP₁ (N : ℕ) : deriv (P (N + 1)) b = a₁ := by
    rw [hdP (N + 1) b hb, Finset.sum_range_succ']
    simp only [deriv_term_add_one hqo hb, sub_self, neg_zero, zero_mul, Finset.sum_const_zero,
      hd₀, zero_add]
  have hsol₀ : solution q b a₀ a₁ b = a₀ := by
    have h := (hconv.tendsto_at hb).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun N => (hP₀ N).symm))
  have hsol₁ : deriv (solution q b a₀ a₁) b = a₁ := by
    have h := (hconvD.tendsto_at hb).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun N => (hP₁ N).symm))
  refine ⟨hA, hsol₀, hsol₁, fun z hz => ?_⟩
  have hrec (N : ℕ) : deriv (deriv (P (N + 1))) z = -q z * P N z := by
    rw [hddP (N + 1) z hz, Finset.sum_range_succ']
    simp only [deriv_deriv_term_add_one hqo hz, hd₀, deriv_const, add_zero, ← Finset.mul_sum]
    rfl
  have hleft := (hconvDD.tendsto_at hz).comp (tendsto_add_atTop_nat 1)
  have hright := (hconv.tendsto_at hz).const_mul (-q z)
  have heq : deriv (deriv (solution q b a₀ a₁)) z = -q z * solution q b a₀ a₁ z :=
    tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun N => (hrec N).symm))
  rw [heq]
  ring

end Complex.PicardSeries
