/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Heun.JacobiExpansion.RecurrenceCoefficients
import DLMF.Heun.Basic.Equation
import DLMF.Hypergeometric.Basic.GaussEquation
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Algebra

/-!
# Coefficient comparison in the Jacobi expansion of Heun's equation

Complex Jacobi orthogonality isolates each row of the tridiagonal Heun operator. In the
converse direction, the Jacobi differential equation controls the terms left at the upper
end of a finite expansion, even on a component disjoint from the orthogonality interval.
-/

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology BigOperators Real Interval

namespace DLMF.Heun.JacobiExpansion
open DLMF.Hypergeometric DLMF.OrthogonalPolynomials

/-- A complex number with positive real part avoids the nonpositive integers. -/
private theorem not_neg_nat_of_re_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    c ≠ -(n : ℂ) := by
  intro h
  have H := congrArg Complex.re h
  simp only [neg_re, natCast_re] at H
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Eigenvalue parameter of the shifted Jacobi differential equation. -/
private def jacobiLambda (c d : ℂ) (n : ℕ) : ℂ := n * (n + c + d - 1)

/-- Each shifted Jacobi basis polynomial solves the Jacobi equation. -/
private theorem jacobiBasis_ode {c d : ℂ} (hc : 0 < c.re) (n : ℕ) (z : ℂ) :
    z * (1 - z) * deriv (deriv (jacobiBasis c d n)) z +
      (c - (c + d) * z) * deriv (jacobiBasis c d n) z +
      jacobiLambda c d n * jacobiBasis c d n z = 0 := by
  let F := jacobiBasis c d n
  let G (z : ℂ) := z * (1 - z) * deriv (deriv F) z +
    (c - (c + d) * z) * deriv F z + jacobiLambda c d n * F z
  have hF (z : ℂ) : AnalyticAt ℂ F z := analyticOnNhd_jacobiBasis c d n z (mem_univ z)
  have hG : AnalyticOnNhd ℂ G univ := by
    intro w _
    have h₁ : AnalyticAt ℂ (fun z : ℂ => z * (1 - z)) w := by fun_prop
    have h₂ : AnalyticAt ℂ (fun z : ℂ => c - (c + d) * z) w := by fun_prop
    exact ((h₁.mul (hF w).deriv.deriv).add (h₂.mul (hF w).deriv)).add (analyticAt_const.mul (hF w))
  have hl : G =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
    have H := ordinaryHypergeometric_ode (a := -(n : ℂ)) (b := n + c + d - 1)
      (z := w) (not_neg_nat_of_re_pos hc) (mem_ball_zero_iff.mp hw)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at H
    change w * (1 - w) * deriv (deriv F) w + (c - (-(n : ℂ) + (n + c + d - 1) + 1) * w) *
      deriv F w - -(n : ℂ) * (n + c + d - 1) * F w = 0 at H
    change G w = 0
    dsimp only [G, jacobiLambda]
    linear_combination H
  exact hG.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
    isPreconnected_univ (mem_univ 0) hl (mem_univ z)

/-- Complex Jacobi weight on the unit interval. -/
private def jacobiWeight (c d : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (c - 1) * (1 - (t : ℂ)) ^ (d - 1)

/-- Positive real parts of the parameters make the Jacobi weight integrable. -/
private theorem jacobiWeight_intervalIntegrable {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re) :
    IntervalIntegrable (jacobiWeight c d) volume 0 1 :=
  betaIntegral_convergent hc hd

/-- The Jacobi basis restricted to the real line is continuous. -/
private theorem continuous_jacobiBasis_ofReal (c d : ℂ) (n : ℕ) :
    Continuous fun t : ℝ => jacobiBasis c d n t :=
  (continuous_iff_continuousAt.mpr fun w =>
    (analyticOnNhd_jacobiBasis c d n w (mem_univ w)).continuousAt).comp continuous_ofReal

/-- Distinct Jacobi modes are orthogonal for the bilinear weighted pairing. -/
private theorem jacobiBasis_orthogonal {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re)
    {m n : ℕ} (hmn : m ≠ n) :
    (∫ t in (0 : ℝ)..1, jacobiWeight c d t * jacobiBasis c d n t * jacobiBasis c d m t) = 0 := by
  let F := jacobiBasis c d
  let L := jacobiLambda c d
  let w := jacobiWeight c d
  let p (t : ℝ) := (t : ℂ) ^ c * (1 - (t : ℂ)) ^ d
  let H (t : ℝ) := p t * (deriv (F n) t * F m t - F n t * deriv (F m) t)
  have hF (k : ℕ) (z : ℂ) : AnalyticAt ℂ (F k) z :=
    analyticOnNhd_jacobiBasis c d k z (mem_univ z)
  have hFc (k : ℕ) : Continuous (fun t : ℝ => F k t) := continuous_jacobiBasis_ofReal c d k
  have hFdc (k : ℕ) : Continuous (fun t : ℝ => deriv (F k) t) :=
    (continuous_iff_continuousAt.mpr fun z => (hF k z).deriv.continuousAt).comp continuous_ofReal
  have hpcont : ContinuousOn p (Icc 0 1) := by
    intro t ht
    apply ContinuousWithinAt.mul
    · exact ((continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using ht.1)) hc).comp
        continuous_ofReal.continuousAt).continuousWithinAt
    · exact ((continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith [ht.2])) hd).comp
        (show ContinuousAt (fun u : ℝ => 1 - (u : ℂ)) t by fun_prop)).continuousWithinAt
  have hHcont : ContinuousOn H (Icc 0 1) :=
    hpcont.mul (((hFdc n).continuousOn.mul (hFc m).continuousOn).sub
      ((hFc n).continuousOn.mul (hFdc m).continuousOn))
  have hw : IntervalIntegrable w volume 0 1 := jacobiWeight_intervalIntegrable hc hd
  have hI : IntervalIntegrable (fun t : ℝ => w t * F n t * F m t) volume 0 1 :=
    (hw.mul_continuousOn (hFc n).continuousOn).mul_continuousOn (hFc m).continuousOn
  have hdH (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt H ((L m - L n) * (w t * F n t * F m t)) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hspos : 0 < 1 - t := sub_pos.mpr ht.2
    have hs0 : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    have htSlit : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht.1
    have hsSlit : 1 - (t : ℂ) ∈ slitPlane := Or.inl (by simp; linarith [ht.2])
    have he (v b : ℂ) (hv : v ≠ 0) : v ^ b = v ^ (b - 1) * v := by
      conv_lhs => rw [show b = (b - 1) + 1 by ring, cpow_add _ _ hv, cpow_one]
    have hp : p t = w t * (t : ℂ) * (1 - (t : ℂ)) := by
      dsimp only [p, w, jacobiWeight]
      nth_rw 1 [he _ _ ht0, he (1 - (t : ℂ)) d hs0]
      ring
    have hdp : HasDerivAt p (w t * (c - (c + d) * t)) t := by
      have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := c) htSlit).mul
        (((hasDerivAt_const (t : ℂ) 1).sub (hasDerivAt_id (t : ℂ))).cpow_const (c := d) hsSlit)
      convert! h.comp_ofReal using 1
      simp only [id_eq, Pi.sub_apply, zero_sub, mul_one]
      rw [he (1 - (t : ℂ)) d hs0, he (t : ℂ) c ht0]
      dsimp only [w, jacobiWeight]
      ring
    have hdf (k : ℕ) := (hF k (t : ℂ)).differentiableAt.hasDerivAt.comp_ofReal
    have hddf (k : ℕ) := (hF k (t : ℂ)).deriv.differentiableAt.hasDerivAt.comp_ofReal
    have h := hdp.mul (((hddf n).mul (hdf m)).sub ((hdf n).mul (hddf m)))
    convert! h using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hp]
    linear_combination -(w t * F m t) * jacobiBasis_ode (d := d) hc n (t : ℂ) +
      (w t * F n t) * jacobiBasis_ode (d := d) hc m (t : ℂ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hHcont hdH (hI.const_mul (L m - L n))
  have hc0 : c ≠ 0 := fun h => (by simp [h] at hc)
  have hd0 : d ≠ 0 := fun h => (by simp [h] at hd)
  simp only [H, p, ofReal_zero, ofReal_one, zero_cpow hc0, zero_mul, sub_self,
    zero_cpow hd0, mul_zero] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hL : L m - L n ≠ 0 := by
    have hn : (1 : ℝ) ≤ (n + m : ℕ) := by exact_mod_cast (show 1 ≤ n + m by omega)
    have hpos : 0 < ((m : ℂ) + n + c + d - 1).re := by
      simp only [sub_re, add_re, natCast_re, one_re]
      push_cast at hn
      linarith
    have hnm : (m : ℂ) - n ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
    rw [show L m - L n = ((m : ℂ) - n) * (m + n + c + d - 1) by
      dsimp only [L, jacobiLambda]; ring]
    exact mul_ne_zero hnm (fun h => by simp [h] at hpos)
  exact (mul_eq_zero.mp (by simpa using hFTC)).resolve_left hL


/-- The lower recurrence coefficient is nonzero at every positive index. -/
private theorem jacobiLower_succ_ne_zero {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re) (n : ℕ) :
    lowerCoefficient c d (n + 1) ≠ 0 := by
  have hNZ (z : ℂ) (hz : 0 < z.re) : z ≠ 0 := fun h => by simp [h] at hz
  rw [lowerCoefficient, ite_eq_right (by omega : n + 1 ≠ 0)]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hNZ _ ?_) (hNZ _ ?_)))
    (mul_ne_zero (hNZ _ ?_) (hNZ _ ?_))
  all_goals norm_num [add_re, sub_re, mul_re, natCast_re, natCast_im]
  all_goals linarith

/-- The weighted integral of the square of a Jacobi mode is nonzero. -/
private theorem jacobiBasis_sq_integral_ne_zero {c d : ℂ} (hc : 0 < c.re) (hd : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, jacobiWeight c d t * jacobiBasis c d n t * jacobiBasis c d n t) ≠ 0 := by
  let w := jacobiWeight c d
  let F := jacobiBasis c d
  have hd0 (n : ℕ) : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0 := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (hden n (by omega))
  have hcd : c + d ≠ 0 := fun h => by
    have H := congrArg Complex.re h
    simp only [add_re, zero_re] at H
    linarith
  have hI (i j : ℕ) : IntervalIntegrable (fun t : ℝ => w t * F i t * F j t) volume 0 1 :=
    ((jacobiWeight_intervalIntegrable hc hd).mul_continuousOn
      (continuous_jacobiBasis_ofReal c d i).continuousOn).mul_continuousOn
      (continuous_jacobiBasis_ofReal c d j).continuousOn
  induction n with
  | zero =>
    simp only [jacobiBasis_zero, mul_one]
    change betaIntegral c d ≠ 0
    intro h
    have H := Gamma_mul_Gamma_eq_betaIntegral hc hd
    rw [h, mul_zero] at H
    exact mul_ne_zero (Gamma_ne_zero_of_re_pos hc) (Gamma_ne_zero_of_re_pos hd) H
  | succ n ih =>
    let J (i j : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, w t * F i t * F j t
    let a := upperCoefficient c d
    let b := diagonalCoefficient c d
    let g := lowerCoefficient c d
    let M : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) * (w t * F n t * F (n + 1) t)
    have hmul (i j : ℕ) :
        (∫ t in (0 : ℝ)..1, (t : ℂ) * (w t * F i t * F j t)) =
        a i * J (i + 1) j + b i * J i j + g i * J (i - 1) j := by
      have H (t : ℝ) : (t : ℂ) * (w t * F i t * F j t) =
          a i * (w t * F (i + 1) t * F j t) + b i * (w t * F i t * F j t) +
            g i * (w t * F (i - 1) t * F j t) := by
        have H' : (t : ℂ) * F i t =
            a i * F (i + 1) t + b i * F i t + g i * F (i - 1) t :=
          mul_basis (not_neg_nat_of_re_pos hc) i (hd0 i) hcd (t : ℂ)
        linear_combination w t * F j t * H'
      simp_rw [H]
      rw [intervalIntegral.integral_add ((hI _ _).const_mul _ |>.add ((hI _ _).const_mul _))
        ((hI _ _).const_mul _), intervalIntegral.integral_add ((hI _ _).const_mul _)
          ((hI _ _).const_mul _)]
      simp only [intervalIntegral.integral_const_mul, J]
    have hn (i j : ℕ) (h : i ≠ j) : J i j = 0 := jacobiBasis_orthogonal hc hd h.symm
    have hM₀ : M = a n * J (n + 1) (n + 1) := by
      change (∫ t in (0 : ℝ)..1, (t : ℂ) * (w t * F n t * F (n + 1) t)) = _
      rw [hmul n (n + 1), hn n (n + 1) (by omega), hn (n - 1) (n + 1) (by omega),
        mul_zero, mul_zero, add_zero, add_zero]
    have hM₁ : M = g (n + 1) * J n n := by
      have h : M = ∫ t in (0 : ℝ)..1, (t : ℂ) * (w t * F (n + 1) t * F n t) := by
        unfold M
        congr 1
        funext t
        ring
      rw [h, hmul, hn (n + 1 + 1) n (by omega), hn (n + 1) n (by omega),
        mul_zero, mul_zero, add_zero, zero_add, Nat.add_sub_cancel]
    intro h
    change J (n + 1) (n + 1) = 0 at h
    rw [h, mul_zero, hM₁] at hM₀
    exact mul_ne_zero (jacobiLower_succ_ne_zero hc hd n) ih hM₀

/-- Coefficient of the next mode in the Heun residual of a Jacobi polynomial. -/
private def heunJacobiUpper (a b c d e : ℂ) (n : ℕ) : ℂ :=
  e * derivativeUpperCoefficient c d n + (a * b + jacobiLambda c d n) * upperCoefficient c d n

/-- Coefficient of the current Jacobi mode in the Heun residual. -/
private def heunJacobiDiagonal (A h a b c d e : ℂ) (n : ℕ) : ℂ :=
  e * derivativeDiagonalCoefficient c d n + (a * b + jacobiLambda c d n) *
    diagonalCoefficient c d n - a * b * h - A * jacobiLambda c d n

/-- Coefficient of the preceding Jacobi mode in the Heun residual. -/
private def heunJacobiLower (a b c d e : ℂ) (n : ℕ) : ℂ :=
  e * derivativeLowerCoefficient c d n + (a * b + jacobiLambda c d n) * lowerCoefficient c d n

/-- Left side of the Heun equation after clearing denominators. -/
private def heunResidual (A h a b c d e : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  heunOperator A a b c d e f z - (a * b * h) * f z

/-- The Heun operator acts tridiagonally on the Jacobi basis. -/
private theorem heunResidual_jacobiBasis {A h a b c d e : ℂ} (hc : 0 < c.re) (hd : 0 < d.re)
    (n : ℕ) (hden : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (z : ℂ) :
    heunResidual A h a b c d e (jacobiBasis c d n) z =
      heunJacobiUpper a b c d e n * jacobiBasis c d (n + 1) z +
        heunJacobiDiagonal A h a b c d e n * jacobiBasis c d n z +
          heunJacobiLower a b c d e n * jacobiBasis c d (n - 1) z := by
  have hcd : c + d ≠ 0 := fun h => by
    have H := congrArg Complex.re h
    simp only [add_re, zero_re] at H
    linarith
  have hJ := jacobiBasis_ode (d := d) hc n z
  have hD : z * (z - 1) * deriv (jacobiBasis c d n) z =
      derivativeUpperCoefficient c d n * jacobiBasis c d (n + 1) z +
        derivativeDiagonalCoefficient c d n * jacobiBasis c d n z +
          derivativeLowerCoefficient c d n * jacobiBasis c d (n - 1) z :=
    mul_deriv_basis (not_neg_nat_of_re_pos hc) n hden hcd z
  have hM : z * jacobiBasis c d n z =
      upperCoefficient c d n * jacobiBasis c d (n + 1) z +
        diagonalCoefficient c d n * jacobiBasis c d n z +
          lowerCoefficient c d n * jacobiBasis c d (n - 1) z :=
    mul_basis (not_neg_nat_of_re_pos hc) n hden hcd z
  dsimp only [heunResidual, heunOperator, heunJacobiUpper, heunJacobiDiagonal, heunJacobiLower]
  linear_combination (A - z) * hJ + e * hD + (a * b + jacobiLambda c d n) * hM

/-- Partial sums of the Jacobi expansion with coefficients k. -/
private def heunJacobiSums (c d : ℂ) (k : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, k n * jacobiBasis c d n z

/-- Finite Jacobi sums are analytic. -/
private theorem analyticAt_heunJacobiSums (c d : ℂ) (k : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    AnalyticAt ℂ (heunJacobiSums c d k N) z :=
  Finset.analyticAt_fun_sum _ fun n _ =>
    analyticAt_const.mul (analyticOnNhd_jacobiBasis c d n z (mem_univ z))

/-- The Heun residual of a Jacobi sum is the sum of the individual residuals. -/
private theorem heunResidual_heunJacobiSums {A h a b c d e : ℂ} (c₀ : 0 < c.re) (d₀ : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (k : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    heunResidual A h a b c d e (heunJacobiSums c d k N) z =
      ∑ n ∈ Finset.range N, k n * (heunJacobiUpper a b c d e n * jacobiBasis c d (n + 1) z +
        heunJacobiDiagonal A h a b c d e n * jacobiBasis c d n z +
          heunJacobiLower a b c d e n * jacobiBasis c d (n - 1) z) := by
  let P := jacobiBasis c d
  have hP (n : ℕ) (w : ℂ) : AnalyticAt ℂ (P n) w :=
    analyticOnNhd_jacobiBasis c d n w (mem_univ w)
  have h₀ (n : ℕ) (w : ℂ) : DifferentiableAt ℂ (fun z => k n * P n z) w :=
    (analyticAt_const.mul (hP n w)).differentiableAt
  have H₁ : deriv (heunJacobiSums c d k N) = fun w =>
      ∑ n ∈ Finset.range N, k n * deriv (P n) w := by
    funext w
    change deriv (fun w => ∑ n ∈ Finset.range N, k n * P n w) w = _
    rw [deriv_fun_sum (fun n _ => h₀ n w)]
    simp_rw [fun n => deriv_const_mul (k n) (hP n w).differentiableAt]
  have h₁ (n : ℕ) (w : ℂ) : DifferentiableAt ℂ (fun z => k n * deriv (P n) z) w :=
    (analyticAt_const.mul (hP n w).deriv).differentiableAt
  have H₂ : deriv (deriv (heunJacobiSums c d k N)) z =
      ∑ n ∈ Finset.range N, k n * deriv (deriv (P n)) z := by
    rw [H₁, deriv_fun_sum (fun n _ => h₁ n z)]
    simp_rw [fun n => deriv_const_mul (k n) (hP n z).deriv.differentiableAt]
  have he (n : ℕ) : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0 := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (hden n (by omega))
  simp_rw [← fun n => heunResidual_jacobiBasis (A := A) (h := h) (a := a) (b := b) (e := e)
    c₀ d₀ n (he n) z]
  unfold heunResidual heunOperator
  rw [H₂, H₁]
  simp only [heunJacobiSums, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [P]
  ring


/-- Row of the tridiagonal system for the Jacobi coefficients. -/
private def heunJacobiRow (A h a b c d e : ℂ) (k : ℕ → ℂ) (n : ℕ) : ℂ :=
  k (n + 1) * heunJacobiLower a b c d e (n + 1) +
    k n * heunJacobiDiagonal A h a b c d e n +
      (if n = 0 then 0 else k (n - 1) * heunJacobiUpper a b c d e (n - 1))

/-- Reindexing the residual gives complete rows and boundary terms. -/
private theorem heunJacobiRows_boundary {A h a b c d e : ℂ} (c₀ : 0 < c.re) (d₀ : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (k : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    heunResidual A h a b c d e (heunJacobiSums c d k (N + 1)) z =
      (∑ j ∈ Finset.range (N + 1), heunJacobiRow A h a b c d e k j * jacobiBasis c d j z) +
        k N * heunJacobiUpper a b c d e N * jacobiBasis c d (N + 1) z -
          k (N + 1) * heunJacobiLower a b c d e (N + 1) * jacobiBasis c d N z := by
  let U := heunJacobiUpper a b c d e
  let M := heunJacobiDiagonal A h a b c d e
  let D := heunJacobiLower a b c d e
  let P (n : ℕ) := jacobiBasis c d n z
  have hD₀ : D 0 = 0 := by
    simp [D, heunJacobiLower, derivativeLowerCoefficient, lowerCoefficient]
  rw [heunResidual_heunJacobiSums c₀ d₀ hden]
  change (∑ n ∈ Finset.range (N + 1),
    k n * (U n * P (n + 1) + M n * P n + D n * P (n - 1))) = _
  have hx : ∑ n ∈ Finset.range (N + 1),
      (if n = 0 then (0 : ℂ) else k (n - 1) * U (n - 1)) * P n =
        ∑ n ∈ Finset.range N, k n * (U n * P (n + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hy : ∑ n ∈ Finset.range (N + 1), k n * (D n * P (n - 1)) =
      (∑ n ∈ Finset.range (N + 1), k (n + 1) * D (n + 1) * P n) -
        k (N + 1) * D (N + 1) * P N := by
    rw [Finset.sum_range_succ' (f := fun n => k n * (D n * P (n - 1))),
      Finset.sum_range_succ (f := fun n => k (n + 1) * D (n + 1) * P n)]
    simp only [Nat.add_sub_cancel, hD₀, zero_mul, mul_zero, add_zero, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp only [heunJacobiRow, ← show ∀ n, P n = jacobiBasis c d n z from fun _ => rfl,
    ← show ∀ n, U n = heunJacobiUpper a b c d e n from fun _ => rfl,
    ← show ∀ n, M n = heunJacobiDiagonal A h a b c d e n from fun _ => rfl,
    ← show ∀ n, D n = heunJacobiLower a b c d e n from fun _ => rfl,
    mul_add, add_mul, Finset.sum_add_distrib]
  rw [hx, hy, Finset.sum_range_succ (f := fun n => k n * (U n * P (n + 1)))]
  simp only [mul_assoc]
  abel


/-- A constant sequence converges locally uniformly to its value. -/
private theorem locallyUniformly_const_seq {U : Set ℂ} (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop U := by
  intro u hu z _
  exact ⟨univ, univ_mem, .of_forall fun _ w _ => refl_mem_uniformity hu⟩

/-- Shifting the sequence one step preserves local uniform convergence. -/
private theorem locallyUniformly_succ {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F u atTop U) :
    TendstoLocallyUniformlyOn (fun n => F (n + 1)) u atTop U := by
  intro r hr z hz
  obtain ⟨T, hT, H⟩ := h r hr z hz
  exact ⟨T, hT, (tendsto_add_atTop_nat 1).eventually H⟩

/-- Multiplication by a fixed continuous factor preserves local uniform convergence. -/
private theorem locallyUniformly_mul_fixed {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F u atTop U) (hu : ContinuousOn u U)
    {g : ℂ → ℂ} (hg : ContinuousOn g U) :
    TendstoLocallyUniformlyOn (fun n z => g z * F n z) (fun z => g z * u z) atTop U :=
  (locallyUniformly_const_seq g).fun_mul₀ hF hg hu

/-- The Heun operator preserves local uniform convergence of analytic sums on an open set. -/
private theorem locallyUniformly_heunResidual {A h a b c d e : ℂ} {U : Set ℂ}
    {F : ℕ → ℂ → ℂ} {u : ℂ → ℂ} (hU : IsOpen U)
    (hF : ∀ n z, AnalyticAt ℂ (F n) z) (hlim : TendstoLocallyUniformlyOn F u atTop U) :
    TendstoLocallyUniformlyOn (fun n => heunResidual A h a b c d e (F n))
      (heunResidual A h a b c d e u) atTop U := by
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U :=
    .of_forall fun n z _ => (hF n z).differentiableAt.differentiableWithinAt
  have hddiff : ∀ᶠ n in atTop, DifferentiableOn ℂ ((deriv ∘ F) n) U := by
    exact .of_forall fun n z _ => (hF n z).deriv.differentiableAt.differentiableWithinAt
  have hu := (hlim.differentiableOn hdiff hU).analyticOnNhd hU
  have hl₁ := hlim.deriv hdiff hU
  have hl₂ := hl₁.deriv hddiff hU
  have H := (((locallyUniformly_mul_fixed hl₂ hu.deriv.deriv.continuousOn (by fun_prop :
      ContinuousOn (fun z : ℂ => z * (z - 1) * (z - A)) U)).fun_add
    (locallyUniformly_mul_fixed hl₁ hu.deriv.continuousOn (by fun_prop :
      ContinuousOn (fun z : ℂ =>
        c * (z - 1) * (z - A) + d * z * (z - A) + e * z * (z - 1)) U))).fun_add
    (locallyUniformly_mul_fixed hlim hu.continuousOn (by fun_prop :
      ContinuousOn (fun z : ℂ => a * b * z) U))).fun_sub
    (locallyUniformly_mul_fixed (g := fun _ => a * b * h) hlim hu.continuousOn continuousOn_const)
  exact H

/-- Weighted pairing with a Jacobi basis polynomial. -/
private def jacobiProjection (c d : ℂ) (j : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (jacobiWeight c d t * jacobiBasis c d j t) * f t

/-- Pairing a finite residual with a Jacobi mode extracts its row times its squared norm. -/
private theorem jacobiProjection_heunResidual_succ {A h a b c d e : ℂ}
    (hc : 0 < c.re) (hd : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (k : ℕ → ℂ) {j N : ℕ} (hj : j < N) :
    jacobiProjection c d j (heunResidual A h a b c d e (heunJacobiSums c d k (N + 1))) =
      heunJacobiRow A h a b c d e k j * jacobiProjection c d j (jacobiBasis c d j) := by
  classical
  let w (t : ℝ) := jacobiWeight c d t * jacobiBasis c d j t
  let P := jacobiBasis c d
  let R := heunJacobiRow A h a b c d e k
  let r := k N * heunJacobiUpper a b c d e N
  let s := k (N + 1) * heunJacobiLower a b c d e (N + 1)
  have hw : IntervalIntegrable w volume 0 1 :=
    (jacobiWeight_intervalIntegrable hc hd).mul_continuousOn
      (continuous_jacobiBasis_ofReal c d j).continuousOn
  have hI (C : ℂ) (n : ℕ) :
      IntervalIntegrable (fun t : ℝ => w t * (C * P n t)) volume 0 1 :=
    hw.mul_continuousOn ((continuous_jacobiBasis_ofReal c d n).const_mul C).continuousOn
  have hp (C : ℂ) (n : ℕ) :
      (∫ t in (0 : ℝ)..1, w t * (C * P n t)) =
        C * (if n = j then jacobiProjection c d j (P j) else 0) := by
    have H (t : ℝ) : w t * (C * P n t) = C * (jacobiWeight c d t * P n t * P j t) := by
      dsimp only [w, P]
      ring
    simp_rw [H, intervalIntegral.integral_const_mul]
    by_cases hjn : n = j
    · subst n
      simp only [ite_true, jacobiProjection, P, mul_assoc]
    · rw [ite_eq_right hjn]
      congr 1
      exact jacobiBasis_orthogonal hc hd (Ne.symm hjn)
  have hs : ∫ t in (0 : ℝ)..1, w t * (∑ n ∈ Finset.range (N + 1), R n * P n t) =
      R j * jacobiProjection c d j (P j) := by
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun n _ => hI (R n) n)]
    rw [Finset.sum_eq_single j]
    · exact (hp (R j) j).trans (by simp)
    · intro n _ hne
      rw [hp, ite_eq_right hne, mul_zero]
    · exact fun H => (H (Finset.mem_range.mpr (by omega))).elim
  have hS : IntervalIntegrable (fun t : ℝ => w t *
      (∑ n ∈ Finset.range (N + 1), R n * P n t)) volume 0 1 := by
    apply hw.mul_continuousOn
    have H := continuous_finsetSum (Finset.range (N + 1))
      (fun n _ => (continuous_jacobiBasis_ofReal c d n).const_mul (R n))
    exact H.continuousOn
  change (∫ t in (0 : ℝ)..1, w t * heunResidual A h a b c d e (heunJacobiSums c d k (N + 1)) t) = _
  simp_rw [heunJacobiRows_boundary hc hd hden k N]
  change (∫ t in (0 : ℝ)..1, w t * ((∑ n ∈ Finset.range (N + 1), R n * P n t) +
    r * P (N + 1) t - s * P N t)) = _
  simp_rw [mul_sub, mul_add]
  rw [intervalIntegral.integral_sub (hS.add (hI r (N + 1))) (hI s N),
    intervalIntegral.integral_add hS (hI r (N + 1)), hs, hp r (N + 1), hp s N]
  simp only [ite_eq_right (show N + 1 ≠ j by omega), ite_eq_right (show N ≠ j by omega),
    mul_zero, add_zero, sub_zero, R, P]

/-- The Jacobi projections of the partial residuals tend to zero for a solution. -/
private theorem jacobiProjection_tendsto_zero {A h a b c d e : ℂ} {U : Set ℂ} {u : ℂ → ℂ}
    {k : ℕ → ℂ} (hU : IsOpen U) (hseg : segment ℝ (0 : ℂ) 1 ⊆ U)
    (hA : 1 < ‖A‖) (hc : 0 < c.re) (hd : 0 < d.re)
    (hlim : TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U)
    (hzero : ∀ z ∈ U \ {0, 1, A}, heunResidual A h a b c d e u z = 0) (j : ℕ) :
    Tendsto (fun N => jacobiProjection c d j
      (heunResidual A h a b c d e (heunJacobiSums c d k (N + 1)))) atTop (𝓝 0) := by
  let w (t : ℝ) := jacobiWeight c d t * jacobiBasis c d j t
  let R := heunResidual A h a b c d e
  have hm : MapsTo (fun t : ℝ => (t : ℂ)) (Icc 0 1) U := by
    intro t ht
    apply hseg
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
    simp [Complex.real_smul]
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : R u t = 0 := by
    have htA : (t : ℂ) ≠ A := by
      intro h
      rw [← h, norm_real, Real.norm_of_nonneg ht.1.le] at hA
      exact (lt_asymm hA ht.2)
    apply hzero _ ⟨hm ⟨ht.1.le, ht.2.le⟩, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨ofReal_ne_zero.mpr ht.1.ne', by exact_mod_cast ht.2.ne, htA⟩
  have hL := (locallyUniformly_succ (locallyUniformly_heunResidual (A := A) (h := h)
    (a := a) (b := b) (c := c) (d := d) (e := e) hU (analyticAt_heunJacobiSums c d k) hlim)).comp
      ofReal hm continuous_ofReal.continuousOn
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp hL
  have hw : IntervalIntegrable w volume 0 1 :=
    (jacobiWeight_intervalIntegrable hc hd).mul_continuousOn
      (continuous_jacobiBasis_ofReal c d j).continuousOn
  have hI (N : ℕ) : IntervalIntegrable (fun t : ℝ =>
      w t * R (heunJacobiSums c d k (N + 1)) t) volume 0 1 := by
    have ha (z : ℂ) := analyticAt_heunJacobiSums c d k (N + 1) z
    have hC : Continuous (R (heunJacobiSums c d k (N + 1))) := by
      have h₀ : Continuous (heunJacobiSums c d k (N + 1)) :=
        continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
      have h₁ : Continuous (deriv (heunJacobiSums c d k (N + 1))) :=
        continuous_iff_continuousAt.mpr fun z => (ha z).deriv.continuousAt
      have h₂ : Continuous (deriv (deriv (heunJacobiSums c d k (N + 1)))) :=
        continuous_iff_continuousAt.mpr fun z => (ha z).deriv.deriv.continuousAt
      change Continuous (fun z => R (heunJacobiSums c d k (N + 1)) z)
      dsimp only [R, heunResidual, heunOperator]
      fun_prop
    exact hw.mul_continuousOn (hC.comp continuous_ofReal).continuousOn
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
    rw [ae_iff]
    simp
  have hOn (t : ℝ) (h1 : t ≠ 1) (ht : t ∈ Ι 0 1) : t ∈ Ioo 0 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
  suffices H : Tendsto (fun N => ∫ t in (0 : ℝ)..1, w t * R (heunJacobiSums c d k (N + 1)) t)
      atTop (𝓝 (∫ _t in (0 : ℝ)..1, (0 : ℂ))) by
    simpa only [intervalIntegral.integral_zero, jacobiProjection, w, R] using H
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun t => ‖w t‖)
    (.of_forall fun N => (hI N).def'.aestronglyMeasurable) ?_ hw.norm ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform 1 one_pos] with N hN
    filter_upwards [hae] with t ht htI
    have ht' := hOn t ht htI
    have H := hN t ⟨ht'.1.le, ht'.2.le⟩
    change dist (R u t) (R (heunJacobiSums c d k (N + 1)) t) < 1 at H
    rw [hz t ht', dist_zero_left] at H
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H.le (norm_nonneg (w t))
  · filter_upwards [hae] with t ht htI
    have ht' := hOn t ht htI
    have H := hUniform.tendsto_at ⟨ht'.1.le, ht'.2.le⟩
    change Tendsto (fun N => R (heunJacobiSums c d k (N + 1)) t) atTop (𝓝 (R u t)) at H
    rw [hz t ht'] at H
    simpa only [mul_zero] using H.const_mul (w t)

/-- A Heun solution with a convergent Jacobi expansion satisfies every row equation. -/
private theorem heunJacobiRows_eq_zero_of_solution {A h a b c d e : ℂ} {U : Set ℂ}
    {u : ℂ → ℂ} {k : ℕ → ℂ} (hU : IsOpen U) (hseg : segment ℝ (0 : ℂ) 1 ⊆ U)
    (hA : 1 < ‖A‖) (hc : 0 < c.re) (hd : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (hlim : TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U)
    (hzero : ∀ z ∈ U \ {0, 1, A}, heunResidual A h a b c d e u z = 0) :
    ∀ j, heunJacobiRow A h a b c d e k j = 0 := by
  intro j
  have ht := jacobiProjection_tendsto_zero hU hseg hA hc hd hlim hzero j
  have he : ∀ᶠ N in atTop, jacobiProjection c d j
      (heunResidual A h a b c d e (heunJacobiSums c d k (N + 1))) =
        heunJacobiRow A h a b c d e k j * jacobiProjection c d j (jacobiBasis c d j) := by
    filter_upwards [eventually_gt_atTop j] with N hN
    exact jacobiProjection_heunResidual_succ hc hd hden k hN
  have H := tendsto_nhds_unique (ht.congr' he) tendsto_const_nhds
  have hJ : jacobiProjection c d j (jacobiBasis c d j) ≠ 0 :=
    jacobiBasis_sq_integral_ne_zero hc hd hden j
  exact (mul_eq_zero.mp H.symm).resolve_right hJ


/-- Reciprocals of natural numbers in the complex field tend to zero. -/
private theorem tendsto_natCast_inv_complex : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
  have H := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).ofReal
  simpa only [Function.comp_apply, ofReal_inv, ofReal_natCast, ofReal_zero] using H

/-- Factor giving the Jacobi eigenvalue after multiplication by the squared index. -/
private def jacobiLambdaRatio (c d : ℂ) (n : ℕ) : ℂ :=
  1 + (c + d - 1) * (n : ℂ)⁻¹

/-- The normalized Jacobi eigenvalue tends to one. -/
private theorem tendsto_jacobiLambdaRatio (c d : ℂ) :
    Tendsto (jacobiLambdaRatio c d) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 + (c + d - 1) * (n : ℂ)⁻¹) atTop (𝓝 1)
  simpa only [mul_zero, add_zero] using
    (tendsto_const_nhds.add (tendsto_natCast_inv_complex.const_mul (c + d - 1)) :
      Tendsto (fun n : ℕ => 1 + (c + d - 1) * (n : ℂ)⁻¹) atTop (𝓝 (1 + (c + d - 1) * 0)))

/-- The series terms scaled by n² and their derivatives scaled by n tend locally uniformly to zero.
-/
private theorem jacobiScaledTerm_tendsto {c d : ℂ} {U : Set ℂ} {u : ℂ → ℂ}
    {k : ℕ → ℂ} (hU : IsOpen U) (hc : 0 < c.re) (hd : 0 < d.re)
    (hlim : TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) z => (n : ℂ) ^ 2 * (k n * jacobiBasis c d n z))
        (fun _ => 0) atTop U ∧
      TendstoLocallyUniformlyOn (fun (n : ℕ) z => (n : ℂ) * (k n * deriv (jacobiBasis c d n) z))
        (fun _ => 0) atTop U := by
  let P := jacobiBasis c d
  let F (n : ℕ) (z : ℂ) := k n * P n z
  let r := jacobiLambdaRatio c d
  let W (n : ℕ) (z : ℂ) := (n : ℂ) ^ 2 * F n z
  have Pₐ (n : ℕ) (z : ℂ) : AnalyticAt ℂ (P n) z := analyticOnNhd_jacobiBasis c d n z (mem_univ z)
  have Fₐ (n : ℕ) (z : ℂ) : AnalyticAt ℂ (F n) z := analyticAt_const.mul (Pₐ n z)
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U :=
    .of_forall fun n z _ => (Fₐ n z).differentiableAt.differentiableWithinAt
  have hddiff : ∀ᶠ n in atTop, DifferentiableOn ℂ ((deriv ∘ F) n) U :=
    .of_forall fun n z _ => (Fₐ n z).deriv.differentiableAt.differentiableWithinAt
  have hF : TendstoLocallyUniformlyOn F (fun _ => 0) atTop U := by
    have H := (locallyUniformly_succ hlim).fun_sub hlim
    simp only [sub_self] at H
    exact H.congr fun n z _ => by
      simp only [heunJacobiSums, Finset.sum_range_succ, add_sub_cancel_left, F, P]
  have hd0 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 :=
    funext fun z => deriv_const z 0
  have hF' : TendstoLocallyUniformlyOn (deriv ∘ F) (fun _ => 0) atTop U := by
    simpa only [hd0] using hF.deriv hdiff hU
  have hF'' : TendstoLocallyUniformlyOn (deriv ∘ deriv ∘ F) (fun _ => 0) atTop U := by
    simpa only [hd0] using hF'.deriv hddiff hU
  have hLam : TendstoLocallyUniformlyOn (fun n z => jacobiLambda c d n * F n z)
      (fun _ => 0) atTop U := by
    have H :=
      ((locallyUniformly_const_seq (fun _ : ℂ => (0 : ℂ))).fun_sub
        (locallyUniformly_mul_fixed hF'' continuousOn_const (by fun_prop :
          ContinuousOn (fun z : ℂ => z * (1 - z)) U))).fun_sub
        (locallyUniformly_mul_fixed hF' continuousOn_const (by fun_prop :
          ContinuousOn (fun z : ℂ => c - (c + d) * z) U))
    simp only [mul_zero, sub_zero] at H
    refine H.congr fun n z _ => ?_
    have h₁ : deriv (F n) = fun z => k n * deriv (P n) z :=
      funext fun z => deriv_const_mul (k n) (Pₐ n z).differentiableAt
    have h₂ : deriv (deriv (F n)) z = k n * deriv (deriv (P n)) z := by
      rw [h₁]
      exact deriv_const_mul (k n) (Pₐ n z).deriv.differentiableAt
    change 0 - z * (1 - z) * deriv (deriv (F n)) z -
      (c - (c + d) * z) * deriv (F n) z = jacobiLambda c d n * F n z
    rw [h₂, h₁]
    dsimp only [F, P]
    linear_combination -(k n) * jacobiBasis_ode (d := d) hc n z
  have hrinv := (tendsto_jacobiLambdaRatio c d).inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [inv_one] at hrinv
  have hrmul : TendstoLocallyUniformlyOn (fun n z => (r n)⁻¹ *
      (jacobiLambda c d n * F n z)) (fun _ => 0) atTop U := by
    have H := (hrinv.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
    simpa only [mul_zero] using H.fun_mul₀ hLam continuousOn_const continuousOn_const
  have hW : TendstoLocallyUniformlyOn W (fun _ => 0) atTop U := by
    refine hrmul.congr fun n z _ => ?_
    cases n with
    | zero => simp [W, jacobiLambda]
    | succ n =>
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hr : r (n + 1) ≠ 0 := by
        have hI : ((n : ℂ) + c + d).re > 0 := by
          simp only [add_re, natCast_re]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        intro h
        have H : ((n + 1 : ℕ) : ℂ) * r (n + 1) = ((n : ℂ) + c + d) := by
          unfold r jacobiLambdaRatio
          field_simp [hn]
          push_cast
          ring
        rw [h, mul_zero] at H
        simp [← H] at hI
      have hR : jacobiLambda c d (n + 1) = r (n + 1) * ((n + 1 : ℕ) : ℂ) ^ 2 := by
        unfold jacobiLambda r jacobiLambdaRatio
        field_simp [hn]
        ring
      rw [hR]
      calc
        _ = ((r (n + 1))⁻¹ * r (n + 1)) *
            (((n + 1 : ℕ) : ℂ) ^ 2 * F (n + 1) z) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hr, one_mul]
  refine ⟨hW, ?_⟩
  have hD (n : ℕ) (z : ℂ) : DifferentiableAt ℂ (W n) z :=
    (analyticAt_const.mul (Fₐ n z)).differentiableAt
  have H := hW.deriv (.of_forall fun n z _ => (hD n z).differentiableWithinAt) hU
  rw [hd0] at H
  have hi := (tendsto_natCast_inv_complex.tendstoUniformlyOn_const U).tendstoLocallyUniformlyOn
  have hscaled := hi.fun_mul₀ H continuousOn_const continuousOn_const
  simp only [mul_zero] at hscaled
  refine hscaled.congr fun n z _ => ?_
  have hD₁ : deriv (W n) z = (n : ℂ) ^ 2 * (k n * deriv (P n) z) := by
    unfold W F
    rw [deriv_const_mul _ (Fₐ n z).differentiableAt,
      deriv_const_mul _ (Pₐ n z).differentiableAt]
  change (n : ℂ)⁻¹ * deriv (W n) z = _
  rw [hD₁]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn']
    rfl


/-- The Jacobi diagonal tends to one half and the derivative diagonal divided by n tends to zero.
-/
private theorem jacobiDiagonalLimits (c d : ℂ) :
    Tendsto (diagonalCoefficient c d) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => derivativeDiagonalCoefficient c d n * (n : ℂ)⁻¹) atTop (𝓝 0) := by
  let v (n : ℕ) := 2 + (c + d - 2) * (n : ℂ)⁻¹
  let w (n : ℕ) := 2 + (c + d) * (n : ℂ)⁻¹
  let r := jacobiLambdaRatio c d
  have hv : Tendsto v atTop (𝓝 2) := by
    change Tendsto (fun n : ℕ => 2 + (c + d - 2) * (n : ℂ)⁻¹) atTop (𝓝 2)
    simpa using tendsto_const_nhds.add (tendsto_natCast_inv_complex.const_mul (c + d - 2))
  have hw : Tendsto w atTop (𝓝 2) := by
    change Tendsto (fun n : ℕ => 2 + (c + d) * (n : ℂ)⁻¹) atTop (𝓝 2)
    simpa using tendsto_const_nhds.add (tendsto_natCast_inv_complex.const_mul (c + d))
  have hnv : ∀ᶠ n in atTop, v n ≠ 0 := hv.eventually (isOpen_ne.mem_nhds (by norm_num))
  have hnw : ∀ᶠ n in atTop, w n ≠ 0 := hw.eventually (isOpen_ne.mem_nhds (by norm_num))
  have hD : Tendsto (fun n => v n * w n) atTop (𝓝 (4 : ℂ)) := by
    convert hv.mul hw using 1
    norm_num
  have hi := tendsto_natCast_inv_complex
  have hj : Tendsto (fun n : ℕ =>
      1 / 2 + ((c + d - 2) * (c - d) * ((n : ℂ)⁻¹) ^ 2) / ((2 : ℂ) * (v n * w n)))
        atTop (𝓝 (1 / 2)) := by
    simpa using
      (tendsto_const_nhds.add (((hi.pow 2).const_mul ((c + d - 2) * (c - d))).div
        (hD.const_mul (2 : ℂ)) (by norm_num)))
  have hj' : Tendsto (fun n : ℕ => (r n * (n : ℂ)⁻¹ * (c - d)) / (v n * w n)) atTop (𝓝 0) := by
    have H := (((tendsto_jacobiLambdaRatio c d).mul hi).mul_const (c - d)).div hD (by norm_num)
    simp only [mul_zero, zero_mul, zero_div] at H
    exact H.congr' (.of_forall fun n => by rw [Pi.div_apply])
  constructor
  · refine hj.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hnv, hnw] with n hn hvn hwn
    have hcN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hV : 2 * (n : ℂ) + c + d - 2 = (n : ℂ) * v n := by
      dsimp only [v]
      field_simp [hcN]
      ring
    have hW : 2 * (n : ℂ) + c + d = (n : ℂ) * w n := by
      dsimp only [w]
      field_simp [hcN]
      ring
    rw [diagonalCoefficient, ite_eq_right hn.ne', hV, hW]
    field_simp [hcN, hvn, hwn]
  · refine hj'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hnv, hnw] with n hn hvn hwn
    have hcN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hV : 2 * (n : ℂ) + c + d - 2 = (n : ℂ) * v n := by
      dsimp only [v]
      field_simp [hcN]
      ring
    have hW : 2 * (n : ℂ) + c + d = (n : ℂ) * w n := by
      dsimp only [w]
      field_simp [hcN]
      ring
    rw [derivativeDiagonalCoefficient, ite_eq_right hn.ne', hV, hW]
    dsimp only [r, jacobiLambdaRatio]
    field_simp [hcN, hvn, hwn]
    ring

/-- The boundary terms of the truncated recurrence tend to zero. -/
private theorem jacobiBoundaryTerms_tendsto {a b c d e : ℂ} {U : Set ℂ} {u : ℂ → ℂ}
    {k : ℕ → ℂ} (hU : IsOpen U) (hc : 0 < c.re) (hd : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (hlim : TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U)
    {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun n => k n * heunJacobiUpper a b c d e n * jacobiBasis c d (n + 1) z) atTop (𝓝 0) ∧
    Tendsto (fun n => k n * heunJacobiLower a b c d e n * jacobiBasis c d (n - 1) z)
      atTop (𝓝 0) := by
  let P := jacobiBasis c d
  let B := diagonalCoefficient c d
  let r := jacobiLambdaRatio c d
  let D (n : ℕ) := derivativeDiagonalCoefficient c d n * (n : ℂ)⁻¹
  let M (n : ℕ) := (n : ℂ) + c + d - 1
  let X (n : ℕ) := (n : ℂ) ^ 2 * (k n * P n z)
  let Y (n : ℕ) := (n : ℂ) * (k n * deriv (P n) z)
  let j (n : ℕ) := (a * b) * ((n : ℂ)⁻¹) ^ 2 + r n
  let F (n : ℕ) := e * (n : ℂ)⁻¹ + j n
  let G (n : ℕ) := -(e * r n * (n : ℂ)⁻¹) + j n
  obtain ⟨hb, hd'⟩ := jacobiDiagonalLimits c d
  obtain ⟨hX, hY⟩ := jacobiScaledTerm_tendsto hU hc hd hlim
  have hx : Tendsto X atTop (𝓝 0) := hX.tendsto_at hz
  have hy : Tendsto Y atTop (𝓝 0) := hY.tendsto_at hz
  have hr : Tendsto r atTop (𝓝 1) := tendsto_jacobiLambdaRatio c d
  have hY' : Tendsto (fun n => z * (z - 1) * Y n) atTop (𝓝 0) := by
    simpa using hy.const_mul (z * (z - 1))
  have hpre₁ : Tendsto (fun n => z * (z - 1) * Y n + (r n * (z - B n) - D n) * X n)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      hY'.add (((hr.mul (tendsto_const_nhds.sub hb)).sub hd').mul hx)
  have hpre₂ : Tendsto (fun n => (z - B n + D n) * X n - z * (z - 1) * Y n) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((((tendsto_const_nhds.sub hb).add hd').mul hx).sub hY')
  have hj : Tendsto j atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => (a * b) * ((n : ℂ)⁻¹) ^ 2 + r n) atTop (𝓝 1)
    simpa using ((tendsto_natCast_inv_complex.pow 2).const_mul (a * b)).add hr
  have hf : Tendsto F atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => e * (n : ℂ)⁻¹ + j n) atTop (𝓝 1)
    simpa using (tendsto_natCast_inv_complex.const_mul e).add hj
  have hg : Tendsto G atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ => -(e * r n * (n : ℂ)⁻¹) + j n) atTop (𝓝 1)
    simpa using (((hr.const_mul e).mul tendsto_natCast_inv_complex).neg.add hj)
  have ht : Tendsto (fun n => 1 + r n) atTop (𝓝 (2 : ℂ)) := by
    convert (tendsto_const_nhds.add hr) using 1
    norm_num
  have hup := (hf.div ht (by norm_num)).mul hpre₁
  have hdown := (hg.div ht (by norm_num)).mul hpre₂
  rw [mul_zero] at hup hdown
  have hcd : c + d ≠ 0 := fun h => by
    have H := congrArg Complex.re h
    simp only [add_re, zero_re] at H
    linarith
  have hrow (n : ℕ) (hn : 0 < n) :
      z * (z - 1) * Y n + (r n * (z - B n) - D n) * X n =
          (n : ℂ) * k n * (((n : ℂ) + M n) * upperCoefficient c d n * P (n + 1) z) ∧
      (z - B n + D n) * X n - z * (z - 1) * Y n =
          (n : ℂ) * k n * (((n : ℂ) + M n) * lowerCoefficient c d n * P (n - 1) z) := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hM : r n * (n : ℂ) = M n := by
      dsimp only [r, jacobiLambdaRatio, M]
      field_simp [hn']
      ring
    have hd0 : n = 0 ∨ (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
        (2 * n + c + d) ≠ 0 := Or.inr (hden n hn)
    have hmul : z * P n z = upperCoefficient c d n * P (n + 1) z + B n * P n z +
        lowerCoefficient c d n * P (n - 1) z := mul_basis (not_neg_nat_of_re_pos hc) n hd0 hcd z
    have hder : z * (z - 1) * deriv (P n) z =
        (n : ℂ) * upperCoefficient c d n * P (n + 1) z +
          derivativeDiagonalCoefficient c d n * P n z -
            M n * lowerCoefficient c d n * P (n - 1) z := by
      have H := mul_deriv_basis (not_neg_nat_of_re_pos hc) n hd0 hcd z
      change z * (z - 1) * deriv (P n) z =
        derivativeUpperCoefficient c d n * P (n + 1) z +
          derivativeDiagonalCoefficient c d n * P n z +
          derivativeLowerCoefficient c d n * P (n - 1) z at H
      dsimp only [derivativeUpperCoefficient, derivativeLowerCoefficient] at H
      dsimp only [M]
      linear_combination H
    constructor
    · dsimp only [X, Y, D]
      linear_combination (n : ℂ) * k n *
        (hder + M n * hmul + (z - B n) * P n z * hM) -
          derivativeDiagonalCoefficient c d n * (n : ℂ) * k n * P n z *
            (inv_mul_cancel₀ hn')
    · dsimp only [X, Y, D]
      linear_combination (n : ℂ) * k n * ((n : ℂ) * hmul - hder) +
        derivativeDiagonalCoefficient c d n * (n : ℂ) * k n * P n z *
          (inv_mul_cancel₀ hn')
  have hscale (n : ℕ) (hn : 0 < n) :
      (1 + r n) * (n : ℂ) = (n : ℂ) + M n ∧
      F n * (n : ℂ) ^ 2 = e * n + a * b + jacobiLambda c d n ∧
      G n * (n : ℂ) ^ 2 = -(e * M n) + a * b + jacobiLambda c d n := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [F, G, j, r, jacobiLambdaRatio, M, jacobiLambda] <;>
      field_simp [hn'] <;> ring
  constructor
  · refine hup.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨he, heF, -⟩ := hscale n hn
    change F n / (1 + r n) * _ = _
    rw [(hrow n hn).1, ← he]
    dsimp only [heunJacobiUpper, derivativeUpperCoefficient]
    rw [show F n / (1 + r n) *
        ((n : ℂ) * k n * ((1 + r n) * (n : ℂ) * upperCoefficient c d n * P (n + 1) z)) =
        (F n * (n : ℂ) ^ 2) * (k n * upperCoefficient c d n * P (n + 1) z) by
      have h := (mul_ne_zero_iff.mp (hden n hn)).1
      have h' : (n : ℂ) + M n ≠ 0 := by
        dsimp only [M]
        convert (mul_ne_zero_iff.mp h).1 using 1
        ring
      have hne : 1 + r n ≠ 0 := (mul_ne_zero_iff.mp (he ▸ h')).1
      field_simp [hne], heF]
    ring
  · refine hdown.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨he, -, heG⟩ := hscale n hn
    change G n / (1 + r n) * _ = _
    rw [(hrow n hn).2, ← he]
    dsimp only [heunJacobiLower, derivativeLowerCoefficient]
    rw [show G n / (1 + r n) *
        ((n : ℂ) * k n * ((1 + r n) * (n : ℂ) * lowerCoefficient c d n * P (n - 1) z)) =
        (G n * (n : ℂ) ^ 2) * (k n * lowerCoefficient c d n * P (n - 1) z) by
      have h := (mul_ne_zero_iff.mp (hden n hn)).1
      have h' : (n : ℂ) + M n ≠ 0 := by
        dsimp only [M]
        convert (mul_ne_zero_iff.mp h).1 using 1
        ring
      have hne : 1 + r n ≠ 0 := (mul_ne_zero_iff.mp (he ▸ h')).1
      field_simp [hne], heG]
    dsimp only [M]
    ring


/-- Vanishing of the recurrence rows forces the limiting Heun residual to vanish. -/
private theorem heunResidual_eq_zero_of_jacobiRows_eq_zero {A h a b c d e : ℂ}
    {U : Set ℂ} {u : ℂ → ℂ} {k : ℕ → ℂ} (hU : IsOpen U) (hc : 0 < c.re) (hd : 0 < d.re)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) * (2 * n + c + d - 2) *
      (2 * n + c + d) ≠ 0) (hlim : TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U)
    (hrow : ∀ n, heunJacobiRow A h a b c d e k n = 0) :
    ∀ z ∈ U, heunResidual A h a b c d e u z = 0 := by
  intro z hz
  have H := (locallyUniformly_succ (locallyUniformly_heunResidual (A := A) (h := h)
    (a := a) (b := b) (c := c) (d := d) (e := e) hU (analyticAt_heunJacobiSums c d k) hlim)
    ).tendsto_at hz
  obtain ⟨hl, hr⟩ := jacobiBoundaryTerms_tendsto (a := a) (b := b) (e := e) hU hc hd hden hlim hz
  have H' := hl.sub (hr.comp (tendsto_add_atTop_nat 1))
  simp only [sub_zero, Function.comp_apply, Nat.add_sub_cancel] at H'
  have he (N : ℕ) :
      k N * heunJacobiUpper a b c d e N * jacobiBasis c d (N + 1) z -
        k (N + 1) * heunJacobiLower a b c d e (N + 1) * jacobiBasis c d N z =
          heunResidual A h a b c d e (heunJacobiSums c d k (N + 1)) z := by
    rw [heunJacobiRows_boundary hc hd hden]
    simp only [hrow, zero_mul, Finset.sum_const_zero, zero_add]
  exact tendsto_nhds_unique H (H'.congr he)

/-- The row equations amount to the initial relation and the three-term recurrence. -/
private theorem heunJacobiRows_iff_recurrence {A h a b c d e : ℂ} {k : ℕ → ℂ}
    (hD : ∀ n, recurrenceDenominator a b c d e n ≠ 0) :
    (∀ n, heunJacobiRow A h a b c d e k n = 0) ↔
      k 1 = recurrenceFirstCoefficient A h a b c d e 0 * k 0 ∧
        ∀ n, 1 ≤ n → k (n + 1) = recurrenceFirstCoefficient A h a b c d e n * k n +
          recurrenceSecondCoefficient a b c d e n * k (n - 1) := by
  have hL (n : ℕ) : heunJacobiLower a b c d e (n + 1) = recurrenceDenominator a b c d e n := by
    simp only [heunJacobiLower, jacobiLambda, recurrenceDenominator, Nat.cast_add, Nat.cast_one]
    ring
  have hM (n : ℕ) :
      recurrenceFirstCoefficient A h a b c d e n =
        -heunJacobiDiagonal A h a b c d e n / recurrenceDenominator a b c d e n := by
    unfold recurrenceFirstCoefficient heunJacobiDiagonal jacobiLambda
    congr 2
    ring
  have hU (n : ℕ) (hn : 1 ≤ n) :
      recurrenceSecondCoefficient a b c d e n =
        -heunJacobiUpper a b c d e (n - 1) / recurrenceDenominator a b c d e n := by
    simp only [recurrenceSecondCoefficient, heunJacobiUpper, jacobiLambda, Nat.cast_sub hn,
      Nat.cast_one]
    congr 2
    ring
  have hzero :
      heunJacobiRow A h a b c d e k 0 = 0 ↔
        k 1 = recurrenceFirstCoefficient A h a b c d e 0 * k 0 := by
    simp only [heunJacobiRow, hL, hM, zero_add, ite_true, add_zero]
    constructor <;> intro H <;> field_simp [hD 0] at * <;> linear_combination H
  have hs (n : ℕ) (hn : 1 ≤ n) :
      heunJacobiRow A h a b c d e k n = 0 ↔
        k (n + 1) = recurrenceFirstCoefficient A h a b c d e n * k n +
          recurrenceSecondCoefficient a b c d e n * k (n - 1) := by
    simp only [heunJacobiRow, hL, hM, hU n hn, ite_eq_right (by omega : n ≠ 0)]
    constructor <;> intro H <;> field_simp [hD n] at * <;> linear_combination H
  constructor
  · intro H
    exact ⟨hzero.mp (H 0), fun n hn => (hs n hn).mp (H n)⟩
  · rintro ⟨h₀, hS⟩ n
    by_cases hn : n = 0
    · simpa only [hn] using hzero.mpr h₀
    · exact (hs n (by omega)).mpr (hS n (by omega))

/-- The Jacobi recurrence characterizes solutions of the Heun equation off its singularities. -/
private theorem heunJacobi_recurrence {A h a b c d e : ℂ} {k : ℕ → ℂ}
    {u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hseg : segment ℝ (0 : ℂ) 1 ⊆ U)
    (hc : 0 < c.re) (hd : 0 < d.re) (hA : 1 < ‖A‖)
    (_hbalance : a + b + 1 = c + d + e)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hD : ∀ n, recurrenceDenominator a b c d e n ≠ 0)
    (hconv : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N,
      k n * ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z) u atTop U) :
    IsHeunSolutionOn A (a * b * h) a b c d e u (U \ {0, 1, A}) ↔
      k 1 = recurrenceFirstCoefficient A h a b c d e 0 * k 0 ∧
        ∀ n, 1 ≤ n → k (n + 1) = recurrenceFirstCoefficient A h a b c d e n * k n +
          recurrenceSecondCoefficient a b c d e n * k (n - 1) := by
  change TendstoLocallyUniformlyOn (heunJacobiSums c d k) u atTop U at hconv
  have hdif : ∀ᶠ n in atTop, DifferentiableOn ℂ (heunJacobiSums c d k n) U :=
    .of_forall fun n z _ =>
      (analyticAt_heunJacobiSums c d k n z).differentiableAt.differentiableWithinAt
  have ha := (hconv.differentiableOn hdif hU).analyticOnNhd hU
  have hS (z : ℂ) (hz : z ∈ U \ {0, 1, A}) : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ A := by
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hz.2
  rw [← heunJacobiRows_iff_recurrence hD, isHeunSolutionOn_iff_heunOperator hS]
  constructor
  · intro H
    apply heunJacobiRows_eq_zero_of_solution hU hseg hA hc hd hden hconv
    intro z hz
    exact sub_eq_zero.mpr (H z hz).2.2
  · intro H z hz
    refine ⟨(ha z hz.1).differentiableAt, (ha z hz.1).deriv.differentiableAt, ?_⟩
    exact sub_eq_zero.mp (heunResidual_eq_zero_of_jacobiRows_eq_zero hU hc hd hden hconv H z hz.1)

end DLMF.Heun.JacobiExpansion
