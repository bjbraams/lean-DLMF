/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.Basic.Classical
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
import DLMF.OrthogonalPolynomials.LaguerreSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.Confluent.KummerProperties
import ToMathlib.Analysis.SpecialFunctions.ComplexPowerDeriv
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Polynomial continuation of Laguerre identities

The canonical finite polynomial `laguerreExtended` includes every complex parameter,
including values at which an unregularized hypergeometric expression degenerates.
Rodrigues's identity, the equation and recurrences are Olver, *Asymptotics and Special
Functions*, Chapter 2, §7, pp. 48–52, and Kristensson, *Second Order Differential
Equations*, Chapter 7, §§7.2–7.3, pp. 130–132. The locally uniform Jacobi limit is
Kristensson (7.9), p. 130, and Temme, *Special Functions*, Chapter 6, §6.10.

Every variable derivative is entire in the parameter. The equation, derivative identity and
recurrence follow by analytic continuation from the regular-parameter classical identities.
Rodrigues's formula uses Mathlib's Leibniz rule and complex-power derivative formula.
The scaled finite Jacobi sum gives the locally uniform limit; convergence of all derivatives
uses Mathlib's locally uniform holomorphic derivative theorem.
-/

public noncomputable section

open Complex Filter
open DLMF.Hypergeometric
open scoped Topology

namespace DLMF.OrthogonalPolynomials

/-- The finite Laguerre polynomial sum indexed by the complementary exponent. -/
theorem laguerreExtended_eq_reverse_sum (α : ℂ) (n : ℕ) (z : ℂ) :
    laguerreExtended α n z =
      ∑ k ∈ Finset.range (n + 1),
        pochhammer (α + (n - k : ℕ) + 1) k /
          ((k.factorial : ℂ) * (n - k).factorial) * (-z) ^ (n - k) := by
  rw [laguerreExtended, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
  rw [mul_comm ((n - k).factorial : ℂ)]

/-- The scaled finite Jacobi sum separates a normalized Pochhammer symbol and a
power tending to one; the scaling parameter is nonzero. -/
theorem jacobiExtended_scaled_eq_sum (α b : ℂ) (n : ℕ) (z : ℂ) (hb : b ≠ 0) :
    jacobiExtended α b n (1 - 2 * z / b) =
      ∑ k ∈ Finset.range (n + 1),
        pochhammer (α + (n - k : ℕ) + 1) k /
          ((k.factorial : ℂ) * (n - k).factorial) *
            (pochhammer ((k : ℂ) + 1 + b) (n - k) / b ^ (n - k)) *
              (-z) ^ (n - k) * (1 - z / b) ^ k := by
  rw [jacobiExtended, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hα : α + (n : ℂ) - k + 1 = α + (n - k : ℕ) + 1 := by
    rw [Nat.cast_sub hkn]
    ring
  have hβ : b + (k : ℂ) + 1 = (k : ℂ) + 1 + b := by ring
  have h₁ : 1 - 2 * z / b - 1 = 2 * (-z / b) := by ring
  have h₂ : 1 - 2 * z / b + 1 = 2 * (1 - z / b) := by ring
  rw [hα, hβ, h₁, h₂, mul_pow, mul_pow, div_pow]
  have hpow : (2 : ℂ) ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow]
  field_simp


/-- Every derivative in the variable of a continued Laguerre polynomial is entire in
its parameter. -/
theorem differentiable_iteratedDeriv_laguerreExtended (n k : ℕ) (z : ℂ) :
    Differentiable ℂ fun α : ℂ => iteratedDeriv k (laguerreExtended α n) z := by
  have he (α : ℂ) : iteratedDeriv k (laguerreExtended α n) z =
      ∑ j ∈ Finset.range (n + 1),
        DLMF.Hypergeometric.pochhammer (α + j + 1) (n - j) /
          ((j.factorial : ℂ) * (n - j).factorial) *
            iteratedDeriv k (fun t : ℂ => (-t) ^ j) z := by
    unfold laguerreExtended
    rw [iteratedDeriv_fun_sum (fun j _ =>
      (contDiff_const.mul (contDiff_id.neg.pow j)).contDiffAt)]
    simp only [iteratedDeriv_const_mul_field]
  simp_rw [he]
  refine Differentiable.fun_sum fun j _ => ?_
  refine Differentiable.mul (Differentiable.div_const ?_ _) (differentiable_const _)
  exact (ascPochhammer ℂ (n - j)).differentiable.comp
    ((differentiable_id.add_const _).add_const _)

/-- Rodrigues's formula after polynomial continuation in the Laguerre parameter.
The variable is in the principal slit plane, so all powers share one logarithm.
Kristensson, Chapter 7, §7.2, pp. 130–132; Olver, Chapter 2, §7, pp. 48–49. -/
theorem laguerreExtended_rodrigues (α : ℂ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    laguerreExtended α n z =
      z ^ (-α) * exp z / n.factorial *
        iteratedDeriv n (fun t : ℂ => t ^ ((n : ℂ) + α) * exp (-t)) z := by
  have hpowdiff : ContDiffAt ℂ n (fun t : ℂ => t ^ ((n : ℂ) + α)) z := by
    have h : AnalyticAt ℂ (fun t : ℂ => t ^ ((n : ℂ) + α)) z :=
      analyticAt_id.cpow analyticAt_const hz
    exact h.contDiffAt
  rw [iteratedDeriv_fun_mul hpowdiff
    (by fun_prop : ContDiffAt ℂ n (fun t : ℂ => exp (-t)) z), Finset.mul_sum]
  rw [laguerreExtended, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
  rw [iteratedDeriv_cpow_const _ _ hz]
  have hneg : iteratedDeriv (n - k) (fun t : ℂ => exp (-t)) z =
      (-1 : ℂ) ^ (n - k) * exp (-z) := by
    simpa only [neg_one_mul] using congrFun (iteratedDeriv_cexp_const_mul (n - k) (-1)) z
  have hp : Polynomial.eval ((n : ℂ) + α) (descPochhammer ℂ k) =
      pochhammer (α + (n - k : ℕ) + 1) k := by
    rw [descPochhammer_eval_eq_ascPochhammer, pochhammer]
    congr 1
    rw [Nat.cast_sub hkn]
    ring
  rw [hneg, hp, exp_neg]
  have hpower : z ^ (-α) * z ^ ((n : ℂ) + α - k) = z ^ (n - k) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hz), ← cpow_natCast]
    congr 1
    rw [Nat.cast_sub hkn]
    ring
  have hchoose : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnfac : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [neg_pow]
  have he := exp_ne_zero z
  field_simp [hfac, hkfac, hnfac, he]
  rw [← hchoose, ← hpower]
  ring

/-- The polynomial continuation satisfies the Laguerre equation at every complex
argument, including the origin and exceptional parameters. Olver, Chapter 2, §7,
pp. 49–52. -/
theorem laguerreExtended_differential_equation (α : ℂ) (n : ℕ) (z : ℂ) :
    z * iteratedDeriv 2 (laguerreExtended α n) z +
      (α + 1 - z) * deriv (laguerreExtended α n) z + n * laguerreExtended α n z = 0 := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => z * iteratedDeriv 2 (laguerreExtended a n) z +
      (a + 1 - z) * deriv (laguerreExtended a n) z + n * laguerreExtended a n z)
    (g := fun _ => 0) ?_ (differentiable_const 0) ?_ α
  · have h₀ := differentiable_laguerreExtended n z
    have h₁ : Differentiable ℂ fun a : ℂ => deriv (laguerreExtended a n) z := by
      simpa only [iteratedDeriv_one] using
        differentiable_iteratedDeriv_laguerreExtended n 1 z
    have h₂ := differentiable_iteratedDeriv_laguerreExtended n 2 z
    fun_prop
  · intro a ha
    have hc : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith)
    have he : laguerreExtended a n = laguerrePolynomialL a n :=
      funext (laguerreExtended_eq hc n)
    simpa only [he, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      laguerrePolynomialL_differential_equation ha n z

/-- The derivative identity holds for every complex Laguerre parameter.
Olver, Chapter 2, §7.4, pp. 50–52. -/
theorem deriv_laguerreExtended (α : ℂ) (n : ℕ) (z : ℂ) :
    deriv (laguerreExtended α (n + 1)) z = -laguerreExtended (α + 1) n z := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => deriv (laguerreExtended a (n + 1)) z)
    (g := fun a : ℂ => -laguerreExtended (a + 1) n z) ?_ ?_ ?_ α
  · simpa only [iteratedDeriv_one] using
      differentiable_iteratedDeriv_laguerreExtended (n + 1) 1 z
  · have h := differentiable_laguerreExtended n z
    fun_prop
  · intro a ha
    have hc : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith)
    have hc' : ∀ k : ℕ, (a + 1) + 1 ≠ -(k : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith)
    have he : laguerreExtended a (n + 1) = laguerrePolynomialL a (n + 1) :=
      funext (laguerreExtended_eq hc (n + 1))
    rw [he, laguerreExtended_eq hc']
    exact laguerrePolynomialL_derivative ha n z

/-- The polynomial three-term Laguerre recurrence, including exceptional complex
parameters. Indices start at `n,n+1,n+2` to avoid a negative-degree convention.
Olver, Chapter 2, §7.4, pp. 50–52. -/
theorem laguerreExtended_recurrence (α : ℂ) (n : ℕ) (z : ℂ) :
    (n + 2 : ℂ) * laguerreExtended α (n + 2) z =
      (2 * n + α + 3 - z) * laguerreExtended α (n + 1) z -
        (n + α + 1) * laguerreExtended α n z := by
  refine eq_of_differentiable_of_re_gt
    (f := fun a : ℂ => (n + 2 : ℂ) * laguerreExtended a (n + 2) z)
    (g := fun a : ℂ => (2 * n + a + 3 - z) * laguerreExtended a (n + 1) z -
      (n + a + 1) * laguerreExtended a n z) ?_ ?_ ?_ α
  · have h := differentiable_laguerreExtended (n + 2) z
    fun_prop
  · have h₀ := differentiable_laguerreExtended n z
    have h₁ := differentiable_laguerreExtended (n + 1) z
    fun_prop
  · intro a ha
    have hc : ∀ k : ℕ, a + 1 ≠ -(k : ℂ) :=
      Complex.ne_neg_natCast_of_re_pos (by
        simp only [Complex.add_re, Complex.one_re]
        linarith)
    simp only [laguerreExtended_eq hc]
    exact laguerrePolynomialL_recurrence ha n z

/-- The `n`th derivative is `(-1)^n`, so the polynomial always has degree exactly
`n`, independently of its parameter. Olver, Chapter 2, §7, pp. 48–49. -/
theorem iteratedDeriv_laguerreExtended_self (α : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (laguerreExtended α n) z = (-1 : ℂ) ^ n := by
  induction n generalizing α with
  | zero => simp only [iteratedDeriv_zero, laguerreExtended_zero, pow_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (laguerreExtended α (n + 1)) =
        fun t => -laguerreExtended (α + 1) n t := funext (deriv_laguerreExtended α n)
    rw [he, iteratedDeriv_fun_neg, ih, pow_succ]
    ring

/-- The Jacobi-to-Laguerre limit holds locally uniformly in the complex argument
for every complex parameter, using the genuine polynomial continuations on both
sides. Kristensson (7.9), p. 130; Temme, Chapter 6, §6.10. -/
theorem tendstoLocallyUniformly_jacobiExtended_laguerreExtended (α : ℂ) (n : ℕ) :
    TendstoLocallyUniformly
      (fun b : ℝ => fun z : ℂ => jacobiExtended α b n (1 - 2 * z / b))
      (laguerreExtended α n) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  have hinv : Tendsto (fun b : ℝ => (b : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hvar : Tendsto (fun p : ℝ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have hfixed : Tendsto (fun p : ℝ × ℂ => laguerreExtended α n p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (laguerreExtended α n z)) := by
    apply Continuous.tendsto _ z |>.comp hvar
    unfold laguerreExtended
    fun_prop
  have hsum : Tendsto (fun p : ℝ × ℂ => ∑ k ∈ Finset.range (n + 1),
        pochhammer (α + (n - k : ℕ) + 1) k /
          ((k.factorial : ℂ) * (n - k).factorial) *
            (pochhammer ((k : ℂ) + 1 + p.1) (n - k) / (p.1 : ℂ) ^ (n - k)) *
              (-p.2) ^ (n - k) * (1 - p.2 / p.1) ^ k)
      (atTop ×ˢ 𝓝 z) (𝓝 (laguerreExtended α n z)) := by
    rw [laguerreExtended_eq_reverse_sum]
    have hinv' := hinv.comp (tendsto_fst : Tendsto (fun p : ℝ × ℂ => p.1)
      (atTop ×ˢ 𝓝 z) atTop)
    have hone : Tendsto (fun p : ℝ × ℂ => 1 - p.2 / p.1)
        (atTop ×ˢ 𝓝 z) (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, mul_zero, sub_zero, div_eq_mul_inv] using
        tendsto_const_nhds.sub (hvar.mul hinv')
    apply tendsto_finsetSum
    intro k _
    have hcoeff := (DLMF.Confluent.tendsto_pochhammer_add_div_pow
      ((k : ℂ) + 1) (n - k)).comp
        (tendsto_fst : Tendsto (fun p : ℝ × ℂ => p.1) (atTop ×ˢ 𝓝 z) atTop)
    simpa only [Function.comp_def, mul_one, one_pow] using
      ((hcoeff.const_mul _).mul (hvar.neg.pow (n - k))).mul (hone.pow k)
  have hfam : Tendsto (fun p : ℝ × ℂ => jacobiExtended α p.1 n (1 - 2 * p.2 / p.1))
      (atTop ×ˢ 𝓝 z) (𝓝 (laguerreExtended α n z)) := by
    apply hsum.congr'
    filter_upwards [(tendsto_fst : Tendsto (fun p : ℝ × ℂ => p.1)
      (atTop ×ˢ 𝓝 z) atTop).eventually (eventually_gt_atTop 0)] with p hp
    exact (jacobiExtended_scaled_eq_sum α p.1 n p.2
      (ofReal_ne_zero.mpr hp.ne')).symm
  exact (hfixed.prodMk_nhds hfam).mono_right (nhds_le_uniformity _)

/-- Every monomial coefficient in the Jacobi-to-Laguerre limit converges. At the
origin its `k`th derivative is `k!` times that coefficient, so the derivative
formulation is independent of a second polynomial representation.
Kristensson (7.9), p. 130; Temme, Chapter 6, §6.10. -/
theorem tendsto_iteratedDeriv_jacobiExtended_laguerreExtended
    (α : ℂ) (n k : ℕ) :
    Tendsto (fun b : ℝ =>
      iteratedDeriv k (fun z : ℂ => jacobiExtended α b n (1 - 2 * z / b)) 0)
      atTop (𝓝 (iteratedDeriv k (laguerreExtended α n) 0)) := by
  have hdiff (b : ℝ) :
      Differentiable ℂ (fun z : ℂ => jacobiExtended α b n (1 - 2 * z / b)) := by
    unfold jacobiExtended
    fun_prop
  have hall (m : ℕ) : TendstoLocallyUniformlyOn
      (fun b : ℝ => iteratedDeriv m (fun z : ℂ => jacobiExtended α b n (1 - 2 * z / b)))
      (iteratedDeriv m (laguerreExtended α n)) atTop Set.univ := by
    induction m with
    | zero =>
      have h := tendstoLocallyUniformly_jacobiExtended_laguerreExtended α n
      simpa only [iteratedDeriv_zero] using h.tendstoLocallyUniformlyOn
    | succ m ih =>
      have h := ih.deriv (Eventually.of_forall fun b =>
        ((hdiff b).contDiff.differentiable_iteratedDeriv' m).differentiableOn) isOpen_univ
      simpa only [iteratedDeriv_succ, Function.comp_def] using h
  exact (hall k).tendsto_at (Set.mem_univ 0)

end DLMF.OrthogonalPolynomials
