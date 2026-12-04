/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous complex characters of the real line and positive ray

The elementary character classifications of Andrews, Askey and Roy, *Special Functions*,
Theorem 1.10.1 and Corollary 1.10.2 (§1.10, pp. 39–42). The trivial character is retained,
and continuity of multiplicative characters is explicit.

## Main results

* `Complex.character_real_eq_exp`: a character of `(ℝ, +)` differentiable at `0` is
  `x ↦ exp (c x)`.
* `Complex.character_pos_eq_cpow`: a continuous character of `(ℝ_{>0}, ·)` is `x ↦ x ^ c`.
-/

public section

namespace Complex

open MeasureTheory Set

/-- A solution `f : ℝ → ℂ` of `f (x + y) = f x f y` that is nonzero at one point and
differentiable at `0` is the exponential `x ↦ exp (f'(0) x)`. Andrews–Askey–Roy, *Special
Functions*, Theorem 1.10.1 (§1.10, pp. 39–42). Nonvanishing at one point forces `f 0 = 1` and
`f x ≠ 0` everywhere. -/
theorem character_real_eq_exp (f : ℝ → ℂ) (hzero : ∃ x₀ : ℝ, f x₀ ≠ 0)
    (hadd : ∀ x y : ℝ, f (x + y) = f x * f y)
    (hdiff : DifferentiableAt ℝ f 0) :
    ∀ x : ℝ, f x = exp (deriv f 0 * x) := by
  obtain ⟨x₀, hx₀⟩ := hzero
  have hf₀ : f 0 = 1 := by
    have h : f x₀ * f 0 = f x₀ * 1 := by simpa only [add_zero, mul_one] using (hadd x₀ 0).symm
    exact mul_left_cancel₀ hx₀ h
  let c := deriv f 0
  have hfd (x : ℝ) : HasDerivAt f (f x * c) x := by
    have hs : HasDerivAt (fun y : ℝ => y - x) 1 x :=
      (hasDerivAt_id x).sub_const x
    have hd := (hdiff.hasDerivAt.scomp_of_eq x hs (sub_self x).symm).const_mul (f x)
    simp only [one_smul] at hd
    apply HasDerivAt.congr_of_eventuallyEq hd
    exact Filter.Eventually.of_forall fun y => by
      change f y = f x * f (y - x)
      rw [← hadd, show x + (y - x) = y by ring]
  let G (x : ℝ) := f x * exp (-c * x)
  have hGd (x : ℝ) : HasDerivAt G 0 x := by
    have h := (hasDerivAt_id (x : ℂ)).const_mul (-c)
    have he := (h.cexp).comp_ofReal
    refine ((hfd x).mul he).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hG : EqOn G (fun _ => (1 : ℂ)) univ := by
    refine isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun x _ => (hGd x).differentiableAt.differentiableWithinAt)
      (differentiableOn_const 1) (fun x _ => by rw [(hGd x).deriv, deriv_const])
      (mem_univ (0 : ℝ)) ?_
    simp [G, hf₀]
  intro x
  let E (x : ℝ) := exp (c * x)
  have he : exp (-c * (x : ℂ)) * E x = 1 := by
    dsimp only [E]
    rw [← Complex.exp_add, show -c * (x : ℂ) + c * x = 0 by ring, Complex.exp_zero]
  have h := congrArg (· * E x) (hG (mem_univ x))
  simpa only [G, mul_assoc, he, mul_one, one_mul] using h

/-- A continuous nonvanishing multiplicative character of positive real numbers is a
complex power `x ↦ x ^ c`. Andrews–Askey–Roy, *Special Functions*, Corollary 1.10.2
(§1.10, pp. 39–42). Powers use the real logarithm of the positive input. -/
theorem character_pos_eq_cpow (g : ℝ → ℂ)
    (hzero : ∀ x : ℝ, 0 < x → g x ≠ 0)
    (hmul : ∀ x y : ℝ, 0 < x → 0 < y → g (x * y) = g x * g y)
    (hcont : ContinuousOn g (Set.Ioi 0)) :
    ∃ c : ℂ, ∀ x : ℝ, 0 < x → g x = (x : ℂ) ^ c := by
  let f (t : ℝ) := g (Real.exp t)
  have hfc : Continuous f := hcont.comp_continuous Real.continuous_exp (fun _ => Real.exp_pos _)
  have hfa (x y : ℝ) : f (x + y) = f x * f y := by
    dsimp only [f]
    rw [Real.exp_add, hmul _ _ (Real.exp_pos _) (Real.exp_pos _)]
  have hf₀ : f 0 ≠ 0 := hzero _ (Real.exp_pos _)
  let P (x : ℝ) := ∫ t in 0..x, f t
  have hP (x : ℝ) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
      hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  obtain ⟨a, ha⟩ : ∃ a : ℝ, P a ≠ 0 := by
    by_contra! h
    have he : P = fun _ => 0 := funext h
    have hh := (hP 0).deriv
    rw [he, deriv_const] at hh
    exact hf₀ hh.symm
  have he (x : ℝ) : P (x + a) - P x = P a * f x := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfc.intervalIntegrable 0 x) (hfc.intervalIntegrable x (x + a))
    have ht : (∫ t in x..x + a, f t) = P a * f x := by
      have hs := intervalIntegral.integral_comp_add_right (a := 0) (b := a) f x
      rw [zero_add, add_comm a x] at hs
      rw [← hs]
      simp_rw [hfa]
      rw [intervalIntegral.integral_mul_const]
    change P x + _ = P (x + a) at h
    rw [ht] at h
    linear_combination -h
  have he' : f = fun x => (P (x + a) - P x) / P a := by
    funext x
    rw [he, mul_comm, mul_div_cancel_right₀ _ ha]
  have hfd : DifferentiableAt ℝ f 0 := by
    rw [he']
    exact (((hP (0 + a)).differentiableAt.comp 0
      ((differentiableAt_id).add_const a)).sub (hP 0).differentiableAt).div_const _
  refine ⟨deriv f 0, fun x hx => ?_⟩
  have h := character_real_eq_exp f ⟨0, hf₀⟩ hfa hfd (Real.log x)
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, mul_comm]
  simpa only [f, Real.exp_log hx] using h

end Complex
