module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.TraceSum.ModeFamily
import all DLMF.Mathieu.TraceSum.ModeOverlap
import all DLMF.Mathieu.PeriodicExpansion.ModePairing
import all DLMF.Mathieu.PeriodicExpansion.ModeData
import all DLMF.Mathieu.Properties.FloquetExponents
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The tridiagonal equation for the Mathieu overlap matrix

Green's identity transfers the free derivative term to the free eigenmode. The
multiplication formula for the free modes then gives the two adjacent entries.
-/

noncomputable section

open Complex Set MeasureTheory
open scoped Real

namespace DLMF.Mathieu

/-- Green identity for Mathieu solutions over a full period. -/
private theorem mathieu_green_period {a d q : ℝ} {u v : ℂ → ℂ}
    (hu : IsMathieuSolution a q u) (hv : IsMathieuSolution d 0 v)
    (hpu : ∀ z, u (z + 2 * π) = u z) (hpv : ∀ z, v (z + 2 * π) = v z) :
    ((a : ℂ) - d) * (∫ x in (0 : ℝ)..2 * π, u x * v x) =
      ∫ x in (0 : ℝ)..2 * π, (q : ℂ) * u x * (2 * Complex.cos (2 * x) * v x) := by
  let W (x : ℝ) := deriv u (x : ℂ) * v (x : ℂ) - u (x : ℂ) * deriv v (x : ℂ)
  let F (x : ℝ) := (q : ℂ) * u x * (2 * Complex.cos (2 * x) * v x)
  let G (x : ℝ) := ((a : ℂ) - d) * (u x * v x)
  have hcU := hu.differentiable.continuous.comp continuous_ofReal
  have hcV := hv.differentiable.continuous.comp continuous_ofReal
  have hcF : Continuous F :=
    ((continuous_const (y := (q : ℂ))).mul hcU).mul ((by fun_prop : Continuous
      (fun x : ℝ => 2 * Complex.cos (2 * (x : ℂ)))).mul hcV)
  have hcG : Continuous G := (hcU.mul hcV).const_mul _
  have hD (x : ℝ) : HasDerivAt W (F x - G x) x := by
    have him : HasDerivAt Complex.ofReal (1 : ℂ) x := by
      have H := Complex.ofRealCLM.hasDerivAt (x := x)
      change HasDerivAt Complex.ofReal ((1 : ℝ) : ℂ) x at H
      rwa [ofReal_one] at H
    have h₀ := (hu.differentiable (x : ℂ)).hasDerivAt.comp x him
    have h₁ := (hv.differentiable (x : ℂ)).hasDerivAt.comp x him
    have h₂ := (hu.hasDerivAt_deriv (x : ℂ)).comp x him
    have h₃ := (hv.hasDerivAt_deriv (x : ℂ)).comp x him
    exact ((h₂.mul h₁).sub (h₀.mul h₃)).congr_deriv (by
      simp only [mul_one, Function.comp_apply, mul_zero, zero_mul, zero_sub, F, G]
      ring)
  have hW : W (2 * π) = W 0 := by
    have hu' := deriv_add_of_periodic hpu 0
    have hv' := deriv_add_of_periodic hpv 0
    have hu₀ := hpu 0
    have hv₀ := hpv 0
    simp only [zero_add] at hu' hv' hu₀ hv₀
    simp only [W, ofReal_mul, ofReal_ofNat, ofReal_zero, hu', hv', hu₀, hv₀]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    ((hcF.sub hcG).intervalIntegrable 0 (2 * π))
  change (∫ x in (0 : ℝ)..2 * π, F x - G x) = W (2 * π) - W 0 at H
  rw [hW, sub_self, intervalIntegral.integral_sub (hcF.intervalIntegrable 0 (2 * π))
    (hcG.intervalIntegrable 0 (2 * π))] at H
  dsimp only [G, F] at H
  rw [intervalIntegral.integral_const_mul] at H
  exact (sub_eq_zero.mp H).symm

/-- Recurrence for overlaps of trace modes. -/
private theorem traceOverlap_recurrence (sine odd : Bool) (q : ℝ) (j k : ℕ) :
    traceEigenvalue sine odd q j * traceOverlap sine odd q j k =
      (traceSquare sine odd k + q * traceBias sine odd k) * traceOverlap sine odd q j k +
        (q * traceLink sine odd k) * traceOverlap sine odd q j (k + 1) +
        if k = 0 then 0 else
          (q * traceLink sine odd (k - 1)) * traceOverlap sine odd q j (k - 1) := by
  let u := traceMode sine odd q j
  let v := traceMode sine odd 0
  let a := traceEigenvalue sine odd q j
  let d := traceSquare sine odd k
  let J (k : ℕ) := ∫ x in (0 : ℝ)..2 * π, u x * v k x
  have hc (k : ℕ) : Continuous (fun x : ℝ => u x * v k x) := by
    have hu := isMathieuSolution_periodicMathieuMode q (traceModeIndex sine odd j)
    have hv := isMathieuSolution_periodicMathieuMode 0 (traceModeIndex sine odd k)
    exact (hu.differentiable.continuous.comp continuous_ofReal).mul
      (hv.differentiable.continuous.comp continuous_ofReal)
  have hgreen := mathieu_green_period (a := a) (d := d) (q := q) (u := u) (v := v k)
    (isMathieuSolution_periodicMathieuMode q (traceModeIndex sine odd j))
    (by
      change IsMathieuSolution (traceSquare sine odd k : ℂ) 0 (v k)
      rw [← traceEigenvalue_zero]
      exact isMathieuSolution_periodicMathieuMode 0 (traceModeIndex sine odd k))
    (periodicMathieuMode_periodic q (traceModeIndex sine odd j))
    (periodicMathieuMode_periodic 0 (traceModeIndex sine odd k))
  change ((a : ℂ) - d) * J k =
    ∫ x in (0 : ℝ)..2 * π, (q : ℂ) * u x * (2 * Complex.cos (2 * x) * v k x) at hgreen
  have hcJ (k : ℕ) : (traceOverlap sine odd q j k : ℂ) = (1 / π : ℂ) * J k :=
    ofReal_periodicModeOverlap ..
  let e (k : ℕ) := (traceLink sine odd k : ℂ)
  let c := (traceBias sine odd k : ℂ)
  let b := if k = 0 then (0 : ℂ) else e (k - 1)
  have hmul (x : ℝ) : (q : ℂ) * u x * (2 * Complex.cos (2 * x) * v k x) =
      (q * c) * (u x * v k x) + (q * e k) * (u x * v (k + 1) x) +
        (q * b) * (u x * v (k - 1) x) := by
    rw [traceFreeMode_mul_cos]
    dsimp only [v, b, e, c]
    split_ifs <;> ring
  simp_rw [hmul] at hgreen
  have hI₀ := ((hc k).const_mul ((q : ℂ) * c)).intervalIntegrable (μ := volume) (0 : ℝ) (2 * π)
  have hI₁ := ((hc (k + 1)).const_mul ((q : ℂ) * e k)).intervalIntegrable
    (μ := volume) (0 : ℝ) (2 * π)
  have hI₂ := ((hc (k - 1)).const_mul ((q : ℂ) * b)).intervalIntegrable
    (μ := volume) (0 : ℝ) (2 * π)
  rw [intervalIntegral.integral_add (hI₀.add hI₁) hI₂, intervalIntegral.integral_add hI₀ hI₁,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hgreen
  have H : (a : ℂ) * (traceOverlap sine odd q j k : ℂ) =
      ((d : ℂ) + q * c) * (traceOverlap sine odd q j k : ℂ) +
        (q * e k) * (traceOverlap sine odd q j (k + 1) : ℂ) +
        (q * b) * (traceOverlap sine odd q j (k - 1) : ℂ) := by
    simp only [hcJ]
    linear_combination (1 / π : ℂ) * hgreen
  dsimp only [b, c, e, a, d] at H
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, mul_zero, zero_mul, add_zero] at H ⊢
    exact_mod_cast H
  · simp only [hk, ↓reduceIte] at H ⊢
    exact_mod_cast H

end DLMF.Mathieu
