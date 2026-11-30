/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Paired shifted factorials

The paired infinite shifted factorial `(a exp(i θ), a exp(-i θ); q)∞` is the angular
factor in the Askey–Wilson and Nassrallah–Rahman beta integrals. For `|q|<1` it is
continuous in the real angle, and it is nonzero when also `|a|<1`. The definition
uses the totalized infinite product for every complex parameter and base. Opposite
parameters and the even/odd factors give paired identities with squared base.
-/

public noncomputable section
open Complex DLMF.QSeries
namespace DLMF.QHypergeometric
/-- The paired infinite shifted factorial occurring in trigonometric beta integrals.
Andrews–Askey–Roy, *Special Functions*, §10.8. -/
@[expose]
def pairedShiftedFactorial (a q : ℂ) (θ : ℝ) : ℂ :=
  qPochhammerInf (a * Complex.exp (Complex.I * θ)) q *
    qPochhammerInf (a * Complex.exp (-Complex.I * θ)) q

/-- The paired complex-product formula. -/
theorem pairedShiftedFactorial_def (a q : ℂ) (θ : ℝ) :
    pairedShiftedFactorial a q θ =
      qPochhammerInf (a * Complex.exp (Complex.I * θ)) q *
        qPochhammerInf (a * Complex.exp (-Complex.I * θ)) q := rfl

/-- The paired shifted factorial does not vanish for a parameter in the unit disk. -/
theorem pairedShiftedFactorial_ne_zero {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (θ : ℝ) :
    pairedShiftedFactorial a q θ ≠ 0 := by
  have he (t : ℝ) : ‖exp (I * t)‖ = 1 := by
    rw [norm_exp]
    simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self,
      Real.exp_zero]
  rw [pairedShiftedFactorial_def]
  apply mul_ne_zero
  · apply qPochhammerInf_ne_zero_of_norm_lt_one _ hq
    rwa [norm_mul, he, mul_one]
  · apply qPochhammerInf_ne_zero_of_norm_lt_one _ hq
    rw [neg_mul, ← mul_neg, ← ofReal_neg, norm_mul, he, mul_one]
    exact ha
/-- Continuity of a paired shifted factorial as a function of angle. -/
theorem continuous_pairedShiftedFactorial (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Continuous (pairedShiftedFactorial a q) := by
  have hP := (differentiable_qPochhammerInf_left hq).continuous
  unfold pairedShiftedFactorial
  exact (hP.comp (by fun_prop)).mul (hP.comp (by fun_prop))
/-- Opposite angular parameters combine after squaring the base and doubling the angle. -/
theorem pairedShiftedFactorial_mul_neg_self {a q : ℂ} (hq : ‖q‖ < 1) (θ : ℝ) :
    pairedShiftedFactorial a q θ * pairedShiftedFactorial (-a) q θ =
      pairedShiftedFactorial (a ^ 2) (q ^ 2) (2 * θ) := by
  have he (t : ℝ) : exp (I * ((2 * t : ℝ) : ℂ)) = (exp (I * t)) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hne : exp (-I * ((2 * θ : ℝ) : ℂ)) = (exp (-I * θ)) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    _ = (qPochhammerInf (a * exp (I * θ)) q *
          qPochhammerInf (-(a * exp (I * θ))) q) *
        (qPochhammerInf (a * exp (-I * θ)) q *
          qPochhammerInf (-(a * exp (-I * θ))) q) := by
      simp only [pairedShiftedFactorial_def, neg_mul]
      ring
    _ = _ := by
      rw [qPochhammerInf_mul_neg_self hq,
        qPochhammerInf_mul_neg_self hq]
      simp only [pairedShiftedFactorial_def, he, hne, mul_pow]

/-- Even and odd factors split a paired shifted factorial at squared base. -/
theorem pairedShiftedFactorial_eq_mul_sq_base {a q : ℂ} (hq : ‖q‖ < 1)
    (θ : ℝ) : pairedShiftedFactorial a q θ =
      pairedShiftedFactorial a (q ^ 2) θ * pairedShiftedFactorial (a * q) (q ^ 2) θ := by
  simp only [pairedShiftedFactorial_def]
  rw [qPochhammerInf_eq_mul_sq_base (a := a * exp (I * θ)) hq,
    qPochhammerInf_eq_mul_sq_base (a := a * exp (-I * θ)) hq]
  rw [show a * exp (I * θ) * q = (a * q) * exp (I * θ) by ring,
    show a * exp (-I * θ) * q = (a * q) * exp (-I * θ) by ring]
  ring

end DLMF.QHypergeometric
