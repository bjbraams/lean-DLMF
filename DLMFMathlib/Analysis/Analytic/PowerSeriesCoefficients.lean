/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.RingTheory.PowerSeries.Log
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Analytic families of formal power-series coefficients

Coefficients of products, powers, substitutions and formal logarithms are analytic
whenever the input coefficients are analytic. These assertions concern finite
coefficient formulas, and require no convergence of the formal series.
Substitution uses the finite coefficient formula
`PowerSeries.coeff_subst_eq_sum_range` from pinned TauCeti. Its formal logarithmic
derivative identity `PowerSeries.logDeriv_mul` gives coefficientwise logarithmic
differentiation, including parameter families with values in a normed coefficient algebra.
-/

public noncomputable section
open Filter
open scoped Topology

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- Every coefficient of the product of two coefficientwise analytic formal-series families
is analytic in the parameter. -/
theorem AnalyticAt.powerSeries_coeff_mul {F G : E → PowerSeries A} {x : E}
    (hF : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y)) x)
    (hG : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (G y)) x) (n : ℕ) :
    AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y * G y)) x := by
  simp only [PowerSeries.coeff_mul]
  exact Finset.analyticAt_fun_sum _ fun p _ => (hF p.1).mul (hG p.2)

/-- Every coefficient of a finite power of a coefficientwise analytic formal-series family
is analytic, without any assumption on the radius of convergence. -/
theorem AnalyticAt.powerSeries_coeff_pow {F : E → PowerSeries A} {x : E}
    (hF : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y)) x) (k n : ℕ) :
    AnalyticAt 𝕜 (fun y => PowerSeries.coeff n ((F y) ^ k)) x := by
  simp only [PowerSeries.coeff_pow]
  exact Finset.analyticAt_fun_sum _ fun l _ =>
    Finset.analyticAt_fun_prod _ fun i _ => hF (l i)

/-- A substitution has analytic coefficients if both inputs do and the inner constant
coefficient vanishes near the parameter point. -/
theorem AnalyticAt.powerSeries_coeff_subst {F G : E → PowerSeries A} {x : E}
    (hF : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y)) x)
    (hG : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (G y)) x)
    (hG0 : ∀ᶠ y in 𝓝 x, PowerSeries.constantCoeff (G y) = 0) (n : ℕ) :
    AnalyticAt 𝕜 (fun y => PowerSeries.coeff n ((F y).subst (G y))) x := by
  -- TauCeti reduces the substituted coefficient to a finite sum.
  have hs : AnalyticAt 𝕜 (fun y => ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (F y) * PowerSeries.coeff n ((G y) ^ k)) x :=
    Finset.analyticAt_fun_sum _ fun k _ => (hF k).mul (AnalyticAt.powerSeries_coeff_pow hG k n)
  apply hs.congr
  filter_upwards [hG0] with y hy
  simp only [PowerSeries.coeff_subst_eq_sum_range (F y) hy, smul_eq_mul]

/-- The formal logarithm has analytic coefficients if the input does and its constant
coefficient is one near the parameter point. No analytic convergence of the series is needed. -/
theorem AnalyticAt.powerSeries_coeff_logOf [Algebra ℚ A]
    {F : E → PowerSeries A} {x : E}
    (hF : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y)) x)
    (hF0 : ∀ᶠ y in 𝓝 x, PowerSeries.constantCoeff (F y) = 1) (n : ℕ) :
    AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (PowerSeries.logOf (F y))) x := by
  have hG : ∀ k, AnalyticAt 𝕜
      (fun y => PowerSeries.coeff k (F y - 1)) x := by
    intro k
    simp only [map_sub]
    exact (hF k).sub analyticAt_const
  have hG0 : ∀ᶠ y in 𝓝 x, PowerSeries.constantCoeff (F y - 1) = 0 := by
    filter_upwards [hF0] with y hy
    simp only [map_sub, map_one, hy, sub_self]
  exact AnalyticAt.powerSeries_coeff_subst (fun _ => analyticAt_const) hG hG0 n

/-- The derivative of a product of coefficientwise differentiable formal-series families
is given by the coefficientwise Leibniz rule. -/
theorem HasDerivAt.powerSeries_coeff_mul {F G : 𝕜 → PowerSeries A}
    {P Q : PowerSeries A} {x : 𝕜}
    (hF : ∀ n, HasDerivAt (fun y => PowerSeries.coeff n (F y)) (PowerSeries.coeff n P) x)
    (hG : ∀ n, HasDerivAt (fun y => PowerSeries.coeff n (G y)) (PowerSeries.coeff n Q) x)
    (n : ℕ) :
    HasDerivAt (fun y => PowerSeries.coeff n (F y * G y))
      (PowerSeries.coeff n (P * G x + F x * Q)) x := by
  simpa only [map_add, PowerSeries.coeff_mul, Finset.sum_add_distrib, Pi.mul_apply] using
    (HasDerivAt.fun_sum fun p (_ : p ∈ Finset.antidiagonal n) => (hF p.1).mul (hG p.2))

/-- Differentiation of a coefficientwise differentiable formal-series family commutes
with its formal derivative. -/
theorem HasDerivAt.powerSeries_coeff_derivative {F : 𝕜 → PowerSeries A}
    {P : PowerSeries A} {x : 𝕜}
    (hF : ∀ n, HasDerivAt (fun y => PowerSeries.coeff n (F y)) (PowerSeries.coeff n P) x)
    (n : ℕ) :
    HasDerivAt (fun y => PowerSeries.coeff n (PowerSeries.derivative (F y)))
      (PowerSeries.coeff n (PowerSeries.derivative P)) x := by
  simpa only [PowerSeries.coeff_derivative] using (hF (n + 1)).mul_const (n + 1 : A)

/-- Coefficientwise parameter differentiation of the formal logarithm is logarithmic
differentiation: `δ(log F) * F = δ F`. The input coefficients need only be analytic at the
parameter point, and the constant coefficient is one nearby. -/
theorem AnalyticAt.powerSeries_mk_deriv_logOf_mul [Algebra ℚ A]
    {F : 𝕜 → PowerSeries A} {x : 𝕜}
    (hF : ∀ n, AnalyticAt 𝕜 (fun y => PowerSeries.coeff n (F y)) x)
    (hF0 : ∀ᶠ y in 𝓝 x, PowerSeries.constantCoeff (F y) = 1) :
    PowerSeries.mk (fun n => deriv (fun y => PowerSeries.coeff n
      (PowerSeries.logOf (F y))) x) * F x =
      PowerSeries.mk (fun n => deriv (fun y => PowerSeries.coeff n (F y)) x) := by
  let S := F x
  let L := PowerSeries.logOf S
  let D := PowerSeries.mk (fun n => deriv (fun y => PowerSeries.coeff n (F y)) x)
  let M := PowerSeries.mk (fun n => deriv (fun y => PowerSeries.coeff n
    (PowerSeries.logOf (F y))) x)
  have hS0 : PowerSeries.constantCoeff S = 1 := hF0.self_of_nhds
  have hL (n : ℕ) := AnalyticAt.powerSeries_coeff_logOf hF hF0 n
  have hFd (n : ℕ) : HasDerivAt (fun y => PowerSeries.coeff n (F y))
      (PowerSeries.coeff n D) x := by
    simpa only [D, PowerSeries.coeff_mk] using (hF n).differentiableAt.hasDerivAt
  have hLd (n : ℕ) : HasDerivAt (fun y => PowerSeries.coeff n (PowerSeries.logOf (F y)))
      (PowerSeries.coeff n M) x := by
    simpa only [M, PowerSeries.coeff_mk] using (hL n).differentiableAt.hasDerivAt
  -- TauCeti supplies the formal logarithmic derivative identity.
  have hX : PowerSeries.derivative L * S = PowerSeries.derivative S := by
    simpa only [PowerSeries.logDeriv_def, L] using PowerSeries.logDeriv_mul S hS0
  have hDX : PowerSeries.derivative M * S + PowerSeries.derivative L * D =
      PowerSeries.derivative D := by
    ext n
    have hl := HasDerivAt.powerSeries_coeff_mul
      (fun n => HasDerivAt.powerSeries_coeff_derivative hLd n) hFd n
    have hr := HasDerivAt.powerSeries_coeff_derivative hFd n
    have he : (fun y => PowerSeries.coeff n
        (PowerSeries.derivative (PowerSeries.logOf (F y)) * F y)) =ᶠ[𝓝 x]
        (fun y => PowerSeries.coeff n (PowerSeries.derivative (F y))) := by
      filter_upwards [hF0] with y hy
      have he := PowerSeries.logDeriv_mul (F y) hy
      rw [PowerSeries.logDeriv_def] at he
      exact congrArg (PowerSeries.coeff n) he
    exact (hl.congr_of_eventuallyEq he.symm).unique hr
  have hD0 : PowerSeries.constantCoeff D = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have he : (fun y => PowerSeries.coeff 0 (F y)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hF0] with y hy
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hy
    exact (hFd 0).unique ((hasDerivAt_const x (1 : A)).congr_of_eventuallyEq he)
  have hM0 : PowerSeries.constantCoeff M = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have he : (fun y => PowerSeries.coeff 0 (PowerSeries.logOf (F y))) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [hF0] with y hy
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hy]
    exact (hLd 0).unique ((hasDerivAt_const x (0 : A)).congr_of_eventuallyEq he)
  let : Invertible S := (PowerSeries.isUnit_iff_constantCoeff.mpr (hS0 ▸ isUnit_one)).invertible
  let : HasUniqueDiv A := .of_module_rat A
  let J := M - D * ⅟S
  have hJd : PowerSeries.derivative J = 0 := by
    apply (isUnit_of_invertible S).pow 2 |>.mul_right_cancel
    simp only [zero_mul]
    dsimp only [J]
    rw [map_sub, Derivation.leibniz, PowerSeries.derivative_invOf]
    simp only [smul_eq_mul]
    have hSI : S * ⅟S = 1 := mul_invOf_self S
    linear_combination S * hDX - D * hX -
      PowerSeries.derivative D * S * hSI +
      D * PowerSeries.derivative S * (S * ⅟S + 1) * hSI
  have hJ0 : PowerSeries.constantCoeff J = 0 := by
    simp only [J, map_sub, map_mul, hM0, hD0, zero_mul, sub_zero]
  have hJ : J = 0 := PowerSeries.derivative.ext
    (hJd.trans (map_zero PowerSeries.derivative).symm) (hJ0.trans (map_zero _).symm)
  have he : M = D * ⅟S := sub_eq_zero.mp hJ
  calc
    _ = M * S := rfl
    _ = (D * ⅟S) * S := congrArg (fun T => T * S) he
    _ = D := by rw [mul_assoc, invOf_mul_self, mul_one]
