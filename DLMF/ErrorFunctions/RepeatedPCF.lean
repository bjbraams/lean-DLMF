/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.BoundsAsymptotics.GaussianRemainders
public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.Confluent.Basic.Tricomi
import DLMF.ParabolicCylinder.ElementaryProperties
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.ErrorFunctions.BoundsAsymptotics.ContinuedFractions
import DLMF.ErrorFunctions.Relations
import DLMF.ParabolicCylinder.EquationAndIntegrals
import DLMF.IncompleteGamma.FractionTools
import DLMF.Confluent.Relations
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Order.Interval.Finset.Box
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import Mathlib.Analysis.Convex.Contractible

/-!
# Repeated `erfc` integrals through parabolic cylinder functions

The Hh functions and the repeated `erfc` integrals in terms of `U(a, x)`, and from these the
initial values, derivatives, recurrence, differential equation and power series of `iⁿ erfc(z)`
(DLMF 7.18.1–7.18.7).

## Main definitions

* `gaussianProbabilityHh`: Jeffreys's probability function `Hh_n`.

## Main results

* `iteratedErfc_initial`, `iteratedErfc_tail`: the initial values and the recursive integral
  definition (DLMF 7.18.1, 7.18.2).
* `hasDerivAt_iteratedErfc`, `iteratedDeriv_scaled_erfc`: derivatives (DLMF 7.18.3, 7.18.4).
* `iteratedErfc_ode`, `iteratedErfc_general_solution`: the differential equation and its
  general solution (DLMF 7.18.5).
* `iteratedErfc_hasSum`: the power series (DLMF 7.18.6).
* `iteratedErfc_recurrence`: the three-term recurrence (DLMF 7.18.7).

## Implementation notes

The power series uses Mathlib's `Complex.hasSum_taylorSeries_of_entire` and the weighted
parabolic-cylinder derivative ladder, retaining the zeros of the reciprocal Gamma function in
the higher coefficients.

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat Interval
open DLMF.Core

namespace DLMF.Confluent

/-- Jeffreys probability function Hh_n with its Gaussian-tail normalization. -/
@[expose]
def gaussianProbabilityHh (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ)^n/(n.factorial : ℂ)*exp (-(z+t)^2/2)

/-- Completing the square identifies the Gaussian probability moments with cylinder U. -/
theorem gaussianProbabilityHh_eq_parabolicCylinderU (n : ℕ) (z : ℂ) :
    gaussianProbabilityHh n z=exp (-z^2/4)*parabolicCylinderU (n+1/2) z := by
  rw [parabolicCylinderU_eq_integral
      (by simp only [add_re, natCast_re]; norm_num; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])]
  rw [show (1/2:ℂ)+(n+1/2)=(n:ℂ)+1 by ring, Gamma_nat_eq_factorial,
    show (n:ℂ)+1/2-1/2=n by ring]
  simp only [cpow_natCast]
  rw [gaussianProbabilityHh, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  calc
    (t:ℂ)^n/(n.factorial:ℂ)*exp (-(z+t)^2/2)=
        (t:ℂ)^n/(n.factorial:ℂ)*(exp (-z^2/4)*exp (-z^2/4)*exp (-(t:ℂ)^2/2-z*t)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring
    _ = _ := by ring

/-- The Gaussian change of scale, with its Jacobian and moment power retained. -/
theorem gaussianProbabilityHh_sqrt_two (n : ℕ) (z : ℂ) :
    gaussianProbabilityHh n ((Real.sqrt 2:ℂ)*z)=(Real.sqrt 2:ℂ)^(n+1)*
      ∫ t : ℝ in Ioi 0, (t:ℂ)^n/(n.factorial:ℂ)*exp (-(z+t)^2) := by
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  let F : ℝ → ℂ := fun t => (t:ℂ)^n/(n.factorial:ℂ)*exp (-((Real.sqrt 2:ℂ)*z+t)^2/2)
  have hc := integral_comp_mul_left_Ioi' F 0 hspos
  simp only [mul_zero, Complex.real_smul] at hc
  calc
    gaussianProbabilityHh n ((Real.sqrt 2:ℂ)*z)=(Real.sqrt 2:ℂ)*∫ t : ℝ in Ioi 0,
        F (Real.sqrt 2*t) := hc.symm
    _ = (Real.sqrt 2:ℂ)*∫ t : ℝ in Ioi 0,
        (Real.sqrt 2:ℂ)^n*((t:ℂ)^n/(n.factorial:ℂ)*exp (-(z+t)^2)) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [F]
      push_cast
      rw [mul_pow]
      have he : -((Real.sqrt 2:ℂ)*z+(Real.sqrt 2:ℂ)*t)^2/2=-(z+t)^2 := by
        rw [← mul_add, mul_pow, hs]
        ring
      rw [he]
      ring
    _ = _ := by rw [integral_const_mul, pow_succ]; ring

/-- A natural-power normalization of the repeated complementary Gaussian integral. -/
theorem iteratedErfc_eq_parabolicCylinderU_nat (n : ℕ) (z : ℂ) :
    iteratedErfc n z=2/((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n+1))*
      exp (-z^2/2)*parabolicCylinderU (n+1/2) ((Real.sqrt 2:ℂ)*z) := by
  have hs0 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hH := gaussianProbabilityHh_eq_parabolicCylinderU n ((Real.sqrt 2:ℂ)*z)
  have hS := gaussianProbabilityHh_sqrt_two n z
  rw [mul_pow, hs, show -(2*z^2)/4=-z^2/2 by ring] at hH
  rw [iteratedErfc, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((n : ℤ) = -1) by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((n : ℤ) < 0) by omega))]
  simp only [Int.toNat_natCast]
  calc
    2/(Real.sqrt π:ℂ)*(∫ t : ℝ in Ioi 0, (t:ℂ)^n/(n.factorial:ℂ)*exp (-(z+t)^2)) =
        2/(Real.sqrt π:ℂ)*(gaussianProbabilityHh n ((Real.sqrt 2:ℂ)*z)/(Real.sqrt 2:ℂ)^(n+1)) := by
      rw [hS]
      field_simp
    _ = _ := by rw [hH]; ring

/-- The positive square-root normalization agrees with the natural Gaussian scale. -/
theorem iteratedErfc_normalization (n : ℕ) :
    ((2:ℂ)^((n:ℤ)-1)*π)^(1/2:ℂ)=(Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n+1)/2 := by
  have hpow : (2:ℝ)^((n:ℤ)-1)=(2:ℝ)^n/2 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  have hc : (2:ℂ)^((n:ℤ)-1)*π=(((2:ℝ)^n/2)*π:ℝ) := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, hpow]
  have hexp : (((2:ℝ)^n/2*π:ℝ):ℂ)^(1/2:ℂ)=(Real.sqrt ((2:ℝ)^n/2*π):ℂ) := by
    have h := Complex.ofReal_cpow (show 0 ≤ (2:ℝ)^n/2*π by positivity) (1/2:ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
    exact h.symm
  rw [hc,hexp]
  have hr : Real.sqrt ((2:ℝ)^n/2*π)=Real.sqrt π*(Real.sqrt 2)^(n+1)/2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp := Real.sq_sqrt Real.pi_pos.le
    have hh := Real.sq_sqrt (show 0 ≤ (2:ℝ)^n/2*π by positivity)
    have he : (Real.sqrt π*(Real.sqrt 2)^(n+1)/2)^2=(2:ℝ)^n/2*π := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm (n+1) 2, pow_mul, hs, hp, pow_succ]
      ring
    nlinarith [show 0 ≤ Real.sqrt π*(Real.sqrt 2)^(n+1)/2 by positivity,
      Real.sqrt_nonneg ((2:ℝ)^n/2*π)]
  rw [hr]
  push_cast
  rfl

/-- `i⁻¹erfc z = (2/√π) e^{-z²}` and `i⁰erfc z = erfc z` (DLMF 7.18.1). -/
@[dlmf 7.18.E1]
theorem iteratedErfc_initial (z : ℂ) :
    iteratedErfc (-1) z=2/Real.sqrt π*exp (-z^2) ∧ iteratedErfc 0 z=erfc z := by
  refine ⟨by simp [iteratedErfc], ?_⟩
  have h0 := iteratedErfc_eq_parabolicCylinderU_nat 0 z
  norm_num only [Nat.cast_zero] at h0
  rw [h0, parabolicCylinderU_half]
  have hs0 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hπ0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rw [show ((Real.sqrt 2:ℂ)*z)/(Real.sqrt 2:ℂ)=z by field_simp,
    mul_pow, hs, show (2*z^2)/4=z^2/2 by ring]
  rw [show (Real.sqrt (π/2):ℂ)=(Real.sqrt π:ℂ)/(Real.sqrt 2:ℂ)
      by exact_mod_cast Real.sqrt_div Real.pi_pos.le 2]
  rw [← mul_assoc, show 2/((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(0+1))*exp (-z^2/2)*
      ((Real.sqrt π:ℂ)/(Real.sqrt 2:ℂ)*exp (z^2/2))=
      (2/(Real.sqrt 2:ℂ)^2)*(exp (-z^2/2)*exp (z^2/2)) by field_simp; ring,
    hs, ← Complex.exp_add, show -z^2/2+z^2/2=(0:ℂ) by ring]
  simp

/-- Integer-index form of the Gaussian-cylinder bridge, including the initial index -1. -/
theorem iteratedErfc_eq_parabolicCylinderU_int (n : ℤ) (hn : -1≤n) (z : ℂ) :
    iteratedErfc n z=2/((Real.sqrt π:ℂ)*(Real.sqrt 2:ℂ)^(n+1))*
      exp (-z^2/2)*parabolicCylinderU ((n:ℂ)+1/2) ((Real.sqrt 2:ℂ)*z) := by
  by_cases h : n = -1
  · subst n
    norm_num only [Int.cast_neg, Int.cast_one, neg_add_cancel, zpow_zero, mul_one]
    rw [show -(1/2:ℂ)= -1/2 by ring, parabolicCylinderU_neg_half, (iteratedErfc_initial z).1,
      mul_pow, show (Real.sqrt 2:ℂ)^2=2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · have hn0 : 0≤n := by omega
    lift n to ℕ using hn0 with m
    simpa only [Int.cast_natCast, ← Int.natCast_add_one, zpow_natCast] using
        iteratedErfc_eq_parabolicCylinderU_nat m z

/-- Entire differentiability of every nonnegative repeated erfc integral. -/
theorem differentiable_iteratedErfc (n : ℕ) : Differentiable ℂ (iteratedErfc n) := by
  have he := funext (iteratedErfc_eq_parabolicCylinderU_nat n)
  rw [he]
  have hU : Differentiable ℂ (parabolicCylinderU ((n:ℂ)+1/2)) := fun z =>
      (hasDerivAt_parabolicCylinderU _ z).differentiableAt
  fun_prop

/-- At `z`, the function `(iteratedErfc n)` has derivative `(-iteratedErfc ((n : ℤ)-1) z)`. -/
@[dlmf 7.18.E3]
theorem hasDerivAt_iteratedErfc (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedErfc n) (-iteratedErfc ((n : ℤ)-1) z) z := by
  let s : ℂ := Real.sqrt 2
  let c (k : ℤ) : ℂ := 2/((Real.sqrt π:ℂ)*s^(k+1))
  have hs : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have hc : c ((n:ℤ)-1)=c n*s := by
    dsimp [c]
    rw [sub_add_cancel, zpow_add₀ hs0, zpow_one]
    field_simp
  have he : iteratedErfc n = fun w => c n*exp (-w^2/2)*parabolicCylinderU ((n:ℂ)+1/2) (s*w) := by
    funext w
    exact iteratedErfc_eq_parabolicCylinderU_int n (by omega) w
  rw [he]
  have hd : HasDerivAt (fun w : ℂ => exp (-w^2/2)) (-z*exp (-z^2/2)) z := by
    convert (((hasDerivAt_pow 2 z).neg).div_const 2).cexp using 1
    simp only [Pi.neg_apply]
    ring
  have hu := (hasDerivAt_parabolicCylinderU ((n:ℂ)+1/2) (s*z)).comp z
      ((hasDerivAt_id z).const_mul s)
  refine (((hd.const_mul (c n)).mul hu).congr_of_eventuallyEq
      (Eventually.of_forall fun w=>rfl)).congr_deriv ?_
  rw [iteratedErfc_eq_parabolicCylinderU_int ((n:ℤ)-1) (by omega), ← deriv_parabolicCylinderU]
  change _ = -(c ((n:ℤ)-1)*exp (-z^2/2)*parabolicCylinderU (((n:ℤ)-1:ℤ)+1/2) (s*z))
  rw [hc]
  have hr := parabolicCylinderU_recurrence_sub ((n:ℂ)+1/2) (s*z)
  norm_num only [Int.cast_sub, Int.cast_natCast, Int.cast_one] at *
  rw [show (n:ℂ)-1+1/2=n+1/2-1 by ring]
  simp only [Function.comp_apply]
  linear_combination (norm := ring_nf) c n*s*exp (-z^2/2)*hr
  rw [hs]
  ring

/-- The repeated erfc integrals decay along the positive real direction. -/
theorem tendsto_iteratedErfc_add_atTop (n : ℕ) (z : ℂ) :
    Tendsto (fun R : ℝ => iteratedErfc n (z+R)) atTop (𝓝 0) := by
  have hdef (w : ℂ) : iteratedErfc n w =
      2/Real.sqrt π*(∫ t : ℝ in Ioi 0, (t : ℂ)^n/(n.factorial : ℂ)*exp (-(w+t)^2)) := by
    have h1 : ¬((n:ℤ) = -1) := by omega
    have h2 : ¬((n:ℤ) < 0) := by omega
    simp only [iteratedErfc, h1, h2, ite_false, Int.toNat_natCast]
  set M : ℝ := ∫ t : ℝ in Ioi 0, t^n/(n.factorial:ℝ)*Real.exp (-t^2)
  have hgi : IntegrableOn (fun t : ℝ => t^n/(n.factorial:ℝ)*Real.exp (-t^2)) (Ioi 0) := by
    have : IntegrableOn (fun t : ℝ => t^(n:ℝ)*Real.exp (-1*t^2)/(n.factorial:ℝ)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
        (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).div_const (n.factorial:ℝ)
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast]; ring_nf
  have hev : ∀ᶠ R : ℝ in atTop, ‖iteratedErfc n (z+R)‖ ≤
      2/Real.sqrt π*(Real.exp (z.im^2)*M)*Real.exp (-(z.re+R)^2) := by
    filter_upwards [eventually_ge_atTop (-z.re)] with R hR
    have hxR : 0 ≤ z.re+R := by linarith
    rw [hdef, norm_mul]
    have h2 : ‖(2:ℂ)/(Real.sqrt π:ℂ)‖ = 2/Real.sqrt π := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb : ∀ t ∈ Ioi (0:ℝ), ‖(t : ℂ)^n/(n.factorial : ℂ)*exp (-(z+R+t)^2)‖ ≤
        Real.exp (z.im^2)*Real.exp (-(z.re+R)^2)*(t^n/(n.factorial:ℝ)*Real.exp (-t^2)) := by
      intro t ht
      have ht : (0:ℝ) < t := ht
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        Complex.norm_natCast, Complex.norm_exp]
      have hre : (-(z+(R:ℂ)+(t:ℂ))^2).re = -((z.re+R+t)^2) + z.im^2 := by
        simp [sq]; ring
      rw [hre]
      have hle : Real.exp (-((z.re+R+t)^2) + z.im^2) ≤
          Real.exp (z.im^2)*Real.exp (-(z.re+R)^2)*Real.exp (-t^2) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_nonneg hxR ht.le]
      calc t^n/(n.factorial:ℝ)*Real.exp (-((z.re+R+t)^2) + z.im^2)
          ≤ t^n/(n.factorial:ℝ)*(Real.exp (z.im^2)*Real.exp (-(z.re+R)^2)*Real.exp (-t^2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    calc ‖∫ t : ℝ in Ioi 0, (t : ℂ)^n/(n.factorial : ℂ)*exp (-(z+R+t)^2)‖
        ≤ ∫ t : ℝ in Ioi 0, Real.exp (z.im^2)*Real.exp (-(z.re+R)^2)*
            (t^n/(n.factorial:ℝ)*Real.exp (-t^2)) :=
          norm_integral_le_of_norm_le (hgi.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hb))
      _ = _ := by rw [integral_const_mul]; ring
  refine squeeze_zero_norm' hev ?_
  have : Tendsto (fun R : ℝ => -(z.re+R)^2) atTop atBot := by
    have h1 : Tendsto (fun R : ℝ => z.re+R) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
    exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp h1)
  simpa using (Real.tendsto_exp_atBot.comp this).const_mul (2/Real.sqrt π*(Real.exp (z.im^2)*M))

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => iteratedErfc ((n :
ℤ)-1) (z+t)) 0 (iteratedErfc n z)`. -/
@[dlmf 7.18.E2]
theorem iteratedErfc_tail (n : ℕ) (z : ℂ) :
    HasIntegralAtTop (fun t : ℝ => iteratedErfc ((n : ℤ)-1) (z+t)) 0 (iteratedErfc n z) := by
  have hcont : Continuous (iteratedErfc ((n:ℤ)-1)) := by
    cases n with
    | zero =>
      have : iteratedErfc (((0:ℕ):ℤ)-1) = fun w => 2/Real.sqrt π*exp (-w^2) := by
        funext w; simp
      rw [this]; fun_prop
    | succ m =>
      have : ((m+1:ℕ):ℤ)-1 = ((m:ℕ):ℤ) := by push_cast; ring
      rw [this]; exact (differentiable_iteratedErfc m).continuous
  have hR : ∀ R : ℝ, (∫ t in (0:ℝ)..R, iteratedErfc ((n : ℤ)-1) (z+t)) =
      iteratedErfc n z - iteratedErfc n (z+R) := by
    intro R
    have hd : ∀ x ∈ uIcc (0:ℝ) R, HasDerivAt (fun t : ℝ => -iteratedErfc n (z+t))
        (iteratedErfc ((n : ℤ)-1) (z+x)) x := by
      intro x _
      have h2 : HasDerivAt (fun t : ℝ => z+(t:ℂ)) 1 x := by
        simpa using ((hasDerivAt_id (x:ℂ)).const_add z).comp_ofReal
      have h3 := ((hasDerivAt_iteratedErfc n (z+x)).comp x h2).neg
      exact h3.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcont.comp (by fun_prop : Continuous fun t : ℝ => z+(t:ℂ))).intervalIntegrable _ _)]
    simp; ring
  refine ⟨fun R _ =>
    (hcont.comp (by fun_prop : Continuous fun t : ℝ => z + (t : ℂ))).intervalIntegrable 0 R,
    ?_⟩
  simp_rw [hR]
  simpa using (tendsto_iteratedErfc_add_atTop n z).const_sub (iteratedErfc n z)

/-- The recurrence `iⁿerfc z = -(z/n) iⁿ⁻¹erfc z + (1/(2n)) iⁿ⁻²erfc z` for `n ≥ 1` (DLMF 7.18.7).
-/
@[dlmf 7.18.E7]
theorem iteratedErfc_recurrence {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    iteratedErfc n z = -z/n*iteratedErfc ((n : ℤ)-1) z+1/(2*n)*iteratedErfc ((n : ℤ)-2) z := by
  let s : ℂ := Real.sqrt 2
  have hs : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iteratedErfc_eq_parabolicCylinderU_int n (by omega),
      iteratedErfc_eq_parabolicCylinderU_int ((n:ℤ)-1) (by omega),
    iteratedErfc_eq_parabolicCylinderU_int ((n:ℤ)-2) (by omega)]
  change 2/((Real.sqrt π:ℂ)*s^((n:ℤ)+1))*exp (-z^2/2)*parabolicCylinderU ((n:ℂ)+1/2) (s*z) = _
  have hp : s^((n:ℤ)+1)=s^((n:ℤ)-1)*2 := by
    rw [show (n:ℤ)+1=(n-1)+2 by ring, zpow_add₀ hs0, zpow_ofNat, hs]
  have hq : s^(n:ℤ)=s^((n:ℤ)-1)*s := by
    calc
      s^(n:ℤ)=s^(((n:ℤ)-1)+1) := by congr 1; ring
      _ = _ := by rw [zpow_add₀ hs0, zpow_one]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, sub_add_cancel,
    show (n:ℤ)-2+1=n-1 by ring]
  change _ = -z/n*(2/((Real.sqrt π:ℂ)*s^(n:ℤ))*exp (-z^2/2)*parabolicCylinderU ((n:ℂ)-1+1/2) (s*z))+
    1/(2*n)*(2/((Real.sqrt π:ℂ)*s^((n:ℤ)-1))*exp (-z^2/2)*parabolicCylinderU ((n:ℂ)-2+1/2) (s*z))
  rw [hp,hq]
  have hr := parabolicCylinderU_three_term ((n:ℂ)-1/2) (s*z)
  rw [show (n:ℂ)-1/2-1=n-2+1/2 by ring, show (n:ℂ)-1/2+1=n+1/2 by ring,
    show (n:ℂ)-1/2+1/2=n by ring, show (n:ℂ)-1/2=n-1+1/2 by ring] at hr
  have hπ0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hs0,hπ0,hn0]
  linear_combination (norm := ring_nf) s*hr
  simp only [hs]
  ring

/-- The derivative of the exponentially weighted repeated Gaussian tail raises its index. -/
theorem hasDerivAt_exp_mul_iteratedErfc (n : ℕ) (z : ℂ) :
    HasDerivAt (fun t => exp (t^2)*iteratedErfc n t)
      (-2*(n+1)*exp (z^2)*iteratedErfc (n+1:ℕ) z) z := by
  have hd := ((hasDerivAt_pow 2 z).cexp).mul (hasDerivAt_iteratedErfc n z)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t=>rfl)).congr_deriv ?_
  have hr := iteratedErfc_recurrence (n:=n+1) (by omega) z
  simp only [Nat.cast_succ,
    add_sub_cancel_right, show (n:ℤ)+1-2=n-1 by ring] at hr
  have hn0 : (n:ℂ)+1≠0 := by exact_mod_cast n.succ_ne_zero
  field_simp [hn0] at hr
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Int.natCast_add, Int.natCast_one]
  linear_combination exp (z^2)*hr

/-- `(d/dz)ⁿ (e^{z²} erfc z) = (-1)ⁿ 2ⁿ n! e^{z²} iⁿerfc z` (DLMF 7.18.4). -/
@[dlmf 7.18.E4]
theorem iteratedDeriv_scaled_erfc (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun t => exp (t^2)*erfc t) z=(-1 : ℂ)^n*2^n*n.factorial*exp
        (z^2)*iteratedErfc n z := by
  induction n generalizing z with
  | zero => simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
              Nat.cast_zero, one_mul]; rw [(iteratedErfc_initial z).2]
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    have hf : (fun t : ℂ => (-1:ℂ)^n*2^n*(n.factorial:ℂ)*exp (t^2)*iteratedErfc n t)=
        (fun t : ℂ => ((-1:ℂ)^n*2^n*(n.factorial:ℂ))*(exp (t^2)*iteratedErfc n t)) :=
            by funext t; ring
    rw [hf]
    rw [((hasDerivAt_exp_mul_iteratedErfc n z).const_mul _).deriv]
    rw [pow_succ,pow_succ,Nat.factorial_succ]
    push_cast
    ring

/-- The second derivative equation transferred from the first-derivative recurrence. -/
theorem hasDerivAt_deriv_iteratedErfc (n : ℕ) (z : ℂ) :
    HasDerivAt (deriv (iteratedErfc n))
      (2*n*iteratedErfc n z-2*z*deriv (iteratedErfc n) z) z := by
  cases n with
  | zero =>
    have he : deriv (iteratedErfc (0:ℕ))=(fun w : ℂ => -(2/(Real.sqrt π:ℂ)*exp (-w^2))) := by
      funext w
      rw [(hasDerivAt_iteratedErfc 0 w).deriv]
      norm_num only [Int.natCast_zero,zero_sub]
      rw [(iteratedErfc_initial w).1]
    rw [he]
    have hd := (((hasDerivAt_pow 2 z).neg).cexp).const_mul (-(2/(Real.sqrt π:ℂ)))
    refine (hd.congr_of_eventuallyEq
        (Eventually.of_forall fun w=>by simp only [Pi.neg_apply]; ring)).congr_deriv ?_
    simp only [Pi.neg_apply,Nat.cast_zero,Nat.cast_ofNat]
    ring
  | succ n =>
    have he : deriv (iteratedErfc (n+1:ℕ))=(fun w : ℂ => -iteratedErfc n w) := by
      funext w
      rw [(hasDerivAt_iteratedErfc (n+1) w).deriv]
      norm_num only [Int.natCast_add,Int.natCast_one,add_sub_cancel_right]
    rw [he]
    have hd := (hasDerivAt_iteratedErfc n z).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w=>rfl)).congr_deriv ?_
    have hr := iteratedErfc_recurrence (n:=n+1) (by omega) z
    simp only [Nat.cast_succ,add_sub_cancel_right,
      show (n:ℤ)+1-2=n-1 by ring] at hr
    have hn0 : (n:ℂ)+1≠0 := by exact_mod_cast n.succ_ne_zero
    field_simp [hn0] at hr
    simp only [Nat.cast_succ]
    linear_combination -hr

/-- `W = A iⁿerfc z + B iⁿerfc(-z)` satisfies `W'' + 2zW' - 2nW = 0` for all constants `A`, `B`
(DLMF 7.18.5). -/
@[dlmf 7.18.E5]
theorem iteratedErfc_ode (n : ℕ) (A B z : ℂ) :
    let W := fun t => A*iteratedErfc n t+B*iteratedErfc n (-t);
        deriv (deriv W) z+2*z*deriv W z-2*n*W z=0 := by
  dsimp only
  have h1 (w : ℂ) := (differentiable_iteratedErfc n w).hasDerivAt
  have h2 (w : ℂ) := hasDerivAt_deriv_iteratedErfc n w
  have hd : deriv (fun t=>A*iteratedErfc n t+B*iteratedErfc n (-t))=
      (fun t=>A*deriv (iteratedErfc n) t-B*deriv (iteratedErfc n) (-t)) := by
    funext t
    have hneg := (h1 (-t)).comp t (hasDerivAt_neg t)
    exact (((h1 t).const_mul A).add (hneg.const_mul B)).deriv.trans (by simp only [mul_neg]; ring)
  rw [hd]
  have hn := (h2 (-z)).comp z (hasDerivAt_neg z)
  have hh := ((h2 z).const_mul A).sub (hn.const_mul B)
  have hh' : HasDerivAt (fun t=>A*deriv (iteratedErfc n) t-B*deriv (iteratedErfc n) (-t)) _ z :=
    hh.congr_of_eventuallyEq (Eventually.of_forall fun t=>rfl)
  rw [hh'.deriv]
  simp only
  ring

/-- The Wronskian conservation law for the repeated-erfc differential equation. -/
theorem iteratedErfc_ode_wronskian (n : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf2 : Differentiable ℂ (deriv f))
    (hg : Differentiable ℂ g) (hg2 : Differentiable ℂ (deriv g))
    (hfo : ∀ z, deriv (deriv f) z+2*z*deriv f z-2*n*f z=0)
    (hgo : ∀ z, deriv (deriv g) z+2*z*deriv g z-2*n*g z=0) (z : ℂ) :
    exp (z^2)*(f z*deriv g z-deriv f z*g z)=f 0*deriv g 0-deriv f 0*g 0 := by
  have hd (w : ℂ) : HasDerivAt
      (fun w=>exp (w^2)*(f w*deriv g w-deriv f w*g w)) 0 w := by
    have h := ((hasDerivAt_pow 2 w).cexp).mul
      (((hf w).hasDerivAt.mul (hg2 w).hasDerivAt).sub ((hf2 w).hasDerivAt.mul (hg w).hasDerivAt))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w=>rfl)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.mul_apply,Pi.sub_apply]
    linear_combination exp (w^2)*f w*hgo w-exp (w^2)*g w*hfo w
  have h := is_const_of_deriv_eq_zero (fun w=>(hd w).differentiableAt) (fun w=>(hd w).deriv) z 0
  simpa using h

/-- The Gaussian moment initial values do not vanish for indices at least -1. -/
theorem iteratedErfc_ne_zero_at_zero (k : ℤ) (hk : -1≤k) : iteratedErfc k 0≠0 := by
  have hs0 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hπ0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hkr : (-1:ℝ)≤k := by exact_mod_cast hk
  have hg : 0<(3/4+((k:ℂ)+1/2)/2).re := by
    norm_num
    linarith
  rw [iteratedErfc_eq_parabolicCylinderU_int k hk, mul_zero,parabolicCylinderU_zero']
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),neg_zero,zero_div,Complex.exp_zero,mul_one]
  apply mul_ne_zero
  · exact div_ne_zero (by norm_num) (mul_ne_zero hπ0 (zpow_ne_zero _ hs0))
  · exact mul_ne_zero (mul_ne_zero hπ0 (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (inv_ne_zero (Gamma_ne_zero_of_re_pos hg))

/-- Every twice-differentiable entire solution of `W'' + 2zW' - 2nW = 0` is
`A iⁿerfc z + B iⁿerfc(-z)` (DLMF 7.18.5): the two functions form a fundamental pair. -/
@[dlmf 7.18.E5]
theorem iteratedErfc_general_solution (n : ℕ) {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hW2 : Differentiable ℂ (deriv W)) (hode : ∀ z, deriv (deriv W) z+2*z*deriv W z-2*n*W z=0) :
    ∃ A B : ℂ, ∀ z, W z=A*iteratedErfc n z+B*iteratedErfc n (-z) := by
  let f : ℂ → ℂ := iteratedErfc n
  let g : ℂ → ℂ := fun z=>iteratedErfc n (-z)
  have hf : Differentiable ℂ f := differentiable_iteratedErfc n
  have hf2 : Differentiable ℂ (deriv f) :=
      fun z=>(hasDerivAt_deriv_iteratedErfc n z).differentiableAt
  have hgd : deriv g=(fun z=> -deriv f (-z)) := by
    funext z
    exact ((hf (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).deriv.trans (by simp)
  have hg : Differentiable ℂ g := by
    change Differentiable ℂ (fun z=>f (-z))
    exact hf.comp (by fun_prop)
  have hg2 : Differentiable ℂ (deriv g) := by rw [hgd]; fun_prop
  have hfo (z : ℂ) : deriv (deriv f) z+2*z*deriv f z-2*n*f z=0 := by
    linear_combination (hasDerivAt_deriv_iteratedErfc n z).deriv
  have hgo (z : ℂ) : deriv (deriv g) z+2*z*deriv g z-2*n*g z=0 := by
    have h := iteratedErfc_ode n 0 1 z
    simpa only [zero_mul,one_mul,zero_add] using h
  let D : ℂ := f 0*deriv g 0-deriv f 0*g 0
  have hD : D≠0 := by
    have hf0 : f 0≠0 := iteratedErfc_ne_zero_at_zero n (by omega)
    have hdf0 : deriv f 0≠0 := by
      rw [(hasDerivAt_iteratedErfc n 0).deriv]
      exact neg_ne_zero.mpr (iteratedErfc_ne_zero_at_zero ((n:ℤ)-1) (by omega))
    dsimp only [D]
    rw [hgd]
    change f 0*(-deriv f (-0))-deriv f 0*f (-0)≠0
    simp only [neg_zero]
    rw [show f 0*(-deriv f 0)-deriv f 0*f 0= -2*f 0*deriv f 0 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hf0) hdf0
  let A : ℂ := (W 0*deriv g 0-deriv W 0*g 0)/D
  let B : ℂ := (f 0*deriv W 0-deriv f 0*W 0)/D
  refine ⟨A,B,fun z=>?_⟩
  have h1 := iteratedErfc_ode_wronskian n hW hW2 hg hg2 hode hgo z
  have h2 := iteratedErfc_ode_wronskian n hW hW2 hf hf2 hode hfo z
  have h3 := iteratedErfc_ode_wronskian n hf hf2 hg hg2 hfo hgo z
  change W z=A*f z+B*g z
  dsimp only [A,B]
  field_simp [hD]
  dsimp only [D]
  linear_combination f z*h1-g z*h2-W z*h3

/-- Positive real Gaussian scale as a principal complex half-power, at every integer exponent. -/
theorem two_cpow_int_half (k : ℤ) : (2:ℂ)^((k:ℂ)/2)=(Real.sqrt 2:ℂ)^k := by
  rw [show (k:ℂ)/2=(k:ℂ)*(1/2) by ring, cpow_int_mul, two_cpow_half]

/-- Every Taylor coefficient follows from the weighted cylinder derivative ladder, including
reciprocal-Gamma zeros after the repeated-integral index has been exhausted. -/
theorem iteratedDeriv_iteratedErfc_zero (n k : ℕ) :
    iteratedDeriv k (iteratedErfc n) 0=
      (-1:ℂ)^k/((2:ℂ)^((n:ℤ)-k)*Gamma (1+((n:ℂ)-k)/2)) := by
  let s : ℂ := Real.sqrt 2
  let F : ℂ → ℂ := fun w => exp (-1*w^2/4)*parabolicCylinderU ((n:ℂ)+1/2) w
  have hs : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hs0 : s≠0 := by intro h; rw [h] at hs; norm_num at hs
  have hp0 : (Real.sqrt π:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hF : Differentiable ℂ F := by
    have hu : Differentiable ℂ (parabolicCylinderU ((n:ℂ)+1/2)) := fun w =>
        (hasDerivAt_parabolicCylinderU _ w).differentiableAt
    dsimp [F]; fun_prop
  have he : iteratedErfc n=fun z => 2/((Real.sqrt π:ℂ)*s^(n+1))*F (s*z) := by
    funext z
    rw [iteratedErfc_eq_parabolicCylinderU_nat]
    have hexp : -1*(s*z)^2/4= -z^2/2 := by rw [mul_pow,hs]; ring
    simp only [F,hexp,s]
    ring
  rw [he,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (contDiffOn_univ.mp (hF.differentiableOn.contDiffOn isOpen_univ))]
  dsimp only [F]
  rw [iteratedDeriv_exp_neg_mul_parabolicCylinderU, mul_zero, zero_pow two_ne_zero, mul_zero,
      zero_div,
      Complex.exp_zero,
    mul_one,parabolicCylinderU_zero]
  rw [show ((n:ℂ)+1/2-k)/2+1/4=(((n:ℤ)-k+1:ℤ):ℂ)/2 by push_cast; ring,
    show 3/4+((n:ℂ)+1/2-k)/2=1+((n:ℂ)-k)/2 by ring,two_cpow_int_half]
  change 2/((Real.sqrt π:ℂ)*s^(n+1)) *
    (s^k*((-1:ℂ)^k*((Real.sqrt π:ℂ)/(s^((n:ℤ)-k+1)*Gamma (1+((n:ℂ)-k)/2))))) = _
  have hc : 2/((Real.sqrt π:ℂ)*s^(n+1))*s^k*(Real.sqrt π:ℂ)/s^((n:ℤ)-k+1)=
      1/(2:ℂ)^((n:ℤ)-k) := by
    rw [zpow_add₀ hs0,zpow_sub₀ hs0,zpow_natCast,zpow_natCast,zpow_one,
      zpow_sub₀ (by norm_num : (2:ℂ)≠0), zpow_natCast, zpow_natCast, ← hs, pow_right_comm s 2 n,
          pow_right_comm s 2 k, pow_succ]
    field_simp
    ring
  generalize Gamma (1+((n:ℂ)-k)/2)=G
  simp only [div_eq_mul_inv,mul_inv_rev] at hc ⊢
  linear_combination ((-1:ℂ)^k*G⁻¹)*hc

/-- The Maclaurin series `iⁿerfc z = ∑ₖ (-1)ᵏ zᵏ/(2^{n-k} k! Γ(1 + (n-k)/2))` (DLMF 7.18.6). -/
@[dlmf 7.18.E6]
theorem iteratedErfc_hasSum (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ =>
        (-1 : ℂ)^k*z^k/((2 : ℂ)^((n : ℤ)-k)*(k.factorial : ℂ)*Gamma (1+((n : ℂ)-k)/2)))
        (iteratedErfc n z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_iteratedErfc n) 0 z
  refine h.congr_fun fun k => ?_
  rw [iteratedDeriv_iteratedErfc_zero]
  simp only [sub_zero,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

end DLMF.Confluent
