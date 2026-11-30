/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.Confluent.Basic.TricomiLogarithmic
import DLMF.ParabolicCylinder.EquationAndIntegrals
import DLMF.Confluent.Asymptotics.LogarithmicSector
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Correlated parabolic-cylinder and Tricomi continuation

Olver, *Asymptotics and Special Functions*, Chapter 7, §§9–10,
pp. 257–262. The Tricomi logarithm is `2w-log(2)` when
`z=exp(w)`; it is not replaced by the principal logarithm of `z²/2` after
turning around the origin. The parabolic-cylinder function itself is entire.
-/

public noncomputable section

open Complex Filter
open scoped Real Topology

namespace DLMF.Confluent

/-- The full logarithmic-plane cylinder/Tricomi identity, including negative real
arguments obtained by a correlated half-turn. Olver, Chapter 7, §§9–10,
pp. 257–262. -/
theorem parabolicCylinderU_eq_kummerUContinuedOnLog (a w : ℂ) :
    parabolicCylinderU a (exp w) =
      (2 : ℂ) ^ (-a / 2 - 1 / 4) * exp (-(exp w) ^ 2 / 4) *
        kummerUContinuedOnLog (a / 2 + 1 / 4) (1 / 2) (2 * w - Real.log 2) := by
  let α : ℂ := a / 2 + 1 / 4
  let W := fun v : ℂ => 2 * v - (Real.log 2 : ℂ)
  let f := fun v : ℂ => parabolicCylinderU a (exp v)
  let g := fun v : ℂ => (2 : ℂ) ^ (-a / 2 - 1 / 4) * exp (-(exp v) ^ 2 / 4) *
    kummerUContinuedOnLog α (1 / 2) (W v)
  have hb (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
    intro h
    have he := congrArg Complex.re h
    have he' : (2 : ℝ) * k = 1 := by
      simp only [div_ofNat_re, one_re, intCast_re] at he
      linarith
    have ht : (2 : ℤ) * k = 1 := by exact_mod_cast he'
    omega
  have hdiff : Differentiable ℂ (parabolicCylinderU a) :=
    fun v => (hasDerivAt_parabolicCylinderU a v).differentiableAt
  have hL : AnalyticOnNhd ℂ f Set.univ := fun v _ =>
    (hdiff.analyticAt (exp v)).comp_of_eq analyticAt_cexp rfl
  have hA (n : ℕ) : (1 / 2 : ℂ) ≠ -↑n := by
    intro h
    have he := congrArg Complex.re h
    simp only [div_ofNat_re, one_re, neg_re, natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB (n : ℕ) : (2 - 1 / 2 : ℂ) ≠ -↑n := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : AnalyticOnNhd ℂ g Set.univ := by
    intro v _
    simp only [g, kummerUContinuedOnLog_of_not_int _ _ _ hb, kummerUConnectionOnLog_def]
    have hE : AnalyticAt ℂ (fun y => exp (W y)) v := by unfold W; fun_prop
    have hU := ((analyticOnNhd_kummerM (a := α) hA) (exp (W v)) (Set.mem_univ _)).comp_of_eq hE rfl
    have hV := ((analyticOnNhd_kummerM (a := α - 1 / 2 + 1) hB)
      (exp (W v)) (Set.mem_univ _)).comp_of_eq hE rfl
    refine AnalyticAt.fun_mul (by fun_prop) ((analyticAt_const.fun_mul hU).fun_add
      ((AnalyticAt.fun_mul analyticAt_const ?_).fun_mul hV))
    unfold W
    fun_prop
  have he : f =ᶠ[𝓝 (0 : ℂ)] g := by
    have hpos : ∀ᶠ v : ℂ in 𝓝 0, 0 < (exp v).re :=
      (continuous_re.comp continuous_exp).continuousAt.eventually
        (show Set.Ioi (0 : ℝ) ∈ 𝓝 ((re ∘ exp) (0 : ℂ)) by
          simp only [Function.comp_apply, exp_zero, one_re]
          exact Ioi_mem_nhds zero_lt_one)
    have hstrip : ∀ᶠ v : ℂ in 𝓝 0, |(W v).im| < π := by
      have hcont : Continuous (fun v => |(W v).im|) := by unfold W; fun_prop
      exact hcont.continuousAt.eventually (Iio_mem_nhds (by
        simp only [W, mul_zero, sub_im, zero_im, ofReal_im, sub_zero, abs_zero]
        exact Real.pi_pos))
    filter_upwards [hpos, hstrip] with v hv hs
    have hw : exp (W v) = exp v ^ 2 / 2 := by
      dsimp only [W]
      have hlog : exp (Real.log 2 : ℂ) = (2 : ℂ) := by
        rw [← ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2), ofReal_ofNat]
      rw [exp_sub, hlog, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, exp_nat_mul]
    simp only [f, g, kummerUContinuedOnLog_eq_principal _ _ hs, hw, α]
    rw [parabolicCylinderU_eq_kummerU a hv, show -a / 2 - 1 / 4 = -(1 / 4) - a / 2 by ring]
  exact congrFun (hL.eq_of_eventuallyEq hR he) w

end DLMF.Confluent
