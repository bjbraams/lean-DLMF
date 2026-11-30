/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Confluent.Asymptotics.LogarithmicSector
import DLMF.Confluent.BasicProperties.Wronskians
public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import DLMF.Confluent.Basic.TricomiLogarithmic
import DLMF.Confluent.Regularized
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The full two-exponential regularized Kummer expansion on lifted sectors

Olver, *Asymptotics and Special Functions*, Chapter 7, §§9–10,
pp. 255–262. Each exact connection identity
continues globally in the logarithmic coordinate. Its two corresponding
closed sectors retain both absolute remainder scales, including exceptional
parameters where either reciprocal-Gamma coefficient vanishes.
-/

public noncomputable section

open Complex Filter Asymptotics DLMF.Hypergeometric
open scoped Real Topology BigOperators

namespace DLMF.Confluent

/-- Both continued upper/lower Tricomi connection identities hold on the entire
logarithmic plane, with correlated shifts rather than principal reevaluation at `-z`.
Olver, Chapter 7, §9. -/
theorem regularizedConfluent_eq_tricomi_continued (a b w : ℂ) (upper : Bool) :
    let s : ℂ := if upper then 1 else -1
    regularizedHGFun {a} {b} (exp w) =
      exp (s * π * I * a) * kummerUContinuedOnLog a b w / Gamma (b - a) +
      exp (s * π * I * (a - b) + exp w) *
        kummerUContinuedOnLog (b - a) b (w - s * π * I) / Gamma a := by
  intro s
  let L := fun v : ℂ => regularizedHGFun {a} {b} (exp v)
  let R := fun v : ℂ =>
    exp (s * π * I * a) * kummerUContinuedOnLog a b v / Gamma (b - a) +
    exp (s * π * I * (a - b) + exp v) *
      kummerUContinuedOnLog (b - a) b (v - s * π * I) / Gamma a
  have hL : AnalyticOnNhd ℂ L Set.univ := by
    have hM : Differentiable ℂ (fun z => regularizedHGFun {a} {b} z) :=
      fun z => differentiableAt_regularizedConfluent a b z
    exact analyticOnNhd_univ_iff_differentiable.mpr (hM.comp differentiable_exp)
  have hR : AnalyticOnNhd ℂ R Set.univ := by
    intro v _
    have hU := (analyticAt_kummerUContinuedOnLog a b v).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have hV := (analyticAt_kummerUContinuedOnLog (b - a) b (v - s * π * I)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.sub analyticAt_const))) rfl
    refine ((analyticAt_const.fun_mul hU).div_const).fun_add ?_
    exact (((analyticAt_const.fun_add analyticAt_cexp).cexp).fun_mul hV).div_const
  have hflip : (if !upper then (1 : ℂ) else -1) = -s := by cases upper <;> simp [s]
  have hsre : s.re = 1 ∨ s.re = -1 := by cases upper <;> simp [s]
  let v₀ : ℂ := ((s.re * π / 2 : ℝ) : ℂ) * I
  have hv₀ : v₀.im = s.re * π / 2 := by simp [v₀]
  have hπ := Real.pi_pos
  have h₁ : |v₀.im| < π := by
    rw [hv₀, abs_lt]
    rcases hsre with h | h <;> rw [h] <;> constructor <;> linarith
  have h₂ : |(v₀ - s * π * I).im| < π := by
    rw [sub_im, hv₀, mul_I_im, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, abs_lt]
    rcases hsre with h | h <;> rw [h] <;> constructor <;> linarith
  have h₃ : 0 < s.re * v₀.im := by
    rw [hv₀]
    rcases hsre with h | h <;> rw [h] <;> nlinarith
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ (Set.mem_univ v₀) ?_
    (Set.mem_univ w)
  filter_upwards [
    (continuous_im.abs.continuousAt.eventually (Iio_mem_nhds h₁)),
    ((continuous_im.comp (continuous_id.sub continuous_const)).abs.continuousAt.eventually
      (Iio_mem_nhds h₂)),
    ((continuous_const.mul continuous_im).continuousAt.eventually (Ioi_mem_nhds h₃))]
      with v hv₁ hv₂ hv₃
  have hv₁' : |v.im| < π := hv₁
  have hv₂' : |(v - s * π * I).im| < π := hv₂
  have hv₃' : 0 < s.re * v.im := hv₃
  have hlog := log_exp (abs_lt.mp hv₁').1 (abs_lt.mp hv₁').2.le
  have harg : (exp v).arg = v.im := by simpa only [log_im] using congrArg Complex.im hlog
  have hz : exp v ∈ slitPlane :=
    mem_slitPlane_iff_arg.mpr ⟨by rw [harg]; exact (abs_lt.mp hv₁').2.ne, exp_ne_zero _⟩
  have hsign : if !upper then (exp v).arg ≤ 0 else 0 < (exp v).arg := by
    cases upper <;> simp [s, harg] at hv₃' ⊢ <;> linarith
  dsimp only [L, R]
  rw [kummerUContinuedOnLog_eq_principal a b hv₁',
    kummerUContinuedOnLog_eq_principal (b - a) b hv₂',
    regularizedHGFun_eq_kummerU_connection a b hz (!upper) hsign, hflip, exp_add]
  have hev : exp (-s * π * I) * exp v = exp (v - s * π * I) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hev]
  rw [show - -s * a * π * I = s * π * I * a by ring,
    show -s * (b - a) * π * I = s * π * I * (a - b) by ring]
  ring

/-- Full two-exponential asymptotics on either lifted sector of opening `2π-2δ`.
The bound is absolute relative to both exponential scales and remains valid at zeros
of the combined leading expression. Olver, Chapter 7, §9. -/
theorem isBigO_regularizedConfluentOnLog_two_exponentials (a b : ℂ) (upper : Bool)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) (N : ℕ) :
    let s : ℂ := if upper then 1 else -1
    let l := if upper then
        DLMF.Core.logSectorFilter (-π / 2 + δ) (3 * π / 2 - δ) 0
      else DLMF.Core.logSectorFilter (-3 * π / 2 + δ) (π / 2 - δ) 0
    (fun w : ℂ => regularizedHGFun {a} {b} (exp w) -
      (exp (exp w + (a - b) * w) / Gamma a *
        ∑ n ∈ Finset.range N, pochhammer (1 - a) n * pochhammer (b - a) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w) +
      exp (s * π * I * a - a * w) / Gamma (b - a) *
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * pochhammer a n * pochhammer (1 + a - b) n /
          (n.factorial : ℂ) * exp (-(n : ℂ) * w)))
      =O[l] (fun w : ℂ =>
        Real.exp ((a.re - b.re - N) * w.re + (exp w).re) +
          Real.exp ((-a.re - N) * w.re)) := by
  sorry

end DLMF.Confluent
