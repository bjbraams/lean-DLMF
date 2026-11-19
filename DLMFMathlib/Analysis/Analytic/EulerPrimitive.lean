/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Euler primitives with removable resonances

The equation `z * g'(z) + c * g(z) = f(z)`, with real `c` and analytic `f`, has an analytic
solution with a prescribed value at zero whenever the constant term is compatible and
all positive-degree resonant Taylor coefficients vanish. This includes `c = 0`, with
an arbitrary integration constant. Finite Taylor subtraction leaves an integrable
weighted-ray primitive for the remainder.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

set_option maxHeartbeats 1000000 in
/-- A real-coefficient Euler equation has an analytic primitive with a prescribed value
when its constant term is compatible and each positive-degree resonant Taylor coefficient
vanishes. For coefficient zero, the prescribed value is arbitrary. -/
theorem AnalyticAt.exists_euler_primitive {f : ℂ → ℂ} {α : ℝ} (hf : AnalyticAt ℂ f 0) (value : ℂ)
    (hvalue : (α : ℂ) * value = f 0)
    (hresidue : ∀ n : ℕ, 0 < n → (α : ℂ) + n = 0 → iteratedDeriv n f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = value ∧
      (fun z => z * deriv g z + (α : ℂ) * g z) =ᶠ[𝓝 0] f := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (-α)
  let N := k + 1
  let β : ℝ := α + N - 1
  have hβ : -1 < β := by dsimp only [β, N]; push_cast; linarith
  obtain ⟨H, hH₀, hTaylor₀⟩ := hf.exists_eq_sum_add_pow_mul N
  let r := fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)
  have hTaylor (z : ℂ) : f z =
      (∑ n ∈ Finset.range N, r n * z ^ n) + z ^ N * H z := by
    rw [hTaylor₀ z]
    simp only [smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [r]
    ring
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hH₀.eventually_analyticAt
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 ρ) := fun z hz => hball hz
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 ρ) :=
    (convex_ball (0 : ℂ) ρ).starConvex (Metric.mem_ball_self hρ)
  let I := weightedRayPrimitive β H
  have hI : AnalyticOnNhd ℂ I (Metric.ball 0 ρ) :=
    analyticOnNhd_weightedRayPrimitive hβ Metric.isOpen_ball hstar hH
  let a := fun n => if n = 0 then value else r n / ((α : ℂ) + n)
  have ha (n : ℕ) : ((α : ℂ) + n) * a n = r n := by
    by_cases hn : n = 0
    · subst n
      simpa only [a, ↓reduceIte, add_zero, Nat.cast_zero, r,
        iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using hvalue
    · dsimp only [a]
      rw [ite_eq_right hn]
      by_cases hd : (α : ℂ) + n = 0
      · rw [hd]
        simp only [r, hresidue n (Nat.pos_of_ne_zero hn) hd, zero_div, zero_mul]
      · exact mul_div_cancel₀ (r n) hd
  let P := fun z => ∑ n ∈ Finset.range N, a n * z ^ n
  let g := fun z => P z + z ^ N * I z
  have hPa (z : ℂ) : AnalyticAt ℂ P z :=
    Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.fun_mul (analyticAt_id.pow n)
  have hg : AnalyticAt ℂ g 0 := (hPa 0).fun_add
    ((analyticAt_id.pow N).fun_mul (hI 0 (Metric.mem_ball_self hρ)))
  have hg₀ : g 0 = value := by
    dsimp only [g, P, N]
    rw [Finset.sum_range_succ']
    simp only [zero_pow (by omega : (k + 1) ≠ 0), zero_mul, add_zero]
    simp [a]
  refine ⟨g, hg, hg₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hρ] with z hz
  have hIE : z * deriv I z + ((β + 1 : ℝ) : ℂ) * I z = H z :=
    weightedRayPrimitive_complex_differential_equation hβ Metric.isOpen_ball hstar hH hz
  have hPD : HasDerivAt P
      (∑ n ∈ Finset.range N, a n * ((n : ℂ) * z ^ (n - 1))) z := by
    apply HasDerivAt.fun_sum
    intro n _
    simpa only [id_eq, Pi.pow_apply, mul_one] using
      ((hasDerivAt_id z).pow n).const_mul (a n)
  have hPE : z * deriv P z + (α : ℂ) * P z =
      ∑ n ∈ Finset.range N, r n * z ^ n := by
    rw [hPD.deriv]
    dsimp only [P]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← ha n]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
  have hTD := ((hasDerivAt_id z).pow N).fun_mul (hI z hz).differentiableAt.hasDerivAt
  simp only [id_eq, Pi.pow_apply, mul_one] at hTD
  have hTE : z * deriv (fun t => t ^ N * I t) z + (α : ℂ) * (z ^ N * I z) =
      z ^ N * H z := by
    rw [hTD.deriv, ← hIE]
    dsimp only [β, N]
    push_cast
    simp only [pow_succ]
    ring
  have hd := (hPa z).differentiableAt.hasDerivAt.fun_add hTD
  rw [hd.deriv]
  calc
    _ = (z * deriv P z + (α : ℂ) * P z) +
        (z * deriv (fun t => t ^ N * I t) z + (α : ℂ) * (z ^ N * I z)) := by
      dsimp only [g]
      rw [hTD.deriv]
      ring
    _ = _ := by rw [hPE, hTE, ← hTaylor]
