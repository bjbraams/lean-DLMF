/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Uniqueness for a two-parameter shift equation

For a function analytic in its first parameter, a two-parameter `q`-difference equation
with continuous coefficients implies uniqueness from its values on the coordinate axes.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-- Suppose a `q`-shift equation for `H` has equal nonzero coefficients at the first parameter
zero for `H (a*q) b` and `H a b`, and a vanishing coefficient there for `H a (b*q)`.
If `‖q‖ < 1` and `H` vanishes on the axes, then every Taylor coefficient in the first
parameter vanishes and `H` is zero throughout the product of the open unit disks. -/
theorem eq_zero_of_analyticOnNhd_of_parameter_shift {q : ℂ} (hq : ‖q‖ < 1)
    {H B C D : ℂ → ℂ → ℂ}
    (hH : ∀ b, ‖b‖ < 1 → AnalyticOnNhd ℂ (fun a => H a b) (ball 0 1))
    (hzero_left : ∀ b, ‖b‖ < 1 → H 0 b = 0)
    (hzero_right : ∀ a, ‖a‖ < 1 → H a 0 = 0)
    (hB : ∀ b, ContinuousAt (fun a => B a b) 0)
    (hC : ∀ b, ContinuousAt (fun a => C a b) 0)
    (hD : ∀ b, ContinuousAt (fun a => D a b) 0)
    (hBC : ∀ b, C 0 b = B 0 b) (hD₀ : ∀ b, D 0 b = 0)
    (hB₀ : ∀ b, b ≠ 0 → B 0 b ≠ 0)
    (hshift : ∀ a b, ‖a‖ < 1 → ‖b‖ < 1 →
      B a b * H (a * q) b - D a b * H a (b * q) = C a b * H a b)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : H a b = 0 := by
  have atZero (b : ℂ) (hb : ‖b‖ < 1) : AnalyticAt ℂ (fun a => H a b) 0 := hH b hb 0 (by simp)
  have allOrders (n : ℕ) (b : ℂ) (hb : ‖b‖ < 1) :
      (n : ℕ∞) ≤ analyticOrderAt (fun a => H a b) 0 := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      have hball : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ ball 0 1 :=
        Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)
      by_cases hb₀ : b = 0
      · have hbz : ∀ᶠ a : ℂ in 𝓝 0, H a b = 0 := by
          filter_upwards [hball] with a ha
          rw [hb₀, hzero_right a (mem_ball_zero_iff.mp ha)]
        rw [analyticOrderAt_eq_top.mpr hbz]
        exact le_top
      obtain ⟨g, hg, heg⟩ := (natCast_le_analyticOrderAt (atZero b hb)).mp (ih b hb)
      have hbq := TauCeti.norm_mul_lt_one b q hb hq
      obtain ⟨k, hk, hek⟩ := (natCast_le_analyticOrderAt (atZero (b * q) hbq)).mp (ih (b * q) hbq)
      have hc : ContinuousAt (fun x : ℂ => x * q) 0 := continuousAt_id.mul_const q
      have heq : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
          B x b * (q ^ n * g (x * q)) - D x b * k x = C x b * g x := by
        have hs : Tendsto (fun x : ℂ => x * q) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
        have hegq := hs.eventually heg
        filter_upwards [heg.filter_mono nhdsWithin_le_nhds, hek.filter_mono nhdsWithin_le_nhds,
          hegq.filter_mono nhdsWithin_le_nhds, hball.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with x h₁ h₂ h₃ hx hx0
        have e := hshift x b (mem_ball_zero_iff.mp hx) hb
        change H (x * q) b = (x * q - 0) ^ n • g (x * q) at h₃
        rw [h₁, h₂, h₃] at e
        simp only [sub_zero, smul_eq_mul, mul_pow] at e
        refine mul_left_cancel₀ (pow_ne_zero n (show x ≠ 0 from hx0)) ?_
        linear_combination e
      have hgc : ContinuousAt (fun x : ℂ => g (x * q)) 0 := by
        apply ContinuousAt.comp _ hc
        simpa using hg.continuousAt
      have hleft := ((hB b).mul (hgc.const_mul (q ^ n))).sub ((hD b).mul hk.continuousAt)
      have hright := (hC b).mul hg.continuousAt
      have at0 := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
        hleft.continuousWithinAt hright.continuousWithinAt heq
      change B 0 b * (q ^ n * g (0 * q)) - D 0 b * k 0 = C 0 b * g 0 at at0
      simp only [zero_mul, hD₀, sub_zero, hBC] at at0
      have hg0 : g 0 = 0 := by
        by_cases hn : n = 0
        · simpa [hn, hzero_left b hb] using (heg.self_of_nhds).symm
        have hq1 : q ^ n ≠ 1 := fun e => by
          have h := pow_lt_one₀ (norm_nonneg q) hq hn
          rw [← norm_pow, e, norm_one] at h
          exact lt_irrefl _ h
        have h : B 0 b * (q ^ n - 1) * g 0 = 0 := by linear_combination at0
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (hB₀ b hb₀) (sub_ne_zero.mpr hq1))
      have hgord : (1 : ℕ∞) ≤ analyticOrderAt g 0 :=
        Order.one_le_iff_ne_zero.mpr (hg.analyticOrderAt_ne_zero.mpr hg0)
      have horder := analyticOrderAt_congr heg
      simp only [sub_zero, smul_eq_mul] at horder
      rw [horder, analyticOrderAt_fun_mul (by fun_prop) hg]
      have hpow : analyticOrderAt (fun z : ℂ => z ^ n) 0 = n := by
        simpa only [sub_zero, Pi.pow_def] using
          analyticOrderAt_centeredMonomial (z₀ := (0 : ℂ)) (n := n)
      simpa only [hpow, Nat.cast_succ] using add_le_add_right hgord (n : ℕ∞)
  have ho : analyticOrderAt (fun a => H a b) 0 = ⊤ := by
    apply top_unique
    rw [← ENat.iSup_natCast]
    exact iSup_le fun n => allOrders n b hb
  exact (hH b hb).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 0))
    (convex_ball (0 : ℂ) 1).isPreconnected (by simp) (analyticOrderAt_eq_top.mp ho)
      (mem_ball_zero_iff.mpr ha)

end Complex
