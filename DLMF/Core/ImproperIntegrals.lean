/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Arithmetic of improper integrals

Addition, multiplication by constants, and congruence preserve the finite
integrability and convergence of right-tail improper integrals. Multiplication by a
constant and translation preserve convergence of whole-line improper integrals.
`HasIntegralAtTop.eq_integral_Ioi` identifies an integrable tail with its improper limit.
-/

public noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace DLMF.Core

/-- A convergent improper integral of an integrable function is its Lebesgue integral. -/
theorem HasIntegralAtTop.eq_integral_Ioi {f : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (h : HasIntegralAtTop f a v) (hi : IntegrableOn f (Ioi a)) : ∫ t in Ioi a, f t = v :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id) h.tendsto

/-- Convergent improper integrals add. -/
theorem HasIntegralAtTop.add {f g : ℝ → ℂ} {a : ℝ} {u v : ℂ}
    (hf : HasIntegralAtTop f a u)
    (hg : HasIntegralAtTop g a v) :
    HasIntegralAtTop (fun t => f t + g t) a (u + v) := by
  refine ⟨fun _ hR => (hf.intervalIntegrable hR).add (hg.intervalIntegrable hR), ?_⟩
  refine (hf.tendsto.add hg.tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  rw [intervalIntegral.integral_add (hf.intervalIntegrable hR) (hg.intervalIntegrable hR)]

/-- Improper integrals scale by constants. -/
theorem HasIntegralAtTop.const_mul {f : ℝ → ℂ} {a : ℝ} {u : ℂ}
    (hf : HasIntegralAtTop f a u)
    (c : ℂ) : HasIntegralAtTop (fun t => c*f t) a (c*u) := by
  refine ⟨fun R hR => (hf.intervalIntegrable hR).const_mul c, ?_⟩
  refine (hf.tendsto.const_mul c).congr' (Eventually.of_forall fun R => ?_)
  exact (intervalIntegral.integral_const_mul c f).symm

/-- Changing the integrand off the half-line does not change the improper integral. -/
theorem HasIntegralAtTop.congr {f g : ℝ → ℂ} {a : ℝ} {u : ℂ}
    (hf : HasIntegralAtTop f a u)
    (h : ∀ t, a ≤ t → f t = g t) : HasIntegralAtTop g a u := by
  refine ⟨fun R hR => (hf.intervalIntegrable hR).congr fun t ht => ?_, hf.tendsto.congr' ?_⟩
  · rw [uIoc_of_le hR] at ht
    exact h t ht.1.le
  · filter_upwards [eventually_ge_atTop a] with R hR
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    exact h t ht.1

/-- A constant factor passes through an improper whole-line integral. -/
theorem hasIntegralWholeLine_const_mul {f : ℝ → ℂ} {v : ℂ} (c : ℂ)
    (h : HasIntegralWholeLine f v) : HasIntegralWholeLine (fun t => c * f t) (c * v) := by
  obtain ⟨u, w, hu, hw, huw⟩ := h
  refine ⟨c * u, c * w, ?_, ?_, by rw [← huw]; ring⟩
  · refine ⟨fun _ hR => (hu.intervalIntegrable hR).const_mul c, ?_⟩
    simp_rw [intervalIntegral.integral_const_mul]
    exact hu.tendsto.const_mul c
  · refine ⟨fun _ hR => (hw.intervalIntegrable hR).const_mul c, ?_⟩
    simp_rw [intervalIntegral.integral_const_mul]
    exact hw.tendsto.const_mul c

/-- A translation of the variable leaves a convergent improper whole-line integral unchanged. -/
theorem hasIntegralWholeLine_comp_add_right {f : ℝ → ℂ} {v : ℂ} (h : HasIntegralWholeLine f v)
    (c : ℝ) : HasIntegralWholeLine (fun s => f (s + c)) v := by
  obtain ⟨u, w, hu, hw, hsum⟩ := h
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    have h0 : ∀ a : ℝ, IntervalIntegrable f volume 0 a := fun a => by
      rcases le_total 0 a with ha | ha
      · exact hw.intervalIntegrable ha
      · exact (hu.intervalIntegrable ha).symm
    exact fun a b => (h0 a).symm.trans (h0 b)
  refine ⟨u + ∫ s in (0 : ℝ)..c, f s, (∫ s in c..0, f s) + w, ⟨fun R _ => ?_, ?_⟩,
    ⟨fun R _ => ?_, ?_⟩, ?_⟩
  · simpa using (hint (R + c) (0 + c)).comp_add_right c
  · simp_rw [intervalIntegral.integral_comp_add_right f c, zero_add]
    have ht := hu.tendsto.comp (tendsto_atBot_add_const_right _ c tendsto_id)
    refine (ht.add_const (∫ s in (0 : ℝ)..c, f s)).congr' (Eventually.of_forall fun R => ?_)
    simp only [Function.comp_apply, id]
    exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  · simpa using (hint (0 + c) (R + c)).comp_add_right c
  · simp_rw [intervalIntegral.integral_comp_add_right f c, zero_add]
    have ht := hw.tendsto.comp (tendsto_atTop_add_const_right _ c tendsto_id)
    refine (ht.const_add (∫ s in c..0, f s)).congr' (Eventually.of_forall fun R => ?_)
    simp only [Function.comp_apply, id]
    exact intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  · rw [← hsum, intervalIntegral.integral_symm c 0]
    ring


end DLMF.Core
