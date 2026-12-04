/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import ToMathlib.Analysis.SpecialFunctions.RamanujanMaster
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Carlson uniqueness for Hardy's Ramanujan class

Andrews, Askey and Roy, *Special Functions*, Corollary 10.12.3,
pp. 548–549. The class is the canonical
lean-codes `Complex.RamanujanClass`; its growth controls imply Carlson's hypotheses.
-/

public section

open Set Filter
open scoped Topology

namespace Complex.RamanujanClass

/-- Natural-number data uniquely determine a function in Hardy's Ramanujan class on its full
half-plane. Andrews–Askey–Roy, Corollary 10.12.3.
Carlson's theorem first gives the closed right half-plane; the identity principle extends it. -/
theorem eq_zero_of_natCast_eq_zero {φ : ℂ → ℂ} {δ C P A : ℝ}
    (hφ : Complex.RamanujanClass φ δ C P A) (hzero : ∀ n : ℕ, φ n = 0) :
    ∀ z : ℂ, -δ < z.re → φ z = 0 := by
  let U : Set ℂ := {z | -δ < z.re}
  let H : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hsub : closure H ⊆ U := by
    have hs : closure H ⊆ {z : ℂ | 0 ≤ z.re} :=
      closure_minimal (fun z hz => show 0 ≤ z.re from le_of_lt hz)
        (isClosed_le continuous_const Complex.continuous_re)
    exact fun z hz => (neg_neg_of_pos hφ.delta_pos).trans_le (hs hz)
  have hdiff : DifferentiableOn ℂ φ U :=
    fun z hz => (hφ.differentiableAt z hz).differentiableWithinAt
  have han := hdiff.analyticOnNhd hU
  have hd : DiffContOnCl ℂ φ H := by
    refine ⟨?_, ?_⟩
    · exact fun z hz => (han z (hsub (subset_closure hz))).differentiableAt.differentiableWithinAt
    · exact fun z hz => (han z (hsub hz)).continuousAt.continuousWithinAt
  have hC : 0 ≤ C := by
    have h := hφ.bound 0 (by simpa using hφ.delta_pos)
    simpa using (norm_nonneg (φ 0)).trans h
  have hg (z : ℂ) (hz : 0 ≤ z.re) : ‖φ z‖ ≤ C * Real.exp ((|P| + |A|) * ‖z‖) := by
    refine (hφ.bound z ((neg_neg_of_pos hφ.delta_pos).trans_le hz)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    rw [add_mul]
    exact add_le_add
      (mul_le_mul (le_abs_self P) (Complex.re_le_norm z) hz (abs_nonneg P))
      (mul_le_mul (le_abs_self A) (Complex.abs_im_le_norm z) (abs_nonneg _) (abs_nonneg A))
  have hi (y : ℝ) : ‖φ (y * I)‖ ≤ C * Real.exp (A * |y|) := by
    have hr : ((y : ℂ) * I).re = 0 := by simp
    have hm : ((y : ℂ) * I).im = y := by simp
    simpa only [hr, hm, mul_zero, zero_add] using
      hφ.bound (y * I) (by rw [hr]; exact neg_neg_of_pos hφ.delta_pos)
  have hzero' := Complex.eqOn_zero_of_natCast_eq_zero hd hg hi hφ.lt_pi hzero
  have h₁ : (1 : ℂ) ∈ H := by simp [H]
  have hev : φ =ᶠ[𝓝 (1 : ℂ)] (fun _ => 0) :=
    Filter.mem_of_superset (hH.mem_nhds h₁) fun z hz => hzero' z (le_of_lt hz)
  intro z hz
  exact han.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_halfSpace_re_gt (-δ)).isPreconnected (hsub (subset_closure h₁)) hev hz

end Complex.RamanujanClass
