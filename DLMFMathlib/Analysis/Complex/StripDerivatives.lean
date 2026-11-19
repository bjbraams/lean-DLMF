/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville

/-!
# Derivative bounds on horizontal half-strips

A complex differentiable function bounded at the infinite end of a closed horizontal
half-strip has bounded derivative on every strictly narrower half-strip. The center and
widths are arbitrary, and empty strips are allowed. The target is any complex normed
space; no completeness is needed for the first derivative.

The proof uses Mathlib's Cauchy derivative estimate on a fixed-radius disc contained in
the wider strip. Differentiability is needed only in the open wider half-strip.
-/

public noncomputable section
open Filter Set Asymptotics Metric
open scoped Topology
namespace Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex differentiable function which is eventually bounded on a horizontal
half-strip has an eventually bounded derivative on every strictly narrower half-strip.
No completeness of the target is required. Empty strips are allowed. -/
theorem isBigO_deriv_one_halfStrip {f : ℂ → E} {a b c R₀ : ℝ} (hba : b < a)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < z.re ∧ |z.im - c| < a})
    (hO : f =O[comap (fun z : ℂ => z.re) atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ a}]
      (fun _ : ℂ => (1 : ℝ))) :
    deriv f =O[comap (fun z : ℂ => z.re) atTop ⊓ 𝓟 {z : ℂ | |z.im - c| ≤ b}]
      (fun _ : ℂ => (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hO.isBigOWith
  have hb := hC.bound
  simp only [norm_one, mul_one] at hb
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_comap.mp (eventually_inf_principal.mp hb))
  let r := (a - b) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hmargin : b + r < a := by dsimp only [r]; linarith
  apply IsBigO.of_bound (C / r)
  rw [eventually_inf_principal, eventually_comap]
  filter_upwards [eventually_ge_atTop (max R₀ R + r + 1)] with x hx z hzx hzb
  rw [← hzx] at hx
  simp only [norm_one, mul_one]
  have hdisk (w : ℂ) (hw : w ∈ closedBall z r) :
      R₀ < w.re ∧ |w.im - c| < a ∧ R ≤ w.re := by
    have hdist : ‖w - z‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have hreal : |w.re - z.re| ≤ r := by
      simpa only [sub_re] using (abs_re_le_norm (w - z)).trans hdist
    have himag : |w.im - z.im| ≤ r := by
      simpa only [sub_im] using (abs_im_le_norm (w - z)).trans hdist
    have hreal' := abs_le.mp hreal
    have himag' := abs_le.mp himag
    have hz' := abs_le.mp hzb
    have him : |w.im - c| ≤ b + r := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith [le_max_left R₀ R], him.trans_lt hmargin,
      by linarith [le_max_right R₀ R]⟩
  apply norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball (fun w hw => ⟨(hdisk w hw).1, (hdisk w hw).2.1⟩))
  intro w hw
  have hw' := hdisk w (sphere_subset_closedBall hw)
  exact hR w.re hw'.2.2 w rfl hw'.2.1.le
end Complex
