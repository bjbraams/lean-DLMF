/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE

/-!
# The shifted slit plane `ℂ ∖ (-∞, 1]` and principal logarithms

## Main results

* `Complex.mem_slitPlane_of_sub_one_mem_slitPlane`, `Complex.add_one_mem_slitPlane_of_sub_one`:
  `ℂ ∖ (-∞, 1]` lies in `ℂ ∖ (-∞, 0]` and in `ℂ ∖ (-∞, -1]`.
* `Complex.isOpen_setOf_sub_one_mem_slitPlane`,
  `Complex.isPreconnected_setOf_sub_one_mem_slitPlane`: the shifted slit plane is open and
  connected.
* `Complex.add_one_div_sub_one_mem_slitPlane_of_sub_one`: `(z + 1)/(z - 1)` lies in the slit
  plane for `z ∉ (-∞, 1]`.
* `Complex.log_add_one_sub_log_sub_one`: `log (z + 1) - log (z - 1) = log ((z + 1)/(z - 1))`
  for `z ∉ (-∞, 1]`.
* `Complex.log_I_mul_sub_one_add_log_I_mul_add_one`:
  `log (ix - 1) + log (ix + 1) = log (1 + x²) + πi` for `x > 0`.
-/

public section

open Set Filter
open scoped Real Topology ComplexConjugate

namespace Complex

/-- `z ∉ (-∞, 1]` implies `z ∉ (-∞, 0]`. -/
theorem mem_slitPlane_of_sub_one_mem_slitPlane {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left; simp at h; linarith
  · right; simpa using h

/-- `z ∉ (-∞, 1]` implies `z ∉ (-∞, -1]`. -/
theorem add_one_mem_slitPlane_of_sub_one {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    z + 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left; simp at h ⊢; linarith
  · right; simpa using h

/-- The shifted slit plane `ℂ ∖ (-∞, 1]` is open. -/
theorem isOpen_setOf_sub_one_mem_slitPlane : IsOpen {z : ℂ | z - 1 ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- The shifted slit plane `ℂ ∖ (-∞, 1]` is connected. -/
theorem isPreconnected_setOf_sub_one_mem_slitPlane :
    IsPreconnected {z : ℂ | z - 1 ∈ slitPlane} := by
  have h := ((StarConvex.isPathConnected starConvex_one_slitPlane
    (by simp)).isConnected.isPreconnected).image (fun w : ℂ => w + 1)
    (by fun_prop : Continuous fun w : ℂ => w + 1).continuousOn
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun h => ⟨z - 1, h, by ring⟩, fun ⟨w, hw, hwz⟩ => by rw [← hwz]; simpa using hw⟩

/-- For `z ∉ (-∞, 1]`, `(z + 1)/(z - 1)` lies in the slit plane. -/
theorem add_one_div_sub_one_mem_slitPlane_of_sub_one {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (z + 1) / (z - 1) ∈ slitPlane := by
  have hz1 : z - 1 ≠ 0 := slitPlane_ne_zero hz
  have hi := inv_mem_slitPlane hz
  rw [show (z + 1) / (z - 1) = 1 + 2 * (z - 1)⁻¹ by field_simp; ring]
  rw [mem_slitPlane_iff] at hi ⊢
  rcases hi with h | h
  · left; simp at h ⊢; linarith
  · right; simpa using h

/-- `log (z + 1) - log (z - 1) = log ((z + 1)/(z - 1))` for `z ∉ (-∞, 1]`. -/
theorem log_add_one_sub_log_sub_one {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    log (z + 1) - log (z - 1) = log ((z + 1) / (z - 1)) := by
  set D : Set ℂ := {w | w - 1 ∈ slitPlane}
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => log (w + 1) - log (w - 1)) D := by
    intro w hw
    exact ((analyticAt_clog (add_one_mem_slitPlane_of_sub_one hw)).comp_of_eq
      (f := fun w : ℂ => w + 1) (by fun_prop) rfl).sub
      ((analyticAt_clog hw).comp_of_eq (f := fun w : ℂ => w - 1) (by fun_prop) rfl)
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => log ((w + 1) / (w - 1))) D := by
    intro w hw
    have hw1 : w - 1 ≠ 0 := slitPlane_ne_zero hw
    exact (analyticAt_clog (add_one_div_sub_one_mem_slitPlane_of_sub_one hw)).comp_of_eq
      (by fun_prop (disch := exact hw1)) rfl
  have h2 : ((2 : ℝ) : ℂ) ∈ D := by show ((2 : ℝ) : ℂ) - 1 ∈ slitPlane; norm_num
  refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_setOf_sub_one_mem_slitPlane
    h2 ?_ hz
  have ht := tendsto_ofReal_nhdsNE 2
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with r hr
  have hr1 : (0 : ℝ) < r - 1 := by linarith [show (1 : ℝ) < r from hr]
  have hr2 : (0 : ℝ) < r + 1 := by linarith [show (1 : ℝ) < r from hr]
  rw [show (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) by push_cast; ring,
    show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_div,
    ← ofReal_log hr2.le, ← ofReal_log hr1.le, ← ofReal_log (by positivity),
    Real.log_div hr2.ne' hr1.ne']
  push_cast; ring

/-- `log (ix - 1) + log (ix + 1) = log (1 + x²) + πi` for `x > 0` (principal branches). -/
theorem log_I_mul_sub_one_add_log_I_mul_add_one (x : ℝ) (hx : 0 < x) :
    log (I * x - 1) + log (I * x + 1) = Real.log (1 + x ^ 2) + π * I := by
  have hn : ‖(I * x + 1 : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    rw [show (I * x + 1 : ℂ) = ⟨1, x⟩ by apply Complex.ext <;> simp, Complex.norm_def,
      Complex.normSq_mk]
    congr 1; ring
  have hn' : ‖(I * x - 1 : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    rw [show (I * x - 1 : ℂ) = ⟨-1, x⟩ by apply Complex.ext <;> simp, Complex.norm_def,
      Complex.normSq_mk]
    congr 1; ring
  have hw : (I * x - 1 : ℂ) = -conj (I * x + 1) := by simp; ring
  have him : (conj (I * x + 1 : ℂ)).im < 0 := by simp [hx]
  have hpi : arg (I * x + 1 : ℂ) ≠ π := by
    intro h; have := (arg_eq_pi_iff).mp h; simp at this; linarith [this.2]
  have harg : arg (I * x - 1 : ℂ) + arg (I * x + 1) = π := by
    rw [hw, arg_neg_eq_arg_add_pi_of_im_neg him, arg_conj]; simp only [hpi, ↓reduceIte]; ring
  apply Complex.ext
  · simp only [add_re, log_re, hn, hn', ofReal_re, mul_re, ofReal_im, I_re, I_im]
    rw [← Real.log_mul (by positivity) (by positivity), Real.mul_self_sqrt (by positivity)]
    ring
  · simp only [add_im, log_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, harg]
    ring

end Complex
