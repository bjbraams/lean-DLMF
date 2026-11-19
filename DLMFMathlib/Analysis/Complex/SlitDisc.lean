/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Path connectivity of slit discs

A positive-radius disc centered at a branch point remains path connected after a slit
along any ray. Mathlib's star-convexity of the slit plane gives the centered case;
a nonzero complex affine change of variables gives translated and rotated discs.
The conclusions include arbitrary choices of the cut direction and scale.

## Main results

* `Complex.isPathConnected_ball_inter_slitPlane`: a centered disc with its negative real slit.
* `Complex.isPathConnected_ball_inter_sub_div_slitPlane`: a translated and rotated slit disc.
-/

public noncomputable section
open Set Metric

namespace Complex

/-- Every positive-radius disc centered at the branch point remains path connected
after removing the negative real axis. -/
theorem isPathConnected_ball_inter_slitPlane {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : ℂ) r ∩ slitPlane) := by
  have hcenter : (r / 2 : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    norm_num
    linarith
  have hstar : StarConvex ℝ (r / 2 : ℂ) (ball (0 : ℂ) r ∩ slitPlane) :=
    ((convex_ball (0 : ℂ) r).starConvex hcenter).inter (by
      convert starConvex_ofReal_slitPlane (half_pos hr) using 1
      push_cast
      rfl)
  exact hstar.isPathConnected ⟨hcenter, by
    convert ofReal_mem_slitPlane.mpr (half_pos hr) using 1
    push_cast
    rfl⟩

/-- A disc centered at a branch point remains path connected after a nonzero rotation
and rescaling of its slit. -/
theorem isPathConnected_ball_inter_sub_div_slitPlane {z₀ ρ : ℂ} {r : ℝ}
    (hr : 0 < r) (hρ : ρ ≠ 0) :
    IsPathConnected {z | z ∈ ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane} := by
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have h := (isPathConnected_ball_inter_slitPlane (div_pos hr hρpos)).image
    (f := fun w : ℂ => z₀ + ρ * w) (by fun_prop)
  have he : (fun w : ℂ => z₀ + ρ * w) '' (ball (0 : ℂ) (r / ‖ρ‖) ∩ slitPlane) =
      {z | z ∈ ball z₀ r ∧ (z - z₀) / ρ ∈ slitPlane} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwball, hwslit⟩, rfl⟩
      have hw : ‖w‖ < r / ‖ρ‖ := by
        simpa only [mem_ball, dist_zero_right] using hwball
      constructor
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
        rw [mul_comm]
        exact (lt_div_iff₀ hρpos).mp hw
      · have heq : (z₀ + ρ * w - z₀) / ρ = w := by field_simp; ring
        rwa [heq]
    · intro hz
      refine ⟨(z - z₀) / ρ, ⟨?_, hz.2⟩, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_div, div_lt_div_iff_of_pos_right hρpos]
        simpa only [mem_ball, dist_eq_norm] using hz.1
      · field_simp
        ring
  rwa [he] at h

end Complex
