/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Affine recurrences with a vanishing coefficient

An affine recurrence whose scalar coefficient tends to zero converges to the limit of
its forcing. The recurrence need only hold eventually; the target may be any seminormed
space over a normed field and need not be complete.

## Main results

* `tendsto_of_eventually_eq_smul_add_of_tendsto_zero`: convergence of the affine recurrence.
-/

public section
open Filter
open scoped Topology

/-- An affine recurrence with vanishing scalar coefficient tends to the limit of its forcing.
Only an eventual recurrence is required, and the target need not be complete. -/
theorem tendsto_of_eventually_eq_smul_add_of_tendsto_zero
    {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a : ℕ → 𝕜} {b u : ℕ → E} {v : E}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 v))
    (hu : ∀ᶠ n in atTop, u (n + 1) = a n • u n + b n) :
    Tendsto u atTop (𝓝 v) := by
  have ha' : ∀ᶠ n in atTop, ‖a n‖ ≤ 1 / 2 :=
    (ha.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : 𝕜)‖ < 1 / 2))).mono
      fun n hn => hn.le
  have hb' : ∀ᶠ n in atTop, ‖b n‖ ≤ ‖v‖ + 1 :=
    (hb.norm.eventually (gt_mem_nhds (by linarith : ‖v‖ < ‖v‖ + 1))).mono
      fun n hn => hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha'.and (hb'.and hu))
  let C : ℝ := max ‖u N‖ (2 * (‖v‖ + 1))
  have hC (n : ℕ) : ‖u (N + n)‖ ≤ C := by
    induction n with
    | zero => simpa only [add_zero] using le_max_left ‖u N‖ (2 * (‖v‖ + 1))
    | succ n ih =>
      obtain ⟨han, hbn, hun⟩ := hN (N + n) (by omega)
      rw [show N + (n + 1) = (N + n) + 1 by omega, hun]
      calc
        ‖a (N + n) • u (N + n) + b (N + n)‖ ≤
            ‖a (N + n)‖ * ‖u (N + n)‖ + ‖b (N + n)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) le_rfl)
        _ ≤ 1 / 2 * C + (‖v‖ + 1) := by gcongr
        _ ≤ C := by
          have := le_max_right ‖u N‖ (2 * (‖v‖ + 1))
          dsimp only [C]
          linarith
  have hbounded : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := by
    refine ⟨C, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    exact (by simpa only [Nat.add_sub_of_le hn] using hC (n - N) : ‖u n‖ ≤ C)
  have hlim := (ha.zero_smul_isBoundedUnder_le hbounded).add hb
  simp only [zero_add] at hlim
  have hshift : Tendsto (fun n => u (n + 1)) atTop (𝓝 v) :=
    hlim.congr' (hu.mono fun n hn => hn.symm)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

