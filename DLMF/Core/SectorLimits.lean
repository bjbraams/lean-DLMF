/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector

import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Limits, translations and logarithms in principal sectors

The sector filter expresses uniform approach to complex infinity with bounded principal
argument. Its inverse variable tends to zero, and every nonnegative-angle sector contains
the positive real axis at infinity. A fixed complex translation maps a sector into any
strictly larger sector whose half-angle is below `π`.

`eventually_add_sector_and_log_add_eq` also gives the branch-preserving principal-logarithm
identity for a fixed translation. The proof uses Mathlib’s continuity of the principal
argument at `1` and its exact criterion for the logarithm of a product. Exponentiation maps
a closed logarithmic sector to its corresponding norm/real-part sector, including empty
negative-angle sectors and the endpoint half-angle `π`. The filter characterization separates
real-part growth from the eventual imaginary-part bound.
-/

public noncomputable section

open Complex Filter Bornology Asymptotics
open scoped Topology

namespace DLMF.Core

/-- The inverse variable tends to zero uniformly in every principal sector at infinity. -/
theorem tendsto_inv_sector (α : ℝ) :
    Tendsto (fun z : ℂ => z⁻¹) (sector α) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def, sector] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      ((Filter.tendsto_comap : Tendsto (norm : ℂ → ℝ) (comap norm atTop) atTop).mono_left
        inf_le_left)

/-- A fixed complex translation eventually lies in any strictly larger sector below angle `π`.
Its principal logarithm is the sum of the original logarithm and `log (1 + a/z)`. -/
theorem eventually_add_sector_and_log_add_eq {α β : ℝ} (hαβ : α < β) (hβ : β < Real.pi)
    (a : ℂ) : ∀ᶠ z in sector α,
      z + a ≠ 0 ∧ |arg (z + a)| < β ∧ log (z + a) = log z + log (1 + a / z) := by
  have hfactor : Tendsto (fun z : ℂ => 1 + a / z) (sector α) (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_inv_sector α).const_mul a |>.const_add 1
  have harg : Tendsto (fun z : ℂ => |arg (1 + a / z)|) (sector α) (𝓝 0) := by
    simpa only [arg_one, abs_zero, Function.comp_def] using
      ((continuousAt_arg one_mem_slitPlane).tendsto.comp hfactor).abs
  have hn := hfactor.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
  have hbound := harg.eventually (gt_mem_nhds (sub_pos.mpr hαβ))
  have hz : ∀ᶠ z in sector α, z ≠ 0 ∧ |arg z| ≤ α := by
    simp only [sector, eventually_inf_principal]
    exact Eventually.of_forall fun _ h => h
  filter_upwards [hn, hbound, hz] with z hn hb hz
  have hid : z * (1 + a / z) = z + a := by field_simp [hz.1]
  have hsum : arg z + arg (1 + a / z) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor
    · have h1 := neg_abs_le (arg z)
      have h2 := neg_abs_le (arg (1 + a / z))
      linarith
    · have h1 := le_abs_self (arg z)
      have h2 := le_abs_self (arg (1 + a / z))
      linarith
  refine ⟨hid ▸ mul_ne_zero hz.1 hn, ?_, ?_⟩
  · rw [← hid, arg_mul hz.1 hn hsum]
    exact (abs_add_le _ _).trans_lt (by linarith [hz.2])
  · rw [← hid]
    exact log_mul hz.1 hn hsum

/-- A fixed complex translation tends to infinity in every strictly larger principal sector
whose half-angle is below `π`. -/
theorem tendsto_add_sector {α β : ℝ} (hαβ : α < β) (hβ : β < Real.pi)
    (a : ℂ) : Tendsto (fun z : ℂ => z + a) (sector α) (sector β) := by
  apply tendsto_inf.mpr
  constructor
  · rw [comap_norm_atTop]
    exact (tendsto_add_const_cobounded a).mono_left
      (by simp only [sector, comap_norm_atTop]; exact inf_le_left)
  · apply tendsto_principal.mpr
    filter_upwards [eventually_add_sector_and_log_add_eq hαβ hβ a] with z hz
    exact ⟨hz.1, hz.2.1.le⟩

/-- The positive real axis tends to infinity in every principal sector of nonnegative angle. -/
theorem tendsto_ofReal_atTop_sector {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun x : ℝ => (x : ℂ)) atTop (sector α) := by
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using
      tendsto_abs_atTop_atTop
  · apply tendsto_principal.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ⟨ofReal_ne_zero.mpr hx.ne', by simpa [arg_ofReal_of_nonneg hx.le] using hα⟩

/-- Exponentiation maps a closed logarithmic sector to its corresponding norm/relation sector.
Negative half-angles give the empty filter; the endpoint half-angle `π` is allowed. -/
theorem tendsto_exp_logSector_sectorAtTop {α : ℝ} (hα : α ≤ Real.pi) :
    Tendsto exp (logSector α) (sectorAtTop (Real.cos α)) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · have h : Tendsto (fun w : ℂ => Real.exp w.re) (logSector α) atTop :=
      tendsto_comap.mono_left inf_le_left
    simpa only [Function.comp_def, norm_exp] using h
  · have he : ∀ᶠ w in logSector α, |w.im| ≤ α :=
      mem_inf_of_right (by exact Set.Subset.rfl)
    filter_upwards [he] with w hw
    have hcos : Real.cos α ≤ Real.cos w.im := by
      simpa only [Real.cos_abs] using
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w.im) hα hw
    rw [norm_exp, exp_re]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hcos (Real.exp_pos w.re).le

/-- A map approaches infinity in a logarithmic sector exactly when the exponential of
its real part tends to infinity and its imaginary part eventually stays in the sector. -/
theorem tendsto_logSector_iff {ι : Type*} {l : Filter ι} {f : ι → ℂ} {α : ℝ} :
    Tendsto f l (logSector α) ↔
      Tendsto (fun x => Real.exp (f x).re) l atTop ∧ ∀ᶠ x in l, |(f x).im| ≤ α := by
  simp only [logSector, tendsto_inf, tendsto_comap_iff, tendsto_principal,
    Function.comp_def, Set.mem_ofPred_eq]

end DLMF.Core
