/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The complex logarithm near the origin

The norm of the principal logarithm diverges throughout the punctured neighborhood of zero,
since its real part is `Real.log ‖z‖`. Thus its reciprocal tends to zero, and the totalized
reciprocal logarithm is continuous at zero. The product `z log z` is also continuous there:
the logarithm has a bounded imaginary part and `r |log r|` tends to zero.
If `g → 0` and `f/g → c ≠ 0`, then `log f / log g → 1`: the difference of the real parts
of the logarithms is bounded, and their imaginary parts lie in a fixed interval.
None of these limit assertions requires a slit-plane restriction. A real shift between two
points of the principal slit plane also preserves the logarithmic difference formula.
-/

public noncomputable section

open Complex Filter Bornology Asymptotics
open scoped Topology

namespace Complex

/-- The norm of the principal logarithm tends to infinity throughout a punctured
complex neighborhood of zero. -/
theorem tendsto_norm_log_nhdsNE_zero : Tendsto (fun z : ℂ => ‖log z‖) (𝓝[≠] 0) atTop := by
  have hreal : Tendsto (fun z : ℂ => -(Real.log ‖z‖)) (𝓝[≠] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  apply tendsto_atTop_mono _ hreal
  intro z
  rw [← log_re]
  exact (neg_le_abs _).trans (abs_re_le_norm _)

/-- The reciprocal principal logarithm is continuous at zero, with its totalized value zero. -/
theorem continuousAt_inv_log_zero : ContinuousAt (fun z : ℂ => (log z)⁻¹) 0 := by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt]
  have h := (tendsto_inv₀_cobounded (α := ℂ)).comp
    (tendsto_norm_atTop_iff_cobounded.mp tendsto_norm_log_nhdsNE_zero)
  simpa only [log_zero,inv_zero,Function.comp_def] using h

/-- The product of a complex variable and its principal logarithm is continuous at zero,
with value zero, throughout the full complex neighborhood. -/
theorem continuousAt_mul_log_zero : ContinuousAt (fun z : ℂ => z * log z) 0 := by
  have hreal : Tendsto (fun z : ℂ => ‖z‖ * |Real.log ‖z‖| + Real.pi * ‖z‖)
      (𝓝 0) (𝓝 0) := by
    have hmul : Tendsto (fun z : ℂ => ‖z‖ * |Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def,abs_mul,abs_norm,norm_zero,zero_mul,abs_zero] using
        (Real.continuous_mul_log.abs.comp continuous_norm).tendsto (0 : ℂ)
    have hnorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using continuous_norm.tendsto (0 : ℂ)
    simpa only [zero_mul,mul_zero,zero_add] using hmul.add (hnorm.const_mul Real.pi)
  rw [ContinuousAt,zero_mul]
  apply squeeze_zero_norm _ hreal
  intro z
  rw [norm_mul]
  calc
    _ ≤ ‖z‖ * (|(log z).re| + |(log z).im|) :=
      mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im _) (norm_nonneg _)
    _ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) := by
      rw [log_re,log_im]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (abs_arg_le_pi z)) (norm_nonneg _)
    _ = _ := by ring

/-- Principal logarithms are asymptotically proportional when their arguments have a
nonzero limiting ratio and the denominator argument tends to zero. This holds for any
index filter and any nonzero complex limiting ratio; no branch-cut restriction is needed.
The nonzero limiting ratio already implies that both arguments are eventually nonzero. -/
theorem tendsto_log_div_log_of_tendsto_div {α : Type*} {l : Filter α} {f g : α → ℂ} {c : ℂ}
    (hg : Tendsto g l (𝓝 0)) (hfg : Tendsto (fun x => f x / g x) l (𝓝 c)) (hc : c ≠ 0) :
    Tendsto (fun x => log (f x) / log (g x)) l (𝓝 1) := by
  have hnorm := (continuous_norm.tendsto c).comp hfg
  have hreal := (Real.continuousAt_log (norm_ne_zero_iff.mpr hc)).tendsto.comp hnorm
  have hbound := hreal.abs.eventually (gt_mem_nhds (lt_add_one |Real.log ‖c‖|))
  have hratio0 := hfg.eventually_ne hc
  have hg0 : ∀ᶠ x in l, g x ≠ 0 := hratio0.mono fun x hx => (div_ne_zero_iff.mp hx).2
  have hbig : (fun x => log (f x) - log (g x)) =O[l] (fun _ => (1 : ℂ)) := by
    refine isBigO_iff.mpr ⟨|Real.log ‖c‖| + 1 + 2 * Real.pi, ?_⟩
    filter_upwards [hbound, hg0, hratio0] with x hx hgx hfx
    dsimp only [Function.comp_apply] at hx
    have hf0 : f x ≠ 0 := fun hf => hfx (by simp [hf])
    have hre : (log (f x) - log (g x)).re = Real.log ‖f x / g x‖ := by
      rw [sub_re, log_re, log_re, norm_div, Real.log_div
        (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hgx)]
    have him : |(log (f x) - log (g x)).im| ≤ 2 * Real.pi := by
      rw [sub_im, log_im, log_im]
      exact (abs_sub _ _).trans (by linarith [abs_arg_le_pi (f x), abs_arg_le_pi (g x)])
    calc
      ‖log (f x) - log (g x)‖ ≤ |(log (f x) - log (g x)).re| +
          |(log (f x) - log (g x)).im| := norm_le_abs_re_add_abs_im _
      _ ≤ |Real.log ‖c‖| + 1 + 2 * Real.pi := by rw [hre]; linarith
      _ = _ := by simp
  have hinv : Tendsto (fun x => (log (g x))⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, log_zero, inv_zero] using
      continuousAt_inv_log_zero.tendsto.comp hg
  have hsmall : (fun x => (log (f x) - log (g x)) * (log (g x))⁻¹) =o[l]
      (fun _ => (1 : ℂ)) := by
    simpa only [one_mul] using hbig.mul_isLittleO ((isLittleO_one_iff ℂ).mpr hinv)
  have hlim := ((isLittleO_one_iff ℂ).mp hsmall).add_const 1
  rw [zero_add] at hlim
  have hgp : Tendsto g l (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hg, by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hg0⟩
  have hln := (tendsto_norm_log_nhdsNE_zero.comp hgp).eventually (eventually_gt_atTop 0)
  apply hlim.congr'
  filter_upwards [hln] with x hx
  have hlog0 : log (g x) ≠ 0 := norm_pos_iff.mp hx
  field_simp [hlog0]
  ring

/-- A real shift between two points of the principal slit plane preserves the
logarithmic difference formula. -/
theorem log_add_ofReal_sub_log {z : ℂ} {r : ℝ} (hz : z ∈ slitPlane)
    (hzr : z + r ∈ slitPlane) : log (z + r) - log z = log (1 + r / z) := by
  have him : (z + r).im = z.im := by simp
  have haz : arg z < Real.pi := lt_of_le_of_ne (arg_le_pi z) (slitPlane_arg_ne_pi hz)
  have har : arg (z + r) < Real.pi :=
    lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi hzr)
  have hb : -Real.pi < (log (z + r) - log z).im ∧
      (log (z + r) - log z).im ≤ Real.pi := by
    simp only [sub_im, log_im]
    by_cases hzsign : 0 ≤ z.im
    · have h1 : 0 ≤ arg z := arg_nonneg_iff.mpr hzsign
      have h2 : 0 ≤ arg (z + r) := arg_nonneg_iff.mpr (by rwa [him])
      constructor <;> linarith
    · have h1 : arg z < 0 := arg_neg_iff.mpr (lt_of_not_ge hzsign)
      have h2 : arg (z + r) < 0 := arg_neg_iff.mpr (by rw [him]; exact lt_of_not_ge hzsign)
      constructor <;> linarith [neg_pi_lt_arg z, neg_pi_lt_arg (z + r)]
  have he := Complex.log_exp hb.1 hb.2
  rw [Complex.exp_sub, exp_log (slitPlane_ne_zero hzr), exp_log (slitPlane_ne_zero hz)] at he
  have hrat : (z + (r : ℂ)) / z = 1 + r / z := by
    rw [add_div, div_self (slitPlane_ne_zero hz)]
  rw [hrat] at he
  exact he.symm

end Complex
