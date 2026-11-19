/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivatives after removing an inverse-square-root singularity

Taylor cancellation gives `f(z) - z • f'(z) - f(0) = O(z²)` for an analytic map to a
complete normed space. In complex square-root coordinates this shows that removing the
leading inverse-square-root term leaves a derivative of order `|z-w|^(-1/2)`.
The approach domain keeps the principal slit explicit, and the center may have any scale.
The proof uses Mathlib's analytic Taylor factorization and principal complex-power calculus.
-/

public section

open Complex Filter Asymptotics
open scoped Topology

noncomputable section

section TaylorCancellation

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
/-- Subtracting a variable first derivative cancels both constant and linear jets. -/
theorem AnalyticAt.isBigO_sub_smul_deriv_sub {F : 𝕜 → E} (hf : AnalyticAt 𝕜 F 0) :
    (fun z : 𝕜 => F z - z • deriv F z - F 0) =O[𝓝 0] fun z : 𝕜 => z ^ 2 := by
  let K (z : 𝕜) := F z - z • deriv F z - F 0
  have hK : AnalyticAt 𝕜 K 0 := (hf.sub (analyticAt_id.smul hf.deriv)).sub analyticAt_const
  have hK0 : K 0 = 0 := by simp only [K, zero_smul, sub_zero, sub_self]
  have hK1 : deriv K 0 = 0 := by
    have hd := (hf.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id (0 : 𝕜)).smul hf.deriv.differentiableAt.hasDerivAt)).sub_const (F 0)
    simpa only [K, Pi.sub_apply, Pi.smul_apply', id_eq, one_smul, zero_smul, add_zero,
      zero_add, sub_self] using hd.deriv
  obtain ⟨G, hGa, he⟩ := hK.exists_eventuallyEq_sum_add_pow_mul 2
  have hEq : K =ᶠ[𝓝 0] fun z => z ^ 2 • G z := by
    filter_upwards [he] with z hz
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_zero,
      iteratedDeriv_one, hK0, hK1, smul_zero, zero_add] using hz
  have hG : G =O[𝓝 (0 : 𝕜)] fun _ => (1 : 𝕜) :=
    hGa.continuousAt.tendsto.isBigO_one 𝕜
  have hp := (isBigO_refl (fun z : 𝕜 => z ^ 2) (𝓝 0)).smul hG
  simpa only [smul_eq_mul, mul_one] using hp.congr' hEq.symm Filter.EventuallyEq.rfl


end TaylorCancellation

/-- A normalized linear factor lies in the slit plane on its closed disk away from its root. -/
theorem Complex.one_sub_div_mem_slitPlane_of_norm_le {w z : ℂ} (hz : ‖z‖ ≤ ‖w‖) (hzw : z ≠ w) :
    1 - z / w ∈ slitPlane := by
  have hw0 : w ≠ 0 := by
    intro he
    have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [he, norm_zero] using hz)
      (norm_nonneg z))
    exact hzw (hz0.trans he.symm)
  have hnorm : ‖z / w‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hw0)]
    exact hz
  have hu : z / w ≠ 1 := fun he => hzw (by
    simpa only [one_mul] using (div_eq_iff hw0).mp he)
  have hp : 0 ≤ (1 - z / w).re := by
    simp only [sub_re, one_re]
    linarith [(re_le_norm (z / w)).trans hnorm]
  by_cases hi : (1 - z / w).im = 0
  · exact Or.inl (lt_of_le_of_ne hp fun he => hu
      (sub_eq_zero.mp (Complex.ext he.symm hi)).symm)
  · exact Or.inr hi

/-- The principal square-root base has positive real part inside the corresponding disk. -/
theorem Complex.one_sub_div_mem_slitPlane_of_norm_lt {w z : ℂ} (hw : w ≠ 0) (hz : ‖z‖ < ‖w‖) :
    1 - z / w ∈ slitPlane := by
  apply Or.inl
  have hb := re_le_norm (z / w)
  rw [norm_div] at hb
  have hl : ‖z‖ / ‖w‖ < 1 := (div_lt_one (norm_pos_iff.mpr hw)).mpr hz
  simp only [sub_re, one_re]
  linarith
/-- Derivative of the principal square-root coordinate on its slit-plane domain. -/
theorem Complex.hasDerivAt_one_sub_div_cpow_half {w z : ℂ} (hw0 : w ≠ 0)
    (hslit : 1 - z / w ∈ slitPlane) :
    HasDerivAt (fun u : ℂ => (1 - u / w) ^ (1 / 2 : ℂ))
      (-1 / (2 * w * (1 - z / w) ^ (1 / 2 : ℂ))) z := by
  have hbase : 1 - z / w ≠ 0 := slitPlane_ne_zero hslit
  have hu0 : (1 - z / w) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hbase)
  have hd := ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const w)).cpow_const
    (c := (1 / 2 : ℂ)) hslit
  simp only [Pi.sub_apply, id_eq, zero_sub] at hd
  convert hd using 1
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num, cpow_neg]
  field_simp [hw0, hu0]
/-- The norm of a principal square-root coordinate is a scaled square root of root distance. -/
theorem Complex.norm_one_sub_div_cpow_half {w : ℂ} (hw0 : w ≠ 0) (z : ℂ) :
    ‖(1 - z / w) ^ (1 / 2 : ℂ)‖ = (‖z - w‖ / ‖w‖) ^ (1 / 2 : ℝ) := by
  have hn : ‖1 - z / w‖ = ‖z - w‖ / ‖w‖ := by
    rw [show 1 - z / w = (w - z) / w by field_simp [hw0], norm_div, norm_sub_rev]
  calc
    _ = ‖1 - z / w‖ ^ (1 / 2 : ℝ) := by
      convert norm_cpow_real (1 - z / w) (1 / 2 : ℝ) using 1
      norm_num
    _ = _ := by rw [hn]
/-- Removing the leading inverse-square-root singularity leaves a derivative of order
`|z-w|^(-1/2)` along the principal slit. For `w = 0`, totalized division gives a constant
quotient and hence an identically zero derivative. -/
theorem AnalyticAt.isBigO_deriv_sub_div_cpow_half {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (w : ℂ) :
    deriv (fun z : ℂ =>
      (H ((1 - z / w) ^ (1 / 2 : ℂ)) - H 0) / (1 - z / w) ^ (1 / 2 : ℂ))
      =O[𝓝[{z : ℂ | 1 - z / w ∈ slitPlane}] w]
        fun z : ℂ => ‖z - w‖ ^ (-(1 / 2 : ℝ)) := by
  by_cases hw : w = 0
  · subst w
    simp only [div_zero, sub_zero, one_cpow, div_one, deriv_const']
    exact isBigO_zero _ _
  · let U (z : ℂ) := (1 - z / w) ^ (1 / 2 : ℂ)
    have hU : Tendsto U (𝓝[{z : ℂ | 1 - z / w ∈ slitPlane}] w) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℂ => x ^ (1 / 2 : ℂ)) 0 :=
        (continuousAt_cpow_zero_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re)).comp
          (f := fun x : ℂ => (x, (1 / 2 : ℂ)))
          (continuousAt_id.prodMk continuousAt_const)
      have ha : Tendsto (fun z : ℂ => 1 - z / w) (𝓝 w) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℂ => 1 - z / w) w := by fun_prop
        simpa only [div_self hw, sub_self] using hcont.tendsto
      have h := hc.tendsto.comp ha
      simpa only [Function.comp_def, zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        h.mono_left nhdsWithin_le_nhds
    have hcancel : (fun z : ℂ => H z - z * deriv H z - H 0) =O[𝓝 0]
        fun z : ℂ => z ^ 2 := by
      simpa only [smul_eq_mul] using hH.isBigO_sub_smul_deriv_sub
    obtain ⟨C, _, hb⟩ := (hcancel.comp_tendsto hU).exists_pos
    have hHa := hU.eventually hH.eventually_analyticAt
    refine IsBigO.of_bound (C / (2 * ‖w‖) * ‖w‖ ^ (1 / 2 : ℝ)) ?_
    filter_upwards [hb.bound, hHa, self_mem_nhdsWithin] with z hbz hHz hz
    have hu0 : U z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz))
    have hdu : HasDerivAt U (-1 / (2 * w * U z)) z :=
      Complex.hasDerivAt_one_sub_div_cpow_half hw hz
    have hd := ((hHz.differentiableAt.hasDerivAt.comp z hdu).sub_const (H 0)).div hdu hu0
    simp only [Function.comp_def] at hd
    have hd' : HasDerivAt (fun z : ℂ => (H (U z) - H 0) / U z) _ z := hd
    have hv : deriv (fun z : ℂ => (H (U z) - H 0) / U z) z =
        (H (U z) - U z * deriv H (U z) - H 0) / (2 * w * U z ^ 3) := by
      rw [hd'.deriv]
      field_simp [hw, hu0]
      ring
    have hnU : 0 < ‖U z‖ := norm_pos_iff.mpr hu0
    have hnW : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinv : ‖U z‖⁻¹ = ‖w‖ ^ (1 / 2 : ℝ) * ‖z - w‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_one_sub_div_cpow_half hw z, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
      simp only [Real.rpow_neg (norm_nonneg _), div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ = ‖H (U z) - U z * deriv H (U z) - H 0‖ / (2 * ‖w‖ * ‖U z‖ ^ 3) := by
        rw [hv, norm_div, norm_mul, norm_mul, norm_pow]
        norm_num
      _ ≤ (C * ‖U z‖ ^ 2) / (2 * ‖w‖ * ‖U z‖ ^ 3) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [Function.comp_def, norm_pow] using hbz
      _ = C / (2 * ‖w‖) * ‖U z‖⁻¹ := by
        field_simp [hnU.ne', hnW.ne']
      _ = _ := by rw [hinv]; ring
