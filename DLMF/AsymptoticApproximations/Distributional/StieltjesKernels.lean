/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Gamma.ComplexBinet
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Power kernels of the Stieltjes transform

The integrability of the power kernels on the positive ray, and the integral of the
logarithmic kernel after subtracting its low-end pole.
-/

public noncomputable section

open MeasureTheory Set Real Filter Complex
open scoped Topology

namespace DLMF.AsymptoticApproximations

/-- `t^{-α}/(1+t)` is integrable on `(0, ∞)` for `0 < α < 1`. -/
theorem integrableOn_rpow_neg_div_one_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => t ^ (-α) / (1 + t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (r := -α) (by linarith)
        (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
      fun t ht => ?_))
    · exact ((continuousOn_id.rpow_const fun t (ht : t ∈ Ioc (0 : ℝ) 1) =>
        Or.inl (show t ≠ 0 from ht.1.ne')).div (by fun_prop)
        fun t (ht : t ∈ Ioc (0 : ℝ) 1) => by linarith [ht.1]).aestronglyMeasurable
        measurableSet_Ioc
    · have h0 := Real.rpow_pos_of_pos ht.1 (-α)
      rw [Real.norm_of_nonneg (by have := ht.1; positivity)]
      exact div_le_self h0.le (by linarith [ht.1])
  · have hi := integrableOn_Ioi_rpow_of_lt (a := -α - 1) (by linarith) one_pos
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t (ht : 1 < t) => ?_))
    · exact ((continuousOn_id.rpow_const fun t (ht : 1 < t) =>
        Or.inl (show t ≠ 0 by linarith)).div
        (by fun_prop) fun t (ht : 1 < t) => by linarith).aestronglyMeasurable measurableSet_Ioi
    · have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub ht0, Real.rpow_one]
      exact div_le_div_of_nonneg_left (by positivity) ht0 (by linarith)

/-- A point of the slit plane stays at distance `≥ κ (1 + t)` from `-t`, `t ≥ 0`. -/
theorem exists_mul_one_add_le_norm_ofReal_add {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ κ > 0, ∀ t : ℝ, 0 ≤ t → κ * (1 + t) ≤ ‖(t : ℂ) + z‖ := by
  obtain ⟨κ, hκ, hκt'⟩ := DLMF.Gamma.exists_mul_one_add_le_norm_add hz
  exact ⟨κ, hκ, fun t ht => by rw [add_comm (t : ℂ)]; exact hκt' t ht⟩

/-- The absolute logarithm divided by `(1+x)²` is integrable on the positive half-line. -/
theorem integrableOn_abs_log_div_one_add_sq :
    IntegrableOn (fun t : ℝ => |Real.log t| / (1 + t) ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun t : ℝ => |Real.log t|) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).norm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
      simpa using this
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall
      fun t ht => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => |Real.log t| / (1 + t) ^ 2).aestronglyMeasurable
    · have h1 : 1 ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith [ht.1])
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (abs_nonneg _) h1
  · have hi := (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos).const_mul 2
    refine hi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
      fun t (ht : 1 < t) => ?_))
    · exact (by fun_prop : Measurable fun t : ℝ => |Real.log t| / (1 + t) ^ 2).aestronglyMeasurable
    · have ht0 : 0 < t := by linarith
      have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hl := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hl0]
      have hsq : t ^ (2 : ℝ) ≤ (1 + t) ^ 2 := by
        rw [Real.rpow_two]; nlinarith
      have hsplit : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ (2 : ℝ) := by
        rw [← Real.rpow_sub ht0]; norm_num
      rw [hsplit]
      calc Real.log t / (1 + t) ^ 2 ≤ (t ^ (1 / 2 : ℝ) / (1 / 2)) / t ^ (2 : ℝ) := by
            gcongr
        _ = _ := by ring

/-- `log t · (t+z)^{-m}` is integrable on `(0, ∞)` for `m ≥ 2`, `z` in the slit plane. -/
theorem integrableOn_log_mul_inv_add_pow {z : ℂ} (hz : z ∈ Complex.slitPlane) {m : ℕ}
    (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ) * (((t : ℂ) + z) ^ m)⁻¹) (Ioi 0) := by
  obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hz
  refine (integrableOn_abs_log_div_one_add_sq.const_mul ((1 / κ) ^ m)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  · exact (by fun_prop : Measurable fun t : ℝ =>
      (Real.log t : ℂ) * (((t : ℂ) + z) ^ m)⁻¹).aestronglyMeasurable
  · have h1 := hκt t ht.le
    have hpos : 0 < κ * (1 + t) := by positivity
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hp : (κ * (1 + t)) ^ m ≤ ‖(t : ℂ) + z‖ ^ m := pow_le_pow_left₀ hpos.le h1 m
    have hq : (1 + t) ^ 2 ≤ (1 + t) ^ m := pow_le_pow_right₀ (by linarith) hm
    calc |Real.log t| * (‖(t : ℂ) + z‖ ^ m)⁻¹ ≤ |Real.log t| * ((κ * (1 + t)) ^ m)⁻¹ := by
          gcongr
      _ = (1 / κ) ^ m * (|Real.log t| / (1 + t) ^ m) := by
          rw [mul_pow, one_div_pow]; field_simp
      _ ≤ (1 / κ) ^ m * (|Real.log t| / (1 + t) ^ 2) := by gcongr

/-- The nonintegral power kernel of the Stieltjes transform is integrable on the positive ray. -/
theorem integrableOn_stieltjes_power_kernel {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => ((t ^ (-α) : ℝ) : ℂ) / ((t : ℂ) + z)) (Ioi 0) := by
  obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hz
  refine ((integrableOn_rpow_neg_div_one_add hα₀ hα₁).const_mul κ⁻¹).mono'
    ((by fun_prop : Measurable fun t : ℝ =>
      ((t ^ (-α) : ℝ) : ℂ) / ((t : ℂ) + z)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ t ^ (-α) / (κ * (1 + t)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (hκt t ht.le)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The power kernel at exponent one, with its low-end pole subtracted on `(0, 1]`. -/
@[expose]
def stieltjesLogKernel (z : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 then -1 / (z * ((t : ℂ) + z)) else 1 / ((t : ℂ) * ((t : ℂ) + z))

/-- The two branches of the subtracted power kernel. -/
theorem stieltjesLogKernel_def (z : ℂ) (t : ℝ) :
    stieltjesLogKernel z t =
      if t ≤ 1 then -1 / (z * ((t : ℂ) + z)) else 1 / ((t : ℂ) * ((t : ℂ) + z)) := rfl

/-- The subtracted logarithmic kernel is integrable on the positive ray. -/
theorem integrableOn_stieltjesLogKernel {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (stieltjesLogKernel z) (Ioi 0) := by
  have htz (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) + z ≠ 0 :=
    slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => -1 / (z * ((t : ℂ) + z))) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun t ht =>
        mul_ne_zero (slitPlane_ne_zero hz) (htz t ht.1)
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro t ht
    simp [stieltjesLogKernel, ht.2]
  · obtain ⟨κ, hκ, hκt⟩ := exists_mul_one_add_le_norm_ofReal_add hz
    have hm : Measurable (stieltjesLogKernel z) := by
      unfold stieltjesLogKernel
      exact Measurable.ite (show MeasurableSet (Set.Iic (1 : ℝ)) from measurableSet_Iic)
        (by fun_prop) (by fun_prop)
    refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul κ⁻¹).mono'
      hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_))
    have ht₀ := zero_lt_one.trans ht
    rw [stieltjesLogKernel, ite_eq_right (not_le_of_gt ht), norm_div, norm_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    have hden : κ * t ^ 2 ≤ t * ‖(t : ℂ) + z‖ := by
      calc
        κ * t ^ 2 ≤ t * (κ * (1 + t)) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (hκt t ht₀.le) ht₀.le
    calc
      _ ≤ 1 / (κ * t ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      _ = _ := by
        rw [Real.rpow_neg ht₀.le, Real.rpow_two, one_div, mul_inv_rev]
        ac_rfl

/-- The subtracted logarithmic kernel integrates to the principal logarithm divided by `z`. -/
theorem integral_stieltjesLogKernel {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), stieltjesLogKernel z t = log z / z := by
  let L : ℝ → ℂ := fun t => -log ((t : ℂ) + z) / z
  let H : ℝ → ℂ := fun t => (↑(Real.log t) - log ((t : ℂ) + z)) / z
  have hz₀ := slitPlane_ne_zero hz
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u : ℝ => log ((u : ℂ) + z)) (((t : ℂ) + z)⁻¹) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const z).clog_real
      (TauCeti.ofReal_add_mem_slitPlane hz ht)
  have hlo : (∫ t in Ioc (0 : ℝ) 1, stieltjesLogKernel z t) = L 1 - L 0 := by
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt L (-1 / (z * ((t : ℂ) + z))) t := by
      refine ((hd t ht.1).neg.div_const z).congr_deriv ?_
      simp only [div_eq_mul_inv, mul_inv_rev, neg_mul]
      ring
    have hcont : ContinuousOn (fun t : ℝ => -1 / (z * ((t : ℂ) + z))) (Icc 0 1) :=
      continuousOn_const.div (by fun_prop) fun t ht =>
        mul_ne_zero hz₀ (slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht.1))
    have hi : IntervalIntegrable (fun t : ℝ => -1 / (z * ((t : ℂ) + z))) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (Ioo_subset_Icc_self ht)) hi
    rw [intervalIntegral.integral_of_le zero_le_one] at hint
    exact (setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp [stieltjesLogKernel, ht.2]).trans hint
  have hhi : (∫ t in Ioi (1 : ℝ), stieltjesLogKernel z t) = -H 1 := by
    have hderiv (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) :
        HasDerivAt H (1 / ((t : ℂ) * ((t : ℂ) + z))) t := by
      have ht₀ := zero_lt_one.trans_le ht
      have htC := ofReal_ne_zero.mpr ht₀.ne'
      have htz := slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht₀.le)
      have h := (((Real.hasDerivAt_log ht₀.ne').ofReal_comp).sub (hd t ht₀.le)).div_const z
      refine h.congr_deriv ?_
      rw [ofReal_inv]
      field_simp
      ring
    have hlim : Tendsto H atTop (𝓝 0) := by
      have hrec : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹)) atTop (𝓝 0) := by
        have h := (continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
        change Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) at h
        simpa only [ofReal_inv, ofReal_zero] using h
      have hnear : Tendsto (fun t : ℝ => 1 + z / (t : ℂ)) atTop (𝓝 1) := by
        simpa only [div_eq_mul_inv, mul_zero, add_zero] using tendsto_const_nhds.add
          (tendsto_const_nhds.mul hrec) (a := (1 : ℂ))
      have hlog := (continuousAt_clog one_mem_slitPlane).tendsto.comp hnear
      have h := (hlog.neg.div_const z).congr' (show
        (fun t : ℝ => -log (1 + z / (t : ℂ)) / z) =ᶠ[atTop] H from ?_)
      · simpa using h
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
        have htz := slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane hz ht.le)
        have hfac : (t : ℂ) + z = (t : ℂ) * (1 + z / (t : ℂ)) := by
          field_simp
        have hnonzero : 1 + z / (t : ℂ) ≠ 0 := by
          intro h
          rw [hfac, h, mul_zero] at htz
          exact htz rfl
        simp only [H]
        rw [hfac, Complex.log_ofReal_mul ht hnonzero]
        ring
    have hint := (integrableOn_stieltjesLogKernel hz).mono_set (Ioi_subset_Ioi zero_le_one)
    have heq : EqOn (stieltjesLogKernel z) (fun t : ℝ => 1 / ((t : ℂ) * ((t : ℂ) + z)))
        (Ioi 1) := fun t (ht : 1 < t) => by simp [stieltjesLogKernel, not_le_of_gt ht]
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (hint.congr_fun heq measurableSet_Ioi) hlim, zero_sub]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_stieltjesLogKernel hz).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_stieltjesLogKernel hz).mono_set (Ioi_subset_Ioi zero_le_one)),
    hlo, hhi]
  simp [L, H]
  ring

end DLMF.AsymptoticApproximations
