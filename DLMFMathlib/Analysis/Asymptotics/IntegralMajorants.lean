/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integral power majorants at infinity

Olver, *Asymptotics and Special Functions*, Chapter 1, §4.1, pp. 8–9,
synopsis O-1.04. Local Bochner integrability is retained independently of the tail bound.
Primitive comparisons require only finite-interval integrability. They split off a fixed
initial interval and integrate the uniform bound on the remaining tail; the continuity
versions in `IntegralComparison` are corollaries. Power and logarithmic primitive growth
uses Mathlib's exact integrals.
Integrability uses Mathlib's locally integrable comparison theorem. The tail estimate
integrates the uniform little-oh bound using Mathlib's exact real-power tail integral.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace Asymptotics

/-- A big-oh comparison passes to primitives when the nonnegative reference primitive diverges.
Only integrability on finite intervals is required. -/
theorem IsBigO.intervalIntegral_of_nonneg_of_intervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a : ℝ} (h : f =O[atTop] g)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (hg : ∀ b, a ≤ b → IntervalIntegrable g volume a b)
    (hg0 : ∀ x ∈ Ici a, 0 ≤ g x)
    (hG : Tendsto (fun x => ∫ t in a..x, g t) atTop atTop) :
    (fun x => ∫ t in a..x, f t) =O[atTop] fun x => ∫ t in a..x, g t := by
  obtain ⟨c, hc, hb⟩ := isBigO_iff'.mp h
  obtain ⟨A, hA⟩ := eventually_atTop.mp hb
  let b := max a A
  have hab : a ≤ b := le_max_left _ _
  have hAb : A ≤ b := le_max_right _ _
  let C := ‖∫ t in a..b, f t‖ + c * |∫ t in a..b, g t|
  refine IsBigO.of_bound (1 + c) ?_
  filter_upwards [eventually_ge_atTop b, hG.eventually (eventually_ge_atTop C)]
    with x hbx hxC
  have hax := hab.trans hbx
  have hG0 : 0 ≤ ∫ t in a..x, g t :=
    intervalIntegral.integral_nonneg hax fun t ht => hg0 t ht.1
  have hig : IntervalIntegrable g volume b x := (hg x hax).mono_set (by
    rw [uIcc_of_le hbx, uIcc_of_le hax]
    exact Icc_subset_Icc hab le_rfl)
  have hif : IntervalIntegrable f volume b x := (hf x hax).mono_set (by
    rw [uIcc_of_le hbx, uIcc_of_le hax]
    exact Icc_subset_Icc hab le_rfl)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le hbx
    (Eventually.of_forall fun t ht => by
      have he := hA t (hAb.trans ht.1.le)
      rwa [Real.norm_of_nonneg (hg0 t (hab.trans ht.1.le))] at he)
    (hig.const_mul c)
  rw [intervalIntegral.integral_const_mul] at hbound
  have hgSplit := intervalIntegral.integral_add_adjacent_intervals (hg b hab) hig
  have hfSplit := intervalIntegral.integral_add_adjacent_intervals (hf b hab) hif
  rw [← hfSplit, Real.norm_of_nonneg hG0]
  calc
    ‖(∫ t in a..b, f t) + ∫ t in b..x, f t‖ ≤
        ‖∫ t in a..b, f t‖ + ‖∫ t in b..x, f t‖ := norm_add_le _ _
    _ ≤ ‖∫ t in a..b, f t‖ + c * ∫ t in b..x, g t := add_le_add le_rfl hbound
    _ ≤ C + c * ∫ t in a..x, g t := by
      dsimp only [C]
      nlinarith [neg_abs_le (∫ t in a..b, g t)]
    _ ≤ (1 + c) * ∫ t in a..x, g t := by linarith

/-- A little-oh comparison passes to primitives when the nonnegative reference primitive
diverges. Only integrability on finite intervals is required. -/
theorem IsLittleO.intervalIntegral_of_nonneg_of_intervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a : ℝ} (h : f =o[atTop] g)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (hg : ∀ b, a ≤ b → IntervalIntegrable g volume a b)
    (hg0 : ∀ x ∈ Ici a, 0 ≤ g x)
    (hG : Tendsto (fun x => ∫ t in a..x, g t) atTop atTop) :
    (fun x => ∫ t in a..x, f t) =o[atTop] fun x => ∫ t in a..x, g t := by
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h.bound (half_pos hε))
  let b := max a A
  have hab : a ≤ b := le_max_left _ _
  have hAb : A ≤ b := le_max_right _ _
  let C := ‖∫ t in a..b, f t‖ + ε / 2 * |∫ t in a..b, g t|
  have hC : ∀ᶠ x in atTop, C ≤ ε / 2 * ∫ t in a..x, g t :=
    (hG.const_mul_atTop (half_pos hε)).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop b, hC] with x hbx hxC
  have hax := hab.trans hbx
  have hG0 : 0 ≤ ∫ t in a..x, g t :=
    intervalIntegral.integral_nonneg hax fun t ht => hg0 t ht.1
  have hig : IntervalIntegrable g volume b x := (hg x hax).mono_set (by
    rw [uIcc_of_le hbx, uIcc_of_le hax]
    exact Icc_subset_Icc hab le_rfl)
  have hif : IntervalIntegrable f volume b x := (hf x hax).mono_set (by
    rw [uIcc_of_le hbx, uIcc_of_le hax]
    exact Icc_subset_Icc hab le_rfl)
  have hb := intervalIntegral.norm_integral_le_of_norm_le hbx
    (Eventually.of_forall fun t ht => by
      have he := hA t (hAb.trans ht.1.le)
      rwa [Real.norm_of_nonneg (hg0 t (hab.trans ht.1.le))] at he)
    (hig.const_mul (ε / 2))
  rw [intervalIntegral.integral_const_mul] at hb
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg b hab) hig
  have hfsplit := intervalIntegral.integral_add_adjacent_intervals (hf b hab) hif
  rw [← hfsplit, Real.norm_of_nonneg hG0]
  calc ‖(∫ t in a..b, f t) + ∫ t in b..x, f t‖ ≤
      ‖∫ t in a..b, f t‖ + ‖∫ t in b..x, f t‖ := norm_add_le _ _
    _ ≤ ‖∫ t in a..b, f t‖ + ε / 2 * ∫ t in b..x, g t := add_le_add le_rfl hb
    _ ≤ C + ε / 2 * ∫ t in a..x, g t := by
      dsimp only [C]
      nlinarith [neg_abs_le (∫ t in a..b, g t)]
    _ ≤ ε * ∫ t in a..x, g t := by linarith

/-- For an exponent greater than minus one, the power primitive diverges and has the
order of the next power on a positive half-line. -/
theorem intervalIntegral_rpow_growth {a r : ℝ} (ha : 0 < a) (hr : -1 < r) :
    Tendsto (fun x : ℝ => ∫ t in a..x, t ^ r) atTop atTop ∧
      (fun x : ℝ => ∫ t in a..x, t ^ r) =O[atTop] fun x : ℝ => x ^ (r + 1) := by
  have hp : 0 < r + 1 := by linarith
  have heq (x : ℝ) : (∫ t in a..x, t ^ r) =
      (x ^ (r + 1) - a ^ (r + 1)) / (r + 1) := integral_rpow (Or.inl hr)
  constructor
  · have hsub : Tendsto (fun x : ℝ => x ^ (r + 1) - a ^ (r + 1)) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
        (-(a ^ (r + 1))) (tendsto_rpow_atTop hp)
    simpa only [← heq] using (tendsto_div_const_atTop_of_pos hp).mpr hsub
  · refine IsBigO.of_bound (r + 1)⁻¹ ?_
    filter_upwards [eventually_ge_atTop a] with x hx
    have hnonneg : 0 ≤ ∫ t in a..x, t ^ r :=
      intervalIntegral.integral_nonneg hx fun t ht => Real.rpow_nonneg (ha.trans_le ht.1).le _
    rw [Real.norm_of_nonneg hnonneg, heq,
      Real.norm_of_nonneg (Real.rpow_nonneg (ha.trans_le hx).le _)]
    calc
      (x ^ (r + 1) - a ^ (r + 1)) / (r + 1) ≤ x ^ (r + 1) / (r + 1) :=
        div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.le _)) hp.le
      _ = (r + 1)⁻¹ * x ^ (r + 1) := by ring

/-- On a positive half-line, the inverse-linear primitive diverges and has logarithmic order. -/
theorem intervalIntegral_inv_growth {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => ∫ t in a..x, t⁻¹) atTop atTop ∧
      (fun x : ℝ => ∫ t in a..x, t⁻¹) =O[atTop] Real.log := by
  have heq (x : ℝ) (hx : a ≤ x) : (∫ t in a..x, t⁻¹) = Real.log x - Real.log a := by
    rw [integral_inv_of_pos ha (ha.trans_le hx),
      Real.log_div (ha.trans_le hx).ne' ha.ne']
  constructor
  · have ht : Tendsto (fun x : ℝ => Real.log x - Real.log a) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-Real.log a) Real.tendsto_log_atTop
    exact ht.congr' ((eventually_ge_atTop a).mono fun x hx => (heq x hx).symm)
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop a,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop |Real.log a|)] with x hx hx'
    rw [heq x hx]
    calc
      ‖Real.log x - Real.log a‖ ≤ ‖Real.log x‖ + ‖Real.log a‖ := norm_sub_le _ _
      _ ≤ 2 * ‖Real.log x‖ := by simpa only [Real.norm_eq_abs] using
        (show |Real.log x| + |Real.log a| ≤ 2 * |Real.log x| from by
          have hlog : Real.log x ≤ |Real.log x| := le_abs_self _
          linarith)

-- Retain the complete-space assumption in the original primitive API.
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option linter.unusedSectionVars false in
/-- Integrating a growing power majorant. Olver, Chapter 1, §4.1, synopsis O-1.04. -/
theorem IsBigO.intervalIntegral_rpow {f : ℝ → E} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =O[atTop] fun t : ℝ => t ^ r) (hr : -1 < r) :
    (fun x => ∫ t in a..x, f t) =O[atTop] fun x : ℝ => x ^ (r + 1) := by
  obtain ⟨hG, hO⟩ := intervalIntegral_rpow_growth ha hr
  exact (IsBigO.intervalIntegral_of_nonneg_of_intervalIntegrable h hf
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' hr)
    (fun x hx => Real.rpow_nonneg (ha.trans_le hx).le _) hG).trans hO

set_option linter.unusedSectionVars false in
/-- Integrating a little-oh growing power majorant. Olver, Chapter 1, §4.1,
synopsis O-1.04. -/
theorem IsLittleO.intervalIntegral_rpow {f : ℝ → E} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =o[atTop] fun t : ℝ => t ^ r) (hr : -1 < r) :
    (fun x => ∫ t in a..x, f t) =o[atTop] fun x : ℝ => x ^ (r + 1) := by
  obtain ⟨hG, hO⟩ := intervalIntegral_rpow_growth ha hr
  exact (IsLittleO.intervalIntegral_of_nonneg_of_intervalIntegrable h hf
    (fun _ _ => intervalIntegral.intervalIntegrable_rpow' hr)
    (fun x hx => Real.rpow_nonneg (ha.trans_le hx).le _) hG).trans_isBigO hO

set_option linter.unusedSectionVars false in
/-- The borderline inverse-linear majorant gives a logarithmic primitive bound.
Olver, Chapter 1, §4.1, synopsis O-1.04. -/
theorem IsBigO.intervalIntegral_log {f : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =O[atTop] fun t : ℝ => t⁻¹) :
    (fun x => ∫ t in a..x, f t) =O[atTop] Real.log := by
  obtain ⟨hG, hO⟩ := intervalIntegral_inv_growth ha
  have hg (b : ℝ) (hb : a ≤ b) : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact (continuousAt_id.inv₀ (ha.trans_le hx.1).ne').continuousWithinAt
  exact (IsBigO.intervalIntegral_of_nonneg_of_intervalIntegrable h hf hg
    (fun x hx => inv_nonneg.mpr (ha.trans_le hx).le)
    hG).trans hO

set_option linter.unusedSectionVars false in
/-- The little-oh borderline bound gives a little-oh logarithmic primitive.
Olver, Chapter 1, §4.1, synopsis O-1.04. -/
theorem IsLittleO.intervalIntegral_log {f : ℝ → E} {a : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =o[atTop] fun t : ℝ => t⁻¹) :
    (fun x => ∫ t in a..x, f t) =o[atTop] Real.log := by
  obtain ⟨hG, hO⟩ := intervalIntegral_inv_growth ha
  have hg (b : ℝ) (hb : a ≤ b) : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact (continuousAt_id.inv₀ (ha.trans_le hx.1).ne').continuousWithinAt
  exact (IsLittleO.intervalIntegral_of_nonneg_of_intervalIntegrable h hf hg
    (fun x hx => inv_nonneg.mpr (ha.trans_le hx).le)
    hG).trans_isBigO hO

-- Retain the complete normed-space assumptions shared by this API.
set_option linter.unusedSectionVars false in
/-- An integrable power bound makes every positive-half-line tail integrable.
Olver, Chapter 1, §4.1, synopsis O-1.04. -/
theorem IsBigO.integrableOn_Ioi_of_rpow {f : ℝ → E} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =O[atTop] fun t : ℝ => t ^ r) (hr : r < -1) :
    IntegrableOn f (Ioi a) := by
  have hlocal : LocallyIntegrableOn f (Ici a) := by
    intro x hx
    have hax : a ≤ x + a := by linarith [mem_Ici.mp hx]
    refine ⟨Icc a (x + a), ?_,
      (intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp (hf (x + a) hax)⟩
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_of_pos_right x ha)))
  exact (hlocal.integrableOn_of_isBigO_atTop h
    (integrableAtFilter_rpow_atTop_iff.mpr hr)).mono Ioi_subset_Ici_self le_rfl

/-- Little-oh integrable power bounds pass to little-oh tail bounds.
Olver, Chapter 1, §4.1, synopsis O-1.04. -/
theorem IsLittleO.integral_Ioi_rpow {f : ℝ → E} {a r : ℝ} (ha : 0 < a)
    (hf : ∀ b, a ≤ b → IntervalIntegrable f volume a b)
    (h : f =o[atTop] fun t : ℝ => t ^ r) (hr : r < -1) :
    (fun x => ∫ t in Ioi x, f t) =o[atTop] fun x : ℝ => x ^ (r + 1) := by
  have hi := IsBigO.integrableOn_Ioi_of_rpow ha hf h.isBigO hr
  refine IsLittleO.of_bound fun ε hε => ?_
  let c := ε * (-(r + 1))
  have hc : 0 < c := mul_pos hε (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h.bound hc)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop a] with x hxA hxa
  have hx : 0 < x := ha.trans hxa
  have hfi : IntegrableOn f (Ioi x) := hi.mono_set fun t ht => hxa.trans ht
  have hgi := (integrableOn_Ioi_rpow_of_lt hr hx).const_mul c
  have hb : ‖∫ t in Ioi x, f t‖ ≤ c * (-(x ^ (r + 1)) / (r + 1)) := by
    calc
      ‖∫ t in Ioi x, f t‖ ≤ ∫ t in Ioi x, ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi x, c * t ^ r := by
        apply integral_mono_ae hfi.norm hgi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)]
          using hA t (hxA.trans ht.le)
      _ = _ := by rw [integral_const_mul, integral_Ioi_rpow_of_lt hr hx]
  apply hb.trans_eq
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  dsimp only [c]
  field_simp [show r + 1 ≠ 0 by linarith]

end Asymptotics

/-!
## Power-tail estimates and finite right endpoints

Big-oh estimates pass to actual initial and tail integrals without target completeness.
The local-integrability adapters use Mathlib's `IsBigO.integrableAtFilter` with only
almost everywhere strong measurability on the original interval; the integral estimates
use Mathlib's exact real-power integrals.
-/

namespace Asymptotics
/-- An integrable power majorant at infinity gives an integrable tail as soon as the
function is almost everywhere strongly measurable on a half-line. -/
theorem IsBigO.exists_integrableOn_Ioi_of_rpow {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a r : ℝ} (hfm : AEStronglyMeasurable f (volume.restrict (Ioi a)))
    (h : f =O[atTop] fun t : ℝ => t ^ r) (hr : r < -1) :
    ∃ R : ℝ, a ≤ R ∧ IntegrableOn f (Ioi R) := by
  have hfi := h.integrableAtFilter
    ⟨Ioi a, Ioi_mem_atTop a, hfm⟩ (integrableAtFilter_rpow_atTop_iff.mpr hr)
  obtain ⟨s, hs, hi⟩ := hfi
  obtain ⟨R, hR⟩ := eventually_atTop.mp hs
  refine ⟨max a R, le_max_left _ _, hi.mono_set fun t ht => ?_⟩
  exact hR t ((le_max_right a R).trans ht.le)

/-- A locally integrable power majorant at a finite right endpoint gives integrability
on some endpoint interval, assuming only almost everywhere strong measurability. -/
theorem IsBigO.exists_integrableOn_Ioo_zero_of_rpow {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a r : ℝ} (ha : 0 < a)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo 0 a)))
    (h : f =O[𝓝[>] 0] fun t : ℝ => t ^ r) (hr : -1 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ IntegrableOn f (Ioo 0 δ) := by
  have hp : IntegrableAtFilter (fun t : ℝ => t ^ r) (𝓝[>] 0) volume :=
    ⟨Ioo 0 1, Ioo_mem_nhdsGT zero_lt_one,
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hr⟩
  obtain ⟨s, hs, hi⟩ := h.integrableAtFilter ⟨Ioo 0 a, Ioo_mem_nhdsGT ha, hfm⟩ hp
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  refine ⟨min a δ, lt_min ha hδ, min_le_left _ _, hi.mono_set fun t ht => ?_⟩
  exact hsub ⟨ht.1, ht.2.le.trans (min_le_right a δ)⟩

/-- Integrable big-oh power bounds at zero give the corresponding big-oh initial-integral
bounds in arbitrary normed real vector spaces, without target completeness. -/
theorem IsBigO.integral_Ioo_zero_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a r : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Ioo 0 a))
    (h : f =O[𝓝[>] 0] fun t : ℝ => t ^ r) (hr : -1 < r) :
    (fun x => ∫ t in Ioo 0 x, f t) =O[𝓝[>] 0] fun x : ℝ => x ^ (r + 1) := by
  obtain ⟨C, _, hCb⟩ := h.exists_pos
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hCb.bound
  refine IsBigO.of_bound (C / (r + 1)) ?_
  filter_upwards [Ioo_mem_nhdsGT ha, Ioo_mem_nhdsGT hδ] with x hxa hxδ
  have hx : 0 < x := hxa.1
  have hfi : IntegrableOn f (Ioo 0 x) := hf.mono_set (Ioo_subset_Ioo le_rfl hxa.2.le)
  have hgi : IntegrableOn (fun t : ℝ => C * t ^ r) (Ioo 0 x) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr hr).const_mul C
  calc
    ‖∫ t in Ioo 0 x, f t‖ ≤ ∫ t in Ioo 0 x, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioo 0 x, C * t ^ r := by
      apply integral_mono_ae hfi.norm hgi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hb : ‖f t‖ ≤ C * ‖t ^ r‖ := hsub ⟨ht.1, ht.2.le.trans hxδ.2.le⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] using hb
    _ = C / (r + 1) * ‖x ^ (r + 1)‖ := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx.le,
        integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0),
        sub_zero, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      ring
end Asymptotics
