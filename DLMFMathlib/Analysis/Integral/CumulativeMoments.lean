/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Power moments of cumulative integrals

For any integrable real density, the integral of the density times the `n`th power
of its accumulated integral is the successor power of the total divided by `n + 1`.
The density need not have a constant sign or any continuity. Compact interval
orientations, arbitrary additive constants, left half-lines and measurable-set
truncations are included. All integrability assertions are explicit. An integrable density
on an extended-endpoint initial segment has integral tending to zero at that endpoint,
without any atom or target-completeness hypothesis.

The proofs use Mathlib's Lebesgue differentiation theorem, together with TauCeti's
`AbsolutelyContinuousOnInterval.integral_comp_mul_deriv_of_continuous` and
`MeasureTheory.Integrable.continuous_integral_Iic`.

## Main results

* `intervalIntegral.integral_mul_pow_const_add_integral`: the shifted compact identity.
* `MeasureTheory.Integrable.integral_Iic_mul_pow_integral_Iic`: the left half-line identity.
* `MeasureTheory.IntegrableOn.integral_mul_pow_integral_inter_Iic`: measurable-set truncations.
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace intervalIntegral
/-- A shifted indefinite integral satisfies the power moment identity for every integrable
real density, with no sign or continuity requirement and either interval orientation. -/
theorem integral_mul_pow_const_add_integral {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (C : ℝ) (n : ℕ) :
    (∫ t in a..b, f t * (C + ∫ s in a..t, f s) ^ n) =
      ((C + ∫ s in a..b, f s) ^ (n + 1) - C ^ (n + 1)) / (n + 1) := by
  let F := fun t => C + ∫ s in a..t, f s
  have hF : AbsolutelyContinuousOnInterval F a b :=
    (isometry_add_left C).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  -- TauCeti supplies substitution for absolutely continuous changes of variable.
  have hsub := hF.integral_comp_mul_deriv_of_continuous (f := fun x => x ^ n) (by fun_prop)
  have hFd : ∀ᵐ t, t ∈ uIoc a b → deriv F t = f t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht hmem
    exact ((ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add C).deriv
  have heq : (∫ t in a..b, f t * F t ^ n) = ∫ t in a..b, F t ^ n * deriv F t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hFd] with t ht hmem
    rw [ht hmem, mul_comm]
  rw [heq, hsub, integral_pow]
  simp only [F, integral_same, add_zero]
/-- The power moment of an indefinite integral, with either interval orientation. -/
theorem integral_mul_pow_integral {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (n : ℕ) :
    (∫ t in a..b, f t * (∫ s in a..t, f s) ^ n) =
      (∫ s in a..b, f s) ^ (n + 1) / (n + 1) := by
  simpa only [zero_add, zero_pow (Nat.succ_ne_zero n), sub_zero] using
    integral_mul_pow_const_add_integral hf 0 n
end intervalIntegral

namespace MeasureTheory
/-- Multiplying an integrable density by a natural power of its cumulative integral
preserves integrability. The real density need not have a constant sign. -/
theorem Integrable.mul_pow_integral_Iic {f : ℝ → ℝ} (hf : Integrable f)
    (n : ℕ) : Integrable (fun t => f t * (∫ s in Iic t, f s) ^ n) := by
  let C := ∫ t, ‖f t‖
  have hbound (t : ℝ) : ‖∫ s in Iic t, f s‖ ≤ C := by
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun s => norm_nonneg (f s)) hf.norm)
  refine (hf.norm.mul_const (C ^ n)).mono'
    -- TauCeti supplies continuity of cumulative Bochner integrals for atomless measures.
    (hf.aestronglyMeasurable.mul (hf.continuous_integral_Iic.pow n).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul, norm_pow]
  gcongr
  exact hbound t

/-- The power moment of a cumulative integral over a left half-line is its endpoint
power divided by the successor exponent. The density is any integrable real function. -/
theorem Integrable.integral_Iic_mul_pow_integral_Iic {f : ℝ → ℝ} (hf : Integrable f)
    (n : ℕ) (b : ℝ) :
    (∫ t in Iic b, f t * (∫ s in Iic t, f s) ^ n) =
      (∫ s in Iic b, f s) ^ (n + 1) / (n + 1) := by
  let F := fun t => ∫ s in Iic t, f s
  have hF (a t : ℝ) : F a + ∫ s in a..t, f s = F t := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    dsimp only [F]
    ring
  have heq (a : ℝ) :
      (∫ t in a..b, f t * F t ^ n) = (F b ^ (n + 1) - F a ^ (n + 1)) / (n + 1) := by
    have H := intervalIntegral.integral_mul_pow_const_add_integral
      (hf.intervalIntegrable (a := a) (b := b)) (F a) n
    simpa only [hF] using H
  have hlim₁ := intervalIntegral_tendsto_integral_Iic b
    (hf.mul_pow_integral_Iic n).integrableOn tendsto_id
  have hlim₂ : Tendsto (fun a => (F b ^ (n + 1) - F a ^ (n + 1)) / (n + 1))
      atBot (𝓝 (F b ^ (n + 1) / (n + 1))) := by
    simpa only [F, id_eq, zero_pow (Nat.succ_ne_zero n), sub_zero] using
      (tendsto_const_nhds.sub ((tendsto_integral_Iic_zero (f := f) tendsto_id).pow
        (n + 1))).div_const (n + 1 : ℝ)
  exact tendsto_nhds_unique hlim₁ (hlim₂.congr (fun a => (heq a).symm))
end MeasureTheory


namespace MeasureTheory
/-- Multiplication by powers of a cumulative integral preserves integrability on any
measurable set truncated at a finite upper endpoint. -/
theorem IntegrableOn.mul_pow_integral_inter_Iic {f : ℝ → ℝ} {S : Set ℝ} {b : ℝ}
    (hf : IntegrableOn f (S ∩ Iic b)) (hS : MeasurableSet S) (n : ℕ) :
    IntegrableOn (fun t => f t * (∫ s in S ∩ Iic t, f s) ^ n) (S ∩ Iic b) := by
  let T := S ∩ Iic b
  let g := T.indicator f
  have hT : MeasurableSet T := hS.inter measurableSet_Iic
  have hg : Integrable g := hf.integrable_indicator hT
  have hG (s : ℝ) (hs : s ≤ b) : (∫ t in Iic s, g t) = ∫ t in S ∩ Iic s, f t := by
    dsimp only [g]
    rw [integral_indicator hT, Measure.restrict_restrict hT]
    congr 1
    dsimp only [T]
    rw [inter_assoc, Iic_inter_Iic, min_eq_right hs]
  refine (hg.mul_pow_integral_Iic n).integrableOn.congr_fun ?_ hT
  intro t ht
  dsimp only
  rw [hG t ht.2]
  dsimp only [g]
  rw [indicator_of_mem ht]

/-- The cumulative-density power moment on an arbitrary measurable set has the same
endpoint formula as on an interval. No positivity or continuity assumption is imposed. -/
theorem IntegrableOn.integral_mul_pow_integral_inter_Iic {f : ℝ → ℝ} {S : Set ℝ} {b : ℝ}
    (hf : IntegrableOn f (S ∩ Iic b)) (hS : MeasurableSet S) (n : ℕ) :
    (∫ t in S ∩ Iic b, f t * (∫ s in S ∩ Iic t, f s) ^ n) =
      (∫ s in S ∩ Iic b, f s) ^ (n + 1) / (n + 1) := by
  let T := S ∩ Iic b
  let g := T.indicator f
  have hT : MeasurableSet T := hS.inter measurableSet_Iic
  have hg : Integrable g := hf.integrable_indicator hT
  have hG (s : ℝ) (hs : s ≤ b) : (∫ t in Iic s, g t) = ∫ t in S ∩ Iic s, f t := by
    dsimp only [g]
    rw [integral_indicator hT, Measure.restrict_restrict hT]
    congr 1
    dsimp only [T]
    rw [inter_assoc, Iic_inter_Iic, min_eq_right hs]
  have heq : (fun t => g t * (∫ s in Iic t, g s) ^ n) =
      T.indicator (fun t => f t * (∫ s in S ∩ Iic t, f s) ^ n) := by
    funext t
    by_cases ht : t ∈ T
    · rw [indicator_of_mem ht, hG t ht.2]
      dsimp only [g]
      rw [indicator_of_mem ht]
    · simp only [g, indicator_of_notMem ht, zero_mul]
  have H := hg.integral_Iic_mul_pow_integral_Iic n b
  rw [heq, integral_indicator hT, Measure.restrict_restrict hT, hG b le_rfl] at H
  have hTi : T ∩ Iic b = T := inter_eq_left.mpr inter_subset_right
  simpa only [hTi] using H
end MeasureTheory

namespace MeasureTheory
/-- An integrable density on one initial segment has vanishing integral at its finite or
infinite lower endpoint. No atom condition or completeness assumption is needed. -/
theorem IntegrableOn.tendsto_integral_ereal_initialSegment_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    {f : ℝ → E} {a : EReal} {T : ℝ}
    (hf : IntegrableOn f {s : ℝ | a < (s : EReal) ∧ s ≤ T} μ) (ha : a < (T : EReal)) :
    Tendsto (fun t : ℝ => ∫ s : ℝ in {s : ℝ | a < (s : EReal) ∧ s ≤ t}, f s ∂μ)
      (comap (fun t : ℝ => (t : EReal)) (𝓝 a)) (𝓝 0) := by
  let S : Set ℝ := {s | a < (s : EReal) ∧ s ≤ T}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_coe_real_ereal).measurableSet.inter measurableSet_Iic
  let l := comap (fun t : ℝ => (t : EReal)) (𝓝 a)
  have hevent (s : ℝ) (hs : a < (s : EReal)) : ∀ᶠ t in l, t < s := by
    have H : ∀ᶠ (t : ℝ) in l, (t : EReal) < (s : EReal) :=
      tendsto_comap.eventually (Iio_mem_nhds hs)
    filter_upwards [H] with t ht
    exact EReal.coe_lt_coe_iff.mp ht
  have hlim : ∀ᵐ s ∂μ.restrict S,
      Tendsto (fun t => (Iic t).indicator f s) l (𝓝 (0 : E)) := by
    filter_upwards [ae_restrict_mem hS] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent s hs.1] with t ht
    simp only [indicator_of_notMem (show s ∉ Iic t from not_le.mpr ht)]
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := μ.restrict S) (fun s => ‖f s‖)
    (Eventually.of_forall fun t => hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun t => Eventually.of_forall fun s =>
      norm_indicator_le_norm_self f s)
    hf.norm hlim
  simp only [integral_zero] at hD
  refine hD.congr' ?_
  filter_upwards [hevent T ha] with t ht
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic t ∩ S = {s : ℝ | a < (s : EReal) ∧ s ≤ t} := by
    ext s
    exact ⟨fun hs => ⟨hs.2.1, hs.1⟩,
      fun hs => ⟨hs.2, hs.1, hs.2.trans ht.le⟩⟩
  rw [hset]
end MeasureTheory
