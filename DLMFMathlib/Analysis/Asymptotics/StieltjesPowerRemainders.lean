/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power series remainder bounds for Stieltjes and complete Bernstein functions

A Stieltjes transform with a finite limit at zero has a Stieltjes signed difference quotient.
Iteration shows that a power expansion has the sign and bound of its first omitted term.
The same bound for complete Bernstein functions follows by dividing the nonconstant part
by the parameter.
-/

public noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace TauCeti

private theorem IsStieltjesFunction.antitoneOn {f : ℝ → ℝ} (hf : IsStieltjesFunction f) :
    AntitoneOn f (Ioi 0) := by
  obtain ⟨a, b, μ, hμ⟩ := isStieltjesFunction_iff.mp hf
  intro v (hv : 0 < v) w (hw : 0 < w) hvw
  rw [hμ.eq_div_add_add_integral_inv_add hv, hμ.eq_div_add_add_integral_inv_add hw]
  have h1 : (a : ℝ) / w ≤ a / v := by gcongr
  have h2 := integral_mono (integrable_inv_add hμ.integrable_weight hw)
    (integrable_inv_add hμ.integrable_weight hv) (fun x => inv_anti₀ (by positivity) (by gcongr))
  linarith

/-- The signed difference quotient at a finite right limit keeps the Stieltjes property.
Its representing measure is weighted by the reciprocal of the integration variable. -/
theorem IsStieltjesFunction.limit_sub_div {f : ℝ → ℝ} {c : ℝ} (hf : IsStieltjesFunction f)
    (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    IsStieltjesFunction fun v => (c - f v) / v := by
  obtain ⟨a, b, μ, hμ⟩ := isStieltjesFunction_iff.mp hf
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  have hvzero : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hnonneg : ∀ (v : ℝ), 0 < v → 0 ≤ ∫ x : ℝ≥0, (v + (x : ℝ))⁻¹ ∂μ :=
    fun v hv => integral_nonneg fun x => by positivity
  have ha0 : a = 0 := by
    have hl := hvzero.mul hc
    simp only [zero_mul] at hl
    have hle : (a : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hl <|
      hpos.mono fun v hv => calc
        (a : ℝ) = v * ((a : ℝ) / v) := by field_simp [hv.ne']
        _ ≤ v * f v := mul_le_mul_of_nonneg_left (by
          rw [hμ.eq_div_add_add_integral_inv_add hv]
          linarith [hnonneg v hv, b.coe_nonneg]) hv.le
    exact NNReal.coe_eq_zero.1 (le_antisymm hle a.coe_nonneg)
  have hrepr (v : ℝ) (hv : 0 < v) : f v = (b : ℝ) + ∫ x : ℝ≥0, (v + (x : ℝ))⁻¹ ∂μ := by
    simpa [ha0] using hμ.eq_div_add_add_integral_inv_add hv
  have himp := lintegral_inv_le_of_eventually_integral_inv_add_le hμ.integrable_weight
    (hc.sub_const b)
    (hpos.mono fun v hv => by rw [hrepr v hv]; linarith)
  have hμae : ∀ᵐ x : ℝ≥0 ∂μ, x ≠ 0 := ae_iff.2 (by simpa using hμ.measure_singleton_zero)
  have hinv : Integrable (fun x : ℝ≥0 => ((x : ℝ))⁻¹) μ := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)).2 ?_⟩
    have heq : ∫⁻ x : ℝ≥0, ENNReal.ofReal ((x : ℝ)⁻¹) ∂μ = ∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ := by
      refine lintegral_congr_ae (hμae.mono fun x hx => ?_)
      change ENNReal.ofReal ((x : ℝ)⁻¹) = (x : ℝ≥0∞)⁻¹
      rw [← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv hx]
    rw [heq]
    exact lt_of_le_of_lt himp ENNReal.ofReal_lt_top
  have hbound (v : ℝ) (hv : 0 < v) : ∀ᵐ x : ℝ≥0 ∂μ, ‖(v + (x : ℝ))⁻¹‖ ≤ (x : ℝ)⁻¹ := by
    filter_upwards [hμae] with x hx
    have hx' : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hx' (by linarith)
  have hlim : Tendsto (fun v : ℝ => ∫ x : ℝ≥0, (v + (x : ℝ))⁻¹ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ≥0, (x : ℝ)⁻¹ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ => by fun_prop)
      (hpos.mono hbound) hinv (hμae.mono fun x hx => ?_)
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    simpa using (hvzero.add_const (x : ℝ)).inv₀ (by simpa using hx')
  have hc' : c = (b : ℝ) + ∫ x : ℝ≥0, (x : ℝ)⁻¹ ∂μ :=
    tendsto_nhds_unique hc
      ((hlim.const_add (b : ℝ)).congr' (hpos.mono fun v hv => (hrepr v hv).symm))
  let ν := μ.withDensity (fun x : ℝ≥0 => ((x⁻¹ : ℝ≥0) : ℝ≥0∞))
  have hm : Measurable (fun x : ℝ≥0 => x⁻¹) := by fun_prop
  have hνfinite : IsFiniteMeasure ν := by
    constructor
    change (μ.withDensity (fun x : ℝ≥0 => ((x⁻¹ : ℝ≥0) : ℝ≥0∞))) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hh := hinv.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)] at hh
    simpa only [← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal] using hh
  refine isStieltjesFunction_iff.mpr ⟨0, 0, ν, representsStieltjes_iff.mpr
    ⟨?_, integrable_stieltjesWeight ν, fun v hv => ?_⟩⟩
  · simp [ν, withDensity_apply _ (measurableSet_singleton (0 : ℝ≥0))]
  · simp only [NNReal.coe_zero, zero_div, zero_add]
    rw [hc', hrepr v hv, add_sub_add_left_eq_sub,
      ← integral_sub hinv (integrable_inv_add hμ.integrable_weight hv), ← integral_div]
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (hμae.mono fun x hx => ?_)
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    have hs : v + x ≠ 0 := by positivity
    simp only [NNReal.smul_def, NNReal.coe_inv, smul_eq_mul]
    field_simp
    ring

/-- A Stieltjes function with a real power expansion at zero has remainders bounded by and
of the sign of the first omitted term. -/
theorem IsStieltjesFunction.remainder_bounds {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : IsStieltjesFunction f)
    (h : ∀ n : ℕ, (fun v => f v - ∑ k ∈ Finset.range n, c k * v ^ k) =O[𝓝[>] 0] (· ^ n))
    (n : ℕ) {v : ℝ} (hv : 0 < v) :
    0 ≤ (-1) ^ n * (f v - ∑ k ∈ Finset.range n, c k * v ^ k) ∧
      (-1) ^ n * (f v - ∑ k ∈ Finset.range n, c k * v ^ k) ≤ (-1) ^ n * c n * v ^ n := by
  let r (n : ℕ) (v : ℝ) := (-1 : ℝ) ^ n * (f v - ∑ k ∈ Finset.range n, c k * v ^ k) / v ^ n
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  have hzero : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr (m : ℕ) : Tendsto (r m) (𝓝[>] 0) (𝓝 ((-1 : ℝ) ^ m * c m)) := by
    have he := (h (m + 1)).mul (isBigO_refl (fun v : ℝ => (v ^ m)⁻¹) (𝓝[>] 0))
    have he' : (fun v => (f v - ∑ k ∈ Finset.range (m + 1), c k * v ^ k) / v ^ m)
        =O[𝓝[>] 0] fun v : ℝ => v := by
      refine he.congr' (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
        (hpos.mono fun v hv => ?_)
      change v ^ (m + 1) * (v ^ m)⁻¹ = v
      rw [pow_succ]
      field_simp
    have ht := ((he'.trans_tendsto hzero).const_mul ((-1 : ℝ) ^ m)).add_const
      ((-1 : ℝ) ^ m * c m)
    simp only [mul_zero, zero_add] at ht
    refine ht.congr' (hpos.mono fun v hv => ?_)
    simp [r, Finset.sum_range_succ]
    field_simp
    ring
  have hs (m : ℕ) : IsStieltjesFunction (r m) := by
    induction m with
    | zero => exact hf.congr fun v _ => by simp [r]
    | succ m hm =>
      refine (IsStieltjesFunction.limit_sub_div hm (hr m)).congr fun v (hv : 0 < v) => ?_
      simp only [r, Finset.sum_range_succ, pow_succ]
      field_simp
      ring
  have hp := (hs n).nonneg hv
  have hwv : ∀ᶠ w : ℝ in 𝓝[>] 0, w < v :=
    (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds
  have hb : r n v ≤ (-1 : ℝ) ^ n * c n := le_of_tendsto_of_tendsto tendsto_const_nhds (hr n) <|
    (hwv.and hpos).mono fun w hw =>
      IsStieltjesFunction.antitoneOn (hs n) hw.2 hv hw.1.le
  have hvn : 0 < v ^ n := pow_pos hv _
  exact ⟨by simpa only [zero_mul] using (le_div_iff₀ hvn).mp hp, (div_le_iff₀ hvn).mp hb⟩

/-- For a function with a complete Bernstein representation, the first omitted term has
sign `(-1)^n` after `n + 1` terms, and bounds the remainder. -/
theorem IsCompleteBernsteinFunction.remainder_bounds {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : IsCompleteBernsteinFunction f) (h0 : f 0 = c 0)
    (h : ∀ n : ℕ, (fun v => f v - ∑ k ∈ Finset.range n, c k * v ^ k) =O[𝓝[>] 0] (· ^ n))
    (n : ℕ) {v : ℝ} (hv : 0 < v) :
    0 ≤ (-1) ^ n * (f v - ∑ k ∈ Finset.range (n + 1), c k * v ^ k) ∧
      (-1) ^ n * (f v - ∑ k ∈ Finset.range (n + 1), c k * v ^ k) ≤
        (-1) ^ n * c (n + 1) * v ^ (n + 1) := by
  obtain ⟨a, b, μ, hμ⟩ := isCompleteBernsteinFunction_iff.mp hf
  have ha : c 0 = a := h0.symm.trans hμ.apply_zero
  let g : ℝ → ℝ := fun v => (f v - c 0) / v
  have hg : IsStieltjesFunction g := by
    refine isStieltjesFunction_iff.mpr ⟨0, b, μ, representsStieltjes_iff.mpr
      ⟨hμ.measure_singleton_zero, hμ.integrable_weight, fun t ht => ?_⟩⟩
    have he := hμ.representsStieltjes_div.eq_div_add_add_integral_inv_add ht
    simp only [g, NNReal.coe_zero, zero_div, zero_add, sub_div, ha]
    linarith
  have hsum (m : ℕ) (v : ℝ) :
      ∑ k ∈ Finset.range (m + 1), c k * v ^ k =
        c 0 + v * ∑ k ∈ Finset.range m, c (k + 1) * v ^ k := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  have hgexp (m : ℕ) : (fun v => g v - ∑ k ∈ Finset.range m, c (k + 1) * v ^ k)
      =O[𝓝[>] 0] (fun v : ℝ => v ^ m) := by
    refine ((h (m + 1)).mul (isBigO_refl (fun v : ℝ => v⁻¹) (𝓝[>] 0))).congr'
      (hpos.mono fun v hv => ?_) (hpos.mono fun v hv => ?_)
    · simp [g, hsum]
      field_simp
      ring
    · change v ^ (m + 1) * v⁻¹ = v ^ m
      rw [pow_succ]
      field_simp
  obtain ⟨hleft, hright⟩ := IsStieltjesFunction.remainder_bounds hg hgexp n hv
  have hcompat : v * ((-1 : ℝ) ^ n * (g v - ∑ k ∈ Finset.range n, c (k + 1) * v ^ k)) =
      (-1 : ℝ) ^ n * (f v - ∑ k ∈ Finset.range (n + 1), c k * v ^ k) := by
    simp only [g, hsum]
    field_simp
    ring
  constructor
  · rw [← hcompat]
    exact mul_nonneg hv.le hleft
  · rw [← hcompat, pow_succ]
    rw [mul_comm (v ^ n) v]
    simpa only [mul_assoc, mul_left_comm v] using mul_le_mul_of_nonneg_left hright hv.le

end TauCeti
