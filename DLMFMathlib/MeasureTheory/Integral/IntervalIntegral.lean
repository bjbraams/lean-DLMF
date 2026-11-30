/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Real embeddings and shrinking-segment interval integrals

Mathlib's `MeasureTheory.Integrable.ofReal` applies on each of the two half-open
intervals in `IntervalIntegrable`. This gives the real-to-`RCLike` bridge over
an arbitrary measure, with no endpoint order or completeness assumption.

For functions continuous near zero between real normed spaces, the integral over
the unit parameter interval of `f(t • z)` tends to `f(0)` as `z → 0`, provided the
target is complete. A complex specialization gives the normalized straight-segment
integral on the punctured neighborhood of zero.

## Main results

* `IntervalIntegrable.ofReal`: interval integrability is preserved by the real embedding.
* `intervalIntegral.tendsto_integral_comp_smul_zero`: averaging on a shrinking segment.
* `intervalIntegral.intervalIntegrable_and_integral_eq_of_affine_pullback`: the substitution
  `t = 2u - 1` from `[0, 1]` to `[-1, 1]`, with integrability.
* `Complex.tendsto_integral_mul_comp_mul_div`: the normalized complex segment integral.
-/

public noncomputable section

/-- The real embedding of an interval-integrable function into any `RCLike` field
is interval integrable for the same measure and endpoints. -/
theorem IntervalIntegrable.ofReal {𝕜 : Type*} [RCLike 𝕜] {μ : MeasureTheory.Measure ℝ}
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f μ a b) :
    IntervalIntegrable (fun x => (f x : 𝕜)) μ a b :=
  ⟨hf.1.ofReal, hf.2.ofReal⟩

open Filter Set
open scoped Topology

namespace intervalIntegral

/-- The average of a continuous function on a shrinking segment tends to its value at zero.
The domain and target are real normed spaces; the target is complete so its Bochner
integral has the usual constant-function and norm-bound properties. -/
theorem tendsto_integral_comp_smul_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ∀ᶠ z in 𝓝 0, ContinuousAt f z) :
    Tendsto (fun z : E => ∫ t : ℝ in 0..1, f (t • z)) (𝓝 0) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff_ball.1 hf
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 (hfr 0 (Metric.mem_ball_self hr)) (ε / 2)
    (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr hδ)] with z hz
  have hzr : ‖z‖ < min r δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • z‖ < min r δ := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
      _ < _ := by rwa [one_mul]
  have hcont : ContinuousOn (fun t : ℝ => f (t • z)) (Icc 0 1) := by
    intro t ht
    have hm : t • z ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hball t ht).trans_le (min_le_left _ _)
    have h1 := hfr _ hm
    have h2 : ContinuousAt (fun t : ℝ => t • z) t := by fun_prop
    exact (ContinuousAt.comp (g := f) (f := fun t : ℝ => t • z) h1 h2).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => f (t • z)) MeasureTheory.volume 0 1 :=
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [dist_eq_norm]
  have h2 : (∫ t : ℝ in 0..1, f (t • z)) - f 0 = ∫ t : ℝ in 0..1, (f (t • z) - f 0) := by
    rw [integral_sub hint intervalIntegrable_const]
    simp
  rw [h2]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht => ?_).trans_lt ?_
  · rw [uIoc_of_le zero_le_one] at ht
    have hm : dist (t • z) 0 < δ := by
      rw [dist_zero_right]
      exact (hball t (Ioc_subset_Icc_self ht)).trans_le (min_le_right _ _)
    simpa only [dist_eq_norm] using (hδf hm).le
  · simpa using (half_lt_self hε)

/-- Pulling back along `t = 2u - 1`: if `f (2u - 1) = C g(u)` on `[0, 1]` and `g` is
interval integrable on `[0, 1]`, then `f` is interval integrable on `[-1, 1]` and
`∫_{-1}^1 f = 2 C ∫_0^1 g`. -/
theorem intervalIntegrable_and_integral_eq_of_affine_pullback {f g : ℝ → ℂ} {C : ℂ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1, f (2 * u - 1) = C * g u) :
    IntervalIntegrable f MeasureTheory.volume (-1) 1 ∧
      (∫ t in (-1 : ℝ)..1, f t) = 2 * C * ∫ u in (0 : ℝ)..1, g u := by
  have hcomp : IntervalIntegrable (fun u : ℝ => f (2 * u - 1)) MeasureTheory.volume 0 1 := by
    apply (hg.const_mul C).congr
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact (hpoint u ⟨hu.1.le, hu.2⟩).symm
  have hshift := (hcomp.comp_add_right (1 / 2)).comp_mul_left (c := 1 / 2)
  have hf : IntervalIntegrable f MeasureTheory.volume (-1) 1 := by
    convert hshift using 1
    · funext t
      congr 1
      ring
    · norm_num
    · norm_num
  refine ⟨hf, ?_⟩
  have hchange := intervalIntegral.smul_integral_comp_mul_sub f (a := 0) (b := 1)
    (2 : ℝ) (1 : ℝ)
  norm_num only [mul_zero, mul_one, zero_sub, Complex.real_smul, Complex.ofReal_ofNat] at hchange
  have he : (∫ u in (0 : ℝ)..1, f (2 * u - 1)) = C * ∫ u in (0 : ℝ)..1, g u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    exact hpoint u (by simpa only [Set.uIcc_of_le zero_le_one] using hu)
  rw [← hchange, he]
  ring

end intervalIntegral

namespace Complex

/-- Dividing the complex segment integral from zero to `z` by `z` recovers the
integrand at zero in the limit, for an integrand continuous near zero. -/
theorem tendsto_integral_mul_comp_mul_div {f : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝 0, ContinuousAt f z) :
    Tendsto (fun z : ℂ => (∫ t : ℝ in 0..1, z * f (t * z)) / z)
      (𝓝[≠] 0) (𝓝 (f 0)) := by
  have h : Tendsto (fun z : ℂ => ∫ t : ℝ in 0..1, f (t • z))
      (𝓝[≠] 0) (𝓝 (f 0)) :=
    (intervalIntegral.tendsto_integral_comp_smul_zero hf).mono_left nhdsWithin_le_nhds
  simp only [Complex.real_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [intervalIntegral.integral_const_mul]
  exact (mul_div_cancel_left₀ _ hz).symm

end Complex
