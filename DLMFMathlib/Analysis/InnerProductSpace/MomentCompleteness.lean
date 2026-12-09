/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Completeness from a nonvanishing exponentially decaying multiplier

Andrews, Askey and Roy, *Special Functions*, Theorem 6.5.2, pp. 307–308.
The multiplier may change sign or be complex;
it is not interpreted as a positive measure density. A bounded integration
interval makes the tail condition vacuous. At infinite endpoints the condition
is the precise exponential big-oh hypothesis of the source.
The uniqueness step applies TauCeti's vanishing-moments theorem to the real and
imaginary parts of the product.
-/

public section

open Filter MeasureTheory ProbabilityTheory

namespace MeasureTheory.MemLp

private theorem memLp_exp_half_mul_of_exponential_decay {S : Set ℝ} (hS : MeasurableSet S)
    {p : ℝ → ℂ} (hp : MemLp p 2 (volume.restrict S))
    {c C R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ x ∈ S, R ≤ |x| → ‖p x‖ ≤ C * Real.exp (-c * |x|)) :
    MemLp (fun x => (Real.exp ((c / 2) * |x|) : ℂ) * p x) 2 (volume.restrict S) := by
  let b := c / 2
  have hb : 0 < b := half_pos hc
  let weight (x : ℝ) := Real.exp (b * |x|)
  have hweight : Continuous weight := by unfold weight; fun_prop
  have hweight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _
  let wp (x : ℝ) := (weight x : ℂ) * p x
  have hwpm : AEStronglyMeasurable wp (volume.restrict S) :=
    (Complex.continuous_ofReal.comp hweight).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hpSq := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have htail := (TauCeti.integrable_exp_neg_mul_abs hc).integrableOn (s := S)
  refine (memLp_two_iff_integrable_sq_norm hwpm).mpr ?_
  refine ((hpSq.const_mul (weight R ^ 2)).add (htail.const_mul (C ^ 2))).mono'
    (hwpm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have he : ‖wp x‖ = weight x * ‖p x‖ := by
    simp [wp, Complex.norm_real, abs_of_pos (hweight_pos x)]
  rw [he, mul_pow]
  by_cases h : R ≤ |x|
  · have hm : weight x * ‖p x‖ ≤ C * Real.exp (-b * |x|) := by
      calc
        weight x * ‖p x‖ ≤ weight x * (C * Real.exp (-c * |x|)) :=
          mul_le_mul_of_nonneg_left (hbound x hx h) (hweight_pos x).le
        _ = C * Real.exp (-b * |x|) := by
          dsimp only [weight]
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp [b]
          ring
    have hs := pow_le_pow_left₀ (mul_nonneg (hweight_pos x).le (norm_nonneg _)) hm 2
    rw [mul_pow, mul_pow] at hs
    have hexp : Real.exp (-b * |x|) ^ 2 = Real.exp (-(c * |x|)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      dsimp [b]
      ring
    rw [hexp] at hs
    exact hs.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have hle : weight x ≤ weight R := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hR]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hb.le
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hweight_pos x).le hle 2)
      (sq_nonneg ‖p x‖)
    exact hs.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hC 2) (Real.exp_pos _).le))

/-- Vanishing polynomial moments after multiplication by a nonzero exponentially decaying
`L²` function force an `L²` function to vanish. Andrews–Askey–Roy,
*Special Functions*, Theorem 6.5.2, pp. 307–308.
Arbitrary measurable subsets and complex multipliers
are permitted; the book's interval and real-multiplier form is a special case. -/
theorem ae_eq_zero_of_moments_mul_eq_zero_of_exponential_decay {S : Set ℝ}
    (hS : MeasurableSet S) {f p : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict S)) (hp : MemLp p 2 (volume.restrict S))
    (hpnonzero : ∀ᵐ x ∂volume.restrict S, p x ≠ 0)
    {c C R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ x ∈ S, R ≤ |x| → ‖p x‖ ≤ C * Real.exp (-c * |x|))
    (hmom : ∀ n : ℕ, ∫ x : ℝ in S, (x : ℂ) ^ n * f x * p x = 0) :
    f =ᵐ[volume.restrict S] 0 := by
  let μ := volume.restrict S
  let b := c / 2
  have hb : 0 < b := half_pos hc
  let weight (x : ℝ) := Real.exp (b * |x|)
  let g (x : ℝ) := f x * p x
  have hgm : AEStronglyMeasurable g μ := hf.aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hweighted : Integrable (fun x => (weight x : ℂ) * g x) μ := by
    have hpw := memLp_exp_half_mul_of_exponential_decay hS hp hc hC hR hbound
    refine (hpw.integrable_mul hf).congr (Eventually.of_forall fun x => ?_)
    dsimp [g, weight, b]
    ring
  have hmonom (n : ℕ) : Integrable (fun x : ℝ => (x : ℂ) ^ n * g x) μ := by
    refine (hweighted.const_mul ((((n : ℝ) / b) ^ n : ℝ) : ℂ)).mono
      ((Complex.continuous_ofReal.pow n).aestronglyMeasurable.mul hgm) ?_
    filter_upwards with x
    have h := rpow_abs_le_mul_exp_abs x (p := (n : ℝ)) (t := b) (Nat.cast_nonneg n) hb.ne'
    rw [abs_of_pos hb, Real.rpow_natCast, Real.rpow_natCast] at h
    calc
      ‖(x : ℂ) ^ n * g x‖ = |x| ^ n * ‖g x‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (((n : ℝ) / b) ^ n * Real.exp (b * |x|)) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg (g x))
      _ = ‖((((n : ℝ) / b) ^ n : ℝ) : ℂ) * ((weight x : ℂ) * g x)‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg n) hb.le) n),
          abs_of_pos (Real.exp_pos (b * |x|)), weight, mul_assoc]
  have hm (n : ℕ) : ∫ x : ℝ, (x : ℂ) ^ n * g x ∂μ = 0 := by
    simpa [g, μ, mul_assoc] using hmom n
  have hzero (L : ℂ →L[ℝ] ℝ) : (fun x => L (g x)) =ᵐ[μ] 0 := by
    apply TauCeti.ae_eq_zero_of_forall_moment_eq_zero
    · refine ⟨b, hb, (L.integrable_comp hweighted).congr (Eventually.of_forall ?_)⟩
      intro x
      simp only [← Complex.real_smul, L.map_smul, smul_eq_mul, weight]
    · intro n
      rw [← L.map_zero, ← hm n, ← L.integral_comp_comm (hmonom n)]
      congr 1
      funext x
      rw [← Complex.ofReal_pow, ← Complex.real_smul, L.map_smul, smul_eq_mul]
  filter_upwards [hzero Complex.reCLM, hzero Complex.imCLM, hpnonzero] with x hre him hnz
  have hz : g x = 0 := Complex.ext (by simpa using hre) (by simpa using him)
  exact (mul_eq_zero.mp hz).resolve_right hnz

end MeasureTheory.MemLp
