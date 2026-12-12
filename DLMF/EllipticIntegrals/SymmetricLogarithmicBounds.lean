/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMFMathlib.Analysis.Integral.LogarithmicSquareRootKernel
import Carlson.Elliptic.Addition

/-!
# Logarithmic bounds for the first symmetric elliptic integral

For real `x ≥ 0`, `y > 0`, and `x + y < 4`, the logarithm
`log (4 / (√x + √y))` approximates `R_F(x,y,1)` from below with relative
error less than `(x + y) / 4`. This yields the bounds in DLMF 19.9.15.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals.SymmetricLogarithmicEndpoint

/-- The product of the square roots of the two shifted variables. -/
private def pairRoot (x y t : ℝ) : ℝ := √(t + x) * √(t + y)

/-- The symmetric first-kind kernel with third argument one. -/
private def firstKindKernel (x y t : ℝ) : ℝ := 1 / (pairRoot x y t * √(t + 1))

/-- The two-root singular kernel with an elementary tail correction. -/
private def approximateFirstKindKernel (x y t : ℝ) : ℝ :=
  1 / pairRoot x y t - 1 / (√(t + 1) * (√(t + 1) + 1))

/-- The approximation underestimates the kernel by a positive bounded error. -/
private theorem firstKindKernel_error_bounds {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (ht : 0 < t) :
    0 < firstKindKernel x y t - approximateFirstKindKernel x y t ∧
      firstKindKernel x y t - approximateFirstKindKernel x y t <
        (x + y) / 4 * firstKindKernel x y t := by
  let S := pairRoot x y t
  let H := √(t + 1)
  have ht₁ : 0 < t + 1 := by linarith
  have Hsq : H ^ 2 = t + 1 := Real.sq_sqrt ht₁.le
  have hH : 1 < H := by
    have := Real.sqrt_nonneg (t + 1)
    nlinarith
  have hS0 : 0 < S := by
    dsimp [S, pairRoot]
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hSsq : S ^ 2 = (t + x) * (t + y) := by
    simp [S, pairRoot, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ t + x),
      Real.sq_sqrt (by linarith : 0 ≤ t + y)]
  have htS : t < S := by
    have hsq : t ^ 2 < S ^ 2 := by
      rw [hSsq]
      nlinarith [mul_pos (add_pos_of_pos_of_nonneg ht hx) hy, mul_nonneg ht.le hx]
    exact lt_of_pow_lt_pow_left₀ _ hS0.le hsq
  have hSa : S ≤ t + (x + y) / 2 := by
    have hu := Real.sq_sqrt (show 0 ≤ t + x by linarith)
    have hv := Real.sq_sqrt (show 0 ≤ t + y by linarith)
    dsimp [S, pairRoot]
    nlinarith [sq_nonneg (√(t + x) - √(t + y))]
  have hf : 0 < firstKindKernel x y t := by
    change 0 < 1 / (S * H)
    positivity
  have heq : firstKindKernel x y t - approximateFirstKindKernel x y t =
      (S - t) / (H + 1) * firstKindKernel x y t := by
    change 1 / (S * H) - (1 / S - 1 / (H * (H + 1))) =
      (S - t) / (H + 1) * (1 / (S * H))
    field_simp [hS0.ne', (by linarith : H ≠ 0), (by linarith : H + 1 ≠ 0)]
    nlinarith
  have hb : (S - t) / (H + 1) < (x + y) / 4 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos (show 0 < x + y by linarith) (sub_pos.mpr hH)]
  rw [heq]
  exact ⟨mul_pos (div_pos (sub_pos.mpr htS) (by linarith)) hf,
    mul_lt_mul_of_pos_right hb hf⟩

/-- Complexification identifies the real kernel with the reciprocal Carlson root product. -/
private theorem ofReal_firstKindKernel {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ht : 0 < t) :
    ((firstKindKernel x y t : ℝ) : ℂ) = (carlsonRootProduct x y 1 t)⁻¹ := by
  have htx : 0 ≤ t + x := by linarith
  have hty : 0 ≤ t + y := by linarith
  have htz : 0 ≤ t + 1 := by linarith
  unfold carlsonRootProduct
  rw [← ofReal_add, ← ofReal_add,
    show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by norm_cast]
  rw [Carlson.ofReal_cpow_half htx, Carlson.ofReal_cpow_half hty, Carlson.ofReal_cpow_half htz]
  simp [firstKindKernel, pairRoot]

/-- The first-kind kernel is integrable on the positive half-line. -/
private theorem integrableOn_firstKindKernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    IntegrableOn (firstKindKernel x y) (Ioi 0) := by
  have H := (integrableOn_carlsonRootProduct_inv_of_nonneg (x := 1) (y := x) (z := y)
    (by norm_num) hx hy.le (fun _ => hy.ne') (p := 1) (by norm_num)).1
  refine H.re.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  change ((carlsonRootProduct 1 x y t)⁻¹).re = firstKindKernel x y t
  rw [show carlsonRootProduct 1 x y t = carlsonRootProduct x y 1 t by simp [carlsonRootProduct,
    mul_comm, mul_left_comm, mul_assoc], ← ofReal_firstKindKernel hx hy ht, ofReal_re]

/-- Express the symmetric integral through its real kernel integral. -/
private theorem integral_firstKindKernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (symmetricEllipticRF x y 1).re = (1 / 2) * ∫ t in Ioi (0 : ℝ), firstKindKernel x y t := by
  have heq : (∫ t in Ioi (0 : ℝ), (carlsonRootProduct x y 1 t)⁻¹) =
      ((∫ t in Ioi (0 : ℝ), firstKindKernel x y t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => (ofReal_firstKindKernel hx hy ht).symm)
  rw [symmetricEllipticRF, heq, ← ofReal_one, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ofReal_re]

/-- Strict positivity on the positive half-line gives a positive integral for integrable data. -/
private theorem integral_Ioi_pos_of_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f := fun t ht => (hpos t ht).ne'
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hf).2 (lt_of_lt_of_le ?_ (measure_mono hsub))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (hpos t ht).le
  · rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
    simp

/-- Evaluate the elementary approximation integral in logarithmic form. -/
private theorem integral_approximateFirstKindKernel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hA : IntegrableOn (approximateFirstKindKernel x y) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), approximateFirstKindKernel x y t) =
      2 * Real.log (4 / (√x + √y)) := by
  let P (t : ℝ) := 2 * Real.log (√(t + x) + √(t + y)) - 2 * Real.log (√(t + 1) + 1)
  have hpos : 0 < √x + √y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hy)
  have hP0 : P 0 = 2 * Real.log (√x + √y) - 2 * Real.log 2 := by
    norm_num [P]
  have hPcont : ContinuousWithinAt P (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have hleft : ContinuousAt (fun t : ℝ => √(t + x) + √(t + y)) 0 := by fun_prop
    have hright : ContinuousAt (fun t : ℝ => √(t + 1) + 1) 0 := by fun_prop
    exact ((hleft.log (by simpa using hpos.ne')).const_mul 2).sub
      ((hright.log (by norm_num)).const_mul 2)
  have hPderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt P (approximateFirstKindKernel x y t) t := by
    have hpos₁ : 0 < t + 1 := by linarith [ht.out]
    have hsqrt := (Real.hasDerivAt_sqrt hpos₁.ne').comp t ((hasDerivAt_id t).add_const 1)
    have hright := (hsqrt.add_const 1).log (show √(t + 1) + 1 ≠ 0 by positivity)
    have hleft := LogarithmicSquareRoot.hasDerivAt_log_sqrt_add_sqrt hx hy.le ht
    have h := hleft.sub (hright.const_mul 2)
    refine h.congr_deriv ?_
    simp only [approximateFirstKindKernel, pairRoot, Function.comp_apply, id_eq]
    have hs := Real.sqrt_pos.mpr hpos₁
    field_simp [hs.ne', (by positivity : √(t + 1) + 1 ≠ 0)]
  have hPlimit : Tendsto P atTop (𝓝 (2 * Real.log 2)) := by
    have hleft := LogarithmicSquareRoot.tendsto_logarithmic_primitive hx hy.le
      (σ := 1) zero_lt_one
    have hroot : Tendsto (fun t : ℝ => √(t + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have hrat := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hroot)
    have hright : Tendsto (fun t : ℝ => 2 * Real.log (√(t + 1) + 1) - Real.log (t + 1))
        atTop (𝓝 (0 : ℝ)) := by
      have h := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp
        (show Tendsto (fun t => 1 + (√(t + 1))⁻¹) atTop (𝓝 1) by simpa using hrat)
      have h2 := h.const_mul 2
      simp only [Real.log_one, mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hu : 0 < t + 1 := by linarith
      have hs : 0 < √(t + 1) := Real.sqrt_pos.mpr hu
      have hre : 1 + (√(t + 1))⁻¹ = (√(t + 1) + 1) / √(t + 1) := by field_simp
      simp only [Function.comp_apply, hre, Real.log_div (by positivity : √(t + 1) + 1 ≠ 0) hs.ne',
        Real.log_sqrt hu.le]
      ring
    have H := hleft.sub hright
    rw [sub_zero] at H
    exact H.congr (fun t => by dsimp [P]; ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hPcont hPderiv hA hPlimit, hP0,
    Real.log_div (by norm_num) hpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The logarithmic approximation to `R_F(x,y,1)` is a strict lower bound.
The relative error is less than `(x+y)/4`. -/
theorem log_lt_re_symmetricEllipticRF_and_mul_re_lt_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : x + y < 4) :
    Real.log (4 / (√x + √y)) < (symmetricEllipticRF x y 1).re ∧
      (1 - (x + y) / 4) * (symmetricEllipticRF x y 1).re < Real.log (4 / (√x + √y)) := by
  let f := firstKindKernel x y
  let g := approximateFirstKindKernel x y
  let c := (x + y) / 4
  have hc : c < 1 := by dsimp [c]; linarith
  have hposf (t : ℝ) (ht : 0 < t) : 0 < f t := by
    change 0 < 1 / (pairRoot x y t * √(t + 1))
    dsimp [pairRoot]
    positivity
  have hbg (t : ℝ) (ht : 0 < t) : 0 ≤ g t ∧ g t ≤ f t := by
    have hb := firstKindKernel_error_bounds hx hy ht
    have hu : f t - g t < c * f t := hb.2
    have hfc := mul_lt_of_lt_one_left (hposf t ht) hc
    exact ⟨by linarith, sub_nonneg.mp hb.1.le⟩
  have hIf := integrableOn_firstKindKernel hx hy
  have hmg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun t : ℝ =>
      1 / (√(t + x) * √(t + y)) - 1 / (√(t + 1) * (√(t + 1) + 1)))
    fun_prop
  have hIg : IntegrableOn g (Ioi 0) := by
    refine hIf.mono' hmg ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hbg t ht).1]
    exact (hbg t ht).2
  have hL : 0 < ∫ t in Ioi (0 : ℝ), f t - g t :=
    integral_Ioi_pos_of_pos (hIf.sub hIg)
      (fun t ht => (firstKindKernel_error_bounds hx hy ht).1)
  have hU : 0 < ∫ t in Ioi (0 : ℝ), g t - (1 - c) * f t :=
    integral_Ioi_pos_of_pos (hIg.sub (hIf.const_mul (1 - c))) fun t ht => by
      have hh : f t - g t < c * f t := (firstKindKernel_error_bounds hx hy ht).2
      linarith
  rw [integral_sub hIf hIg] at hL
  rw [integral_sub hIg (hIf.const_mul (1 - c)), integral_const_mul] at hU
  have hg := integral_approximateFirstKindKernel hx hy hIg
  have hf := integral_firstKindKernel hx hy
  change _ = (1 / 2) * ∫ t in Ioi (0 : ℝ), f t at hf
  change (∫ t in Ioi (0 : ℝ), g t) = _ at hg
  rw [hg] at hL hU
  rw [hf]
  constructor
  · linarith
  · change (1 - c) * ((1 / 2) * ∫ t in Ioi (0 : ℝ), f t) < _
    linarith

end DLMF.EllipticIntegrals.SymmetricLogarithmicEndpoint
