/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Transforms.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert

import DLMFMathlib.Analysis.Fourier.HilbertRiesz
import DLMFMathlib.Analysis.Integral.HilbertAbel

/-!
# The Hilbert transform on square-integrable data

The difference between the principal-value cutoff kernel and its conjugate Poisson regularization
is odd and dominated by the Poisson kernel. Lebesgue differentiation controls this difference.
The Poisson representation of the signed real-line Riesz transform then gives the principal-value
limit and its norm identity.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

namespace DLMF.AlgebraicAnalytic

/-- Difference of the sharply truncated Hilbert kernel and the conjugate Poisson kernel. -/
private def hilbertCutoffDifference (y u : ℝ) : ℝ :=
  π⁻¹ * (({u | y < |u|} : Set ℝ).indicator (fun u => u⁻¹) u - u / (u^2 + y^2))

/-- The cutoff difference is measurable at every height. -/
private lemma measurable_hilbertCutoffDifference (y : ℝ) : Measurable (hilbertCutoffDifference y) :=
  (((measurable_id.inv.indicator (measurableSet_lt measurable_const continuous_abs.measurable)).sub
    (measurable_id.div ((measurable_id.pow_const 2).add_const (y^2)))).const_mul _)

/-- Both kernels are odd, hence so is their difference. -/
private lemma hilbertCutoffDifference_neg (y u : ℝ) :
    hilbertCutoffDifference y (-u) = -hilbertCutoffDifference y u := by
  unfold hilbertCutoffDifference
  by_cases hu : y < |u|
  · simp [Set.indicator, hu, abs_neg, neg_div]
    ring
  · simp [Set.indicator, hu, abs_neg, neg_div]

/-- The Poisson kernel dominates the absolute cutoff error at positive height. -/
private lemma abs_hilbertCutoffDifference_le (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    |hilbertCutoffDifference y (t - x)| ≤ Real.poissonKernelLine x y t := by
  generalize hu : t - x = u
  unfold hilbertCutoffDifference Real.poissonKernelLine
  rw [hu, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  rw [show y / (π * (u^2 + y^2)) = π⁻¹ * (y / (u^2 + y^2)) by rw [div_eq_mul_inv, mul_inv]; ring]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  by_cases h : y < |u|
  · have hne : u ≠ 0 := abs_pos.mp (hy.trans h)
    rw [Set.indicator_of_mem (show u ∈ {u : ℝ | y < |u|} from h)]
    have he : u⁻¹ - u / (u^2 + y^2) = y^2 / (u * (u^2 + y^2)) := by
      field_simp [hne, hpos.ne']
      ring
    rw [he, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hy), abs_of_pos hpos,
      ← div_div, div_le_div_iff_of_pos_right hpos, div_le_iff₀ (hy.trans h)]
    nlinarith [mul_le_mul_of_nonneg_left h.le hy.le]
  · rw [Set.indicator_of_notMem (show u ∉ {u : ℝ | y < |u|} from h), zero_sub,
      abs_neg, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
    exact le_of_not_gt h

/-- The Poisson average of the norm of the increment is finite for square-integrable data. -/
private lemma integrable_poisson_mul_norm_sub {f : ℝ → ℂ} (hf : MemLp f 2) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => Real.poissonKernelLine x y t * ‖f t - f x‖) := by
  have hP : MemLp (Real.poissonKernelLine x y) 2 := by
    have he (t : ℝ) : ‖(Real.poissonKernelLine x y t : ℂ)‖ = Real.poissonKernelLine x y t :=
      Complex.norm_of_nonneg (Real.poissonKernelLine_nonneg x hy t)
    simpa only [he] using (Real.memLp_ofReal_poissonKernelLine x hy).norm
  have hi := hP.integrable_mul hf.norm
  have hj := (Real.integrable_poissonKernelLine x hy).mul_const ‖f x‖
  refine (hi.add hj).mono' ((Real.continuous_poissonKernelLine x hy).aestronglyMeasurable.mul
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.poissonKernelLine_nonneg x hy t) (norm_nonneg _))]
  change Real.poissonKernelLine x y t * ‖f t - f x‖ ≤
    Real.poissonKernelLine x y t * ‖f t‖ + Real.poissonKernelLine x y t * ‖f x‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.poissonKernelLine_nonneg x hy t)

/-- Bound the Poisson approximation error by the Poisson average of the norm of the increment. -/
private lemma norm_integral_poisson_sub_le {f : ℝ → ℂ} (hf : MemLp f 2) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    ‖(∫ t, (Real.poissonKernelLine x y t : ℂ) * f t) - f x‖ ≤
      ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖ := by
  have hm := Real.integrable_poissonKernelLine x hy
  have hc : Integrable (fun t => (Real.poissonKernelLine x y t : ℂ)) := hm.ofReal
  have hc' : (∫ t, (Real.poissonKernelLine x y t : ℂ) * f x) = f x := by
    rw [integral_mul_const]
    change (∫ t, (Real.poissonKernelLine x y t : ℂ)) * f x = f x
    rw [integral_complex_ofReal, Real.integral_poissonKernelLine_univ x hy, ofReal_one, one_mul]
  have hi : Integrable (fun t => (Real.poissonKernelLine x y t : ℂ) * f t) :=
    (Real.memLp_ofReal_poissonKernelLine x hy).integrable_mul hf
  nth_rw 1 [← hc']
  rw [← integral_sub hi (hc.mul_const _)]
  refine norm_integral_le_of_norm_le (integrable_poisson_mul_norm_sub hf x hy)
    (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul]
  exact le_of_eq (congrArg (fun r : ℝ => r * ‖f t - f x‖)
    (Complex.norm_of_nonneg (Real.poissonKernelLine_nonneg x hy t)))

/-- Oddness cancels the translated cutoff error over the whole line. -/
private lemma integral_hilbertCutoffDifference_eq_zero (x y : ℝ) :
    (∫ t, hilbertCutoffDifference y (t - x)) = 0 := by
  let D := hilbertCutoffDifference y
  have hs := (measurePreserving_add_right volume (-x)).integral_comp
    (MeasurableEquiv.addRight (-x)).measurableEmbedding D
  have h := (Measure.measurePreserving_neg volume).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding D
  have h' : (∫ t, D (-t)) = ∫ t, D t := h
  simp_rw [D, hilbertCutoffDifference_neg, integral_neg] at h'
  have hz : (∫ t, D t) = 0 := by
    dsimp only [D]
    linarith
  have he : (∫ t, D (t - x)) = ∫ t, D t := by
    simpa only [MeasurableEquiv.coe_addRight, Function.comp_apply, sub_eq_add_neg] using hs
  exact he.trans hz

/-- The cutoff error at positive height is integrable. -/
private lemma integrable_hilbertCutoffDifference (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => (hilbertCutoffDifference y (t - x) : ℂ)) := by
  refine (Real.integrable_poissonKernelLine x hy).mono'
    (continuous_ofReal.measurable.comp ((measurable_hilbertCutoffDifference y).comp
      (measurable_id.sub_const x))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_hilbertCutoffDifference_le x t hy

/-- Multiplication by square-integrable data gives an integrable cutoff error. -/
private lemma integrable_hilbertCutoffDifference_mul {f : ℝ → ℂ} (hf : MemLp f 2) (x : ℝ)
    {y : ℝ} (hy : 0 < y) : Integrable (fun t => (hilbertCutoffDifference y (t - x) : ℂ) * f t) := by
  have hP := (Real.memLp_ofReal_poissonKernelLine x hy).norm
  refine (hP.integrable_mul hf.norm).mono'
    ((integrable_hilbertCutoffDifference x hy).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_hilbertCutoffDifference_le x t hy).trans_eq
    (Complex.norm_of_nonneg (Real.poissonKernelLine_nonneg x hy t)).symm) (norm_nonneg _)

/-- The cutoff error measures the difference between the two regularizations. -/
private lemma hilbertTruncated_eq_integral_cutoffDifference {f : ℝ → ℂ} (hf : MemLp f 2)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    hilbertTruncated f x y = (∫ t, (hilbertCutoffDifference y (t - x) : ℂ) * f t) +
      ∫ t, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t := by
  have hset : MeasurableSet {t : ℝ | y < |t - x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const x))
  have hQ : Integrable (fun t => (Real.conjugatePoissonKernelLine x y t : ℂ) * f t) :=
    (Real.memLp_ofReal_conjugatePoissonKernelLine x hy).integrable_mul hf
  rw [hilbertTruncated_def, ← integral_indicator hset, ← integral_const_mul,
    ← integral_add (integrable_hilbertCutoffDifference_mul hf x hy) hQ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  by_cases ht : y < |t - x|
  · rw [indicator_of_mem (show t ∈ {t : ℝ | y < |t - x|} from ht), hilbertCutoffDifference,
      indicator_of_mem (show t - x ∈ {u : ℝ | y < |u|} from ht), Real.conjugatePoissonKernelLine]
    push_cast
    rw [div_eq_mul_inv]
    ring
  · rw [indicator_of_notMem (show t ∉ {t : ℝ | y < |t - x|} from ht), hilbertCutoffDifference,
      indicator_of_notMem (show t - x ∉ {u : ℝ | y < |u|} from ht), Real.conjugatePoissonKernelLine]
    push_cast
    ring

/-- The Poisson average of the increment bounds the truncation error after cancellation. -/
private lemma norm_hilbertTruncated_sub_conjugatePoisson_le {f : ℝ → ℂ} (hf : MemLp f 2)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖hilbertTruncated f x y - (∫ t, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t)‖ ≤
      ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖ := by
  have hDc : (∫ t, (hilbertCutoffDifference y (t - x) : ℂ) * f x) = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_hilbertCutoffDifference_eq_zero,
      ofReal_zero, zero_mul]
  rw [hilbertTruncated_eq_integral_cutoffDifference hf x hy, add_sub_cancel_right,
    ← sub_zero (∫ t, (hilbertCutoffDifference y (t - x) : ℂ) * f t), ← hDc,
    ← integral_sub (integrable_hilbertCutoffDifference_mul hf x hy)
      ((integrable_hilbertCutoffDifference x hy).mul_const _)]
  refine norm_integral_le_of_norm_le (integrable_poisson_mul_norm_sub hf x hy)
    (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_hilbertCutoffDifference_le x t hy) (norm_nonneg _)

/-- Poisson averages of the norm of the increment tend to zero almost everywhere. -/
private lemma ae_tendsto_norm_sub_for_memLp {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x ∂volume,
      Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖) (𝓝[>] 0) (𝓝 0) := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  filter_upwards [hfg, ae_tendsto_integral_poissonKernelLine_norm_sub hgm (hf.ae_eq hfg)]
    with x hx h
  refine h.congr fun y => integral_congr_ae (hfg.mono fun t ht => ?_)
  dsimp only
  rw [ht, hx]

/-- The conjugate Poisson integral is a Poisson regularization of the signed Riesz transform. -/
private lemma integral_mul_conjugatePoisson_eq_poisson_riesz_of_memLp {f : ℝ → ℂ} (hf : MemLp f 2)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ t, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t =
      ∫ t, (Real.poissonKernelLine x y t : ℂ) *
        (-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) t := by
  refine (integral_congr_ae (hf.coeFn_toLp.symm.mono fun t ht => ?_)).trans
    (Real.integral_conjugatePoissonKernelLine_mul_eq_poissonKernelLine_mul_neg_rieszTransform
      (hf.toLp f) x hy)
  rw [ht]

/-- Vanishing Poisson oscillation transfers convergence to the sharp truncations. -/
private lemma tendsto_hilbertTruncated_of_poisson_norm_sub {f g : ℝ → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) (hfg : ⇑(-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) =ᵐ[volume] g)
    (x : ℝ)
    (hx : Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * ‖f t - f x‖)
      (𝓝[>] 0) (𝓝 0))
    (hxg : Tendsto (fun y : ℝ => ∫ t, Real.poissonKernelLine x y t * ‖g t - g x‖)
      (𝓝[>] 0) (𝓝 0)) : Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [add_zero] using hx.add hxg)
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  let C := ∫ t, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t
  have hC : C = ∫ t, (Real.poissonKernelLine x y t : ℂ) * g t := by
    refine (integral_mul_conjugatePoisson_eq_poisson_riesz_of_memLp hf x hy).trans ?_
    exact integral_congr_ae (hfg.mono fun t ht => by dsimp only; rw [ht])
  have he : hilbertTruncated f x y - g x = (hilbertTruncated f x y - C) + (C - g x) := by
    abel
  calc
    ‖hilbertTruncated f x y - g x‖ ≤ ‖hilbertTruncated f x y - C‖ + ‖C - g x‖ := by
      rw [he]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (norm_hilbertTruncated_sub_conjugatePoisson_le hf x hy)
      (by rw [hC]; exact norm_integral_poisson_sub_le hg x hy)

/-- Almost everywhere the sharp truncations converge to the signed Riesz transform. -/
private lemma ae_tendsto_hilbertTruncated_riesz {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x ∂volume, Tendsto (hilbertTruncated f x) (𝓝[>] 0)
      (𝓝 ((-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) x)) := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := -TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)
  have hg := Lp.memLp g
  filter_upwards [ae_tendsto_norm_sub_for_memLp hf, ae_tendsto_norm_sub_for_memLp hg]
    with x hx hxg
  exact tendsto_hilbertTruncated_of_poisson_norm_sub hf hg .rfl x hx hxg

/-- For continuous `L²` data whose signed Riesz transform admits a continuous representative,
the Hilbert principal value exists at every point and equals that representative. -/
theorem hilbertTransform_eq_of_continuous_of_neg_rieszTransform_ae_eq {f g : ℝ → ℂ}
    (hf : MemLp f 2) (hfc : Continuous f) (hgc : Continuous g)
    (hfg : ⇑(-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) =ᵐ[volume] g) (x : ℝ) :
    hilbertTransform f x = g x := by
  have hg := (Lp.memLp (-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f))).ae_eq hfg
  have h := tendsto_hilbertTruncated_of_poisson_norm_sub hf hg hfg x
    (tendsto_integral_poissonKernelLine_norm_sub_of_continuousAt hfc.measurable hf hfc.continuousAt)
    (tendsto_integral_poissonKernelLine_norm_sub_of_continuousAt hgc.measurable hg hgc.continuousAt)
  exact h.limUnder_eq

/-- The principal-value Hilbert transform of square-integrable data agrees almost everywhere
with the real-line Riesz transform with the sign convention of DLMF. -/
theorem hilbertTransform_ae_eq_neg_rieszTransform {f : ℝ → ℂ} (hf : MemLp f 2) :
    hilbertTransform f =ᵐ[volume] ⇑(-TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) := by
  filter_upwards [ae_tendsto_hilbertTruncated_riesz hf] with x hx
  exact hx.limUnder_eq

/-- For square-integrable data the principal value defining the Hilbert transform exists at
almost every point. -/
theorem ae_tendsto_hilbertTruncated_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∀ᵐ x ∂volume, Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 (hilbertTransform f x)) := by
  filter_upwards
    [ae_tendsto_hilbertTruncated_riesz hf, hilbertTransform_ae_eq_neg_rieszTransform hf]
    with x h hx
  exact hx ▸ h

/-- The integral of the squared pointwise norm is the squared L² norm. -/
private lemma integral_sq_norm_Lp_eq_sq_norm (F : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ t, ‖F t‖ ^ 2) = ‖F‖ ^ 2 := by
  have he (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z).symm
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ t, ⟪F t, F t⟫_ℂ := integral_congr_ae (ae_of_all _ fun t => he (F t))
    _ = ⟪F, F⟫_ℂ := (L2.inner_def F F).symm
    _ = _ := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F

/-- DLMF §1.14(v): for `p = 2` the Hilbert transform is an isometry of `L²`. -/
@[dlmf 1.14.E45]
theorem integral_norm_hilbertTransform_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖hilbertTransform f x‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := hf.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := -TauCeti.rieszTransform ℂ (1 : ℝ) F
  have hG : ‖G‖ = ‖F‖ := by
    simp [G]
  calc
    _ = ∫ x, ‖G x‖ ^ 2 := integral_congr_ae ((hilbertTransform_ae_eq_neg_rieszTransform hf).mono
      fun x hx => by dsimp only; rw [hx])
    _ = ‖G‖ ^ 2 := integral_sq_norm_Lp_eq_sq_norm G
    _ = ‖F‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hG
    _ = ∫ t, ‖F t‖ ^ 2 := (integral_sq_norm_Lp_eq_sq_norm F).symm
    _ = _ := integral_congr_ae (hf.coeFn_toLp.mono fun t ht => by dsimp only [F]; rw [ht])

end DLMF.AlgebraicAnalytic
