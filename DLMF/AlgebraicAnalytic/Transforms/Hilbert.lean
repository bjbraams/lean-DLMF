/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Transforms.HilbertL2
public import DLMF.AlgebraicAnalytic.Transforms.HilbertMaximal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import DLMFMathlib.Analysis.Fourier.Pichorides
import DLMFMathlib.Analysis.Integral.HilbertAbel
import DLMFMathlib.Analysis.Integral.HilbertKernel
import DLMFMathlib.Analysis.Integral.HilbertRegularization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Hilbert transform (DLMF §1.14(v))

The sign of the kernel `1/(t-x)` and the positive exponential in the Fourier transform
give the multiplier `-i sign x`. For compactly supported continuously differentiable data,
the symmetric difference quotient is absolutely integrable near the origin. On a
symmetric window `[-R,R]`, the interval of shift parameters for which the shifted support
is fully contained in the window gives the Dirichlet integral. The remaining shift
parameters lie in an interval of bounded length and their contribution tends to zero.

**Correction (1.14.45).** DLMF prints `∫ |ℋf|^p ≤ A_p ∫ |f|^p` with the Pichorides constants
`A_p = tan(π/(2p))` (`1 < p ≤ 2`) and `cot(π/(2p))` (`p ≥ 2`), "sharp". These constants are the
sharp bounds of the `L^p` operator norm, `‖ℋf‖_p ≤ A_p ‖f‖_p`; for the integrals of `p`-th powers
the sharp constant is `A_p^p`. The printed form fails: for `p = 4/3` (`A_p = 1 + √2 ≈ 2.414`) the
boundary values `u + iv` of `G(z) = (-iz)^{-0.745} (1 - iz)^{-1/2}` (analytic in the upper
half-plane, `v = -ℋu` in DLMF's sign) give `∫|v|^p / ∫|u|^p ≈ 3.19 > 2.414`. The statement
here uses `A_p^p`.
-/

public noncomputable section

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal Interval Real Topology

namespace DLMF.AlgebraicAnalytic

/-! ### Hilbert transform (§1.14(v)) -/

/-- DLMF 1.14.43: for `f ∈ L^p`, `1 ≤ p < ∞`, and every `x`, the truncated integrals of 1.14.41
equal `(1/π) ∫_ε^∞ (f(x + t) - f(x - t))/t dt`; hence
`ℋ(f)(x) = lim_{ε→0+} (1/π) ∫_ε^∞ (f(x + t) - f(x - t))/t dt` whenever either limit exists. -/
@[dlmf 1.14.E43]
theorem hilbertTruncated_eq_integral_Ioi {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    hilbertTruncated f x ε = (Real.pi⁻¹ : ℂ) * ∫ t in Ioi ε, (f (x + t) - f (x - t)) / t := by

  have hplus := hf.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ) x)
  have hminus := hf.comp_measurePreserving
    ((measurePreserving_add_left (volume : Measure ℝ) x).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hiP := MeasureTheory.integrableOn_Ioi_div_of_memLp hp hpt hplus hε
  have hiM := MeasureTheory.integrableOn_Ioi_div_of_memLp hp hpt hminus hε
  simp only [Function.comp_def] at hiP hiM
  simp only [← sub_eq_add_neg] at hiM
  have he := MeasureTheory.integral_abs_sub_cut_eq_integral_Ioi hε hiP hiM
  unfold hilbertTruncated
  exact congrArg (fun z : ℂ => (Real.pi⁻¹ : ℂ) * z) he

/-- The symmetric difference about `u` divided by the positive displacement `t`. -/
private def hilbertDifference (f : ℝ → ℂ) (u t : ℝ) : ℂ :=
  (f (u + t) - f (u - t)) / (t : ℂ)

/-- The symmetric difference of an Lᵖ function is integrable away from zero. -/
private lemma integrableOn_hilbertDifference_of_memLp {f : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (hilbertDifference f x) (Ioi ε) := by
  have hplus := hf.comp_measurePreserving (measurePreserving_add_left (volume : Measure ℝ) x)
  have hminus := hf.comp_measurePreserving
    ((measurePreserving_add_left (volume : Measure ℝ) x).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hiP := integrableOn_Ioi_div_of_memLp hp hpt hplus hε
  have hiM := integrableOn_Ioi_div_of_memLp hp hpt hminus hε
  simp only [Function.comp_def, ← sub_eq_add_neg] at hiM
  refine (hiP.sub hiM).congr_fun (fun t _ => ?_) measurableSet_Ioi
  change f (x + t) / (t : ℂ) - f (x - t) / (t : ℂ) = (f (x + t) - f (x - t)) / (t : ℂ)
  rw [sub_div]

/-- Locally coincident functions have a constant difference of sufficiently small truncations. -/
private lemma hilbertTruncated_sub_eq_const_of_agree {f g : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) (hg : MemLp g p)
    (x : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ)
    (hfg : ∀ t ∈ closedBall x δ, f t = g t) :
    hilbertTruncated f x ε - hilbertTruncated g x ε =
      (π⁻¹ : ℂ) * ∫ t in Ioi δ, (hilbertDifference f x t - hilbertDifference g x t) := by
  rw [hilbertTruncated_eq_integral_Ioi hp hpt hf x hε,
    hilbertTruncated_eq_integral_Ioi hp hpt hg x hε, ← mul_sub]
  change (π⁻¹ : ℂ) * ((∫ t in Ioi ε, hilbertDifference f x t) -
    ∫ t in Ioi ε, hilbertDifference g x t) = _
  have hif := integrableOn_hilbertDifference_of_memLp hp hpt hf x hε
  have hig := integrableOn_hilbertDifference_of_memLp hp hpt hg x hε
  rw [← integral_sub hif hig]
  congr 1
  let q := hilbertDifference f x - hilbertDifference g x
  have hi : IntegrableOn q (Ioi ε) := hif.sub hig
  have he : (∫ t in Ioc ε δ, q t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht0 : 0 < t := hε.trans ht.1
    have hp : x + t ∈ closedBall x δ := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact ht.2
    have hm : x - t ∈ closedBall x δ := by
      rw [mem_closedBall, Real.dist_eq, show x - t - x = -t by ring, abs_neg, abs_of_pos ht0]
      exact ht.2
    change hilbertDifference f x t - hilbertDifference g x t = 0
    simp only [hilbertDifference, hfg _ hp, hfg _ hm, sub_self]
  have hd : Disjoint (Ioc ε δ) (Ioi δ) :=
    Set.disjoint_left.mpr fun _ ht ht' => not_lt_of_ge ht.2 ht'
  change (∫ t in Ioi ε, q t) = ∫ t in Ioi δ, q t
  rw [← Ioc_union_Ioi_eq_Ioi hεδ.le, setIntegral_union hd measurableSet_Ioi
    (hi.mono_set fun _ ht => ht.1) (hi.mono_set (Ioi_subset_Ioi hεδ.le)), he, zero_add]

/-- Local agreement transfers existence of the principal value. -/
private lemma exists_tendsto_hilbertTruncated_of_local_agreement {f g : ℝ → ℂ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) (hg : MemLp g p)
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (hfg : ∀ t ∈ closedBall x δ, f t = g t)
    (hlim : Tendsto (hilbertTruncated g x) (𝓝[>] 0) (𝓝 (hilbertTransform g x))) :
    ∃ L : ℂ, Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 L) := by
  let c := (π⁻¹ : ℂ) * ∫ t in Ioi δ, (hilbertDifference f x t - hilbertDifference g x t)
  refine ⟨_, (hlim.add_const c).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have he : hilbertTruncated f x ε - hilbertTruncated g x ε = c :=
    hilbertTruncated_sub_eq_const_of_agree hp hpt hf hg x hε.1 hε.2 hfg
  change hilbertTruncated g x ε + c = hilbertTruncated f x ε
  linear_combination -he

/-- DLMF §1.14(v), 1.14.41: for `f ∈ L^p`, `1 ≤ p < ∞`, the principal value 1.14.41 exists for
almost every `x`, i.e. `hilbertTruncated f x ε → ℋ(f)(x)` as `ε → 0⁺`. -/
@[dlmf 1.14.E41]
theorem ae_tendsto_hilbertTruncated {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p) :
    ∀ᵐ x, Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 (hilbertTransform f x)) := by
  let S (n : ℕ) := Icc (-(n : ℝ)) n
  let g (n : ℕ) := (S n).indicator f
  have hgi (n : ℕ) : Integrable (g n) := (integrable_indicator_iff measurableSet_Icc).mpr
    ((hf.locallyIntegrable hp).integrableOn_isCompact isCompact_Icc)
  have hgp (n : ℕ) : MemLp (g n) p := hf.indicator measurableSet_Icc.nullMeasurableSet
  filter_upwards [ae_all_iff.2 (fun n => ae_tendsto_hilbertTruncated_of_integrable (hgi n))]
    with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  let δ : ℝ := n - |x|
  have hδ : 0 < δ := sub_pos.mpr hn
  have he (t : ℝ) (ht : t ∈ closedBall x δ) : f t = g n t := by
    have hb : |t - x| ≤ δ := by simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
    have hsum := abs_add_le (t - x) x
    rw [sub_add_cancel] at hsum
    have htt : |t| ≤ n := by linarith
    have hmem : t ∈ S n := abs_le.mp htt
    exact (indicator_of_mem hmem f).symm
  obtain ⟨L, hL⟩ := exists_tendsto_hilbertTruncated_of_local_agreement hp hpt hf (hgp n)
    x hδ he (hx n)
  rw [hilbertTransform_def, hL.limUnder_eq]
  exact hL

/-- Convergence of Hilbert truncations gives the same limit for conjugate Poisson integrals. -/
private lemma tendsto_conjugatePoisson_of_tendsto_truncated {f : ℝ → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hf : MemLp f p) (hfm : Measurable f)
    (x : ℝ) {L : ℂ} (hlim : Tendsto (hilbertTruncated f x) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun y : ℝ => (π⁻¹ : ℂ) *
        ∫ t, (((t - x) / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * f t) (𝓝[>] 0) (𝓝 L) := by
  let g : ℝ → ℂ := fun t => f (x + t)
  let q : ℝ → ℂ := fun t => (g t - g (-t)) / (t : ℂ)
  have hg : MemLp g p := hf.comp_measurePreserving (measurePreserving_add_left volume x)
  have hgm : Measurable g := hfm.comp (measurable_const.add measurable_id)
  have hqm : Measurable q := (hgm.sub (hgm.comp measurable_neg)).div continuous_ofReal.measurable
  have hq (t : ℝ) (ht : 0 < t) : IntegrableOn q (Ioi t) := by
    have hpos := integrableOn_Ioi_div_of_memLp hp hpt hg ht
    have hnegLp : MemLp (fun t : ℝ => g (-t)) p :=
      hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hneg := integrableOn_Ioi_div_of_memLp hp hpt hnegLp ht
    refine (hpos.sub hneg).congr_fun (fun t _ => ?_) measurableSet_Ioi
    change g t / (t : ℂ) - g (-t) / (t : ℂ) = q t
    rw [← sub_div]
  have hp0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlim' : Tendsto (fun t : ℝ => ∫ s in Ioi t, q s) (𝓝[>] 0) (𝓝 ((π : ℂ) * L)) := by
    refine (hlim.const_mul (π : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hilbertTruncated_eq_integral_Ioi hp hpt hf x hε, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [q, g]
    rw [sub_eq_add_neg x t]
  have hw (y : ℝ) (hy : 0 < y) :=
    integrableOn_symmetricDifference_and_integral_conjugatePoissonMul_eq
      hy (integrable_conjugatePoissonMul_of_memLp hp hpt hg hy)
  have hr := (tendsto_integral_conjugatePoissonWeight_of_tendsto hqm hq
    (fun y hy => (hw y hy).1) hlim').const_mul (π⁻¹ : ℂ)
  rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [← (hw y hy).2]
  congr 1
  let K : ℝ → ℂ := fun t => (((t - x) / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * f t
  have he := (measurePreserving_add_left volume x).integral_comp
    (MeasurableEquiv.addLeft x).measurableEmbedding K
  simpa only [K, g, add_sub_cancel_left] using! he

/-- DLMF 1.14.42: for `f ∈ L^p`, `1 ≤ p < ∞`, and almost every `x`,
`ℋ(f)(x) = lim_{y→0+} (1/π) ∫ (t - x)/((t - x)² + y²) f(t) dt` (conjugate Poisson integral). -/
@[dlmf 1.14.E42]
theorem ae_tendsto_conjugatePoisson_hilbertTransform {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ∞) (hf : MemLp f p) :
    ∀ᵐ x, Tendsto (fun y : ℝ => (Real.pi⁻¹ : ℂ) *
        ∫ t, (((t - x) / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * f t) (𝓝[>] 0)
      (𝓝 (hilbertTransform f x)) := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg := hf.ae_eq hfg
  have htrunc (x : ℝ) : hilbertTruncated g x = hilbertTruncated f x := by
    funext ε
    simp only [hilbertTruncated_def]
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae hfg.symm |>.mono fun t ht => ?_)
    change g t / ((t : ℂ) - x) = f t / ((t : ℂ) - x)
    rw [ht]
  have hHilbert (x : ℝ) : hilbertTransform g x = hilbertTransform f x := by
    simp only [hilbertTransform_def, htrunc x]
  filter_upwards [ae_tendsto_hilbertTruncated hp hpt hg] with x hx
  have h := tendsto_conjugatePoisson_of_tendsto_truncated hp hpt hg hgm x hx
  rw [hHilbert x] at h
  refine h.congr fun y => ?_
  congr 1
  refine integral_congr_ae (hfg.symm.mono fun t ht => ?_)
  dsimp only
  rw [ht]


/-- The Pichorides constant `A_p` of DLMF 1.14.45: `tan(π/(2p))` for `1 < p ≤ 2`,
`cot(π/(2p))` for `p ≥ 2` (the two agree at `p = 2`). -/
@[expose]
def pichoridesConstant (p : ℝ) : ℝ :=
  if p ≤ 2 then Real.tan (Real.pi / (2 * p)) else Real.cot (Real.pi / (2 * p))

/-- The defining formula of `pichoridesConstant`. -/
theorem pichoridesConstant_def (p : ℝ) :
    pichoridesConstant p =
      if p ≤ 2 then Real.tan (Real.pi / (2 * p)) else Real.cot (Real.pi / (2 * p)) := rfl

/-- DLMF 1.14.45 (M. Riesz inequality with Pichorides' sharp constant), **corrected**: if
`|f|^p` is integrable, `1 < p < ∞`, then so is `|ℋ(f)|^p` and
`∫ |ℋ(f)(x)|^p dx ≤ A_p^p ∫ |f(t)|^p dt`. DLMF prints `A_p` instead of `A_p^p`, which is
false for `p ≠ 2` (see the module docstring); equality of norms holds for `p = 2`. -/
@[dlmf 1.14.E45]
theorem hilbertTransform_lp_bound {f : ℝ → ℂ} {p : ℝ} (hp : 1 < p)
    (hf : MemLp f (ENNReal.ofReal p)) :
    MemLp (hilbertTransform f) (ENNReal.ofReal p) ∧
      ∫ x, ‖hilbertTransform f x‖ ^ p ≤ pichoridesConstant p ^ p * ∫ t, ‖f t‖ ^ p := by
  by_cases hp₂ : p = 2
  · subst p
    have hf₂ : MemLp f 2 := by simpa using hf
    have he := hilbertTransform_ae_eq_neg_rieszTransform hf₂
    have hg := (Lp.memLp (-TauCeti.rieszTransform ℂ (1 : ℝ) (hf₂.toLp f))).ae_eq he.symm
    refine ⟨by simpa using hg, ?_⟩
    rw [pichoridesConstant, ite_eq_left le_rfl]
    norm_num [Real.tan_pi_div_four, Real.rpow_natCast, integral_norm_hilbertTransform_sq hf₂]
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  rw [pichoridesConstant_def]
  apply Real.integral_norm_rpow_le_of_ae_tendsto_conjugatePoisson hp hp₂ hf
  have h := ae_tendsto_conjugatePoisson_hilbertTransform hp₁ ENNReal.ofReal_ne_top hf
  filter_upwards [h] with x hx
  refine hx.congr fun y => ?_
  unfold Real.conjugatePoissonIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [Real.conjugatePoissonKernelLine, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc])

/-- A compactly supported function vanishes beyond some absolute radius. -/
private lemma exists_zero_outside_abs_of_hasCompactSupport {f : ℝ → ℂ} (hc : HasCompactSupport f) :
    ∃ B > 0, ∀ u : ℝ, B ≤ |u| → f u = 0 := by
  obtain ⟨K, hK⟩ := hc.isBounded.exists_norm_le
  refine ⟨max 1 (K + 1), lt_of_lt_of_le one_pos (le_max_left _ _), fun u hu => ?_⟩
  by_contra hn
  have h := hK u (subset_tsupport _ (Function.mem_support.mpr hn))
  rw [Real.norm_eq_abs] at h
  linarith [(le_max_right 1 (K + 1)).trans hu]

/-- The continuous derivative of a compactly supported function is bounded. -/
private lemma exists_norm_deriv_le_of_hasCompactSupport {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ‖deriv f u‖ ≤ K := by
  have hdc : HasCompactSupport (deriv f) := hc.deriv
  obtain ⟨M, hM⟩ := hdc.exists_bound_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun u => ?_⟩
  by_cases hu : u ∈ tsupport (deriv f)
  · exact (hM u hu).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]
    exact le_max_left _ _

/-- A derivative bound controls the symmetric difference by twice that bound. -/
private lemma norm_hilbertDifference_le {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ u : ℝ, ‖deriv f u‖ ≤ K) (u t : ℝ) :
    ‖hilbertDifference f u t‖ ≤ 2 * K := by
  by_cases ht : t = 0
  · simp [ht, hilbertDifference, hK]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun x _ => hD x) (mem_univ (u - t)) (mem_univ (u + t))
  rw [show (u + t) - (u - t) = 2 * t by ring, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [hilbertDifference, norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr ht)]
  nlinarith only [h]

/-- The symmetric difference vanishes when both arguments are outside the support. -/
private lemma hilbertDifference_eq_zero_of_large_abs {f : ℝ → ℂ} {B : ℝ}
    (hB : ∀ s : ℝ, B ≤ |s| → f s = 0) {u t : ℝ} (ht : B + |u| ≤ |t|) :
    hilbertDifference f u t = 0 := by
  have hp : B ≤ |u + t| := by
    have h := abs_sub (u + t) u
    rw [add_sub_cancel_left] at h
    linarith
  have hm : B ≤ |u - t| := by
    have h := abs_sub u (u - t)
    rw [sub_sub_cancel] at h
    linarith
  rw [hilbertDifference, hB _ hp, hB _ hm, sub_self, zero_div]

/-- The symmetric difference is jointly measurable in its center and displacement. -/
private lemma measurable_hilbertDifference {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => hilbertDifference f p.1 p.2) := by
  exact ((hf.comp (measurable_fst.add measurable_snd)).sub
    (hf.comp (measurable_fst.sub measurable_snd))).div
      (continuous_ofReal.measurable.comp measurable_snd)

/-- The symmetric quotient is absolutely integrable for a compactly supported smooth input. -/
private lemma integrableOn_hilbertDifference {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    IntegrableOn (hilbertDifference f u) (Ioi 0) := by
  let g : ℝ → ℂ := fun t => f (u + t)
  have hg : Continuous g := hf.continuous.comp (continuous_const.add continuous_id)
  have hgd : DifferentiableAt ℝ g 0 := by
    exact ((hf.differentiable one_ne_zero).comp
      (show Differentiable ℝ (fun t : ℝ => u + t) from by fun_prop)).differentiableAt
  have hgi : Integrable g := (measurePreserving_add_left volume u).integrable_comp_of_integrable
    (hf.continuous.integrable_of_hasCompactSupport hc)
  refine (integrableOn_Ioi_symmetric_div hg hgd hgi).congr_fun (fun t _ => ?_) measurableSet_Ioi
  change (f (u + t) - f (u + -t)) / (t : ℂ) = (f (u + t) - f (u - t)) / (t : ℂ)
  rw [sub_eq_add_neg u t]

/-- For smooth compactly supported data, the principal value equals the symmetric quotient. -/
private lemma hilbertTransform_eq_symmetricDifference {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (u : ℝ) :
    hilbertTransform f u = (π⁻¹ : ℂ) * ∫ t in Ioi (0 : ℝ), hilbertDifference f u t := by
  have hLp : MemLp f 1 :=
    memLp_one_iff_integrable.mpr (hf.continuous.integrable_of_hasCompactSupport hc)
  have htend := (integrableOn_hilbertDifference hf hc u).continuousWithinAt_Ici_primitive_Ioi.mono
    Ioi_subset_Ici_self
  have hlim : Tendsto (fun ε : ℝ => ∫ t in Ioi ε, hilbertDifference f u t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), hilbertDifference f u t)) := htend
  have he : hilbertTruncated f u =ᶠ[𝓝[>] 0] fun ε =>
      (π⁻¹ : ℂ) * ∫ t in Ioi ε, hilbertDifference f u t := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hilbertTruncated_eq_integral_Ioi (by norm_num) (by simp) hLp u hε
  rw [hilbertTransform_def]
  exact ((hlim.const_mul (π⁻¹ : ℂ)).congr' he.symm).limUnder_eq

/-- The Hilbert transform of a smooth compactly supported function is continuous. -/
private lemma continuous_hilbertTransform_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : Continuous (hilbertTransform f) := by
  obtain ⟨B, hB0, hB⟩ := exists_zero_outside_abs_of_hasCompactSupport hc
  obtain ⟨K, hK, hD⟩ := exists_norm_deriv_le_of_hasCompactSupport hf hc
  rw [continuous_iff_continuousAt]
  intro x
  let W := B + |x| + 1
  let majorant : ℝ → ℝ := (Ioc 0 W).indicator fun _ => 2 * K
  have hmaj : IntegrableOn majorant (Ioi 0) := by
    have hi : Integrable majorant := (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
    exact hi.integrableOn
  have hs : ∀ᶠ u in 𝓝 x, |u| < |x| + 1 :=
    continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hnorm (u : ℝ) (hu : |u| < |x| + 1) : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖hilbertDifference f u t‖ ≤ majorant t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    by_cases h : t ≤ W
    · change _ ≤ (Ioc 0 W).indicator (fun _ => 2 * K) t
      rw [indicator_of_mem (show t ∈ Ioc 0 W from ⟨ht, h⟩)]
      exact norm_hilbertDifference_le (hf.differentiable one_ne_zero) hK hD u t
    · change _ ≤ (Ioc 0 W).indicator (fun _ => 2 * K) t
      rw [indicator_of_notMem (fun ht' : t ∈ Ioc 0 W => h ht'.2),
        hilbertDifference_eq_zero_of_large_abs hB, norm_zero]
      rw [abs_of_pos ht]
      dsimp only [W] at h
      linarith [lt_of_not_ge h]
  have hpoint (t : ℝ) : Continuous (fun u => hilbertDifference f u t) :=
    ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      (hf.continuous.comp (continuous_id.sub continuous_const))).div_const _
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝 x) majorant
    (Eventually.of_forall fun u => (integrableOn_hilbertDifference hf hc u).aestronglyMeasurable)
    (hs.mono hnorm) hmaj (ae_of_all _ fun t => (hpoint t).tendsto x)
  have he (u : ℝ) := hilbertTransform_eq_symmetricDifference hf hc u
  exact ((h.const_mul (π⁻¹ : ℂ)).congr (fun u => (he u).symm)).trans_eq (congrArg 𝓝 (he x).symm)

/-- Applying the negative Riesz transform twice on the line gives minus the input. -/
private lemma neg_rieszTransform_apply_neg_rieszTransform (F : Lp ℂ 2 (volume : Measure ℝ)) :
    (-TauCeti.rieszTransform ℂ (1 : ℝ)) (-TauCeti.rieszTransform ℂ (1 : ℝ) F) = -F := by
  have h := TauCeti.sum_rieszTransform_compL_rieszTransform (F := ℂ)
    (OrthonormalBasis.singleton (Fin 1) ℝ)
  simp only [Finset.univ_unique, Finset.sum_singleton, OrthonormalBasis.singleton_apply] at h
  have he := congrArg
    (fun A : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) => A F) h
  simpa only [neg_apply, ContinuousLinearMap.map_neg, neg_neg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using he

/-- DLMF 1.14.44 (Hilbert inversion): if `f` is continuously differentiable with compact
support, then `f(x) = -(1/π) P.V.∫ ℋ(f)(u)/(u - x) du`, i.e. `f = -ℋ(ℋ(f))`. -/
@[dlmf 1.14.E44]
theorem hilbertTransform_hilbertTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (x : ℝ) :
    f x = -hilbertTransform (hilbertTransform f) x := by
  have hf₂ : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hc
  let R := TauCeti.rieszTransform ℂ (1 : ℝ)
  let g := hilbertTransform f
  have hG : g =ᵐ[volume] ⇑((-R) (hf₂.toLp f)) := hilbertTransform_ae_eq_neg_rieszTransform hf₂
  have hg : MemLp g 2 := (Lp.memLp ((-R) (hf₂.toLp f))).ae_eq hG.symm
  have hG' : hg.toLp g = (-R) (hf₂.toLp f) := Lp.ext (hg.coeFn_toLp.trans hG)
  have hR : (-R) (hg.toLp g) = -(hf₂.toLp f) := by
    rw [hG']
    exact neg_rieszTransform_apply_neg_rieszTransform (hf₂.toLp f)
  have he : ⇑((-R) (hg.toLp g)) =ᵐ[volume] fun t => -f t := by
    rw [hR]
    filter_upwards [Lp.coeFn_neg (hf₂.toLp f), hf₂.coeFn_toLp] with t ht ht'
    rw [ht]
    change -((hf₂.toLp f) t) = -f t
    rw [ht']
  have h := hilbertTransform_eq_of_continuous_of_neg_rieszTransform_ae_eq hg
    (continuous_hilbertTransform_of_contDiff hf hc) hf.continuous.neg he x
  dsimp only [g] at h
  simp only [h, Pi.neg_apply, neg_neg]

/-- The positive Fourier phase `exp(iωu)`. -/
private def fourierPhase (ω u : ℝ) : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ))

/-- The Fourier phase has unit modulus. -/
private lemma norm_fourierPhase (ω u : ℝ) : ‖fourierPhase ω u‖ = 1 := by
  rw [fourierPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- Translation multiplies the phase by a constant phase factor. -/
private lemma fourierPhase_add (ω u v : ℝ) :
    fourierPhase ω (u + v) = fourierPhase ω u * fourierPhase ω v := by
  rw [fourierPhase, fourierPhase, fourierPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The Fourier integral of the symmetric difference on the window `[-R,R]`. -/
private def hilbertWindowIntegral (f : ℝ → ℂ) (ω R t : ℝ) : ℂ :=
  ∫ u in -R..R, hilbertDifference f u t * fourierPhase ω u

/-- Compact support reduces the integral of the symmetric difference to a finite interval. -/
private lemma integral_hilbertDifference_eq_window {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {B : ℝ} (hB0 : 0 < B) (hB : ∀ s : ℝ, B ≤ |s| → f s = 0)
    {R : ℝ} (hR : 0 ≤ R)
    {u : ℝ} (hu : u ∈ Ioc (-R) R) :
    (∫ t in Ioi (0 : ℝ), hilbertDifference f u t) =
      ∫ t in Ioc (0 : ℝ) (R + B), hilbertDifference f u t := by
  let q := hilbertDifference f u
  have hq := integrableOn_hilbertDifference hf hc u
  have htail : (∫ t in Ioi (R + B), q t) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht' : R + B < t := ht
    have ht0 : 0 ≤ t := (add_nonneg hR hB0.le).trans ht'.le
    have hu' : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2⟩
    exact hilbertDifference_eq_zero_of_large_abs hB (by rw [abs_of_nonneg ht0]; linarith [ht'.le])
  have hd : Disjoint (Ioc 0 (R + B)) (Ioi (R + B)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  rw [← Ioc_union_Ioi_eq_Ioi (add_nonneg hR hB0.le),
    setIntegral_union hd measurableSet_Ioi (hq.mono_set (fun _ ht => ht.1))
      (hq.mono_set (Ioi_subset_Ioi (add_nonneg hR hB0.le))), htail, add_zero]

/-- Exchange integration in the Fourier window and the displacement variable. -/
private lemma integral_hilbert_fourier_eq_window {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {B K : ℝ} (hB0 : 0 < B) (hB : ∀ s : ℝ, B ≤ |s| → f s = 0)
    (hK : 0 ≤ K) (hD : ∀ u : ℝ, ‖deriv f u‖ ≤ K) {R : ℝ} (hR : 0 ≤ R) (ω : ℝ) :
    (∫ u in -R..R, hilbertTransform f u * fourierPhase ω u) =
      (π⁻¹ : ℂ) * ∫ t in 0..R + B, hilbertWindowIntegral f ω R t := by
  let μ : Measure ℝ := volume.restrict (Ioc (-R) R)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (R + B))
  let G (u t : ℝ) := hilbertDifference f u t * fourierPhase ω u
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hphase : Continuous (fourierPhase ω) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
  have hmeas : Measurable (Function.uncurry G) :=
    (measurable_hilbertDifference hf.continuous.measurable).mul
      (hphase.measurable.comp measurable_fst)
  have hnorm (p : ℝ × ℝ) : ‖Function.uncurry G p‖ ≤ 2 * K := by
    change ‖hilbertDifference f p.1 p.2 * fourierPhase ω p.1‖ ≤ 2 * K
    rw [norm_mul, norm_fourierPhase, mul_one]
    exact norm_hilbertDifference_le (hf.differentiable one_ne_zero) hK hD p.1 p.2
  have hInt : Integrable (Function.uncurry G) (μ.prod ν) :=
    (integrable_const (2 * K)).mono' hmeas.aestronglyMeasurable (ae_of_all _ hnorm)
  have hR' : -R ≤ R := by linarith
  calc
    (∫ u in -R..R, hilbertTransform f u * fourierPhase ω u) =
        ∫ u in Ioc (-R) R, (π⁻¹ : ℂ) * ∫ t in Ioc 0 (R + B), G u t := by
      rw [intervalIntegral.integral_of_le hR']
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [hilbertTransform_eq_symmetricDifference hf hc u,
        integral_hilbertDifference_eq_window hf hc hB0 hB hR hu]
      dsimp only [G]
      rw [integral_mul_const, mul_assoc]
    _ = (π⁻¹ : ℂ) * ∫ t in Ioc 0 (R + B), ∫ u in Ioc (-R) R, G u t := by
      rw [integral_const_mul, integral_integral_swap hInt]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (add_nonneg hR hB0.le)]
      simp only [hilbertWindowIntegral, G, intervalIntegral.integral_of_le hR']


/-- At fixed frequency the Fourier phase is continuous. -/
private lemma continuous_fourierPhase (ω : ℝ) : Continuous (fourierPhase ω) :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)

/-- A shift inside a window containing the translated support contributes a phase factor. -/
private lemma intervalIntegral_shifted_fourier_eq {f : ℝ → ℂ}
    {B : ℝ} (hB : ∀ s : ℝ, B ≤ |s| → f s = 0)
    {R v : ℝ} (hR : 0 ≤ R) (hv : |v| ≤ R - B) (ω : ℝ) :
    (∫ u in -R..R, f (u + v) * fourierPhase ω u) =
      (∫ u, f u * fourierPhase ω u) * fourierPhase ω (-v) := by
  let F : ℝ → ℂ := fun u => f u * fourierPhase ω u
  have hshape (u : ℝ) : f (u + v) * fourierPhase ω u = F (u + v) * fourierPhase ω (-v) := by
    dsimp only [F]
    rw [mul_assoc, ← fourierPhase_add, add_neg_cancel_right]
  have hR' : -R + v ≤ R + v := by linarith
  have hdom : Function.support F ⊆ Ioc (-R + v) (R + v) := by
    intro u hu
    have huB : |u| < B := by
      by_contra! h
      exact hu (by simp [F, hB _ h])
    exact ⟨by linarith [(abs_le.mp hv).2, (abs_lt.mp huB).1],
      by linarith [(abs_le.mp hv).1, (abs_lt.mp huB).2]⟩
  have hfull : (∫ u in Ioc (-R + v) (R + v), F u) = ∫ u, F u := by
    rw [← integral_indicator measurableSet_Ioc]
    exact congrArg (fun g : ℝ → ℂ => ∫ u, g u) (indicator_eq_self.2 hdom)
  simp_rw [hshape]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le hR', hfull]

/-- Opposite Fourier phases differ by twice the imaginary unit times a sine. -/
private lemma fourierPhase_sub_eq_sin (ω t : ℝ) :
    fourierPhase ω (-t) - fourierPhase ω t = -2 * I * (Real.sin (ω * t) : ℂ) := by
  have he (v : ℝ) : fourierPhase ω v = Complex.exp (((ω * v : ℝ) : ℂ) * I) := by
    unfold fourierPhase
    push_cast
    ring_nf
  rw [he, he, Complex.exp_mul_I, Complex.exp_mul_I, mul_neg,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

/-- In the inner window both translated supports contribute their full Fourier integrals. -/
private lemma hilbertWindowIntegral_eq_of_abs_le {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ s : ℝ, B ≤ |s| → f s = 0) {R t : ℝ} (hR : 0 ≤ R)
    (ht : |t| ≤ R - B) (ω : ℝ) :
    hilbertWindowIntegral f ω R t =
      (-2 * I * ∫ u, f u * fourierPhase ω u) * ((Real.sin (ω * t) / t : ℝ) : ℂ) := by
  have ht' : |-t| ≤ R - B := by simpa only [abs_neg] using ht
  have hshape (u : ℝ) : hilbertDifference f u t * fourierPhase ω u =
      (f (u + t) * fourierPhase ω u - f (u - t) * fourierPhase ω u) / (t : ℂ) := by
    unfold hilbertDifference
    ring
  have hInt (v : ℝ) : IntervalIntegrable (fun u => f (u + v) * fourierPhase ω u) volume (-R) R :=
    ((hf.comp (continuous_id.add continuous_const)).mul
      (continuous_fourierPhase ω)).intervalIntegrable _ _
  unfold hilbertWindowIntegral
  simp_rw [hshape, show ∀ u : ℝ, u - t = u + -t from fun u => sub_eq_add_neg u t]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hInt t) (hInt (-t)),
    intervalIntegral_shifted_fourier_eq hB hR ht ω,
    intervalIntegral_shifted_fourier_eq hB hR ht' ω, neg_neg, ← mul_sub, fourierPhase_sub_eq_sin]
  push_cast
  ring

/-- Away from zero the window integral is bounded by twice the L¹ mass over the cutoff. -/
private lemma norm_hilbertWindowIntegral_le {f : ℝ → ℂ} (hf : Integrable f) {R D t : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D) (ht : D ≤ t) (ω : ℝ) :
    ‖hilbertWindowIntegral f ω R t‖ ≤ (2 * ∫ u, ‖f u‖) / D := by
  have hR' : -R ≤ R := by linarith
  have ht0 : 0 < t := hD.trans_le ht
  have hnorm (u : ℝ) : ‖hilbertDifference f u t * fourierPhase ω u‖ ≤
      (‖f (u + t)‖ + ‖f (u - t)‖) / D := by
    rw [norm_mul, norm_fourierPhase, mul_one, hilbertDifference, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact (div_le_div_of_nonneg_right (norm_sub_le _ _) ht0.le).trans
      (div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hD ht)
  have hShift (v : ℝ) : Integrable (fun u => f (u + v)) :=
    (measurePreserving_add_right volume v).integrable_comp_of_integrable hf
  have hInt : IntervalIntegrable
      (fun u => ‖hilbertDifference f u t * fourierPhase ω u‖) volume (-R) R := by
    have hf' : Integrable (hilbertDifference f · t) := ((hShift t).sub (hShift (-t))).div_const _
    simpa only [norm_mul, norm_fourierPhase, mul_one] using
      (hf'.norm.intervalIntegrable (a := -R) (b := R))
  have hAbs (v : ℝ) : (∫ u in -R..R, ‖f (u + v)‖) ≤ ∫ u, ‖f u‖ := by
    rw [intervalIntegral.integral_comp_add_right (fun u => ‖f u‖) v,
      intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _)
  calc
    ‖hilbertWindowIntegral f ω R t‖ ≤ ∫ u in -R..R, ‖hilbertDifference f u t * fourierPhase ω u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hR'
    _ ≤ ∫ u in -R..R, (‖f (u + t)‖ + ‖f (u - t)‖) / D := by
      have ht' : IntervalIntegrable (fun u => ‖f (u - t)‖) volume (-R) R :=
        (hShift (-t)).norm.intervalIntegrable
      exact intervalIntegral.integral_mono_on hR' hInt
        (((hShift t).norm.intervalIntegrable.add ht').div_const _) (fun u _ => hnorm u)
    _ ≤ _ := by
      simp only [sub_eq_add_neg]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((hShift t).norm.intervalIntegrable) ((hShift (-t)).norm.intervalIntegrable)]
      apply div_le_div_of_nonneg_right _ hD.le
      linarith [hAbs t, hAbs (-t)]

/-- The outer strip of the Fourier window makes a vanishing contribution as its radius grows. -/
private lemma tendsto_integral_hilbertWindow_outer {f : ℝ → ℂ} (hf : Integrable f)
    {B : ℝ} (hB : 0 < B) (ω : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in R - B..R + B, hilbertWindowIntegral f ω R t) atTop (𝓝 0) := by
  let M := ∫ u, ‖f u‖
  have haux : Tendsto (fun R : ℝ => (2 * M * (2 * B)) / (R - B)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, id_eq, ← sub_eq_add_neg] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_add_const_right atTop (-B)
        tendsto_id)).const_mul (2 * M * (2 * B))
  refine squeeze_zero_norm' ?_ haux
  filter_upwards [eventually_gt_atTop B] with R hR
  have hle : R - B ≤ R + B := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := R - B) (b := R + B) (f := hilbertWindowIntegral f ω R)
    (fun t ht => norm_hilbertWindowIntegral_le hf (hB.le.trans hR.le) (sub_pos.mpr hR)
      (by rw [uIoc_of_le hle] at ht; exact ht.1.le) ω)
  rw [show (R + B) - (R - B) = 2 * B by ring, abs_of_nonneg (by positivity)] at h
  convert h using 1
  dsimp only [M]
  ring

/-- The sine integral at frequency `ω` tends to `sign(ω)π/2`. -/
private lemma tendsto_integral_sin_frequency_div (ω : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in 0..R, Real.sin (ω * t) / t) atTop
      (𝓝 (Real.sign ω * (π / 2))) := by
  rcases lt_trichotomy ω 0 with hω | rfl | hω
  · have hs := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (neg_pos.mpr hω)).neg
    convert hs using 1
    · funext R
      rw [← intervalIntegral.integral_neg]
      simp only [neg_mul, Real.sin_neg, neg_div, neg_neg]
    · rw [Real.sign_of_neg hω, neg_one_mul]
  · simp
  · simpa only [Real.sign_of_pos hω, one_mul] using
      (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hω)

/-- The window integrand is interval-integrable by its uniform symmetric-difference bound. -/
private lemma intervalIntegrable_hilbertWindowIntegral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ u : ℝ, ‖deriv f u‖ ≤ K)
    {R x : ℝ} (hR0 : 0 ≤ R) (p q : ℝ) :
    IntervalIntegrable (hilbertWindowIntegral f x R) volume p q := by
  have hmeas : AEStronglyMeasurable (fun t => hilbertWindowIntegral f x R t) volume := by
    rw [show (fun t => hilbertWindowIntegral f x R t) =
      fun t => ∫ u in Ioc (-R) R, hilbertDifference f u t * fourierPhase x u from funext fun _ =>
        intervalIntegral.integral_of_le (by linarith)]
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ =>
        hilbertDifference f p.1 p.2 * fourierPhase x p.1) :=
      ((measurable_hilbertDifference hf.continuous.measurable).mul
        ((continuous_fourierPhase x).measurable.comp measurable_fst)).stronglyMeasurable
    exact (hmeas.integral_prod_left' (μ := volume.restrict (Ioc (-R) R))).aestronglyMeasurable
  have hbounded (t : ℝ) : ‖hilbertWindowIntegral f x R t‖ ≤ 4 * K * R := by
    unfold hilbertWindowIntegral
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * K)
      (a := -R) (b := R) (f := fun u => hilbertDifference f u t * fourierPhase x u) (by
        intro u _
        rw [norm_mul, norm_fourierPhase, mul_one]
        exact norm_hilbertDifference_le (hf.differentiable one_ne_zero) hK hD u t)
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  have hi : IntegrableOn (hilbertWindowIntegral f x R) (uIoc p q) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas (ae_of_all _ hbounded)
  exact ⟨hi.mono_set Ioc_subset_uIoc, hi.mono_set Ioc_subset_uIoc'⟩

/-- DLMF 1.14.46: for `f` continuously differentiable with compact support,
`(2π)^{-1/2} ∫ ℋ(f)(u) e^{iux} du = -i (sign x) 𝓕(f)(x)`, with `𝓕` as in 1.14.1 (the integral
taken as `lim_{R→∞} ∫_{-R}^{R}`, since `ℋf` decays only like `1/u`). -/
@[dlmf 1.14.E46]
theorem tendsto_fourier_hilbertTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (x : ℝ) :
    Tendsto (fun R : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ u in -R..R, hilbertTransform f u * cexp (I * u * x)) atTop
      (𝓝 (-I * (Real.sign x : ℂ) * fourierTransform f x)) := by
  obtain ⟨B, hB0, hB⟩ := exists_zero_outside_abs_of_hasCompactSupport hc
  obtain ⟨K, hK, hD⟩ := exists_norm_deriv_le_of_hasCompactSupport hf hc
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  let F : ℂ := ∫ u, f u * fourierPhase x u
  let N : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  have hsine := (tendsto_integral_sin_frequency_div x).comp
    (tendsto_atTop_add_const_right atTop (-B) tendsto_id)
  have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hsine
  have hor := tendsto_integral_hilbertWindow_outer hfi hB0 x
  have hcombined := (hcast.const_mul (-2 * I * F)).add hor
  have h := hcombined.const_mul (N * (π⁻¹ : ℂ))
  have hlim : (N * (π⁻¹ : ℂ)) * ((-2 * I * F) * ((Real.sign x * (π / 2) : ℝ) : ℂ) + 0) =
      -I * (Real.sign x : ℂ) * fourierTransform f x := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold fourierTransform
    change _ = -I * (Real.sign x : ℂ) * (N * F)
    push_cast
    field_simp [hπ]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop B] with R hR
  have hR0 : 0 ≤ R := hB0.le.trans hR.le
  have hRa : 0 ≤ R - B := sub_nonneg.mpr hR.le
  have hRb : R - B ≤ R + B := by linarith
  have hsmall : (∫ t in 0..R - B, hilbertWindowIntegral f x R t) =
      (-2 * I * F) * ((∫ t in (0 : ℝ)..R - B, Real.sin (x * t) / t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hRa] at ht
    exact hilbertWindowIntegral_eq_of_abs_le hf.continuous hB hR0
      (by rw [abs_of_nonneg ht.1]; exact ht.2) x
  have hI := intervalIntegrable_hilbertWindowIntegral hf hK hD (x := x) hR0
  have hphase (u : ℝ) : cexp (I * ↑u * ↑x) = fourierPhase x u := by
    unfold fourierPhase
    congr 1
    ring
  simp_rw [hphase, integral_hilbert_fourier_eq_window hf hc hB0 hB hK hD hR0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (R - B)) (hI (R - B) (R + B)),
    hsmall]
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg, N, mul_assoc]


end DLMF.AlgebraicAnalytic
