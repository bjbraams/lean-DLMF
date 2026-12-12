/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Basic.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import DLMF.Struve.Representations.Poisson
import DLMF.Struve.Poisson
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Fourier evaluation of the Struve product integral

For orders with real parts greater than `-1/2`, the positive-axis Poisson representations
are sine transforms. The odd extensions of their weights have conjugate Hölder exponents
when the sum of the orders has positive real part. Fourier inversion of their convolution
then gives the product integral in DLMF 11.7.12 on this range. Its value is the zeroth
beta moment of the product of the Poisson weights.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Convolution ENNReal FourierTransform Real RealInnerProductSpace Topology

namespace DLMF.Struve

/-- Poisson weight on the open unit interval extended by zero. -/
private def positivePoissonWeight (ν : ℂ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun u => (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2))

/-- Odd extension of the Poisson weight from the positive half-line. -/
private def oddPoissonWeight (ν : ℂ) (u : ℝ) : ℂ :=
  positivePoissonWeight ν u - positivePoissonWeight ν (-u)

/-- The positive-side weight belongs to Lᵖ under the endpoint exponent condition. -/
private theorem memLp_positivePoissonWeight {ν : ℂ} {p : ℝ} (hp : 0 < p)
    (hν : -1 < p * (ν.re - 1 / 2)) :
    MemLp (positivePoissonWeight ν) (ENNReal.ofReal p) volume := by
  let w := positivePoissonWeight ν
  let a := p * (ν.re - 1 / 2) + 1 / 2
  have hw : Measurable w := by
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have ha : -1 / 2 < (a : ℂ).re := by rw [ofReal_re]; dsimp only [a]; linarith
  have hI : IntegrableOn (fun u : ℝ => ‖(1 - (u : ℂ) ^ 2) ^ ((a : ℂ) - 1 / 2)‖)
      (Ioo 0 1) := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegrable_poissonWeight ha)).norm
  have hR : IntegrableOn (fun u : ℝ => ‖w u‖ ^ p) (Ioo 0 1) := by
    refine hI.congr_fun (fun u hu => ?_) measurableSet_Ioo
    have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    change ‖(1 - (u : ℂ) ^ 2) ^ ((a : ℂ) - 1 / 2)‖ = ‖w u‖ ^ p
    rw [show w u = (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) from indicator_of_mem hu _,
      show 1 - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hpos, norm_cpow_eq_rpow_re_of_pos hpos,
      ← Real.rpow_mul hpos.le]
    congr 1
    simp only [sub_re, ofReal_re, div_ofNat_re, one_re, a]
    ring
  have hAll : Integrable (fun u : ℝ => ‖w u‖ ^ p) := by
    refine (hR.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu]
      change 0 = ‖w u‖ ^ p
      rw [show w u = 0 from indicator_of_notMem hu _, norm_zero, Real.zero_rpow hp.ne']
  have he := memLp_norm_rpow_iff (μ := volume) (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    hw.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  apply he.mp
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  exact hAll

/-- The odd Poisson weight belongs to Lᵖ under the endpoint exponent condition. -/
private theorem memLp_oddPoissonWeight {ν : ℂ} {p : ℝ} (hp : 0 < p)
    (hν : -1 < p * (ν.re - 1 / 2)) :
    MemLp (oddPoissonWeight ν) (ENNReal.ofReal p) volume := by
  have h := memLp_positivePoissonWeight hp hν
  exact h.sub (h.comp_measurePreserving (Measure.measurePreserving_neg volume))

/-- Integrability of the positive-side Poisson weight. -/
private theorem integrable_positivePoissonWeight {ν : ℂ} (hν : -1 / 2 < ν.re) :
    Integrable (positivePoissonWeight ν) := by
  have h := memLp_positivePoissonWeight (p := 1) (by norm_num) (by linarith :
    -1 < 1 * (ν.re - 1 / 2))
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using h

/-- Conjugate Hölder exponents satisfying both Poisson endpoint conditions exist. -/
private theorem exists_holderExponents {μ ν : ℂ} (hμ : -1 / 2 < μ.re) (hν : -1 / 2 < ν.re)
    (h : 0 < (μ + ν).re) :
    ∃ p q : ℝ, p.HolderConjugate q ∧ -1 < p * (μ.re - 1 / 2) ∧ -1 < q * (ν.re - 1 / 2) := by
  have hsum : 0 < μ.re + ν.re := by simpa only [add_re] using h
  have hlt : max 0 (1 / 2 - μ.re) < min 1 (1 / 2 + ν.re) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hlt
  have hr₀ : 0 < r := (le_max_left _ _).trans_lt hr₁
  have hr1 : r < 1 := hr₂.trans_le (min_le_left _ _)
  have hs : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨r⁻¹, (1 - r)⁻¹, ⟨?_, inv_pos.mpr hr₀, inv_pos.mpr hs⟩, ?_, ?_⟩
  · simp only [inv_inv, inv_one]; ring
  · rw [← div_eq_inv_mul, lt_div_iff₀ hr₀]
    linarith [(le_max_right 0 (1 / 2 - μ.re)).trans_lt hr₁]
  · rw [← div_eq_inv_mul, lt_div_iff₀ hs]
    linarith [hr₂.trans_le (min_le_right 1 (1 / 2 + ν.re))]

/-- The convolution of the two functions is continuous at zero under the Hölder hypotheses. -/
private theorem continuousAt_mul_convolution_zero {f g : ℝ → ℂ} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hf : MemLp f p volume) (hg : MemLp g q volume)
    (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    ContinuousAt (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) 0 := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let w (a : ℝ) (u : ℝ) := g (u + a) - g u
  have hT := hg.tendsto_eLpNorm_comp_add_sub hq hq'
  have hE := ConvolutionExists.of_memLp_memLp L hf hg
  have hM (a : ℝ) : AEStronglyMeasurable (w a) volume :=
    (hg.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume a)).sub
      hg.aestronglyMeasurable
  have hD (a : ℝ) : (f ⋆[L] g) a - (f ⋆[L] g) 0 = (f ⋆[L] w a) 0 := by
    rw [convolution_def, convolution_def, convolution_def, ← integral_sub (hE a) (hE 0)]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [L, ContinuousLinearMap.mul_apply', w, zero_sub, sub_eq_add_neg a u, mul_sub]
      rw [add_comm a (-u)]
  have hK : ‖L‖ₑ * eLpNorm f p volume ≠ ∞ := by finiteness
  have hKlim := ENNReal.Tendsto.const_mul hT (Or.inr hK)
  rw [mul_zero] at hKlim
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKlim
    (fun _ => bot_le) (fun a => ?_)
  rw [eDist_eq_eNorm_sub, hD]
  simpa only [mul_assoc, w] using eNorm_convolution_le L hf.aestronglyMeasurable (hM a) 0

/-- Sine transform of the positive-side Poisson weight. -/
private def sinePoissonIntegral (ν : ℂ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * sin ((t : ℂ) * u)

/-- The Poisson sine transform is odd. -/
private theorem sinePoissonIntegral_neg (ν : ℂ) (t : ℝ) :
    sinePoissonIntegral ν (-t) = -sinePoissonIntegral ν t := by
  rw [sinePoissonIntegral, sinePoissonIntegral, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [ofReal_neg, neg_mul, sin_neg, mul_neg]

/-- Fourier transform of the odd weight in terms of its sine integral. -/
private theorem fourier_oddPoissonWeight {ν : ℂ} (hν : -1 / 2 < ν.re) (v : ℝ) :
    𝓕 (oddPoissonWeight ν) v = -2 * I * sinePoissonIntegral ν (2 * π * v) := by
  let w := positivePoissonWeight ν
  let k (u : ℝ) := exp (-((2 * π * v * u : ℝ) : ℂ) * I)
  have hk : Continuous k := by dsimp only [k]; fun_prop
  have hk₁ (u : ℝ) : ‖k u‖ = 1 := by
    simp only [k, norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero]
  have hw := integrable_positivePoissonWeight hν
  have hi {f : ℝ → ℂ} (hf : Integrable f) : Integrable (fun u => k u * f u) :=
    hf.norm.mono' (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun u => by
        change ‖k u * f u‖ ≤ ‖f u‖
        rw [norm_mul, hk₁, one_mul])
  have hwneg : Integrable (fun u => w (-u)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hw
  rw [Real.fourier_eq']
  have he (u : ℝ) : exp (((-2 * π * ⟪u, v⟫ : ℝ) : ℂ) * I) = k u := by
    simp only [Real.inner_apply, k, ofReal_mul, ofReal_neg, ofReal_ofNat]
    congr 1
    ring
  simp only [he, smul_eq_mul, oddPoissonWeight,
    ← show w = positivePoissonWeight ν from rfl, mul_sub]
  rw [integral_sub (hi hw) (hi hwneg)]
  have hneg : (∫ u : ℝ, k u * w (-u)) = ∫ u : ℝ, k (-u) * w u := by
    have H := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun u => k (-u) * w u)
    simpa only [neg_neg] using H
  have hi' : Integrable (fun u : ℝ => k (-u) * w u) :=
    hw.norm.mono' ((hk.comp continuous_neg).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun u => by rw [norm_mul, hk₁, one_mul])
  rw [hneg, ← integral_sub (hi hw) hi', sinePoissonIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  change (∫ u : ℝ, k u * w u - k (-u) * w u) = _
  have hmod (u : ℝ) : k u * w u - k (-u) * w u =
      (Ioo (0 : ℝ) 1).indicator (fun u => -2 * I *
        ((1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * sin ((2 * π * v : ℝ) * u))) u := by
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu, show w u = _ from indicator_of_mem hu _]
      simp only [k, Complex.sin, mul_neg, ofReal_neg, ofReal_mul]
      ring_nf
      rw [I_sq]
      ring
    · rw [indicator_of_notMem hu, show w u = 0 from indicator_of_notMem hu _, mul_zero, mul_zero,
        sub_zero]
  simp_rw [hmod]
  rw [integral_indicator measurableSet_Ioo]

/-- Normalization relating the weighted Struve function to the sine transform. -/
private def struveSineFactor (ν : ℂ) : ℂ :=
  2 * (1 / 2 : ℂ) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2))

/-- The Struve sine normalization is nonzero for admissible orders. -/
private theorem struveSineFactor_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) : struveSineFactor ν ≠ 0 := by
  unfold struveSineFactor
  refine div_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))) ?_
  exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity))
    (Gamma_ne_zero_of_re_pos (by simp only [add_re, div_ofNat_re, one_re]; linarith))

/-- The weighted Struve function equals a constant times the Poisson sine integral. -/
private theorem weighted_struveH_eq_sine {ν : ℂ} (hν : -1 / 2 < ν.re) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (-ν) * struveH ν t = struveSineFactor ν * sinePoissonIntegral ν t := by
  rw [struveH_integral hν (ofReal_mem_slitPlane.mpr ht), struveSineFactor, sinePoissonIntegral,
    show (t : ℂ) / 2 = ((t * (1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul, mul_cpow_ofReal_nonneg ht.le (by norm_num)]
  have he : (t : ℂ) ^ (-ν) * (t : ℂ) ^ ν = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), neg_add_cancel, cpow_zero]
  push_cast
  linear_combination (2 * (1 / 2 : ℂ) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) *
    (∫ u in (0 : ℝ)..1, (1 - (u : ℂ) ^ 2) ^ (ν - 1 / 2) * sin ((t : ℂ) * u))) * he

/-- Integrability on the positive half-line suffices for an even function. -/
private theorem integrable_even_of_Ioi {F : ℝ → ℂ} (hF : Function.Even F)
    (hi : IntegrableOn F (Ioi 0)) : Integrable F := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hi
  have he : F ∘ Neg.neg = F := funext hF
  rw [he, neg_preimage, neg_Ioi, neg_zero] at h
  rw [← integrableOn_univ, ← Iio_union_Ici, integrableOn_union]
  exact ⟨h, by rwa [integrableOn_Ici_iff_integrableOn_Ioi]⟩

/-- The integral of an even function is twice its positive half-line integral. -/
private theorem integral_even_eq_two_mul_Ioi {F : ℝ → ℂ} (hF : Function.Even F)
    (hi : Integrable F) : (∫ x : ℝ, F x) = 2 * ∫ x in Ioi (0 : ℝ), F x := by
  have he : (∫ x in Iic (0 : ℝ), F x) = ∫ x in Ioi (0 : ℝ), F x := by
    simpa only [show F ∘ Neg.neg = F from funext hF, ← Function.comp_def F Neg.neg,
      neg_zero] using integral_comp_neg_Iic (0 : ℝ) F
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic, he, two_mul]

/-- Evaluation of the integral of a product of odd Poisson weights. -/
private theorem integral_oddPoissonWeight_pair {μ ν : ℂ} (h : 0 < (μ + ν).re)
    (hi : Integrable (fun x => oddPoissonWeight μ x * oddPoissonWeight ν x)) :
    ∫ x : ℝ, oddPoissonWeight μ x * oddPoissonWeight ν x =
      2 * (Real.sqrt π * Gamma (μ + ν) / (2 * Gamma (μ + ν + 1 / 2))) := by
  have hodd (a : ℂ) (x : ℝ) : oddPoissonWeight a (-x) = -oddPoissonWeight a x := by
    simp only [oddPoissonWeight, neg_neg]
    ring
  have he : Function.Even (fun x => oddPoissonWeight μ x * oddPoissonWeight ν x) := by
    intro x
    simp only [hodd, neg_mul_neg]
  rw [integral_even_eq_two_mul_Ioi he hi]
  congr 1
  have hC : (∫ x in Ioi (0 : ℝ), oddPoissonWeight μ x * oddPoissonWeight ν x) =
      ∫ x in Ioo (0 : ℝ) 1, (1 - (x : ℂ) ^ 2) ^ ((μ + ν) - 1) := by
    have he : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
      inter_eq_right.mpr fun x hx => hx.1
    rw [← he, ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx₀ : 0 < x := hx
    have hn : -x ∉ Ioo (0 : ℝ) 1 := fun hh => (not_lt_of_ge (neg_nonpos.mpr hx₀.le)) hh.1
    simp only [oddPoissonWeight, positivePoissonWeight, indicator_of_notMem hn, sub_zero]
    by_cases hxx : x ∈ Ioo (0 : ℝ) 1
    · simp only [indicator_of_mem hxx]
      have hn : 1 - (x : ℂ) ^ 2 ≠ 0 := by
        have hx₁ := hxx.2
        exact_mod_cast (show 1 - x ^ 2 ≠ 0 by nlinarith)
      rw [← cpow_add _ _ hn]
      congr 1
      ring
    · simp only [indicator_of_notMem hxx, mul_zero]
  rw [hC, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hs : -1 / 2 < (μ + ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hm := integral_poissonWeight_mul_pow hs 0
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Gamma_one_half_eq_sqrt] at hm
  rw [show μ + ν - 1 / 2 - 1 / 2 = μ + ν - 1 by ring,
    show μ + ν - 1 / 2 + 1 / 2 = μ + ν by ring, add_comm (1 / 2 : ℂ)] at hm
  exact hm

/-- For `Re μ, Re ν > -1/2` and `Re(μ + ν) > 0`, Fourier convolution evaluates the
integrable Struve product on the positive axis. -/
theorem integral_struveH_product_of_integrable {μ ν : ℂ} (hμ : -1 / 2 < μ.re)
    (hν : -1 / 2 < ν.re) (h : 0 < (μ + ν).re)
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t =
      Real.sqrt π * Gamma (μ + ν) /
        (2 ^ (μ + ν) * Gamma (μ + ν + 1 / 2) * Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2)) := by
  let f := oddPoissonWeight μ
  let g := oddPoissonWeight ν
  let F (t : ℝ) := (t : ℂ) ^ (-μ - ν) * struveH μ t * struveH ν t
  let T (v : ℝ) := (𝓕 f v) * (𝓕 g v)
  let C := struveSineFactor μ * struveSineFactor ν
  let L := ContinuousLinearMap.mul ℂ ℂ
  let W := (f ⋆[L] g)
  have hC : C ≠ 0 := mul_ne_zero (struveSineFactor_ne_zero hμ) (struveSineFactor_ne_zero hν)
  have hr : 0 < (2 * π : ℝ) := by positivity
  have hf : Integrable f := by
    have h := memLp_oddPoissonWeight (p := 1) (by norm_num) (by linarith :
      -1 < 1 * (μ.re - 1 / 2))
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using h
  have hg : Integrable g := by
    have h := memLp_oddPoissonWeight (p := 1) (by norm_num) (by linarith :
      -1 < 1 * (ν.re - 1 / 2))
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using h
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_holderExponents hμ hν h
  let : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hfp : MemLp f (ENNReal.ofReal p) volume := memLp_oddPoissonWeight hpq.pos hp
  have hgq : MemLp g (ENNReal.ofReal q) volume := memLp_oddPoissonWeight hpq.symm.pos hq
  have hWc : ContinuousAt W 0 := continuousAt_mul_convolution_zero hfp hgq
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le)
    ENNReal.ofReal_ne_top
  have hWi : Integrable W := hf.integrable_convolution L hg
  have hTF (v : ℝ) (hv : 0 < v) : T v = (-4 / C) * F (2 * π * v) := by
    have hz : 0 < 2 * π * v := mul_pos hr hv
    have hF : F (2 * π * v) =
        ((2 * π * v : ℝ) : ℂ) ^ (-μ) * struveH μ (2 * π * v : ℝ) *
          (((2 * π * v : ℝ) : ℂ) ^ (-ν) * struveH ν (2 * π * v : ℝ)) := by
      unfold F
      rw [sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.mpr hz.ne')]
      ring
    rw [hF, weighted_struveH_eq_sine hμ hz, weighted_struveH_eq_sine hν hz]
    simp only [T, f, g, fourier_oddPoissonWeight hμ, fourier_oddPoissonWeight hν]
    field_simp [hC]
    unfold C
    ring_nf
    rw [I_sq]
    ring
  have hTV : Function.Even T := by
    intro v
    simp only [T, f, g, fourier_oddPoissonWeight hμ, fourier_oddPoissonWeight hν, mul_neg,
      sinePoissonIntegral_neg]
    ring
  have hsc : IntegrableOn (fun v => F (2 * π * v)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff F 0 hr).mpr (by simpa only [mul_zero] using hi)
  have hTis : IntegrableOn (fun v => (-4 / C) * F (2 * π * v)) (Ioi 0) := hsc.const_mul _
  have hTi : IntegrableOn T (Ioi 0) :=
    hTis.congr_fun (fun v hv => (hTF v hv).symm) measurableSet_Ioi
  have hTi' := integrable_even_of_Ioi hTV hTi
  have hFourier : 𝓕 W = T := funext (Real.fourier_mul_convolution_eq hf hg)
  have hInv := hWi.fourierInv_fourier_eq (hFourier ▸ hTi') hWc
  rw [hFourier, Real.fourierInv_eq'] at hInv
  simp only [inner_zero_right, mul_zero, ofReal_zero, zero_mul, exp_zero, one_smul] at hInv
  have hS : (∫ v in Ioi (0 : ℝ), T v) = (-4 / C) * ((2 * π : ℝ)⁻¹ : ℝ) *
      ∫ t in Ioi (0 : ℝ), F t := by
    calc
      _ = ∫ v in Ioi (0 : ℝ), (-4 / C) * F (2 * π * v) :=
        setIntegral_congr_fun measurableSet_Ioi hTF
      _ = _ := by
        rw [MeasureTheory.integral_const_mul, integral_comp_mul_left_Ioi F 0 hr,
          mul_zero, Complex.real_smul, mul_assoc]
  have hW : W 0 = -2 * (Real.sqrt π * Gamma (μ + ν) / (2 * Gamma (μ + ν + 1 / 2))) := by
    have hw (x : ℝ) : g (-x) = -g x := by simp [g, oddPoissonWeight]
    have hh := ConvolutionExists.of_memLp_memLp L hfp hgq 0
    change Integrable (fun x => f x * g (0 - x)) at hh
    simp only [zero_sub, hw, mul_neg] at hh
    simp only [W, convolution_def, L, ContinuousLinearMap.mul_apply', zero_sub, hw, mul_neg,
      integral_neg]
    rw [show (∫ x : ℝ, f x * g x) = _ from
      integral_oddPoissonWeight_pair h (integrable_neg_iff.mp hh)]
    ring
  rw [integral_even_eq_two_mul_Ioi hTV hTi', hS, hW] at hInv
  let B := Real.sqrt π * Gamma (μ + ν) / (2 * Gamma (μ + ν + 1 / 2))
  have hvalue : (∫ t in Ioi (0 : ℝ), F t) = (π : ℂ) / 2 * C * B := by
    change 2 * (-4 / C * (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), F t) = -2 * B at hInv
    simp only [ofReal_inv, ofReal_mul, ofReal_ofNat] at hInv
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hC, hπ] at hInv ⊢
    linear_combination (-1 / 2 : ℂ) * hInv
  change (∫ t in Ioi (0 : ℝ), F t) = _
  rw [hvalue]
  dsimp only [B]
  have hB : ((1 / 2 : ℂ) ^ μ * (1 / 2 : ℂ) ^ ν) = ((2 : ℂ) ^ (μ + ν))⁻¹ := by
    rw [← cpow_add _ _ (by norm_num), one_div,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from (ofReal_ofNat _).symm,
      inv_cpow_ofReal_nonneg (by norm_num)]
  have hπ : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  unfold C struveSineFactor
  rw [show (2 * (1 / 2 : ℂ) ^ μ / (Real.sqrt π * Gamma (μ + 1 / 2))) *
      (2 * (1 / 2 : ℂ) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2))) =
      4 * ((1 / 2 : ℂ) ^ μ * (1 / 2 : ℂ) ^ ν) /
        ((Real.sqrt π : ℂ) ^ 2 * Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2)) by ring,
    hB, hπ]
  have hπ₀ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [div_eq_mul_inv, mul_inv]
  have hgμ : Gamma (μ + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hgν : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re]; linarith)
  have hgS : Gamma (μ + ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re] at *; linarith)
  have h2 : (2 : ℂ) ^ (μ + ν) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  field_simp [hπ₀, hgμ, hgν, hgS, h2]
  ring

end DLMF.Struve
