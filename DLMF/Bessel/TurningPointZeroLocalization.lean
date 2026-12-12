/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.FourierBessel
public import DLMF.Airy.Zeros.RealAndAi
import DLMF.Airy.Basic.ModulusPhase
import DLMF.Airy.Basic.Properties
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Bessel.DiniZeros
import DLMF.Bessel.OrderAndZeroProperties
import DLMF.Bessel.PositiveZeroSequence
import DLMF.Bessel.SturmZeros
import DLMF.Bessel.TransitionScaleContour
import DLMFMathlib.Analysis.Complex.RealZeroCounting
import DLMFMathlib.Order.Set.NthLeast
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Fixed-index zero localization at the Bessel transition

The complex Airy approximation transfers the number of zeros in each bounded
positive shift interval. All the zeros in the counting disks are real and
simple. The first Bessel zero lies beyond the order, so the positive shifts
inherit the original zero indexing.
-/

public noncomputable section

open Complex Filter Metric Set
open scoped Real Topology

namespace DLMF.Bessel.TransitionScale

/-- Every positive zero of Bessel J exceeds its positive order. -/
private theorem lt_of_besselJ_eq_zero {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x)
    (hJ : besselJ ν x = 0) : ν < x := by
  obtain ⟨d, hmono, _, _, hfirst, hcomplete⟩ :=
    DLMF.Bessel.exists_strictMono_deriv_besselJ_positive_zeros hν
  obtain ⟨u, hu, huz⟩ := DLMF.Bessel.exists_deriv_besselJ_zero_Ioo_of_eq_zero hν hx hJ
  obtain ⟨k, hk⟩ := (hcomplete u).mp ⟨hu.1, huz⟩
  have hlt : ν < d k := lt_of_lt_of_le hfirst (hmono.monotone (Nat.zero_le k))
  exact lt_trans hlt (hk ▸ hu.2)

/-- Count positive real zeros in a disk by the corresponding open interval. -/
private theorem ncard_ball_eq_ncard_Ioo_of_positiveZeros {f : ℂ → ℂ} {R : ℝ}
    (hpos : ∀ z ∈ ball (0 : ℂ) R, f z = 0 → z.im = 0 ∧ 0 < z.re) :
    {z ∈ ball (0 : ℂ) R | f z = 0}.ncard = {x : ℝ | x ∈ Ioo 0 R ∧ f x = 0}.ncard := by
  let S := {x : ℝ | x ∈ Ioo 0 R ∧ f x = 0}
  have hS : {z ∈ ball (0 : ℂ) R | f z = 0} = Complex.ofReal '' S := by
    ext z
    constructor
    · rintro ⟨hz, hzero⟩
      obtain ⟨him, hre⟩ := hpos z hz hzero
      have hR : z.re < R := (re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      exact ⟨z.re, ⟨⟨hre, hR⟩, he.symm ▸ hzero⟩, he⟩
    · rintro ⟨x, ⟨hx, hzero⟩, rfl⟩
      exact ⟨by simpa only [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx.1.le] using hx.2,
        hzero⟩
  rw [hS, Set.ncard_image_of_injective _ Complex.ofReal_injective]

/-- Bessel J in the cubic turning-point scaling with Airy normalization. -/
private def scaledBesselJ (m : ℝ) (z : ℂ) : ℂ :=
  (m / (2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + z * m)

/-- The Airy function with the argument rescaled for the Bessel transition. -/
@[expose] def scaledAiryAi (z : ℂ) : ℂ :=
  DLMF.Airy.airyAi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * z)

/-- The Airy comparison is entire in the shift. -/
theorem analyticOnNhd_scaledAiryAi : AnalyticOnNhd ℂ scaledAiryAi univ := by
  intro z _
  exact (DLMF.Airy.differentiable_airyAi.analyticAt _).comp (by fun_prop)

/-- The scaled Airy function does not vanish at zero. -/
private theorem scaledAiryAi_zero_ne : scaledAiryAi 0 ≠ 0 := by
  simp only [scaledAiryAi, mul_zero]
  intro hz
  have hp := (DLMF.Airy.airyAi_complex_zeros_real hz).2
  simp only [zero_re, lt_irrefl] at hp

/-- Every zero of the scaled Airy function is real and strictly positive. -/
private theorem scaledAiryAi_zero_pos {z : ℂ} (hz : scaledAiryAi z = 0) :
    z.im = 0 ∧ 0 < z.re := by
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  change DLMF.Airy.airyAi (-(c : ℂ) * z) = 0 at hz
  obtain ⟨him, hre⟩ := DLMF.Airy.airyAi_complex_zeros_real hz
  rw [← ofReal_neg, im_ofReal_mul, mul_eq_zero] at him
  rw [← ofReal_neg, re_ofReal_mul] at hre
  exact ⟨him.resolve_left (neg_ne_zero.mpr hc.ne'),
    pos_of_mul_neg_right hre (neg_nonpos.mpr hc.le)⟩

/-- The derivative of the Airy comparison includes the argument scale. -/
theorem hasDerivAt_scaledAiryAi (z : ℂ) :
    let c : ℝ := 2 ^ (1 / 3 : ℝ)
    HasDerivAt scaledAiryAi (DLMF.Airy.airyAiDeriv (-(c : ℂ) * z) * -(c : ℂ)) z := by
  intro c
  have hd := (DLMF.Airy.hasDerivAt_airyAi (-(c : ℂ) * z)).comp z
    ((hasDerivAt_id z).const_mul (-(c : ℂ)))
  simpa only [Function.comp_def, scaledAiryAi, id_eq, mul_one, c] using! hd

/-- The zeros of the scaled Airy comparison remain simple. -/
theorem scaledAiryAi_deriv_ne_zero {z : ℂ} (hz : scaledAiryAi z = 0) :
    deriv scaledAiryAi z ≠ 0 := by
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  let w := -(c : ℂ) * z
  rw [(hasDerivAt_scaledAiryAi z).deriv]
  refine mul_ne_zero ?_ (neg_ne_zero.mpr (ofReal_ne_zero.mpr hc.ne'))
  intro hD
  have hAi : DLMF.Airy.airyAi w = 0 := hz
  have hW := DLMF.Airy.wronskian_airyAi_airyBi w
  rw [hAi, hD, zero_mul, zero_mul, zero_sub, neg_zero] at hW
  exact (one_div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) hW.symm

/-- Uniform convergence of the rescaled Bessel function to the Airy model. -/
private theorem scaledBesselJ_tendstoUniformlyOn (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn scaledBesselJ scaledAiryAi atTop (sphere (0 : ℂ) R) := by
  obtain ⟨C, M, _, hM, hbound⟩ := exists_norm_besselJ_cubicOrder_sub_airy_le hR
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  have h0 : Tendsto (fun m : ℝ => (C / c) * m⁻¹ ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero] using
      (tendsto_inv_atTop_zero.pow 2).const_mul (C / c)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop M, h0.eventually (Iio_mem_nhds hε)] with m hm hεm
  intro z hz
  have hm0 := hM.trans_le hm
  have hn := mem_sphere_zero_iff_norm.mp hz
  have h := hbound m hm z hn.le
  let J := besselJ ((m : ℂ) ^ 3) ((m : ℂ) ^ 3 + z * m)
  have hE : scaledBesselJ m z - scaledAiryAi z =
      (m / c : ℝ) * (J - (c / m : ℝ) * scaledAiryAi z) := by
    change (↑(m / c) : ℂ) * J - scaledAiryAi z =
      (↑(m / c) : ℂ) * (J - (↑(c / m) : ℂ) * scaledAiryAi z)
    push_cast
    field_simp [ofReal_ne_zero.mpr hc.ne', ofReal_ne_zero.mpr hm0.ne']
  rw [dist_eq_norm, norm_sub_rev, hE, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have he : (m / c) * (C / m ^ 3) = (C / c) * m⁻¹ ^ (2 : ℕ) := by
    field_simp [hm0.ne', hc.ne']
  exact ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ m / c)).trans_eq he).trans_lt hεm

/-- Eventual agreement of the zero counts in the turning-point scaling. -/
private theorem scaledBesselJ_eventually_count {R : ℝ} (hR : 0 < R)
    (hRne : scaledAiryAi R ≠ 0) :
    ∀ᶠ m : ℝ in atTop, {x : ℝ | x ∈ Ioo 0 R ∧ scaledBesselJ m x = 0}.ncard =
      {x : ℝ | x ∈ Ioo 0 R ∧ scaledAiryAi x = 0}.ncard := by
  have hslit (m : ℝ) (hm : max 1 (R + 1) ≤ m) (z : ℂ)
      (hz : z ∈ closedBall (0 : ℂ) R) : 0 < (((m : ℂ) ^ 3) + z * m).re := by
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hmR : R + 1 ≤ m := (le_max_right _ _).trans hm
    have hn := mem_closedBall_zero_iff.mp hz
    have hr : -R ≤ z.re := by linarith [abs_re_le_norm z, neg_abs_le z.re]
    have hmp := zero_lt_one.trans_le hm1
    have hR2 : 0 < m ^ 2 - R := by nlinarith [mul_nonneg hmp.le (sub_nonneg.mpr hm1)]
    rw [add_re, ← ofReal_pow, ofReal_re, re_mul_ofReal]
    nlinarith only [mul_pos hmp hR2, mul_le_mul_of_nonneg_right hr hmp.le]
  have hFan (m : ℝ) (hm : max 1 (R + 1) ≤ m) :
      AnalyticOnNhd ℂ (scaledBesselJ m) (closedBall 0 R) := by
    intro z hz
    have hu : AnalyticAt ℂ (fun w : ℂ => (m : ℂ) ^ 3 + w * m) z := by fun_prop
    have hj := (Complex.analyticAt_besselJ ((m : ℂ) ^ 3)
      (Or.inl (hslit m hm z hz))).comp (f := fun w : ℂ => (m : ℂ) ^ 3 + w * m) hu
    exact analyticAt_const.mul hj
  have hbd (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : scaledAiryAi z ≠ 0 := by
    intro he
    obtain ⟨him, hre⟩ := scaledAiryAi_zero_pos he
    have hreal : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    have hn := mem_sphere_zero_iff_norm.mp hz
    rw [← hreal, norm_real, Real.norm_of_nonneg hre.le] at hn
    rw [← hreal, hn] at he
    exact hRne he
  have hFan_ev : ∀ᶠ m : ℝ in atTop, AnalyticOnNhd ℂ (scaledBesselJ m) (closedBall 0 R) :=
    (eventually_ge_atTop _).mono fun m hm => hFan m hm
  have hcount := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (analyticOnNhd_scaledAiryAi.mono (subset_univ _)) hFan_ev
    (scaledBesselJ_tendstoUniformlyOn R hR.le) hbd
  filter_upwards [hcount, eventually_ge_atTop (max 1 (R + 1))] with m hcount hm
  have hm0 := zero_lt_one.trans_le ((le_max_left _ _).trans hm)
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  let U (z : ℂ) := (m : ℂ) ^ 3 + z * m
  have hmul : (↑(m / c) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (div_ne_zero hm0.ne' hc.ne')
  have hzero (z : ℂ) (hz : scaledBesselJ m z = 0) : besselJ ((m : ℂ) ^ 3) (U z) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hmul
  have hpos (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) (hZ : scaledBesselJ m z = 0) :
      z.im = 0 ∧ 0 < z.re := by
    have hJ : besselJ (↑(m ^ 3 : ℝ) : ℂ) (U z) = 0 := by
      simpa only [ofReal_pow] using hzero z hZ
    have hUi := besselJ_im_eq_zero_of_eq_zero
      (by linarith [pow_pos hm0 3] : -1 < m ^ 3) hJ
    have hUr := hslit m hm z (ball_subset_closedBall hz)
    have hE : (↑(U z).re : ℂ) = U z := Complex.ext (by simp) (by simp [hUi])
    have hlt : m ^ 3 < (U z).re :=
      lt_of_besselJ_eq_zero (pow_pos hm0 3) hUr (by simpa only [hE] using hJ)
    have hre : (U z).re = m ^ 3 + z.re * m := by
      simp only [U, add_re, ← ofReal_pow, ofReal_re, re_mul_ofReal]
    have him : (U z).im = z.im * m := by
      simp only [U, add_im, ← ofReal_pow, ofReal_im, zero_add, im_mul_ofReal]
    rw [hre] at hlt
    rw [him, mul_eq_zero] at hUi
    exact ⟨hUi.resolve_right hm0.ne', pos_of_mul_pos_left (by linarith) hm0.le⟩
  have hsimple (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) (hZ : scaledBesselJ m z = 0) :
      deriv (scaledBesselJ m) z ≠ 0 := by
    have hs : U z ∈ slitPlane := Or.inl (hslit m hm z (ball_subset_closedBall hz))
    have hj : deriv (besselJ ((m : ℂ) ^ 3)) (U z) ≠ 0 := by
      intro hd
      have hW := wronskian_besselJ_besselY ((m : ℂ) ^ 3) hs
      rw [hzero z hZ, hd, zero_mul, zero_mul, sub_self] at hW
      exact (div_ne_zero two_ne_zero
        (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (slitPlane_ne_zero hs))) hW.symm
    have hU : HasDerivAt U (m : ℂ) z := by
      simpa only [U, id_eq, one_mul, add_zero, zero_add] using!
        (hasDerivAt_const z ((m : ℂ) ^ 3)).add ((hasDerivAt_id z).mul_const (m : ℂ))
    have hA := (Complex.analyticAt_besselJ ((m : ℂ) ^ 3) hs).differentiableAt.hasDerivAt
    have hD := (hA.comp z hU).const_mul (↑(m / c) : ℂ)
    have he : HasDerivAt (scaledBesselJ m)
        ((↑(m / c) : ℂ) * (deriv (besselJ ((m : ℂ) ^ 3)) (U z) * (m : ℂ))) z := hD
    rw [he.deriv]
    exact mul_ne_zero hmul (mul_ne_zero hj (ofReal_ne_zero.mpr hm0.ne'))
  rw [finsum_analyticOrderNatAt_ball_eq_ncard (hFan m hm) hsimple,
    finsum_analyticOrderNatAt_ball_eq_ncard (analyticOnNhd_scaledAiryAi.mono (subset_univ _))
      (fun z _ => scaledAiryAi_deriv_ne_zero),
    ncard_ball_eq_ncard_Ioo_of_positiveZeros hpos,
    ncard_ball_eq_ncard_Ioo_of_positiveZeros (fun _ _ => scaledAiryAi_zero_pos)] at hcount
  exact hcount

/-- Translate a scaled zero back to a zero of Bessel J. -/
private theorem scaledBesselJ_eq_zero_iff {m : ℝ} (hm : 0 < m) (x : ℝ) :
    scaledBesselJ m x = 0 ↔
      besselJ (↑(m ^ 3 : ℝ) : ℂ) (↑(m ^ 3 + x * m : ℝ) : ℂ) = 0 := by
  have hc : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  simp only [scaledBesselJ, ofReal_add, ofReal_pow, ofReal_mul, mul_eq_zero,
    ofReal_eq_zero, or_iff_right (div_ne_zero hm.ne' hc.ne')]

/-- Finiteness of the scaled Bessel zero set in the specified region. -/
private theorem scaledBesselJ_finite {m : ℝ} (hm : 0 < m) (R : ℝ) :
    {x : ℝ | x ∈ Ioo 0 R ∧ scaledBesselJ m x = 0}.Finite := by
  let f (x : ℝ) := m ^ 3 + x * m
  have hf : Function.Injective f := by
    intro x y he
    dsimp only [f] at he
    exact (mul_left_inj' hm.ne').mp (add_left_cancel he)
  refine Set.Finite.of_finite_image
    ((finite_setOf_besselJ_eq_zero_of_pos_le (m ^ 3) (f R)).subset ?_) hf.injOn
  rintro _ ⟨x, ⟨hx, hzero⟩, rfl⟩
  have hxp : 0 < x := hx.1
  refine ⟨by dsimp only [f]; positivity, (scaledBesselJ_eq_zero_iff hm x).mp hzero, ?_⟩
  dsimp only [f]
  gcongr
  exact hx.2.le

/-- The Airy comparison is real on the real axis. -/
theorem scaledAiryAi_ofReal (x : ℝ) :
    scaledAiryAi x =
      (DLMF.Airy.Real.airyAi (-((2 : ℝ) ^ (1 / 3 : ℝ)) * x) : ℂ) := by
  unfold scaledAiryAi DLMF.Airy.Real.airyAi
  rw [← ofReal_neg, ← ofReal_mul]
  refine Complex.ext (ofReal_re _).symm ?_
  rw [ofReal_im]
  exact DLMF.Airy.airyAi_ofReal_im _

/-- After centering at the order and dividing by its cube root, the nth positive
Bessel zero converges to the corresponding scaled negative Airy zero. -/
theorem tendsto_besselJ_fixed_zero_scaled (j : ℝ → ℕ → ℝ)
    (hj : ∀ ν : ℝ, 0 < ν → IsPositiveBesselZeroSequence ν (j ν)) (n : ℕ) :
    Tendsto (fun m : ℝ => (j (m ^ 3) n - m ^ 3) / m) atTop
      (𝓝 (-DLMF.Airy.airyAiZero (n + 1) / (2 : ℝ) ^ (1 / 3 : ℝ))) := by
  let c : ℝ := 2 ^ (1 / 3 : ℝ)
  let a := DLMF.Airy.airyAiZero (n + 1)
  let z := -a / c
  have hc : 0 < c := by positivity
  obtain ⟨ha, ha0, hacount⟩ := DLMF.Airy.airyAiZero_spec (by omega : 1 ≤ n + 1)
  have hz : 0 < z := div_pos (neg_pos.mpr ha) hc
  have he : -c * z = a := by dsimp only [z]; field_simp [hc.ne']
  have hz0 : scaledAiryAi z = 0 := by
    rw [scaledAiryAi_ofReal]
    change (↑(DLMF.Airy.Real.airyAi (-c * z)) : ℂ) = 0
    rw [he, ha0, ofReal_zero]
  let S := {x : ℝ | x ∈ Ioo 0 z ∧ scaledAiryAi x = 0}
  have hS : (fun x : ℝ => -c * x) '' S =
      {y : ℝ | a < y ∧ y < 0 ∧ DLMF.Airy.Real.airyAi y = 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hzero⟩, rfl⟩
      have h := mul_lt_mul_of_neg_left hx.2 (neg_lt_zero.mpr hc)
      rw [he] at h
      refine ⟨h, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx.1, ?_⟩
      rw [scaledAiryAi_ofReal, ofReal_eq_zero] at hzero
      exact hzero
    · rintro ⟨hy, hy0, hyZ⟩
      let x := -y / c
      have hx : 0 < x := div_pos (neg_pos.mpr hy0) hc
      have hxy : -c * x = y := by dsimp only [x]; field_simp [hc.ne']
      have hxz : x < z := by
        apply lt_of_not_ge
        intro h
        have h' := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le)
        rw [he, hxy] at h'
        exact hy.not_ge h'
      refine ⟨x, ⟨⟨hx, hxz⟩, ?_⟩, hxy⟩
      rw [scaledAiryAi_ofReal]
      change (↑(DLMF.Airy.Real.airyAi (-c * x)) : ℂ) = 0
      rw [hxy, hyZ, ofReal_zero]
  have hSc : S.ncard = n := by
    have hcInj : Function.Injective (fun x : ℝ => -c * x) :=
      fun _ _ h => (mul_right_inj' (neg_ne_zero.mpr hc.ne')).mp h
    have h := congrArg Set.ncard hS
    rw [Set.ncard_image_of_injective _ hcInj] at h
    exact h.trans (by simpa only [Nat.add_sub_cancel] using hacount)
  have hIsol : ∃ δ > 0, ∀ x : ℝ, |x - z| < δ → scaledAiryAi x = 0 → x = z := by
    have h := analyticOnNhd_scaledAiryAi.eventually_ne_zero_nhdsNE_of_preconnected
      isPreconnected_univ (mem_univ 0) scaledAiryAi_zero_ne (mem_univ (z : ℂ))
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨δ, hδ, fun x hx hx0 => ?_⟩
    by_contra hne
    have hmem : (x : ℂ) ∈ ball (z : ℂ) δ := by
      rwa [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hVsub ⟨hδV hmem, fun he => hne (ofReal_injective he)⟩ hx0
  let u (m : ℝ) (k : ℕ) := (j (m ^ 3) k - m ^ 3) / m
  have hU : ∀ᶠ m : ℝ in atTop, 0 < u m n ∧ scaledBesselJ m (u m n) = 0 ∧
      {x : ℝ | x ∈ Ioo 0 (u m n) ∧ scaledBesselJ m x = 0}.ncard = n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hJ := hj (m ^ 3) (pow_pos hm 3)
    have hpos (k : ℕ) : 0 < u m k :=
      div_pos (sub_pos.mpr (lt_of_besselJ_eq_zero (pow_pos hm 3) (hJ.pos k) (hJ.eq_zero k))) hm
    have hmono : StrictMono (u m) := by
      intro k l hkl
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hJ.1 hkl) _) hm
    have hArg (k : ℕ) : m ^ 3 + u m k * m = j (m ^ 3) k := by
      dsimp only [u]
      field_simp [hm.ne']
      ring
    have hZ (k : ℕ) : scaledBesselJ m (u m k) = 0 := by
      rw [scaledBesselJ_eq_zero_iff hm, hArg]
      exact hJ.eq_zero k
    refine ⟨hpos n, hZ n, ?_⟩
    have hset : {x : ℝ | x ∈ Ioo 0 (u m n) ∧ scaledBesselJ m x = 0} =
        range (u m) ∩ Iio (u m n) := by
      ext x
      constructor
      · rintro ⟨hx, hzero⟩
        have hxp : 0 < x := hx.1
        obtain ⟨k, hk⟩ := (hJ.2.2.2 (m ^ 3 + x * m)).mp
          ⟨by positivity, (scaledBesselJ_eq_zero_iff hm x).mp hzero⟩
        refine ⟨⟨k, ?_⟩, hx.2⟩
        dsimp only [u]
        rw [hk]
        field_simp [hm.ne']
        ring
      · rintro ⟨⟨k, rfl⟩, hlt⟩
        exact ⟨⟨hpos k, hlt⟩, hZ k⟩
    rw [hset, Set.ncard_def, hmono.encard_range_inter_Iio n]
    exact ENat.toNat_natCast n
  exact Filter.tendsto_of_eventually_ncard_Ioo_eq hz hz0
    (Complex.finite_setOf_Ioo_and_eq_zero analyticOnNhd_scaledAiryAi scaledAiryAi_zero_ne z)
    hSc hIsol ((eventually_gt_atTop (0 : ℝ)).mono fun _ hm _ => scaledBesselJ_finite hm _)
    (fun _ hr hne => scaledBesselJ_eventually_count hr hne) hU

end DLMF.Bessel.TransitionScale
