/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
public import Mathlib.Analysis.SpecialFunctions.Bessel
import DLMF.Confluent.KummerDecay
import DLMF.Bessel.Lommel
import DLMF.Bessel.Asymptotics
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.BasicProperties.Continuity
import DLMF.Confluent.Regularized
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Bessel.Basic.RegularizedSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Bounds for the Hankel kernels

Laplace bounds for powers and the bounds of the Hankel kernels.

## Main results

* `KummerIntegrals.exists_norm_besselJ_le`: `|J_ν(y)| ≤ C y^{re ν} (1+y)^{-re ν - 1/2}` on the
  positive axis.
* `KummerIntegrals.exists_norm_kernel_le`: the corresponding bound for the Hankel kernel.
* `KummerIntegrals.laplace_kernel`:
  `∫₀^∞ e^{-st} t^{ν/2} J_ν(2√(xt)) dt = x^{ν/2} s^{-ν-1} e^{-x/s}`.

-/

public section

open Complex Filter MeasureTheory FormalMultilinearSeries

open scoped Real Topology ENNReal

open DLMF.Hypergeometric

open DLMF.Bessel

noncomputable section

namespace DLMF.Confluent

section HankelKernel

/-! ### Hankel-kernel bounds and Laplace transform (used for 13.10.15, 13.23.11) -/

open Set Asymptotics

/-- `t^r e^{-st}` is integrable on `(0,∞)` for `r > -1`, `s > 0`. -/
theorem KummerIntegrals.integrableOn_rpow_exp {r s : ℝ} (hr : -1 < r) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-(s * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := s) hr one_pos hs
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

/-- `∫₀^∞ t^r e^{-st} dt = Γ(r+1) s^{-(r+1)}`. -/
theorem KummerIntegrals.integral_rpow_exp {r s : ℝ} (hr : -1 < r) (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, t ^ r * Real.exp (-(s * t)) = Real.Gamma (r + 1) * s ^ (-(r + 1)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := r + 1) (r := s) (by linarith) hs
  rw [add_sub_cancel_right] at h
  rw [h, one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  ring

/-- The Laplace integrand `t^r (1+t)^{-p} e^{-st}` is a.e. strongly measurable on `(0, ∞)`. -/
private lemma KummerIntegrals.aestronglyMeasurable_laplace_rpow (r p s : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := ht
  exact (((Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).mul
    (Real.continuousAt_rpow_const _ _
        (Or.inl (by simp only [Pi.add_apply, _root_.id]; linarith)) |>.comp
      (continuous_const.add continuous_id).continuousAt)).mul
    (Real.continuous_exp.comp (by fun_prop)).continuousAt).continuousWithinAt

/-- The case `p ≥ 0` of `KummerIntegrals.laplace_rpow_le`. -/
private lemma KummerIntegrals.laplace_rpow_le_of_nonneg {r p : ℝ} (hr : -1 < r) (hrp : -1 < r - p)
    (hp : 0 ≤ p) :
    ∃ C, ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t))) (Ioi 0) ∧
      ∫ t : ℝ in Ioi 0, t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
        C * (s ^ (p - r - 1) * (1 + s) ^ (-p)) := by
  have hmeas := KummerIntegrals.aestronglyMeasurable_laplace_rpow r p
  refine ⟨2 ^ p * max (Real.Gamma (r + 1)) (Real.Gamma (r - p + 1)), fun s hs => ?_⟩
  have hI1 := KummerIntegrals.integrableOn_rpow_exp hr hs
  have hI2 := KummerIntegrals.integrableOn_rpow_exp hrp hs
  have hle1 : ∀ t ∈ Ioi (0 : ℝ), t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
      t ^ r * Real.exp (-(s * t)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have : (1 + t) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h0 : 0 ≤ t ^ r * Real.exp (-(s * t)) := by positivity
    nlinarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + t) (-p),
      mul_nonneg (Real.rpow_nonneg ht0.le r) (Real.exp_pos (-(s * t))).le]
  have hle2 : ∀ t ∈ Ioi (0 : ℝ), t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
      t ^ (r - p) * Real.exp (-(s * t)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : (1 + t) ^ (-p) ≤ t ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    rw [show r - p = r + -p by ring, Real.rpow_add ht0]
    have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le r)
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + t) (-p)
    positivity
  have hInt : IntegrableOn (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t))) (Ioi 0) :=
    hI1.mono' (hmeas s) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hnn t ht)]; exact hle1 t ht)
  refine ⟨hInt, ?_⟩
  have hJ1 := setIntegral_mono_on hInt hI1 measurableSet_Ioi hle1
  have hJ2 := setIntegral_mono_on hInt hI2 measurableSet_Ioi hle2
  rw [KummerIntegrals.integral_rpow_exp hr hs] at hJ1
  rw [KummerIntegrals.integral_rpow_exp hrp hs] at hJ2
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < r - p + 1)
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp
  rcases le_or_gt 1 s with hs1 | hs1
  · -- `s ≥ 1`: use the first bound
    refine hJ1.trans ?_
    have e1 : s ^ (-(r + 1)) = s ^ (p - r - 1) * s ^ (-p) := by
      rw [← Real.rpow_add hs]; ring_nf
    have e2 : s ^ (-p) ≤ 2 ^ p * (1 + s) ^ (-p) := by
      have key : (1 + s) ^ p ≤ 2 ^ p * s ^ p :=
        (Real.rpow_le_rpow (by linarith) (by linarith) hp).trans_eq
          (Real.mul_rpow (by norm_num) hs.le)
      rw [Real.rpow_neg hs.le, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc (s ^ p)⁻¹ * (1 + s) ^ p ≤ (s ^ p)⁻¹ * (2 ^ p * s ^ p) := by gcongr
        _ = 2 ^ p := by field_simp
    rw [e1]
    calc Real.Gamma (r + 1) * (s ^ (p - r - 1) * s ^ (-p))
        ≤ max (Real.Gamma (r + 1)) (Real.Gamma (r - p + 1)) *
            (s ^ (p - r - 1) * (2 ^ p * (1 + s) ^ (-p))) := by
          gcongr
          · exact le_max_left _ _
      _ = _ := by ring
  · -- `s < 1`: use the second bound
    refine hJ2.trans ?_
    have e1 : s ^ (-(r - p + 1)) = s ^ (p - r - 1) := by ring_nf
    have e2 : 1 ≤ 2 ^ p * (1 + s) ^ (-p) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hp
    rw [e1]
    calc Real.Gamma (r - p + 1) * s ^ (p - r - 1)
        ≤ max (Real.Gamma (r + 1)) (Real.Gamma (r - p + 1)) *
            (s ^ (p - r - 1) * (2 ^ p * (1 + s) ^ (-p))) := by
          have hs0 : 0 ≤ s ^ (p - r - 1) := by positivity
          calc Real.Gamma (r - p + 1) * s ^ (p - r - 1)
              ≤ max (Real.Gamma (r + 1)) (Real.Gamma (r - p + 1)) * (s ^ (p - r - 1) * 1) := by
                rw [mul_one]; gcongr; exact le_max_right _ _
            _ ≤ _ := by gcongr
      _ = _ := by ring

/-- The case `p < 0` of `KummerIntegrals.laplace_rpow_le`. -/
private lemma KummerIntegrals.laplace_rpow_le_of_neg {r p : ℝ} (hr : -1 < r) (hp : p < 0) :
    ∃ C, ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t))) (Ioi 0) ∧
      ∫ t : ℝ in Ioi 0, t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
        C * (s ^ (p - r - 1) * (1 + s) ^ (-p)) := by
  have hmeas := KummerIntegrals.aestronglyMeasurable_laplace_rpow r p
  set q := -p with hq
  have hq0 : 0 < q := by linarith
  refine ⟨2 ^ q * (Real.Gamma (r + 1) + Real.Gamma (r + q + 1)), fun s hs => ?_⟩
  have hI1 := KummerIntegrals.integrableOn_rpow_exp hr hs
  have hI2 := KummerIntegrals.integrableOn_rpow_exp (r := r + q) (by linarith) hs
  have hle : ∀ t ∈ Ioi (0 : ℝ), t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
      2 ^ q * (t ^ r * Real.exp (-(s * t)) + t ^ (r + q) * Real.exp (-(s * t))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : (1 + t) ^ q ≤ 2 ^ q * (1 + t ^ q) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · calc (1 + t) ^ q ≤ 2 ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
          _ ≤ 2 ^ q * (1 + t ^ q) := le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg ht0.le q])
      · calc (1 + t) ^ q ≤ (2 * t) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0.le
          _ = 2 ^ q * t ^ q := Real.mul_rpow (by norm_num) ht0.le
          _ ≤ 2 ^ q * (1 + t ^ q) := by gcongr; linarith
    rw [show -p = q by rw [hq]]
    rw [Real.rpow_add ht0]
    have he := (Real.exp_pos (-(s * t))).le
    have htr := Real.rpow_nonneg ht0.le r
    calc t ^ r * (1 + t) ^ q * Real.exp (-(s * t))
        ≤ t ^ r * (2 ^ q * (1 + t ^ q)) * Real.exp (-(s * t)) := by gcongr
      _ = _ := by ring
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + t) (-p)
    positivity
  have hS : IntegrableOn (fun t : ℝ => 2 ^ q * (t ^ r * Real.exp (-(s * t)) +
      t ^ (r + q) * Real.exp (-(s * t)))) (Ioi 0) := (hI1.add hI2).const_mul (2 ^ q)
  have hInt : IntegrableOn (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t))) (Ioi 0) :=
    hS.mono' (hmeas s) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hnn t ht)]; exact hle t ht)
  refine ⟨hInt, ?_⟩
  have hJ := setIntegral_mono_on hInt hS measurableSet_Ioi hle
  rw [integral_const_mul, integral_add hI1 hI2, KummerIntegrals.integral_rpow_exp hr hs,
    KummerIntegrals.integral_rpow_exp (by linarith) hs] at hJ
  refine hJ.trans ?_
  have e1 : s ^ (-(r + 1)) ≤ s ^ (p - r - 1) * (1 + s) ^ (-p) := by
    rw [show p - r - 1 = -(r + 1) - q by rw [hq]; ring, ← hq, Real.rpow_sub hs, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le (by linarith) hq0.le) (by positivity)
  have e2 : s ^ (-(r + q + 1)) ≤ s ^ (p - r - 1) * (1 + s) ^ (-p) := by
    rw [show p - r - 1 = -(r + q + 1) by rw [hq]; ring, ← hq]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hq0.le)
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < r + q + 1)
  calc 2 ^ q * (Real.Gamma (r + 1) * s ^ (-(r + 1)) + Real.Gamma (r + q + 1) * s ^ (-(r + q + 1)))
      ≤ 2 ^ q * (Real.Gamma (r + 1) * (s ^ (p - r - 1) * (1 + s) ^ (-p)) +
          Real.Gamma (r + q + 1) * (s ^ (p - r - 1) * (1 + s) ^ (-p))) := by gcongr
    _ = _ := by ring

/-- `∫₀^∞ e^{-st} t^r (1+t)^{-p} dt ≤ C s^{p-r-1} (1+s)^{-p}` for `r > -1`, `r - p > -1`. -/
theorem KummerIntegrals.laplace_rpow_le {r p : ℝ} (hr : -1 < r) (hrp : -1 < r - p) :
    ∃ C, ∀ s : ℝ, 0 < s →
      IntegrableOn (fun t : ℝ => t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t))) (Ioi 0) ∧
      ∫ t : ℝ in Ioi 0, t ^ r * (1 + t) ^ (-p) * Real.exp (-(s * t)) ≤
        C * (s ^ (p - r - 1) * (1 + s) ^ (-p)) := by
  rcases le_or_gt 0 p with hp | hp
  · exact KummerIntegrals.laplace_rpow_le_of_nonneg hr hrp hp
  · exact KummerIntegrals.laplace_rpow_le_of_neg hr hp

/-- Two comparable positive quantities have comparable real powers. -/
theorem KummerIntegrals.rpow_le_of_le_mul {A B m M : ℝ} (hA : 0 < A) (hm : 0 < m) (h1 : m * A ≤ B)
    (h2 : B ≤ M * A) (u : ℝ) : B ^ u ≤ max (m ^ u) (M ^ u) * A ^ u := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) h1
  have hM : 0 < M := by
    by_contra h; push Not at h; nlinarith
  rcases le_or_gt 0 u with hu | hu
  · calc B ^ u ≤ (M * A) ^ u := Real.rpow_le_rpow hB.le h2 hu
      _ = M ^ u * A ^ u := Real.mul_rpow hM.le hA.le
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · calc B ^ u ≤ (m * A) ^ u := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hu.le
      _ = m ^ u * A ^ u := Real.mul_rpow hm.le hA.le
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- A function continuous on `[a₀,∞)` and `O(g)` at infinity, with `g` continuous and positive,
is bounded by a multiple of `g` on `[a₀,∞)`. -/
theorem KummerIntegrals.exists_bound_Ici {f : ℝ → ℂ} {g : ℝ → ℝ} (a₀ : ℝ)
    (hf : ContinuousOn f (Ici a₀))
    (hg : ContinuousOn g (Ici a₀)) (hgpos : ∀ t, a₀ ≤ t → 0 < g t) (h : f =O[atTop] g) :
    ∃ C, ∀ t, a₀ ≤ t → ‖f t‖ ≤ C * g t := by
  obtain ⟨C1, hC1⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC1
  have hq : ContinuousOn (fun t => ‖f t‖ / g t) (Icc a₀ (max T a₀)) :=
    (hf.norm.div hg fun t ht => (hgpos t ht).ne').mono (fun t ht => ht.1)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine ⟨max C1 K, fun t ht => ?_⟩
  have hg0 := hgpos t ht
  rcases le_or_gt t (max T a₀) with htT | htT
  · have h1 := hK t ⟨ht, htT⟩
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hg0.le), div_le_iff₀ hg0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg0.le)
  · have h1 := hT t (le_of_lt (lt_of_le_of_lt (le_max_left _ _) htT))
    rw [Real.norm_of_nonneg hg0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0.le)

/-- `‖cos w‖ ≤ e^{|Im w|}`. -/
theorem KummerIntegrals.norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp only [mul_re, neg_re, I_re, mul_zero, neg_im, I_im, mul_one,
      zero_sub, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  rw [norm_div, Complex.norm_two]
  have := norm_add_le (exp (w * I)) (exp (-w * I))
  linarith

/-- **Global bound for `J_ν` on the positive axis**: `|J_ν(y)| ≤ C y^{re ν} (1+y)^{-re ν - 1/2}`. -/
theorem KummerIntegrals.exists_norm_besselJ_le (ν : ℂ) :
    ∃ C, ∀ y : ℝ, 0 < y → ‖besselJ ν y‖ ≤ C * (y ^ ν.re * (1 + y) ^ (-(ν.re + 1 / 2))) := by
  set σ := ν.re
  obtain ⟨M, hM⟩ := exists_norm_besselJ_mul_le ν (c := 1) one_pos
  -- large `y`
  have hO : (fun y : ℝ => besselJ ν y) =O[atTop] fun y : ℝ => y ^ (-(1 / 2 : ℝ)) := by
    have h1 := besselJ_sub_cos_isBigO ν
    have h2 : (fun y : ℝ => (Real.sqrt (2 / (π * y)) : ℂ) * Complex.cos (y - ν * π / 2 - π / 4))
        =O[atTop] fun y : ℝ => y ^ (-(1 / 2 : ℝ)) := by
      refine IsBigO.of_bound (Real.sqrt (2 / π) * Real.exp |(ν * π / 2).im|) ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      have hc := KummerIntegrals.norm_cos_le ((y : ℂ) - ν * π / 2 - π / 4)
      have him : (((y : ℂ) - ν * π / 2 - π / 4)).im = -((ν * π / 2).im) := by
        simp
      rw [him, abs_neg] at hc
      have hs : Real.sqrt (2 / (π * y)) = Real.sqrt (2 / π) * y ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, div_mul_eq_div_div, Real.sqrt_div' _ hy.le]
        · ring
      rw [hs]
      calc Real.sqrt (2 / π) * y ^ (-(1 / 2 : ℝ)) * ‖Complex.cos (y - ν * π / 2 - π / 4)‖
          ≤ Real.sqrt (2 / π) * y ^ (-(1 / 2 : ℝ)) * Real.exp |(ν * π / 2).im| := by gcongr
        _ = _ := by ring
    have h3 : (fun y : ℝ => y ^ (-(3 / 2) : ℝ)) =O[atTop] fun y : ℝ => y ^ (-(1 / 2 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with y hy
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    exact ((h1.trans h3).add h2).congr_left fun y => by ring
  have hcont : ContinuousOn (fun y : ℝ => besselJ ν y) (Ici 1) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by simp only [mem_Ici] at hy; linarith
    have := continuousAt_besselJ_mul ν (c := 1) one_pos hy0
    simp only [ofReal_one, one_mul] at this
    exact this.continuousWithinAt
  obtain ⟨C2, hC2⟩ := KummerIntegrals.exists_bound_Ici 1 hcont
    (fun y hy => (Real.continuousAt_rpow_const _ _ (Or.inl (by
      simp only [mem_Ici] at hy; linarith))).continuousWithinAt)
    (fun y hy => by positivity) hO
  set u := -(σ + 1 / 2)
  refine ⟨max (M * 2 ^ |u|) (C2 * 2 ^ |u|), fun y hy => ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · have h1 := hM y ⟨hy, hy1⟩
    simp only [ofReal_one, one_mul] at h1
    have h2 : 1 ≤ 2 ^ |u| * (1 + y) ^ u := by
      rcases le_or_gt 0 u with hu | hu
      · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (abs_nonneg _))
          (Real.one_le_rpow (by linarith) hu)
      · rw [abs_of_neg hu]
        have : (2 : ℝ) ^ u ≤ (1 + y) ^ u := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          hu.le
        calc (1 : ℝ) = 2 ^ (-u) * 2 ^ u := by rw [← Real.rpow_add (by norm_num)]; simp
          _ ≤ _ := by gcongr
    have hM0 : 0 ≤ M := by
      have := (norm_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    calc ‖besselJ ν y‖ ≤ M * y ^ σ := h1
      _ ≤ M * y ^ σ * (2 ^ |u| * (1 + y) ^ u) := le_mul_of_one_le_right (by positivity) h2
      _ = (M * 2 ^ |u|) * (y ^ σ * (1 + y) ^ u) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h1 := hC2 y hy1.le
    have h2 : y ^ (-(1 / 2 : ℝ)) ≤ 2 ^ |u| * (y ^ σ * (1 + y) ^ u) := by
      have := KummerDecayBounds.rpow_le_one_add hy1.le u
      calc y ^ (-(1 / 2 : ℝ)) = y ^ σ * y ^ u := by
            rw [← Real.rpow_add hy]; congr 1; simp only [u]; ring
        _ ≤ y ^ σ * (2 ^ |u| * (1 + y) ^ u) := by gcongr
        _ = _ := by ring
    have hC20 : 0 ≤ C2 := by
      have := (norm_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (by positivity)
    calc ‖besselJ ν y‖ ≤ C2 * y ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ C2 * (2 ^ |u| * (y ^ σ * (1 + y) ^ u)) := by gcongr
      _ = (C2 * 2 ^ |u|) * (y ^ σ * (1 + y) ^ u) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

/-- `‖Γ(w+k)‖ Γ(re w) ≥ ‖Γ(w)‖ Γ(re w + k)` for `re w > 0`. -/
theorem KummerIntegrals.norm_Gamma_add_nat_ge {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    ‖Gamma w‖ * Real.Gamma (w.re + k) ≤ ‖Gamma (w + k)‖ * Real.Gamma w.re := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Gamma (w + (k + 1 : ℕ)) = (w + k) * Gamma (w + k) := by
      rw [show w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 by push_cast; ring, Gamma_add_one]
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h2 : Real.Gamma (w.re + (k + 1 : ℕ)) = (w.re + k) * Real.Gamma (w.re + k) := by
      rw [show w.re + ((k + 1 : ℕ) : ℝ) = (w.re + k) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have h3 : w.re + k ≤ ‖w + k‖ := by
      calc w.re + k = (w + k).re := by simp
        _ ≤ _ := re_le_norm _
    rw [h1, h2, norm_mul]
    have hG := (Real.Gamma_pos_of_pos (by positivity : 0 < w.re)).le
    calc ‖Gamma w‖ * ((w.re + k) * Real.Gamma (w.re + k))
        = (w.re + k) * (‖Gamma w‖ * Real.Gamma (w.re + k)) := by ring
      _ ≤ ‖w + k‖ * (‖Gamma (w + k)‖ * Real.Gamma w.re) := by
          gcongr
      _ = _ := by ring

/-- The kernel `t^{ν/2} J_ν(2√(xt))` in power-series form. -/
theorem KummerIntegrals.kernel_eq (ν : ℂ) {x : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)) =
      x ^ (ν / 2) * ((t : ℂ) ^ ν * regularizedHGFun ∅ {ν + 1} (-x * t)) := by
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [besselJ_two_sqrt hx ht]
  have hνt : (t : ℂ) ^ (ν / 2) * (t : ℂ) ^ (ν / 2) = (t : ℂ) ^ ν := by
    rw [← cpow_add _ _ htc]; ring_nf
  linear_combination (x ^ (ν / 2) * regularizedHGFun ∅ {ν + 1} (-x * t)) * hνt

/-- The Hankel kernel `t^{ν/2} J_ν(2√(xt))` is continuous on `(0,∞)`. -/
theorem KummerIntegrals.continuousOn_kernel (ν : ℂ) {x : ℂ} (hx : x ≠ 0) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ν / 2) * besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ)))
      (Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => x ^ (ν / 2) * ((t : ℂ) ^ ν *
      regularizedHGFun ∅ {ν + 1} (-x * t))) (Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.cpow continuous_ofReal.continuousOn continuousOn_const
        fun t ht => ofReal_mem_slitPlane.mpr ht
    · exact (continuous_regularized0F1.comp (by fun_prop :
        Continuous fun t : ℝ => (ν + 1, -x * t))).continuousOn
  exact h.congr fun t ht => KummerIntegrals.kernel_eq ν hx ht

/-- **The Laplace transform of the Hankel kernel**:
`∫₀^∞ e^{-st} t^{ν/2} J_ν(2√(xt)) dt = x^{ν/2} s^{-ν-1} e^{-x/s}`, for `re ν > -1`, `s > 0`. -/
theorem KummerIntegrals.laplace_kernel {ν x : ℂ} (hν : -1 < ν.re) (hx : x ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, exp (-(s * t : ℂ)) * ((t : ℂ) ^ (ν / 2) *
        besselJ ν (2 * (x * t) ^ (1 / 2 : ℂ))) =
      x ^ (ν / 2) * ((s : ℂ) ^ (-(ν + 1)) * exp (-x / s)) := by
  set d := regularizedHGFunCoeff (∅ : Multiset ℂ) {ν + 1} with hd
  set F : ℕ → ℝ → ℂ := fun k t => x ^ (ν / 2) * (d k * (-x) ^ k) *
    ((t : ℂ) ^ (ν + k + 1 - 1) * exp (-(s * t : ℂ))) with hF
  have hνk : ∀ k : ℕ, 0 < (ν + k + 1).re := fun k => by
    simp; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hGk : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (ν + k + 1 - 1) * exp (-(s * t : ℂ)) =
      (1 / (s : ℂ)) ^ (ν + k + 1) * Gamma (ν + k + 1) := fun k => by
    have := integral_cpow_mul_exp_neg_mul_Ioi (a := ν + k + 1) (r := s) (hνk k) hs
    simpa using this
  have hIk : ∀ k : ℕ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ (ν + k + 1 - 1) *
      exp (-(s * t : ℂ))) (Ioi 0) := fun k => by
    have h := KummerIntegrals.integrableOn_rpow_exp (r := (ν + k + 1).re - 1)
        (by linarith [hνk k]) hs
    refine h.mono' ?_ ?_
    · exact (ContinuousOn.mul (ContinuousOn.cpow continuous_ofReal.continuousOn
        continuousOn_const fun t ht => ofReal_mem_slitPlane.mpr ht)
        (by fun_prop : Continuous fun t : ℝ => exp (-(s * t : ℂ))).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      apply le_of_eq; simp
  have hFi : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k => (hIk k).const_mul _
  have hGpos : 0 < Real.Gamma (ν.re + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG0 : Gamma (ν + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hnormF : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, ‖F k t‖ ≤
      ‖x ^ (ν / 2)‖ * (Real.Gamma (ν.re + 1) / ‖Gamma (ν + 1)‖) * s ^ (-(ν.re + 1)) *
        ((‖x‖ / s) ^ k / k.factorial) := by
    intro k
    have hint : ∫ t : ℝ in Ioi 0, ‖F k t‖ = ‖x ^ (ν / 2)‖ * ‖d k‖ * ‖x‖ ^ k *
        (Real.Gamma (ν.re + k + 1) * s ^ (-(ν.re + k + 1))) := by
      have : ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ = ‖x ^ (ν / 2)‖ * ‖d k‖ * ‖x‖ ^ k *
          (t ^ (ν.re + k) * Real.exp (-(s * t))) := by
        intro t ht
        have ht0 : (0 : ℝ) < t := ht
        simp only [hF, norm_mul, norm_pow, norm_neg]
        rw [norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
        simp only [add_re, natCast_re, add_sub_cancel_right]
        have : (-(↑s * ↑t : ℂ)).re = -(s * t) := by simp
        rw [this]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul,
        KummerIntegrals.integral_rpow_exp (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hs]
    rw [hint, hd, DLMF.Bessel.regularizedHGFunCoeff_empty]
    have hGk := KummerIntegrals.norm_Gamma_add_nat_ge (w := ν + 1) (by simp; linarith) k
    simp only [add_re, one_re] at hGk
    have hGnk : 0 < ‖Gamma (ν + 1 + k)‖ := by
      have := Gamma_ne_zero_of_re_pos (s := ν + 1 + k)
          (by simp; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      exact norm_pos_iff.mpr this
    have hG1 : 0 < ‖Gamma (ν + 1)‖ := norm_pos_iff.mpr hG0
    rw [show ν + 1 + (k : ℂ) = ν + 1 + k by rfl] at hGnk
    simp only [norm_div, norm_one, norm_mul, Complex.norm_natCast]
    rw [show ν.re + k + 1 = ν.re + 1 + k by ring, show -(ν.re + 1 + k) = -(ν.re + 1) +
                                              -(k : ℝ) by ring,
      Real.rpow_add hs, Real.rpow_neg hs.le (k : ℝ), Real.rpow_natCast, div_pow]
    have hfac : (0 : ℝ) < k.factorial := by positivity
    have hsk : (0 : ℝ) < s ^ k := by positivity
    have hkey : Real.Gamma (ν.re + 1 + k) / ‖Gamma (ν + 1 + k)‖ ≤
        Real.Gamma (ν.re + 1) / ‖Gamma (ν + 1)‖ := by
      rw [div_le_div_iff₀ hGnk hG1]; linarith
    have hpos : 0 ≤ ‖x ^ (ν / 2)‖ * ‖x‖ ^ k * s ^ (-(ν.re + 1)) / (k.factorial * s ^ k) := by
      positivity
    calc ‖x ^ (ν / 2)‖ * (1 / (k.factorial * ‖Gamma (ν + 1 + k)‖)) * ‖x‖ ^ k *
          (Real.Gamma (ν.re + 1 + k) * (s ^ (-(ν.re + 1)) * (s ^ k)⁻¹))
        = (Real.Gamma (ν.re + 1 + k) / ‖Gamma (ν + 1 + k)‖) *
            (‖x ^ (ν / 2)‖ * ‖x‖ ^ k * s ^ (-(ν.re + 1)) / (k.factorial * s ^ k)) := by
          field_simp
      _ ≤ (Real.Gamma (ν.re + 1) / ‖Gamma (ν + 1)‖) *
            (‖x ^ (ν / 2)‖ * ‖x‖ ^ k * s ^ (-(ν.re + 1)) / (k.factorial * s ^ k)) := by
          gcongr
      _ = _ := by field_simp
  have hsum : Summable fun k => ∫ t : ℝ in Ioi 0, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _) hnormF ?_
    exact (Real.summable_pow_div_factorial (‖x‖ / s)).mul_left _
  have hs' := hasSum_integral_of_summable_integral_norm hFi hsum
  have hterm : ∀ k : ℕ, ∫ t : ℝ in Ioi 0, F k t =
      x ^ (ν / 2) * ((s : ℂ) ^ (-(ν + 1)) * ((-x / s) ^ k / k.factorial)) := by
    intro k
    have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    simp only [hF]
    rw [integral_const_mul, hGk k, hd, DLMF.Bessel.regularizedHGFunCoeff_empty]
    have hGk' : Gamma (ν + 1 + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have hp : (1 / (s : ℂ)) ^ (ν + k + 1) = (s : ℂ) ^ (-(ν + 1)) * ((s : ℂ) ^ k)⁻¹ := by
      rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hs.le]; exact Real.pi_ne_zero.symm),
        ← cpow_neg, show -(ν + k + 1) = -(ν + 1) + -(k : ℂ) by ring, cpow_add _ _ hs0, cpow_neg,
        cpow_neg (s : ℂ) (k : ℂ), cpow_natCast]
    rw [hp, show ν + k + 1 = ν + 1 + k by ring, div_pow]
    field_simp
  simp_rw [hterm] at hs'
  have hexp : HasSum (fun k : ℕ => (-x / s) ^ k / k.factorial) (exp (-x / s)) := by
    simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-x / s)
  have hR := (hexp.mul_left ((s : ℂ) ^ (-(ν + 1)))).mul_left (x ^ (ν / 2))
  rw [← hs'.unique hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  rw [KummerIntegrals.kernel_eq ν hx ht0]
  have h0 := ((DLMF.Bessel.hasFPowerSeriesOnBall_regularized0F1 (ν + 1)).hasSum_mul_pow
    (z := -x * t) (by simp)).mul_left (x ^ (ν / 2) * (exp (-(s * t : ℂ)) * (t : ℂ) ^ ν))
  refine Eq.trans ?_ (h0.tsum_eq.symm.trans (tsum_congr fun k => ?_))
  · ring
  · simp only [hF, ← hd]
    rw [show ν + k + 1 - 1 = ν + k by ring, cpow_add _ _ htc, cpow_natCast, mul_pow]
    ring

/-- `2 ((r t)^{1/2})` as a real number. -/
theorem KummerIntegrals.two_sqrt_eq {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    2 * ((r : ℂ) * t) ^ (1 / 2 : ℂ) = ((2 * (Real.sqrt r * Real.sqrt t) : ℝ) : ℂ) := by
  rw [show ((r : ℂ) * t) = ((r * t : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hr]
  push_cast; ring

/-- The Hankel kernel bound `‖t^{ν/2} J_ν(2√(rt))‖ ≤ C t^{re ν} (1+t)^{-(re ν/2+1/4)}`. -/
theorem KummerIntegrals.exists_norm_kernel_le (ν : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) ^ (ν / 2) * besselJ ν (2 * ((r : ℂ) * t) ^ (1 / 2 : ℂ))‖ ≤
        C * (t ^ ν.re * (1 + t) ^ (-(ν.re / 2 + 1 / 4))) := by
  obtain ⟨C, hC⟩ := KummerIntegrals.exists_norm_besselJ_le ν
  set σ := ν.re with hσ
  set q := Real.sqrt r with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hr
  set m := min 1 (2 * q) with hm
  set M := 1 + 2 * q with hM
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  set u := -(σ + 1 / 2) with hu
  refine ⟨max C 0 * 2 ^ σ * q ^ σ * max (m ^ u) (M ^ u), fun t ht => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set y := 2 * (q * Real.sqrt t) with hy
  have hy0 : 0 < y := by positivity
  rw [KummerIntegrals.two_sqrt_eq hr.le ht.le, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  have hre : (ν / 2).re = σ / 2 := by simp [hσ]
  rw [hre]
  set A := Real.sqrt (1 + t) with hA
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hA1 : 1 ≤ A := by rw [hA, Real.one_le_sqrt]; linarith
  have hAt : Real.sqrt t ≤ A := Real.sqrt_le_sqrt (by linarith)
  have hA2 : A ≤ 1 + Real.sqrt t := by
    rw [hA, Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ht.le, hst]
  have h1 : m * A ≤ 1 + y := by
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ 2 * q := min_le_right _ _
    calc m * A ≤ m * (1 + Real.sqrt t) := by gcongr
      _ = m + m * Real.sqrt t := by ring
      _ ≤ 1 + 2 * q * Real.sqrt t := by gcongr
      _ = 1 + y := by rw [hy]; ring
  have h2 : 1 + y ≤ M * A := by
    rw [hy, hM]; nlinarith
  have hB := KummerIntegrals.rpow_le_of_le_mul hA0 hm0 h1 h2 u
  have hAu : A ^ u = (1 + t) ^ (-(σ / 2 + 1 / 4)) := by
    rw [hA, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), hu]; congr 1; ring
  have hyσ : y ^ σ = 2 ^ σ * q ^ σ * t ^ (σ / 2) := by
    rw [hy, Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hq0.le hst.le,
      Real.sqrt_eq_rpow t, ← Real.rpow_mul ht.le]
    ring_nf
  have htt : t ^ (σ / 2) * t ^ (σ / 2) = t ^ σ := by
    rw [← Real.rpow_add ht]; ring_nf
  have hJ := hC y hy0
  have hJ' : ‖besselJ ν (y : ℂ)‖ ≤ max C 0 * (y ^ σ * (max (m ^ u) (M ^ u) * A ^ u)) := by
    calc ‖besselJ ν (y : ℂ)‖ ≤ C * (y ^ σ * (1 + y) ^ u) := hJ
      _ ≤ max C 0 * (y ^ σ * (1 + y) ^ u) := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have htp : 0 ≤ t ^ (σ / 2) := by positivity
  calc t ^ (σ / 2) * ‖besselJ ν (y : ℂ)‖
      ≤ t ^ (σ / 2) * (max C 0 * (y ^ σ * (max (m ^ u) (M ^ u) * A ^ u))) := by gcongr
    _ = _ := by
      rw [hAu, hyσ, ← htt]; ring

end HankelKernel

end DLMF.Confluent

end

end
