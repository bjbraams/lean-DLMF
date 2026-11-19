/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Bessel.KIntegralRep
import DLMF.Bessel.LargeOrder
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Power moments along modified Bessel rays

The upper `K` moment on `[1,∞)` is holomorphic in the right half-plane for arbitrary
complex order, and the lower `I` moment on `[0,1]` is holomorphic on the slit plane
for real order greater than `-1`. Each moment satisfies an Euler differential equation.
These identities supply the endpoint derivatives in modified Bessel variation of parameters.

The Macdonald kernel also gives sharp Gaussian exponential bounds for power-weighted rays.
The upper moment uses the exponential `K` bound, Mathlib's exponential-moment integrability
and fundamental theorem on a half-line, and locally dominated holomorphic integration.
The lower moment is the principal Bessel prefactor times an entire weighted ray primitive.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.Bessel

/-- For `Re w ≥ 1`, the Macdonald modulus is bounded by
`√π exp((Re ν)²) exp(-Re w) / √(Re w)`. -/
theorem norm_besselK_le_exp_div_sqrt {ν w : ℂ} (hw : 1 ≤ w.re) :
    ‖besselK ν w‖ ≤ Real.sqrt Real.pi * Real.exp (ν.re ^ 2) *
      Real.exp (-w.re) / Real.sqrt w.re := by
  have hw0 : 0 < w.re := zero_lt_one.trans_le hw
  have hcosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
    have hs : |t / 2| ≤ |Real.sinh (t / 2)| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    have hsq : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg (t / 2)) (abs_nonneg _) |>.mpr hs
    have hc := Real.cosh_two_mul (t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_sq] at hc
    nlinarith [hsq]
  let A : ℝ := Real.exp (ν.re ^ 2) * Real.exp (-w.re)
  have hi : Integrable (fun t : ℝ => A * Real.exp (-(w.re / 4) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (div_pos hw0 (by norm_num))).const_mul A
  have hb (t : ℝ) : ‖besselKKernel ν w t‖ ≤
      A * Real.exp (-(w.re / 4) * t ^ 2) := by
    rw [norm_besselKKernel]
    dsimp only [A]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : ν.re * t ≤ w.re / 4 * t ^ 2 + ν.re ^ 2 := by
      nlinarith [sq_nonneg (t / 2 - ν.re),
        mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg t)]
    have hc := mul_le_mul_of_nonneg_left (hcosh t) hw0.le
    nlinarith [hc, hq]
  rw [besselK_eq_half_integral ν hw0, norm_mul]
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hn]
  have hbint := integral_mono (integrable_besselKKernel hw0).norm hi hb
  have hnorm := norm_integral_le_integral_norm (μ := volume) (besselKKernel ν w)
  have heval : (∫ t : ℝ, A * Real.exp (-(w.re / 4) * t ^ 2)) =
      A * (2 * Real.sqrt Real.pi / Real.sqrt w.re) := by
    rw [integral_const_mul, integral_gaussian]
    congr 1
    rw [show Real.pi / (w.re / 4) = (Real.pi * 4) / w.re by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
    norm_num
    ring
  rw [heval] at hbint
  have hbound := (mul_le_mul_of_nonneg_left (hnorm.trans hbint)
    (by norm_num : (0 : ℝ) ≤ 1 / 2))
  dsimp only [A, besselKKernel] at hbound
  convert hbound using 1; ring

/-- For `r > 0` and `Re(a r) ≥ 1`, a power-weighted Macdonald ray retains
its exponential decay and square-root amplitude. -/
theorem norm_cpow_mul_besselK_mul_ofReal_le_exp {ν a : ℂ} {r : ℝ}
    (hr : 0 < r) (hlarge : 1 ≤ (a * (r : ℂ)).re) :
    ‖(r : ℂ) ^ ν * besselK ν (a * r)‖ ≤
      (Real.sqrt Real.pi * Real.exp (ν.re ^ 2)) * a.re ^ (-(1 / 2 : ℝ)) *
        r ^ (ν.re - 1 / 2) * Real.exp (-(a.re * r)) := by
  have hre : (a * (r : ℂ)).re = a.re * r := by simp
  have ha : 0 < a.re := by
    have h := zero_lt_one.trans_le hlarge
    rw [hre] at h
    exact ((mul_pos_iff.mp h).resolve_right (fun h => (not_lt_of_gt hr) h.2)).1
  have hk := norm_besselK_le_exp_div_sqrt (ν := ν) hlarge
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr]
  calc
    _ ≤ r ^ ν.re * (Real.sqrt Real.pi * Real.exp (ν.re ^ 2) *
        Real.exp (-(a * (r : ℂ)).re) / Real.sqrt (a * (r : ℂ)).re) :=
      mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [hre, Real.sqrt_mul ha.le]
      rw [Real.sqrt_eq_rpow a.re, Real.sqrt_eq_rpow r]
      rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv,
        ← Real.rpow_neg ha.le, ← Real.rpow_neg hr.le]
      have hp : r ^ ν.re * r ^ (-(1 / 2 : ℝ)) = r ^ (ν.re - 1 / 2) := by
        rw [← Real.rpow_add hr]
        congr 1
      calc
        _ = (Real.sqrt Real.pi * Real.exp (ν.re ^ 2)) * a.re ^ (-(1 / 2 : ℝ)) *
          (r ^ ν.re * r ^ (-(1 / 2 : ℝ))) * Real.exp (-(a.re * r)) := by ring
        _ = _ := by rw [hp]


/-- An exponential bound for `K_μ(a t)`, uniform when `Re a ≥ ε > 0` and `t ≥ 1`.
The positive real exponent `σ` may be any bound for `|Re μ|`. -/
theorem norm_besselK_mul_ofReal_le_exp {μ a : ℂ} {σ ε t : ℝ} (hσ : 0 < σ)
    (hμ : |μ.re| ≤ σ) (hε : 0 < ε) (ha : ε ≤ a.re) (ht : 1 ≤ t) :
    ‖besselK μ (a * t)‖ ≤
      (Real.Gamma σ * (ε / 4) ^ (-σ)) * Real.exp (-(ε * t / 2)) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ha0 : 0 < a.re := lt_of_lt_of_le hε ha
  have hw : 0 < (a * t).re := by
    simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using mul_pos ha0 ht0
  have hk := norm_besselK_le_exp hw hσ hμ
  have hscale : ε ≤ (a * t).re := by
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    nlinarith
  have hp : ((a * t).re / 4) ^ (-σ) ≤ (ε / 4) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have he : Real.exp (-((a * t).re / 2)) ≤ Real.exp (-(ε * t / 2)) := by
    apply Real.exp_le_exp.mpr
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    nlinarith
  calc
    _ ≤ Real.exp (-((a * t).re / 2)) * (Real.Gamma σ * ((a * t).re / 4) ^ (-σ)) := hk
    _ ≤ Real.exp (-(ε * t / 2)) * (Real.Gamma σ * (ε / 4) ^ (-σ)) :=
      mul_le_mul he (mul_le_mul_of_nonneg_left hp (Real.Gamma_pos_of_pos hσ).le)
        (mul_nonneg (Real.Gamma_pos_of_pos hσ).le
          (Real.rpow_nonneg (by positivity : 0 ≤ (a * t).re / 4) _))
        (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- The upper `K` ray moment and its parameter derivative are absolutely integrable,
and differentiation in the right half-plane passes under the integral. The order is arbitrary. -/
theorem integrableOn_and_hasDerivAt_integral_besselK_mul_pow (m : ℕ) (μ : ℂ)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => besselK μ (z * t) * (t : ℂ) ^ m) (Ioi 1) ∧
      IntegrableOn (fun t : ℝ => deriv (fun w : ℂ =>
        besselK μ (w * t) * (t : ℂ) ^ m) z) (Ioi 1) ∧
      HasDerivAt (fun w : ℂ => ∫ t : ℝ in Ioi 1, besselK μ (w * t) * (t : ℂ) ^ m)
        (∫ t : ℝ in Ioi 1, deriv (fun w : ℂ => besselK μ (w * t) * (t : ℂ) ^ m) z) z := by
  let U : Set ℂ := {z | 0 < z.re}
  let Φ : ℂ → ℝ → ℂ := fun z t => besselK μ (z * t) * (t : ℂ) ^ m
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hmeas (z : ℂ) (hz : z ∈ U) : AEStronglyMeasurable (Φ z) (volume.restrict (Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have hs : (z * t) ∈ slitPlane := Or.inl (by
      simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_pos hz (lt_trans zero_lt_one ht))
    have hK : ContinuousAt (fun s : ℝ => besselK μ (z * s)) t :=
      (hasDerivAt_besselK μ hs).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun s : ℝ => z * s) t) rfl
    exact (hK.mul (by fun_prop : ContinuousAt (fun s : ℝ => (s : ℂ) ^ m) t)).continuousWithinAt
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi 1)), DifferentiableOn ℂ (Φ · t) U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have hs : (z * t) ∈ slitPlane := Or.inl (by
      simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_pos hz (lt_trans zero_lt_one ht))
    have hd := ((hasDerivAt_besselK μ hs).comp z
      ((hasDerivAt_id z).mul_const (t : ℂ))).mul_const ((t : ℂ) ^ m)
    simpa only [Function.comp_def, id_eq, Φ] using hd.differentiableAt.differentiableWithinAt
  have hdom (z : ℂ) (hz : z ∈ U) : ∃ V ∈ 𝓝 z, ∃ g : ℝ → ℝ,
      Integrable g (volume.restrict (Ioi 1)) ∧ ∀ᵐ t ∂(volume.restrict (Ioi 1)),
        ∀ y ∈ V, ‖Φ y t‖ ≤ g t := by
    let ε : ℝ := z.re / 2
    let σ : ℝ := |μ.re| + 1
    let C : ℝ := Real.Gamma σ * (ε / 4) ^ (-σ)
    have hzpos : 0 < z.re := hz
    have hε : 0 < ε := half_pos hzpos
    refine ⟨{y : ℂ | z.re / 2 < y.re}, ?_,
      (fun t : ℝ => C * (t ^ m * Real.exp (-(ε / 2 * t)))), ?_, ?_⟩
    · exact (isOpen_lt continuous_const continuous_re).mem_nhds
        (by simpa only [mem_ofPred_eq] using half_lt_self hzpos)
    · have hm : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(ε / 2 * t)))
          (Ioi 0) volume := by
        have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
          (s := (m : ℝ)) (b := ε / 2)
          (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) one_pos (half_pos hε)
        simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using hi
      exact IntegrableOn.mono_set (hm.const_mul C) (Ioi_subset_Ioi (by norm_num))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
      have hyt : ε ≤ y.re := by
        exact hy.le
      have hk := norm_besselK_mul_ofReal_le_exp (μ := μ) (show 0 < σ by dsimp only [σ]; positivity)
        (show |μ.re| ≤ σ by dsimp only [σ]; linarith) hε hyt ht.le
      dsimp only [Φ]
      rw [norm_mul,norm_pow,norm_real,Real.norm_of_nonneg (le_trans zero_le_one ht.le)]
      calc
        _ ≤ (Real.Gamma σ * (ε / 4) ^ (-σ)) * Real.exp (-(ε * t / 2)) * t ^ m :=
          mul_le_mul_of_nonneg_right hk (pow_nonneg (le_trans zero_le_one ht.le) _)
        _ = _ := by
          rw [show ε * t / 2 = ε / 2 * t by ring]
          dsimp only [C]
          ring
  obtain ⟨V, hV, g, hg, hbound⟩ := hdom z hz
  have hi : Integrable (Φ z) (volume.restrict (Ioi 1)) := by
    apply hg.mono' (hmeas z hz)
    filter_upwards [hbound] with t ht
    exact ht z (mem_of_mem_nhds hV)
  have hif := Complex.integrable_fderiv_of_locally_dominated hU hmeas hdiff hdom hz
  have hid : Integrable (fun t => deriv (Φ · t) z) (volume.restrict (Ioi 1)) := by
    simpa only [fderiv_apply_one_eq_deriv] using hif.apply_continuousLinearMap 1
  exact ⟨hi, hid, Complex.hasDerivAt_integral_of_locally_dominated hU hmeas hdiff hdom hz⟩

/-- The upper `K` ray moment satisfies its Euler equation in the right half-plane,
with boundary term `-K_μ(z)` at the finite endpoint. -/
theorem integral_besselK_mul_pow_euler (m : ℕ) (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z * deriv (fun w : ℂ => ∫ t : ℝ in Ioi 1,
      besselK μ (w * t) * (t : ℂ) ^ m) z +
      (m + 1 : ℕ) * (∫ t : ℝ in Ioi 1, besselK μ (z * t) * (t : ℂ) ^ m) =
        -besselK μ z := by
  let Φ : ℂ → ℝ → ℂ := fun w t => besselK μ (w * t) * (t : ℂ) ^ m
  let Ψ : ℝ → ℂ := fun t => besselK μ (z * t) * (t : ℂ) ^ (m + 1)
  let D : ℝ → ℂ := fun t => (m + 1 : ℕ) * Φ z t + z * deriv (Φ · t) z
  have hp := integrableOn_and_hasDerivAt_integral_besselK_mul_pow m μ hz
  have hdi : IntegrableOn D (Ioi 1) := (hp.1.const_mul _).add (hp.2.1.const_mul _)
  have hd (t : ℝ) (ht : t ∈ Ici 1) : HasDerivAt Ψ (D t) t := by
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hs : z * t ∈ slitPlane := Or.inl (by
      simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos hz htpos)
    have hk := (hasDerivAt_besselK μ hs).differentiableAt.hasDerivAt
    have hparam := (hk.comp z ((hasDerivAt_id z).mul_const (t : ℂ))).mul_const ((t : ℂ) ^ m)
    have he : deriv (Φ · t) z = deriv (besselK μ) (z * t) * t * (t : ℂ) ^ m :=
      by simpa only [Φ, Function.comp_def, id_eq, one_mul] using hparam.deriv
    have hreal : HasDerivAt (fun u : ℝ => besselK μ (z * u))
        (deriv (besselK μ) (z * t) * z) t := by
      have h := (hk.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_mul z)).comp_ofReal
      simpa only [Function.comp_def,id_eq,mul_one] using h
    have hpow : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (m + 1))
        ((m + 1 : ℕ) * (t : ℂ) ^ m) t := by
      simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) (t : ℂ)).comp_ofReal
    convert hreal.mul hpow using 1
    dsimp only [D, Φ]
    rw [he]
    ring
  have htop : Tendsto Ψ atTop (𝓝 0) := by
    let σ : ℝ := |μ.re| + 1
    let C : ℝ := Real.Gamma σ * (z.re / 4) ^ (-σ)
    have hb := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (m + 1 : ℕ) (z.re / 2) (half_pos hz)).const_mul C
    simp only [mul_zero] at hb
    have hb' : Tendsto (fun t : ℝ => C * (t ^ (m + 1) * Real.exp (-(z.re * t / 2))))
        atTop (𝓝 0) := by
      convert hb using 1
      funext t
      rw [Real.rpow_natCast]
      rw [show -(z.re * t / 2) = -(z.re / 2) * t by ring]
    apply squeeze_zero_norm' _ hb'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hk := norm_besselK_mul_ofReal_le_exp (μ := μ) (show 0 < σ by dsimp only [σ]; positivity)
      (show |μ.re| ≤ σ by dsimp only [σ]; linarith) hz le_rfl ht
    dsimp only [Ψ]
    rw [norm_mul,norm_pow,norm_real,Real.norm_of_nonneg (le_trans zero_le_one ht)]
    calc
      _ ≤ (Real.Gamma σ * (z.re / 4) ^ (-σ)) * Real.exp (-(z.re * t / 2)) * t ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg (le_trans zero_le_one ht) _)
      _ = _ := by dsimp only [C]; ring
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd hdi htop
  dsimp only [D] at hi
  rw [integral_add (hp.1.const_mul _) (hp.2.1.const_mul _),
    integral_const_mul, integral_const_mul] at hi
  rw [hp.2.2.deriv]
  simp only [Ψ, ofReal_one, one_pow, mul_one, zero_sub] at hi
  linear_combination hi

/-- For real order `ν > -1`, the lower `I` ray moment is holomorphic on the slit plane
and satisfies its Euler equation with boundary term `I_ν(z)`. -/
theorem differentiableAt_and_integral_besselI_mul_pow_euler (m : ℕ) {ν : ℝ}
    (hν : -1 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => ∫ t : ℝ in 0..1,
      besselI ν (w * t) * (t : ℂ) ^ m) z ∧
    z * deriv (fun w : ℂ => ∫ t : ℝ in 0..1,
      besselI ν (w * t) * (t : ℂ) ^ m) z +
      (m + 1 : ℕ) * (∫ t : ℝ in 0..1, besselI ν (z * t) * (t : ℂ) ^ m) =
        besselI ν z := by
  let H : ℂ → ℂ := fun w => regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (w ^ 2 / 4)
  let W := weightedRayPrimitive (ν + m) H
  have hα : -1 < ν + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hH : AnalyticOnNhd ℂ H univ := by
    intro w _
    exact (analyticAt_regularized0F1 ((ν : ℂ) + 1) (w ^ 2 / 4)).comp (f := fun w : ℂ => w ^ 2 / 4)
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w ^ 2 / 4) w)
  have hW := analyticOnNhd_weightedRayPrimitive hα isOpen_univ (starConvex_univ 0) hH
  have hE := weightedRayPrimitive_complex_differential_equation hα isOpen_univ
    (starConvex_univ 0) hH (mem_univ z)
  have hEq (w : ℂ) (hw : w ∈ slitPlane) :
      (∫ t : ℝ in 0..1, besselI ν (w * t) * (t : ℂ) ^ m) = (w / 2) ^ (ν : ℂ) * W w := by
    dsimp only [W, weightedRayPrimitive]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have htpos : 0 < t := ht.1
    have hpref : (w * t / 2) ^ (ν : ℂ) =
        (w / 2) ^ (ν : ℂ) * (t : ℂ) ^ (ν : ℂ) := by
      rw [show w * t / 2 = (w / 2) * t by ring]
      exact mul_ofReal_cpow (div_ne_zero (slitPlane_ne_zero hw) two_ne_zero) htpos _
    dsimp only [H]
    rw [besselI,hpref]
    simp only [Complex.real_smul,ofReal_cpow htpos.le,ofReal_add,ofReal_natCast]
    rw [cpow_add _ _ (ofReal_ne_zero.mpr htpos.ne'), cpow_natCast]
    rw [show (t : ℂ) * w = w * t by ring]
    ring
  have heq : (fun w : ℂ => ∫ t : ℝ in 0..1, besselI ν (w * t) * (t : ℂ) ^ m) =ᶠ[𝓝 z]
      (fun w => (w / 2) ^ (ν : ℂ) * W w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact hEq w hw
  have hd := (hasDerivAt_besselPrefactor (ν : ℂ) hz).fun_mul
    (hW z (mem_univ z)).differentiableAt.hasDerivAt
  constructor
  · exact (hd.congr_of_eventuallyEq heq).differentiableAt
  · rw [heq.deriv_eq,hd.deriv,hEq z hz,besselI]
    have hz0 := slitPlane_ne_zero hz
    simp only [ofReal_add,ofReal_natCast,ofReal_one] at hE
    dsimp only [H] at hE
    field_simp [hz0]
    simp only [Nat.cast_add,Nat.cast_one]
    linear_combination hE

end DLMF.Bessel
