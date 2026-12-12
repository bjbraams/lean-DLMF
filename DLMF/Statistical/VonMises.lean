/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.VonMises
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import DLMF.Confluent.Basic.IncompleteGamma
import DLMF.Bessel.Basic.RealModified
import DLMF.Bessel.Elementary
import DLMF.Bessel.SturmZeros
import DLMF.Confluent.IncompleteGamma
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.RealPochhammer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Fourier and Gaussian expansions of the von Mises distribution (Temme §11.5)

Expansions of the von Mises distribution function
`F(θ,κ) = (2π I₀(κ))⁻¹ ∫_{-π}^θ e^{κ cos t} dt` of `DLMF.Statistical.Basic.VonMises`, following
Temme, *Special Functions* (1996), §11.5, (11.85)–(11.89).

## Main definitions

* `Real.vonMisesGaussianMoment`: the oriented Gaussian moment
  `Φₙ(θ,κ) = ∫_0^{sin(θ/2)} e^{-2κu²} u^{2n} du` of Temme (11.88); it is negative when
  `sin(θ/2) < 0`.

## Main results

* `Real.vonMisesCDF_neg`: the reflection `F(-θ,κ) = 1 - F(θ,κ)`.
* `Real.hasSum_vonMisesCDF_fourier'`, `Real.hasSum_vonMisesCDF_fourier`: the Fourier series
  `F(θ,κ) = (θ+π)/(2π) + ∑ₙ Iₙ(κ) sin(nθ)/(π n I₀(κ))` (Temme (11.87)), for every real `θ`
  and on Temme's interval `[-π,π]`.
* `Real.hasSum_vonMisesGaussianMoment'`, `Real.hasSum_vonMisesGaussianMoment`: the convergent
  expansion `F(θ,κ) - 1/2 = e^κ/(π I₀(κ)) ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)` (Temme (11.88)) for
  `θ ∈ [-π,π]`, for every real `κ` and for `κ > 0`.
* `Real.vonMisesGaussianMoment_eq_lowerIncompleteGamma`: `Φₙ` as a lower incomplete Gamma
  function (Temme (11.89)).
* `Real.vonMisesCDF_gaussian_uniform`, `Real.vonMisesCDF_erfc_uniform`: the truncation error of
  the Gaussian expansion and of its leading error-function term, uniformly in `θ ∈ [-π,π]`
  as `κ → ∞`.
-/

public noncomputable section
open MeasureTheory Filter Asymptotics Set Finset
open scoped Real Topology Nat
namespace DLMF.Statistical

/-- The oriented Gaussian moment `Φₙ(θ,κ) = ∫_0^{sin(θ/2)} e^{-2κu²} u^{2n} du` of
Temme (11.88). The upper limit `sin(θ/2)` may be negative, and then so is `Φₙ`. -/
@[expose]
def Real.vonMisesGaussianMoment (n : ℕ) (θ κ : ℝ) : ℝ :=
  ∫ u : ℝ in (0 : ℝ)..Real.sin (θ / 2), Real.exp (-2 * κ * u ^ 2) * u ^ (2 * n)

/-- The defining integral of the Gaussian moment `Φₙ(θ,κ)`, Temme (11.88). -/
theorem Real.vonMisesGaussianMoment_def (n : ℕ) (θ κ : ℝ) :
    Real.vonMisesGaussianMoment n θ κ =
      ∫ u : ℝ in (0 : ℝ)..Real.sin (θ / 2), Real.exp (-2 * κ * u ^ 2) * u ^ (2 * n) := rfl

/-- The normalizing denominator 2π I₀(κ) is nonzero. -/
private theorem besselI_zero_mul_two_pi_ne_zero (κ : ℝ) :
    2 * π * Real.besselI 0 κ ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Real.besselI_zero_left_pos κ).ne'

/-- Evaluate the von Mises integral over a full period. -/
private theorem integral_vonMises_full (κ : ℝ) :
    (∫ t in -π..π, Real.exp (κ * Real.cos t)) = 2 * π * Real.besselI 0 κ := by
  simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    using Real.integral_exp_mul_cos_mul_cos κ 0

/-- Reflect the integral at a negative angular endpoint. -/
private theorem integral_vonMises_neg (θ κ : ℝ) :
    (∫ t in -π..-θ, Real.exp (κ * Real.cos t)) =
      ∫ t in θ..π, Real.exp (κ * Real.cos t) := by
  simpa only [Real.cos_neg] using
    (intervalIntegral.integral_comp_neg (a := θ) (b := π)
      (f := fun t => Real.exp (κ * Real.cos t))).symm

/-- Reflection symmetry of the von Mises distribution: `F(-θ,κ) = 1 - F(θ,κ)` for all real
`θ` and `κ`, since `t ↦ e^{κ cos t}` is even and integrates to `2π I₀(κ)` over a period
(Temme (11.85)–(11.86)). -/
theorem Real.vonMisesCDF_neg (θ κ : ℝ) :
    Real.vonMisesCDF (-θ) κ = 1 - Real.vonMisesCDF θ κ := by
  have hc : Continuous (fun t => Real.exp (κ * Real.cos t)) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-π) θ) (hc.intervalIntegrable θ π)
  rw [integral_vonMises_full] at h
  simp only [DLMF.Statistical.Real.vonMisesCDF_def, integral_vonMises_neg]
  rw [← div_self (besselI_zero_mul_two_pi_ne_zero κ), ← sub_div, ← h, add_sub_cancel_left]

/-- Fourier cosine expansion with modified Bessel coefficients. -/
private theorem hasSum_real_besselI_cos (κ θ : ℝ) :
    HasSum (fun n : ℕ => 2 * Real.besselI (n + 1) κ * Real.cos ((n + 1) * θ))
      (Real.exp (κ * Real.cos θ) - Real.besselI 0 κ) := by
  have h := Complex.hasSum_re (DLMF.Bessel.hasSum_besselI_cos (κ : ℂ) θ)
  have he (n : ℕ) :
      2 * DLMF.Bessel.besselI ((n + 1 : ℕ) : ℂ) κ * Complex.cos ((n + 1 : ℕ) * θ) =
        ((2 * Real.cos ((n + 1 : ℕ) * θ) : ℝ) : ℂ) *
          DLMF.Bessel.besselI ((n + 1 : ℕ) : ℂ) κ := by
    push_cast
    ring
  simp only [Complex.sub_re, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_re, ← Complex.ofReal_zero,
    DLMF.Bessel.re_besselI_ofReal] at h
  refine h.congr_fun fun n => ?_
  have hI := DLMF.Bessel.re_besselI_ofReal (((n + 1 : ℕ) : ℝ)) κ
  rw [Complex.ofReal_natCast] at hI
  calc
    _ = ((((2 * Real.cos ((n + 1 : ℕ) * θ) : ℝ) : ℂ) *
        DLMF.Bessel.besselI ((n + 1 : ℕ) : ℂ) κ)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hI]
      push_cast
      ring
    _ = _ := congrArg Complex.re (he n).symm

/-- Absolute summability of the positive-order Bessel coefficients. -/
private theorem summable_norm_real_besselI_succ (κ : ℝ) :
    Summable (fun n : ℕ => ‖Real.besselI (n + 1) κ‖) := by
  have h0 : Summable (fun n : ℤ => ‖DLMF.Bessel.besselI n κ‖) := by
    simpa only [one_zpow, mul_one] using
      (DLMF.Bessel.hasSum_besselI_generating_function (κ : ℂ) 1 one_ne_zero).summable.norm
  have hn : Summable (fun n : ℕ => ‖DLMF.Bessel.besselI ((n + 1 : ℕ) : ℂ) κ‖) := by
    have hi : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
      intro i j h
      change ((i + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) at h
      exact Nat.add_right_cancel (Int.ofNat.inj h)
    have h := h0.comp_injective hi
    change Summable (fun n : ℕ => ‖DLMF.Bessel.besselI (((n + 1 : ℕ) : ℤ) : ℂ) κ‖) at h
    simpa only [Int.cast_natCast] using h
  refine hn.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    ← DLMF.Bessel.re_besselI_ofReal]
  simpa only [Complex.ofReal_natCast, Real.norm_eq_abs] using Complex.abs_re_le_norm
    (DLMF.Bessel.besselI ((n + 1 : ℕ) : ℂ) κ)

/-- Integrate the cosine at a positive integer frequency. -/
private theorem integral_cos_nat_succ (n : ℕ) (θ : ℝ) :
    (∫ t in -π..θ, Real.cos (((n : ℝ) + 1) * t)) =
      Real.sin ((n + 1) * θ) / (n + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : Continuous (fun t => Real.cos ((n + 1) * t)) := by fun_prop
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ => Real.sin ((n + 1) * x) / (n + 1))
        (Real.cos ((n + 1) * t)) t := by
    have h := (((hasDerivAt_id' t).const_mul ((n : ℝ) + 1)).sin).div_const ((n : ℝ) + 1)
    simpa [hn] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hf.intervalIntegrable (-π) θ)]
  have he : ((n : ℝ) + 1) * (-π) = -(((n + 1 : ℕ) : ℝ) * π) := by
    push_cast
    ring
  rw [he, Real.sin_neg, Real.sin_nat_mul_pi]
  simp

/-- The Fourier expansion of the von Mises distribution for every real `θ` and `κ`:
`F(θ,κ) - (θ+π)/(2π) = ∑_{n ≥ 1} Iₙ(κ) sin(nθ)/(π n I₀(κ))`, by integrating
`e^{κ cos t} = I₀(κ) + 2 ∑ Iₙ(κ) cos(nt)` term by term from `-π` to `θ`. Stronger than
Temme (11.87), which assumes `-π ≤ θ ≤ π`. -/
theorem Real.hasSum_vonMisesCDF_fourier' (κ θ : ℝ) :
    HasSum (fun n : ℕ => Real.besselI (n + 1) κ * Real.sin ((n + 1) * θ) /
      (Real.pi * (n + 1) * Real.besselI 0 κ))
      (Real.vonMisesCDF θ κ - (θ + Real.pi) / (2 * Real.pi)) := by
  let F (n : ℕ) (t : ℝ) := 2 * Real.besselI (n + 1) κ * Real.cos ((n + 1) * t)
  let f (t : ℝ) := Real.exp (κ * Real.cos t) - Real.besselI 0 κ
  have hF (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := θ) (F := F) (f := f) (fun n _ => 2 * ‖Real.besselI (n + 1) κ‖)
    (fun n => (hF n).aestronglyMeasurable) (fun n => Eventually.of_forall fun t _ => by
      dsimp only [F]
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos _), show ‖(2 : ℝ)‖ = 2 by norm_num]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    (Eventually.of_forall fun _ _ => (summable_norm_real_besselI_succ κ).mul_left 2)
    intervalIntegrable_const (Eventually.of_forall fun t _ => hasSum_real_besselI_cos κ t)
  have hterm (n : ℕ) : (∫ t in -π..θ, F n t) =
      2 * Real.besselI (n + 1) κ * (Real.sin ((n + 1) * θ) / (n + 1)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_succ]
  have htarget : (∫ t in -π..θ, f t) =
      (∫ t in -π..θ, Real.exp (κ * Real.cos t)) - (θ + π) * Real.besselI 0 κ := by
    have hc : Continuous (fun t => Real.exp (κ * Real.cos t)) := by fun_prop
    dsimp only [f]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  simp_rw [hterm] at h
  rw [htarget] at h
  have h' := h.div_const (2 * π * Real.besselI 0 κ)
  have he : (2 * π * Real.besselI 0 κ) ≠ 0 := besselI_zero_mul_two_pi_ne_zero κ
  convert h' using 1
  · funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [DLMF.Statistical.Real.vonMisesCDF_def]
    have hI := (Real.besselI_zero_left_pos κ).ne'
    field_simp

-- Keep Temme's hypothesis in the source form; the primed theorem drops it.
-- `_hθ` is a hypothesis of the source statement; the proof does not use it.
/-- The Fourier expansion of the von Mises distribution on `-π ≤ θ ≤ π`:
`F(θ,κ) - (θ+π)/(2π) = ∑_{n ≥ 1} Iₙ(κ) sin(nθ)/(π n I₀(κ))` (Temme (11.87)). The identity
holds for every real `θ`; see `Real.hasSum_vonMisesCDF_fourier'`. -/
theorem Real.hasSum_vonMisesCDF_fourier (κ : ℝ) {θ : ℝ}
    (_hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => Real.besselI (n + 1) κ * Real.sin ((n + 1) * θ) /
      (Real.pi * (n + 1) * Real.besselI 0 κ))
      (Real.vonMisesCDF θ κ - (θ + Real.pi) / (2 * Real.pi)) :=
  Real.hasSum_vonMisesCDF_fourier' κ θ

/-- Reciprocal square root weight from the sine half-angle substitution. -/
private def vonMisesWeight (u : ℝ) : ℝ := (Real.sqrt (1 - u ^ 2))⁻¹

/-- Gaussian factor exp(−2κu²) in the transformed von Mises integral. -/
private def vonMisesGaussian (κ u : ℝ) : ℝ := Real.exp (-2 * κ * u ^ 2)

/-- Coefficient of degree 2n in the reciprocal square root weight. -/
private def vonMisesCoeff (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1 / 2) / n.factorial

/-- Nonnegativity of the reciprocal square root weight. -/
private theorem vonMisesWeight_nonneg (u : ℝ) : 0 ≤ vonMisesWeight u := by
  unfold vonMisesWeight
  positivity

/-- Upper bound for the weight in terms of the distance to the endpoint. -/
private theorem vonMisesWeight_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    vonMisesWeight u ≤ (1 - u) ^ (-(1 / 2) : ℝ) := by
  rw [vonMisesWeight, Real.rpow_neg (by linarith [hu.2]), ← Real.sqrt_eq_rpow]
  apply inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hu.2]))
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)]

/-- Bound the Gaussian factor by a constant depending on the concentration. -/
private theorem vonMisesGaussian_le (κ : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    vonMisesGaussian κ u ≤ Real.exp (2 * |κ|) := by
  unfold vonMisesGaussian
  apply Real.exp_le_exp.mpr
  have hu' : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)]
  calc
    -2 * κ * u ^ 2 ≤ (2 * |κ|) * u ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by linarith [neg_abs_le κ]) (sq_nonneg _)
    _ ≤ 2 * |κ| := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2 * |κ|)

/-- Integrability of the weighted Gaussian on the integration interval. -/
private theorem intervalIntegrable_vonMisesGaussian_weight (κ : ℝ) :
    IntervalIntegrable (fun u => vonMisesGaussian κ u * vonMisesWeight u) volume 0 1 := by
  have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 1 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hh : IntervalIntegrable
      (fun u : ℝ => Real.exp (2 * |κ|) * (1 - u) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hi.comp_sub_left 1).const_mul (Real.exp (2 * |κ|))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one (by finiteness)] at hh ⊢
  refine hh.mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Eventually.of_forall fun u hu => ?_))
  · have hm : Measurable (fun u => vonMisesGaussian κ u * vonMisesWeight u) := by
      unfold vonMisesGaussian vonMisesWeight
      fun_prop
    exact hm.aestronglyMeasurable
  · have hg : 0 ≤ vonMisesGaussian κ u := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (vonMisesWeight_nonneg u))]
    exact mul_le_mul (vonMisesGaussian_le κ hu) (vonMisesWeight_le hu)
      (vonMisesWeight_nonneg u) (Real.exp_pos _).le

/-- Integrability of the weighted Gaussian up to the sine half-angle. -/
private theorem intervalIntegrable_vonMisesGaussian_weight_to_sin (θ κ : ℝ) :
    IntervalIntegrable (fun u => vonMisesGaussian κ u * vonMisesWeight u) volume
      0 (Real.sin (θ / 2)) := by
  let f (u : ℝ) := vonMisesGaussian κ u * vonMisesWeight u
  have he : ∀ u, f (-u) = f u := by simp [f, vonMisesGaussian, vonMisesWeight]
  have hpos : IntervalIntegrable f volume 0 1 := intervalIntegrable_vonMisesGaussian_weight κ
  have hneg : IntervalIntegrable f volume 0 (-1) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := f) (by finiteness)).mp hpos
    simpa only [neg_zero, he] using h
  have hi : IntervalIntegrable f volume (-1) 1 := hneg.symm.trans hpos
  apply hi.mono_set
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact uIcc_subset_Icc (by norm_num) (Real.sin_mem_Icc _)

/-- Express the centered distribution by the integral starting at angle zero. -/
private theorem vonMises_centeredIntegral (θ κ : ℝ) :
    (DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2) * (2 * π * Real.besselI 0 κ) =
      ∫ t in (0 : ℝ)..θ, Real.exp (κ * Real.cos t) := by
  have h0 := Real.vonMisesCDF_neg 0 κ
  rw [neg_zero] at h0
  have h00 : DLMF.Statistical.Real.vonMisesCDF 0 κ = 1 / 2 := by linarith
  rw [← h00]
  simp only [DLMF.Statistical.Real.vonMisesCDF_def, ← sub_div,
    div_mul_cancel₀ _ (besselI_zero_mul_two_pi_ne_zero κ)]
  have hc : Continuous (fun t => Real.exp (κ * Real.cos t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-π) 0) (hc.intervalIntegrable 0 θ)]
  ring

/-- Transform the centered distribution into a weighted Gaussian integral. -/
private theorem vonMises_centered_eq_Gaussian {θ : ℝ} (hθ : θ ∈ Icc (-π) π) (κ : ℝ) :
    (DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2) *
        (π * Real.besselI 0 κ) / Real.exp κ =
      ∫ u in (0 : ℝ)..Real.sin (θ / 2), vonMisesGaussian κ u * vonMisesWeight u := by
  let G (t : ℝ) := ∫ v in (0 : ℝ)..t, Real.exp (κ * Real.cos v)
  let A (u : ℝ) := G (2 * Real.arcsin u) / (2 * Real.exp κ)
  have hg : Continuous (fun t => Real.exp (κ * Real.cos t)) := by fun_prop
  have hG (t : ℝ) : HasDerivAt G (Real.exp (κ * Real.cos t)) t := by
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hA (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt A (vonMisesGaussian κ u * vonMisesWeight u) u := by
    have hArc : HasDerivAt (fun v => 2 * Real.arcsin v)
        (2 * (1 / Real.sqrt (1 - u ^ 2))) u :=
      (Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne).const_mul 2
    have hc : HasDerivAt (fun v => G (2 * Real.arcsin v))
        (Real.exp (κ * Real.cos (2 * Real.arcsin u)) *
          (2 * (1 / Real.sqrt (1 - u ^ 2)))) u := (hG _).comp u hArc
    have hh := hc.div_const (2 * Real.exp κ)
    have hcos : Real.cos (2 * Real.arcsin u) = 1 - 2 * u ^ 2 := by
      rw [Real.cos_two_mul_eq_one_sub, Real.sin_arcsin hu.1.le hu.2.le]
    have hExp : Real.exp (κ * Real.cos (2 * Real.arcsin u)) =
        Real.exp κ * vonMisesGaussian κ u := by
      rw [hcos, vonMisesGaussian, ← Real.exp_add]
      congr 1
      ring
    convert hh using 1
    rw [hExp, vonMisesWeight]
    field_simp [Real.exp_ne_zero]
  have hAc : Continuous A := by
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
    unfold A
    fun_prop
  let b := Real.sin (θ / 2)
  have hmem : b ∈ Icc (-1 : ℝ) 1 := Real.sin_mem_Icc _
  have hi := intervalIntegrable_vonMisesGaussian_weight_to_sin θ κ
  have hIntegral : (∫ u in (0 : ℝ)..b, vonMisesGaussian κ u * vonMisesWeight u) =
      A b - A 0 := by
    rcases le_total 0 b with hb | hb
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hAc.continuousOn
        (fun u hu => hA u ⟨by linarith [hu.1], hu.2.trans_le hmem.2⟩) hi
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hAc.continuousOn
          (fun u hu => hA u ⟨hmem.1.trans_lt hu.1, by linarith [hu.2]⟩) hi.symm]
      ring
  change _ = ∫ u in (0 : ℝ)..b, _
  rw [hIntegral]
  have h0 : A 0 = 0 := by simp [A, G]
  have hasin : Real.arcsin b = θ / 2 :=
    Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [h0, sub_zero]
  dsimp only [A]
  rw [hasin, show 2 * (θ / 2) = θ by ring]
  change _ = (∫ t in (0 : ℝ)..θ, Real.exp (κ * Real.cos t)) / (2 * Real.exp κ)
  rw [← vonMises_centeredIntegral]
  ring

/-- The constant coefficient of the weight expansion is one. -/
private theorem vonMisesCoeff_zero : vonMisesCoeff 0 = 1 := by
  simp [vonMisesCoeff]

/-- Recurrence for successive coefficients of the weight expansion. -/
private theorem vonMisesCoeff_succ (n : ℕ) :
    vonMisesCoeff (n + 1) = ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) * vonMisesCoeff n := by
  rw [vonMisesCoeff, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  unfold vonMisesCoeff
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Nonnegativity of the expansion coefficients. -/
private theorem vonMisesCoeff_nonneg (n : ℕ) : 0 ≤ vonMisesCoeff n := by
  induction n with
  | zero => simp [vonMisesCoeff_zero]
  | succ n ih =>
    rw [vonMisesCoeff_succ]
    exact mul_nonneg (by positivity) ih

/-- Even power series for the reciprocal square root weight inside the unit interval. -/
private theorem hasSum_vonMisesWeight {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => vonMisesCoeff n * u ^ (2 * n)) (vonMisesWeight u) := by
  have hp₁ : 0 < 1 + u := by linarith [hu.1]
  have hp₂ : 0 < 1 - u := by linarith [hu.2]
  have hp : u ^ 2 < 1 := by nlinarith [mul_pos hp₁ hp₂]
  have hz : ‖((u ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]
  have h := DLMF.Hypergeometric.hasSum_pochhammer_div_factorial
    (β := ((1 / 2 : ℝ) : ℂ)) hz
  rw [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - u ^ 2),
    Real.rpow_neg (by linarith : 0 ≤ 1 - u ^ 2), ← Real.sqrt_eq_rpow] at h
  have hRe := Complex.hasSum_re h
  simp only [Complex.ofReal_re, vonMisesWeight] at hRe ⊢
  refine hRe.congr_fun fun n => ?_
  rw [DLMF.Hypergeometric.pochhammer_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_mul]
  rfl

/-- The convergent Gaussian-moment expansion of the von Mises distribution for every real
`κ` and `-π ≤ θ ≤ π`: `(F(θ,κ) - 1/2) π I₀(κ) e^{-κ} = ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)`, from
`cos t = 1 - 2 sin²(t/2)`, the substitution `u = sin(t/2)` and the binomial series of
`(1-u²)^{-1/2}`. Stronger than Temme (11.88), which assumes `κ > 0`. -/
theorem Real.hasSum_vonMisesGaussianMoment' {κ θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
      Real.vonMisesGaussianMoment n θ κ)
      ((Real.vonMisesCDF θ κ - 1 / 2) *
        (Real.pi * Real.besselI 0 κ) / Real.exp κ) := by
  let b := Real.sin (θ / 2)
  let F (n : ℕ) (u : ℝ) := vonMisesCoeff n * (vonMisesGaussian κ u * u ^ (2 * n))
  let f (u : ℝ) := vonMisesGaussian κ u * vonMisesWeight u
  have hlim (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : HasSum (fun n => F n u) (f u) := by
    refine ((hasSum_vonMisesWeight hu).mul_left (vonMisesGaussian κ u)).congr_fun fun n => ?_
    dsimp only [F]
    ring
  have hui : uIoo 0 b ⊆ Ioo (-1 : ℝ) 1 :=
    uIoo_subset_Ioo (by norm_num) (Real.sin_mem_Icc _)
  have he : ∀ᵐ u ∂volume, u ∈ uIoc 0 b → u ∈ Ioo (-1 : ℝ) 1 := by
    have hs : uIoo 0 b =ᵐ[volume] uIoc 0 b := Ioo_ae_eq_Ioc
    filter_upwards [hs] with u hu hb using hui (hu.mpr hb)
  have hi : IntervalIntegrable (fun u => ∑' n, F n u) volume 0 b :=
    (intervalIntegrable_vonMisesGaussian_weight_to_sin θ κ).congr_uIoo
      (fun u hu => (hlim u (hui hu)).tsum_eq.symm)
  have hF (n : ℕ) : Continuous (F n) := by
    unfold F vonMisesGaussian
    fun_prop
  rw [vonMises_centered_eq_Gaussian hθ κ]
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := b) (F := F) (f := f) F
    (fun n => (hF n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun u _ => by
      have hu : 0 ≤ u ^ (2 * n) := by rw [pow_mul]; positivity
      have hg : 0 ≤ vonMisesGaussian κ u := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (vonMisesCoeff_nonneg _) (mul_nonneg hg hu))])
    (he.mono fun u hu huv => (hlim u (hu huv)).summable) hi
    (he.mono fun u hu huv => hlim u (hu huv))
  refine h.congr_fun fun n => ?_
  simp only [F, vonMisesGaussian, vonMisesCoeff, intervalIntegral.integral_const_mul,
    DLMF.Statistical.Real.vonMisesGaussianMoment_def, b]

-- Keep Temme's hypothesis in the source form; the primed theorem drops it.
-- `_hκ` is a hypothesis of the source statement; the proof does not use it.
/-- The convergent Gaussian-moment expansion of the von Mises distribution for `κ > 0` and
`-π ≤ θ ≤ π`: `(F(θ,κ) - 1/2) π I₀(κ) e^{-κ} = ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)` (Temme (11.88)). The
sign of `κ` is not needed; see `Real.hasSum_vonMisesGaussianMoment'`. -/
theorem Real.hasSum_vonMisesGaussianMoment {κ θ : ℝ} (_hκ : 0 < κ)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
      Real.vonMisesGaussianMoment n θ κ)
      ((Real.vonMisesCDF θ κ - 1 / 2) *
        (Real.pi * Real.besselI 0 κ) / Real.exp κ) :=
  Real.hasSum_vonMisesGaussianMoment' hθ

/-- Evaluate the Gaussian moment for a positive upper endpoint. -/
private theorem vonMisesGaussianMoment_of_pos_endpoint {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x)
    (n : ℕ) :
    ((∫ u in (0 : ℝ)..x, vonMisesGaussian κ u * u ^ (2 * n) : ℝ) : ℂ) =
      DLMF.Confluent.lowerIncompleteGamma (n + 1 / 2) (2 * κ * x ^ 2) /
        (2 * ((2 * κ : ℝ) ^ ((n : ℝ) + 1 / 2) : ℝ)) := by
  let B : ℝ := 2 * κ
  let s : ℝ := n + 1 / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hsx : 0 < B * x ^ 2 := by positivity
  let f (u : ℝ) := B * u ^ 2
  let g (t : ℝ) := t ^ (s - 1) * Real.exp (-t)
  have hc : Continuous f := by unfold f; fun_prop
  have hd (u : ℝ) : HasDerivAt f (2 * B * u) u := by
    have hu := (((hasDerivAt_id' u).pow 2).const_mul B)
    convert hu using 1
    ring
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := x)
    (f := f) (f' := fun u => 2 * B * u) (g := g) hc.continuousOn (fun u _ => hd u)
    (fun u hu => by
      have hu0 : 0 ≤ u := by
        simpa only [min_eq_left hx.le] using hu.1.le
      positivity)
  have hpoint (u : ℝ) (hu : 0 < u) :
      g (f u) * (2 * B * u) = (2 * B ^ s) * (vonMisesGaussian κ u * u ^ (2 * n)) := by
    have hr : 2 * (s - 1) = ((2 * n : ℕ) : ℝ) - 1 := by
      dsimp only [s]
      push_cast
      ring
    have hBpow : B ^ (s - 1) = B ^ s / B := Real.rpow_sub_one hB.ne' _
    dsimp only [f, g, vonMisesGaussian]
    rw [Real.mul_rpow hB.le (sq_nonneg u), ← Real.rpow_natCast u 2,
      ← Real.rpow_mul hu.le, Nat.cast_ofNat, hr, Real.rpow_sub_one hu.ne',
      Real.rpow_natCast, hBpow]
    have he : -(B * u ^ 2) = -2 * κ * u ^ 2 := by dsimp only [B]; ring
    simp only [Real.rpow_ofNat, he]
    field_simp
  have hSub' : (2 * B ^ s) * (∫ u in (0 : ℝ)..x, vonMisesGaussian κ u * u ^ (2 * n)) =
      ∫ t in (0 : ℝ)..(B * x ^ 2), g t := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ u in (0 : ℝ)..x, (g ∘ f) u * (2 * B * u) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hx.le
        intro u hu
        exact (hpoint u hu.1).symm
      _ = _ := by simpa [f] using hSub
  have hcast : ((s : ℝ) : ℂ) = n + 1 / 2 := by dsimp only [s]; push_cast; rfl
  change _ = _ / (2 * ((B ^ s : ℝ) : ℂ))
  have harg : 2 * (κ : ℂ) * (x : ℂ) ^ 2 = ((B * x ^ 2 : ℝ) : ℂ) := by
    dsimp only [B]
    push_cast
    ring
  rw [← hcast, harg, DLMF.Confluent.lowerIncompleteGamma_ofReal hs hsx,
    TauCeti.lowerIncompleteGamma_eq_integral hsx.le]
  change _ = ((∫ t in (0 : ℝ)..(B * x ^ 2), g t : ℝ) : ℂ) / _
  rw [← hSub']
  push_cast
  have hN : ((B ^ s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos hB _).ne'
  field_simp

/-- The Gaussian moments as lower incomplete Gamma functions: for `κ > 0`,
`Φₙ(θ,κ) = sign(sin(θ/2)) γ(n + 1/2, 2κ sin²(θ/2)) / (2 (2κ)^{n+1/2})` (Temme (11.89)); the sign
factor accounts for a negative upper limit `sin(θ/2)`. -/
theorem Real.vonMisesGaussianMoment_eq_lowerIncompleteGamma {κ : ℝ} (hκ : 0 < κ)
    (n : ℕ) (θ : ℝ) :
    (Real.vonMisesGaussianMoment n θ κ : ℂ) =
      (if Real.sin (θ / 2) < 0 then (-1 : ℝ) else if Real.sin (θ / 2) = 0 then 0 else 1) *
        DLMF.Confluent.lowerIncompleteGamma (n + 1 / 2)
          (2 * κ * Real.sin (θ / 2) ^ 2) /
        (2 * ((2 * κ : ℝ) ^ ((n : ℝ) + 1 / 2) : ℝ)) := by
  let b := Real.sin (θ / 2)
  let f (u : ℝ) := vonMisesGaussian κ u * u ^ (2 * n)
  have he (u : ℝ) : f (-u) = f u := by
    simp [f, vonMisesGaussian, pow_mul]
  change ((∫ u in (0 : ℝ)..b, f u : ℝ) : ℂ) =
    (if b < 0 then (-1 : ℝ) else if b = 0 then 0 else 1) * _ / _
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have h := vonMisesGaussianMoment_of_pos_endpoint hκ (neg_pos.mpr hb) n
    change ((∫ u in (0 : ℝ)..(-b), f u : ℝ) : ℂ) = _ at h
    have hneg : (∫ u in (0 : ℝ)..(-b), f u) = -(∫ u in (0 : ℝ)..b, f u) := by
      simpa only [he, neg_neg, neg_zero, intervalIntegral.integral_symm b 0] using
        (intervalIntegral.integral_comp_neg (a := 0) (b := -b) (f := f))
    rw [hneg] at h
    simp only [Complex.ofReal_neg, neg_sq] at h
    simp only [hb, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_div]
    exact (neg_eq_iff_eq_neg.mp h)
  · simp [hb]
  · simp only [hb.not_gt, hb.ne', ↓reduceIte, Complex.ofReal_one, one_mul]
    exact vonMisesGaussianMoment_of_pos_endpoint hκ hb n

/-- Normalization exp(κ)/(π I₀(κ)) of the transformed integral. -/
private def vonMisesNormalization (κ : ℝ) : ℝ := Real.exp κ / (π * Real.besselI 0 κ)

/-- Modified Bessel function I₀ scaled by √κ exp(−κ). -/
private def besselI0Scale (κ : ℝ) : ℝ := Real.sqrt κ * Real.exp (-κ) * Real.besselI 0 κ

/-- Limiting constant 1/√(2π) of the scaled Bessel function. -/
private def besselI0Limit : ℝ := (Real.sqrt (2 * π))⁻¹

/-- Positivity of the limiting constant of the scaled Bessel function. -/
private theorem besselI0Limit_pos : 0 < besselI0Limit := by
  unfold besselI0Limit
  positivity

/-- Positivity of the normalization factor. -/
private theorem vonMisesNormalization_pos (κ : ℝ) : 0 < vonMisesNormalization κ := by
  unfold vonMisesNormalization
  exact div_pos (Real.exp_pos _) (mul_pos Real.pi_pos (Real.besselI_zero_left_pos _))

/-- Express the normalization in terms of the scaled Bessel function. -/
private theorem vonMisesNormalization_eq {κ : ℝ} (hκ : 0 < κ) :
    vonMisesNormalization κ = Real.sqrt κ / (π * besselI0Scale κ) := by
  have hI := (Real.besselI_zero_left_pos κ).ne'
  have he := Real.exp_ne_zero κ
  have hs := (Real.sqrt_pos.mpr hκ).ne'
  unfold besselI0Scale vonMisesNormalization
  rw [Real.exp_neg]
  field_simp

/-- Eventual bounds on the scaled Bessel function. -/
private theorem besselI0Scale_bounds :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ κ ≥ A,
      besselI0Limit / 2 ≤ besselI0Scale κ ∧ besselI0Scale κ ≤ 3 * besselI0Limit / 2 ∧
        |besselI0Scale κ - besselI0Limit| ≤ C / κ := by
  have hne (n : ℕ) : 1 + 2 * (0 : ℂ) ≠ -(n : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C, hC, hO⟩ := (DLMF.Bessel.besselI_sub_exp_isBigO hne).exists_pos
  obtain ⟨a, ha⟩ := eventually_atTop.1 hO.bound
  let A := max 1 (max a (2 * C / besselI0Limit))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, A, hC, hA, fun κ hκ => ?_⟩
  have hκ0 : 0 < κ := hA.trans_le hκ
  have h := ha κ ((le_max_left _ _).trans ((le_max_right _ _).trans hκ))
  have hI : DLMF.Bessel.besselI 0 (κ : ℂ) = (Real.besselI 0 κ : ℂ) := by
    simpa only [Complex.ofReal_zero] using DLMF.Bessel.besselI_ofReal 0 hκ0.le
  simp only [hI, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hκ0.le _))] at h
  have hm := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sqrt_nonneg κ) (Real.exp_pos (-κ)).le)
  have he : Real.exp (-κ) * Real.exp κ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hL : Real.sqrt κ * Real.exp (-κ) * (Real.exp κ / Real.sqrt (2 * π * κ)) =
      besselI0Limit := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
    unfold besselI0Limit
    have hs := (Real.sqrt_pos.mpr hκ0).ne'
    have hπ := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne'
    field_simp
    linear_combination he
  have hR : Real.sqrt κ * κ ^ (-(3 / 2) : ℝ) = κ⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hκ0]
    norm_num [Real.rpow_neg_one]
  have hb : |besselI0Scale κ - besselI0Limit| ≤ C / κ := by
    rw [show besselI0Scale κ - besselI0Limit = Real.sqrt κ * Real.exp (-κ) *
          (Real.besselI 0 κ - Real.exp κ / Real.sqrt (2 * π * κ)) by
      rw [mul_sub, hL]; rfl]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ Real.sqrt κ * Real.exp (-κ) * (C * (Real.exp κ * κ ^ (-(3 / 2) : ℝ))) := hm
      _ = C * (Real.sqrt κ * κ ^ (-(3 / 2) : ℝ)) * (Real.exp (-κ) * Real.exp κ) := by ring
      _ = _ := by rw [he, mul_one, hR]; rfl
  have hCκ : C / κ ≤ besselI0Limit / 2 := by
    have h' : 2 * C / besselI0Limit ≤ κ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hκ)
    apply (div_le_iff₀ hκ0).2
    have h'' := (div_le_iff₀ besselI0Limit_pos).mp h'
    linarith
  have h := abs_le.mp (hb.trans hCκ)
  exact ⟨by linarith [h.1], by linarith [h.2], hb⟩

/-- Ratio formula comparing the normalization with its leading asymptotic term. -/
private theorem vonMisesNormalization_ratio {κ : ℝ} (hκ : 0 < κ)
    (h₁ : besselI0Limit / 2 ≤ besselI0Scale κ)
    (h₂ : besselI0Scale (κ / 2) ≤ 3 * besselI0Limit / 2) :
    vonMisesNormalization κ / vonMisesNormalization (κ / 2) ≤ 6 := by
  have hκ' : 0 < κ / 2 := half_pos hκ
  have h₁' : 0 < besselI0Scale κ := (half_pos besselI0Limit_pos).trans_le h₁
  have h₂' : 0 < besselI0Scale (κ / 2) := by
    unfold besselI0Scale
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hκ') (Real.exp_pos _))
      (Real.besselI_zero_left_pos _)
  have he : Real.sqrt κ = Real.sqrt 2 * Real.sqrt (κ / 2) := by
    conv_lhs => rw [show κ = 2 * (κ / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : Real.sqrt (κ / 2) ≠ 0 := (Real.sqrt_pos.mpr hκ').ne'
  have hb : besselI0Scale (κ / 2) / besselI0Scale κ ≤ 3 := by
    apply (div_le_iff₀ h₁').2
    linarith
  calc
    _ = Real.sqrt 2 * (besselI0Scale (κ / 2) / besselI0Scale κ) := by
      rw [vonMisesNormalization_eq hκ, vonMisesNormalization_eq hκ', he]
      field_simp [Real.pi_ne_zero]
    _ ≤ 2 * 3 := by
      gcongr
      exact (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)
    _ = _ := by norm_num

/-- Evaluate the weighted Gaussian integral up to the full endpoint. -/
private theorem integral_vonMisesGaussian_weight_full (κ : ℝ) :
    (∫ u in (0 : ℝ)..1, vonMisesGaussian κ u * vonMisesWeight u) =
      1 / (2 * vonMisesNormalization κ) := by
  have h := vonMises_centered_eq_Gaussian
    (θ := π) ⟨by linarith [Real.pi_pos], le_rfl⟩ κ
  simp only [DLMF.Statistical.Real.vonMisesCDF_pi, Real.sin_pi_div_two] at h
  rw [← h]
  unfold vonMisesNormalization
  have hI := (Real.besselI_zero_left_pos κ).ne'
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
  ring

/-- An even integrand on the angle interval may be bounded using its positive half. -/
private theorem abs_integral_even_le {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (he : ∀ u, f (-u) = f u)
    (hG : ∀ u, 0 ≤ g u) (hle : ∀ u ∈ Ioo (0 : ℝ) 1, |f u| ≤ g u)
    {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) :
    |∫ u in (0 : ℝ)..b, f u| ≤ ∫ u in (0 : ℝ)..1, g u := by
  have h (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
      |∫ u in (0 : ℝ)..c, f u| ≤ ∫ u in (0 : ℝ)..1, g u := by
    have hu : uIcc 0 c ⊆ uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hc, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hc'
    have hfa : IntervalIntegrable (fun u => |f u|) volume 0 c := by
      simpa only [Real.norm_eq_abs] using (hf.mono_set hu).norm
    calc
      _ ≤ ∫ u in (0 : ℝ)..c, |f u| := intervalIntegral.abs_integral_le_integral_abs hc
      _ ≤ ∫ u in (0 : ℝ)..c, g u := intervalIntegral.integral_mono_on_of_le_Ioo
        hc hfa (hg.mono_set hu) (fun u hu => hle u ⟨hu.1, hu.2.trans_le hc'⟩)
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hc hc'
        (Eventually.of_forall hG) hg
  by_cases hb0 : 0 ≤ b
  · exact h b hb0 hb.2
  · have hh : (∫ u in (0 : ℝ)..(-b), f u) = -(∫ u in (0 : ℝ)..b, f u) := by
      simpa only [he, neg_neg, neg_zero, intervalIntegral.integral_symm b 0] using
        (intervalIntegral.integral_comp_neg (a := 0) (b := -b) (f := f))
    have h' := h (-b) (by linarith) (by linarith [hb.1])
    rwa [hh, abs_neg] at h'

/-- The coefficients of the weight expansion decrease with the index. -/
private theorem antitone_vonMisesCoeff : Antitone vonMisesCoeff := by
  apply antitone_nat_of_succ_le
  intro n
  rw [vonMisesCoeff_succ]
  have hr : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_of_le_one_left (vonMisesCoeff_nonneg _) hr

/-- Truncated even power series of the reciprocal square root weight. -/
private def vonMisesPolynomial (N : ℕ) (u : ℝ) : ℝ :=
  ∑ n ∈ range N, vonMisesCoeff n * u ^ (2 * n)

/-- Bound the tail after truncating the weight expansion. -/
private theorem vonMisesWeight_remainder_bound {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (N : ℕ) :
    0 ≤ vonMisesWeight u - vonMisesPolynomial N u ∧
      vonMisesWeight u - vonMisesPolynomial N u ≤ u ^ (2 * N) * vonMisesWeight u := by
  let r := u ^ 2
  have hr : 0 ≤ r := sq_nonneg u
  have hS : HasSum (fun n => vonMisesCoeff n * r ^ n) (vonMisesWeight u) := by
    simpa only [r, pow_mul] using hasSum_vonMisesWeight hu
  have hT : HasSum (fun n => vonMisesCoeff (n + N) * r ^ (n + N))
      (vonMisesWeight u - vonMisesPolynomial N u) := by
    have h := (hasSum_nat_add_iff' (G := ℝ) (g := vonMisesWeight u)
      (f := fun n : ℕ => vonMisesCoeff n * r ^ n) N).mpr hS
    have he : (∑ n ∈ range N, vonMisesCoeff n * r ^ n) = vonMisesPolynomial N u := by
      simp only [vonMisesPolynomial, r, pow_mul]
    rw [he] at h
    exact h
  constructor
  · rw [← hT.tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (vonMisesCoeff_nonneg _) (pow_nonneg hr _)
  · have hU := hS.mul_left (r ^ N)
    rw [pow_mul, ← hT.tsum_eq, ← hU.tsum_eq]
    apply hT.summable.tsum_le_tsum _ hU.summable
    intro n
    rw [pow_add]
    calc
      _ ≤ vonMisesCoeff n * (r ^ n * r ^ N) :=
        mul_le_mul_of_nonneg_right (antitone_vonMisesCoeff (Nat.le_add_right n N))
          (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
      _ = _ := by ring

/-- Gaussian decay bound after multiplication by an even power. -/
private theorem vonMisesGaussian_mul_pow_le {κ : ℝ} (hκ : 0 < κ) (u : ℝ) (N : ℕ) :
    vonMisesGaussian κ u * u ^ (2 * N) ≤
      (N.factorial / κ ^ N) * vonMisesGaussian (κ / 2) u := by
  have h := (div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (κ * u ^ 2) (by positivity) N)
  have hn := pow_ne_zero N hκ.ne'
  unfold vonMisesGaussian
  calc
    _ = (Real.exp (-2 * κ * u ^ 2) / κ ^ N) * (κ * u ^ 2) ^ N := by
      rw [mul_pow, pow_mul]
      field_simp
    _ ≤ (Real.exp (-2 * κ * u ^ 2) / κ ^ N) * (Real.exp (κ * u ^ 2) * N.factorial) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (N.factorial / κ ^ N) * (Real.exp (-2 * κ * u ^ 2) * Real.exp (κ * u ^ 2)) := by
      ring
    _ = _ := by rw [← Real.exp_add, show -2 * κ * u ^ 2 + κ * u ^ 2 =
        -2 * (κ / 2) * u ^ 2 by ring]

/-- Continuity of the Gaussian times the truncated weight expansion. -/
private theorem continuous_vonMisesGaussian_mul_polynomial (κ : ℝ) (N : ℕ) :
    Continuous (fun u => vonMisesGaussian κ u * vonMisesPolynomial N u) := by
  unfold vonMisesGaussian vonMisesPolynomial
  fun_prop

/-- The Gaussian-moment expansion is asymptotic uniformly in the angle: for every `N` there
are `C, A > 0` such that for `κ ≥ A` and `-π ≤ θ ≤ π` the error of the `N`-term truncation of
Temme (11.88) is at most `C κ^{-N}`. For `N = 0` this is the boundedness of `F - 1/2`. -/
theorem Real.vonMisesCDF_gaussian_uniform (N : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ κ ≥ A, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.vonMisesCDF θ κ - 1 / 2 - Real.exp κ / (Real.pi * Real.besselI 0 κ) *
        ∑ n ∈ Finset.range N, (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
          Real.vonMisesGaussianMoment n θ κ| ≤ C * κ ^ (-(N : ℝ)) := by
  obtain ⟨_, A, _, hA, hB⟩ := besselI0Scale_bounds
  refine ⟨3 * N.factorial, 2 * A, by positivity, by positivity, fun κ hκ θ hθ => ?_⟩
  have hκ' : 0 < κ := (show 0 < 2 * A by positivity).trans_le hκ
  have hRatio := vonMisesNormalization_ratio hκ' (hB κ (by linarith)).1
    (hB (κ / 2) (by linarith)).2.1
  let b := Real.sin (θ / 2)
  let f (u : ℝ) := vonMisesGaussian κ u *
    (vonMisesWeight u - vonMisesPolynomial N u)
  let g (u : ℝ) := (N.factorial / κ ^ N) * (vonMisesGaussian (κ / 2) u * vonMisesWeight u)
  have hf : IntervalIntegrable f volume 0 1 := by
    simp only [f, mul_sub]
    exact (intervalIntegrable_vonMisesGaussian_weight κ).sub
      ((continuous_vonMisesGaussian_mul_polynomial κ N).intervalIntegrable _ _)
  have hg : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_vonMisesGaussian_weight (κ / 2)).const_mul _
  have hAbs := abs_integral_even_le hf hg
    (fun u => by simp [f, vonMisesGaussian, vonMisesWeight, vonMisesPolynomial, pow_mul])
    (fun u => mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
      (vonMisesWeight_nonneg u)))
    (fun u hu => by
      have hh := vonMisesWeight_remainder_bound ⟨by linarith [hu.1], hu.2⟩ N
      have hG : 0 ≤ vonMisesGaussian κ u := (Real.exp_pos _).le
      rw [show |f u| = f u from abs_of_nonneg (mul_nonneg hG hh.1)]
      calc
        f u ≤ vonMisesGaussian κ u * (u ^ (2 * N) * vonMisesWeight u) :=
          mul_le_mul_of_nonneg_left hh.2 hG
        _ = (vonMisesGaussian κ u * u ^ (2 * N)) * vonMisesWeight u := by ring
        _ ≤ g u := by
          unfold g
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (vonMisesGaussian_mul_pow_le hκ' u N)
            (vonMisesWeight_nonneg u))
    (b := b) (Real.sin_mem_Icc _)
  have hCDF : DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2 =
      vonMisesNormalization κ * ∫ u in (0 : ℝ)..b, vonMisesGaussian κ u * vonMisesWeight u := by
    rw [← vonMises_centered_eq_Gaussian hθ κ]
    unfold vonMisesNormalization
    have hI := (Real.besselI_zero_left_pos κ).ne'
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
  have hP : (∑ n ∈ range N, (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
      DLMF.Statistical.Real.vonMisesGaussianMoment n θ κ) =
      ∫ u in (0 : ℝ)..b, vonMisesGaussian κ u * vonMisesPolynomial N u := by
    simp only [vonMisesPolynomial, mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro n _
      simp only [DLMF.Statistical.Real.vonMisesGaussianMoment_def, vonMisesGaussian, b]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by unfold vonMisesCoeff; ring
    · intro n _
      apply Continuous.intervalIntegrable
      unfold vonMisesGaussian
      fun_prop
  change |DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2 -
    vonMisesNormalization κ * _| ≤ _
  rw [hCDF, hP, ← mul_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_vonMisesGaussian_weight_to_sin θ κ)
    ((continuous_vonMisesGaussian_mul_polynomial κ N).intervalIntegrable _ _)]
  simp_rw [← mul_sub]
  change |vonMisesNormalization κ * ∫ u in (0 : ℝ)..b, f u| ≤ _
  rw [abs_mul, abs_of_pos (vonMisesNormalization_pos κ)]
  calc
    _ ≤ vonMisesNormalization κ * ∫ u in (0 : ℝ)..1, g u :=
      mul_le_mul_of_nonneg_left hAbs (vonMisesNormalization_pos κ).le
    _ = (N.factorial / κ ^ N) / 2 *
        (vonMisesNormalization κ / vonMisesNormalization (κ / 2)) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_vonMisesGaussian_weight_full]
      ring
    _ ≤ (N.factorial / κ ^ N) / 2 * 6 := by
      exact mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hκ'.le, Real.rpow_natCast]
      ring

/-- The weight is at least one in the interior of the unit interval. -/
private theorem vonMisesWeight_one_le {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    1 ≤ vonMisesWeight u := by
  have ht : 0 < 1 - u ^ 2 := by
    have h := mul_pos (show 0 < 1 + u by linarith [hu.1]) (sub_pos.mpr hu.2)
    nlinarith
  unfold vonMisesWeight
  rw [one_le_inv₀ (Real.sqrt_pos.mpr ht), Real.sqrt_le_one]
  nlinarith

/-- Bound the normalized zeroth Gaussian moment in absolute value. -/
private theorem abs_vonMisesGaussianMoment_zero_mul_normalization (θ κ : ℝ) :
    vonMisesNormalization κ * |DLMF.Statistical.Real.vonMisesGaussianMoment 0 θ κ| ≤ 1 / 2 := by
  have hi : Continuous (vonMisesGaussian κ) := by unfold vonMisesGaussian; fun_prop
  have h := abs_integral_even_le (hi.intervalIntegrable 0 1)
    (intervalIntegrable_vonMisesGaussian_weight κ)
    (fun u => by simp [vonMisesGaussian])
    (fun u => mul_nonneg (Real.exp_pos _).le (vonMisesWeight_nonneg u))
    (fun u hu => by
      have hG : 0 ≤ vonMisesGaussian κ u := (Real.exp_pos _).le
      rw [abs_of_nonneg hG]
      exact le_mul_of_one_le_right hG (vonMisesWeight_one_le hu))
    (Real.sin_mem_Icc (θ / 2))
  rw [integral_vonMisesGaussian_weight_full] at h
  have hpos := vonMisesNormalization_pos κ
  simp only [DLMF.Statistical.Real.vonMisesGaussianMoment_def, mul_zero, pow_zero, mul_one]
  change vonMisesNormalization κ * |∫ u in (0 : ℝ)..Real.sin (θ / 2),
    vonMisesGaussian κ u| ≤ _
  calc
    _ ≤ vonMisesNormalization κ * (1 / (2 * vonMisesNormalization κ)) :=
      mul_le_mul_of_nonneg_left h hpos.le
    _ = _ := by field_simp [hpos.ne']

/-- Evaluate the zeroth Gaussian moment with the limiting normalization. -/
private theorem vonMisesGaussianMoment_zero_scaled {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) :
    (Real.sqrt κ / (π * besselI0Limit)) *
        DLMF.Statistical.Real.vonMisesGaussianMoment 0 θ κ =
      TauCeti.Real.erf (Real.sqrt (2 * κ) * Real.sin (θ / 2)) / 2 := by
  let c := Real.sqrt (2 * κ)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hπ := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let b := Real.sin (θ / 2)
  have hscale : Real.sqrt κ / (π * besselI0Limit) = c / Real.sqrt π := by
    dsimp only [besselI0Limit, c]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h₂ := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hInt : (∫ u in (0 : ℝ)..b, Real.exp (-(c * u) ^ 2)) =
      DLMF.Statistical.Real.vonMisesGaussianMoment 0 θ κ := by
    simp only [DLMF.Statistical.Real.vonMisesGaussianMoment_def, mul_zero, pow_zero, mul_one]
    apply intervalIntegral.integral_congr
    intro u _
    change Real.exp (-(c * u) ^ 2) = Real.exp (-2 * κ * u ^ 2)
    rw [mul_pow, show c ^ 2 = 2 * κ from Real.sq_sqrt (by positivity)]
    congr 1
    ring
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := b)
    (fun u : ℝ => Real.exp (-u ^ 2)) c
  simp only [smul_eq_mul, mul_zero, hInt] at h
  rw [hscale, TauCeti.Real.erf_def, ← h]
  ring

/-- The leading error-function approximation is uniform in the angle: there are `C, A > 0`
such that `|F(θ,κ) - erfc(-√(2κ) sin(θ/2))/2| ≤ C/κ` for `κ ≥ A` and `-π ≤ θ ≤ π`
(Temme (11.88)–(11.89)). -/
theorem Real.vonMisesCDF_erfc_uniform :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ κ ≥ A, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.vonMisesCDF θ κ -
        TauCeti.Real.erfc (-Real.sqrt (2 * κ) * Real.sin (θ / 2)) / 2| ≤ C / κ := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hG⟩ := Real.vonMisesCDF_gaussian_uniform 1
  obtain ⟨C₂, A₂, hC₂, hA₂, hB⟩ := besselI0Scale_bounds
  refine ⟨C₁ + C₂ / (2 * besselI0Limit), max A₁ A₂, by positivity [besselI0Limit_pos],
    hA₁.trans_le (le_max_left _ _), fun κ hκ θ hθ => ?_⟩
  have hκ₁ := (le_max_left A₁ A₂).trans hκ
  have hκ₂ := (le_max_right A₁ A₂).trans hκ
  have hκ' := hA₁.trans_le hκ₁
  let M := DLMF.Statistical.Real.vonMisesGaussianMoment 0 θ κ
  let L := Real.sqrt κ / (π * besselI0Limit)
  let W := vonMisesNormalization κ
  have hR : |DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2 - W * M| ≤ C₁ / κ := by
    have h := hG κ hκ₁ θ hθ
    simpa [vonMisesNormalization, W, M, Nat.cast_one, Real.rpow_neg_one, div_eq_mul_inv] using h
  have hBound := hB κ hκ₂
  have hPos : 0 < besselI0Scale κ := (half_pos besselI0Limit_pos).trans_le hBound.1
  have hWL : W - L = W * ((besselI0Limit - besselI0Scale κ) / besselI0Limit) := by
    dsimp only [W, L]
    rw [vonMisesNormalization_eq hκ']
    field_simp [Real.pi_ne_zero, hPos.ne', besselI0Limit_pos.ne']
  have hMoment : W * |M| ≤ 1 / 2 := abs_vonMisesGaussianMoment_zero_mul_normalization θ κ
  have hQ : |(W - L) * M| ≤ (C₂ / (2 * besselI0Limit)) / κ := by
    rw [hWL, abs_mul, abs_mul, abs_of_pos (vonMisesNormalization_pos κ), abs_div,
      abs_of_pos besselI0Limit_pos, abs_sub_comm besselI0Limit]
    calc
      _ = (W * |M|) * (|besselI0Scale κ - besselI0Limit| / besselI0Limit) := by ring
      _ ≤ (1 / 2) * ((C₂ / κ) / besselI0Limit) :=
        mul_le_mul hMoment (div_le_div_of_nonneg_right hBound.2.2 besselI0Limit_pos.le)
          (by positivity [besselI0Limit_pos]) (by norm_num)
      _ = _ := by ring
  rw [neg_mul, TauCeti.Real.erfc_def, TauCeti.Real.erf_neg, sub_neg_eq_add, add_div,
    ← vonMisesGaussianMoment_zero_scaled hκ' θ]
  have he : DLMF.Statistical.Real.vonMisesCDF θ κ - (1 / 2 + L * M) =
      (DLMF.Statistical.Real.vonMisesCDF θ κ - 1 / 2 - W * M) + (W - L) * M := by ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hR hQ).trans_eq (by ring))

end DLMF.Statistical
