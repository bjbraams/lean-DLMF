/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Bessel.GrafCylinder
import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Mathieu.Modified.Basic.IntegralKernels
import DLMF.Mathieu.Modified.BesselSeries
import DLMF.Mathieu.Modified.CrossSeries
import all DLMF.Mathieu.Modified.Properties
import all DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMF.Mathieu.Modified.Wronskians
import all DLMF.Mathieu.Modified.AsymptoticLeading
import DLMF.Mathieu.Noninteger.Eigenfunctions
import DLMF.Mathieu.Noninteger.Fourier
import DLMF.Mathieu.Noninteger.ExpSeries
import DLMF.Mathieu.Basic.FundamentalSolutions
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMFMathlib.MeasureTheory.Integral.IntervalSymmetry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The modified Mathieu cylinder kernel and its Fourier expansion

Graf's addition theorem gives the Fourier expansion of the cylinder kernel for
`Re z > 0`. Integrating the series against the angular Mathieu function selects
its Fourier coefficients and yields the modified Mathieu cross-product series.
At integer orders reflection about the midpoint projects the exponential kernel
onto its cosine or sine part and relates the half-period integrals.
-/

noncomputable section

open Complex
open scoped Real

namespace DLMF.Mathieu

open DLMF.Bessel DLMF.Bessel.Graf
open MeasureTheory

/-- The Mathieu cylinder functions are the four logarithmic cylinder lifts. -/
private lemma cylinderFamily_lift {h : ℂ} (hh : h ≠ 0) {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    ∃ C ∈ DLMF.Bessel.Graf.families, ∀ μ z : ℂ, mathieuCylExp j μ h z = C μ (log h + z) := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨besselJOnLog, by simp [DLMF.Bessel.Graf.families],
      HankelExpansion.besselJExp_eq_besselJOnLog_of_ne_zero hh⟩
  · exact ⟨besselYOnLog, by simp [DLMF.Bessel.Graf.families],
      HankelExpansion.besselYExp_eq_besselYOnLog_of_ne_zero hh⟩
  · exact ⟨hankelH1OnLog, by simp [DLMF.Bessel.Graf.families],
      HankelExpansion.mathieuCylExp_eq_logarithmic_of_ne_zero hh true⟩
  · exact ⟨hankelH2OnLog, by simp [DLMF.Bessel.Graf.families],
      HankelExpansion.mathieuCylExp_eq_logarithmic_of_ne_zero hh false⟩

/-- The two Graf shifts for the modified Mathieu cylinder kernel. -/
private lemma mathieu_kernel_shift_eq {h : ℂ} (hh : h ≠ 0) (z : ℂ) (t : ℝ) :
    leftShift (log h + z) (h * exp (-z)) t = exp (-2 * (z - I * t)) ∧
      rightShift (log h + z) (h * exp (-z)) t = exp (-2 * (z + I * t)) := by
  have he : (h * exp (-z)) / exp (log h + z) = exp (-2 * z) := by
    rw [exp_add, exp_log hh, mul_div_mul_left _ _ hh, ← exp_sub]
    congr 1
    ring
  constructor
  · rw [leftShift, he, ← exp_add]
    congr 1
    ring
  · rw [rightShift, he, ← exp_add]
    congr 1
    ring

/-- The angular Fourier expansion of the Mathieu cylinder kernel. -/
private lemma hasSum_mathieuCylR_fourier {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {h : ℂ}
    (hh : h ≠ 0) (μ : ℂ) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * mathieuCylExp j (μ + k) h z *
      besselJ (k : ℂ) (h * exp (-z)) * exp (-(I * (μ + 2 * k) * t)))
      (mathieuCylR j μ h z t * exp (-(I * μ * mathieuKernelPhi z t))) := by
  obtain ⟨C, hC, hCyl⟩ := cylinderFamily_lift hh hj₁ hj₄
  let w := log h + z
  let v := h * exp (-z)
  have hv : ‖v / exp w‖ < 1 := by
    unfold v w
    rw [exp_add, exp_log hh, mul_div_mul_left _ _ hh, ← exp_sub, norm_exp, Real.exp_lt_one_iff]
    simp only [sub_re, neg_re]
    linarith
  have hsum := (hasSum_grafTerm hC μ w v t hv).mul_right (exp (-(I * μ * t)))
  obtain ⟨hp, hq⟩ := mathieu_kernel_shift_eq hh z t
  change leftShift w v t = _ at hp
  change rightShift w v t = _ at hq
  have he : exp (-(I * μ * mathieuKernelPhi z t)) =
      exp (-(I * μ * t)) * phase μ (leftShift w v t) (rightShift w v t) := by
    rw [mathieuKernelPhi_def, hp, hq, phase, ← exp_add]
    congr 1
    field_simp [I_ne_zero]
    ring
  have harg : argument w (leftShift w v t) (rightShift w v t) =
      log h + (z + mathieuKernelLogR z t) := by
    rw [argument, hp, hq, mathieuKernelLogR_def]
    unfold w
    ring
  have hval : product C μ w (leftShift w v t) (rightShift w v t) * exp (-(I * μ * t)) =
      mathieuCylR j μ h z t * exp (-(I * μ * mathieuKernelPhi z t)) := by
    rw [product, harg, ← hCyl, mathieuCylR_def, he]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [grafTerm, hCyl]
  have hE : exp (-(I * (μ + 2 * k) * t)) =
      exp (-(2 * I * (k : ℂ) * t)) * exp (-(I * μ * t)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hE]
  unfold w v
  ring

/-- Orthogonality extracts a coefficient of a noninteger Floquet function. -/
private lemma integral_mathieuMe_fourier_coefficient {ν : ℝ}
    (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ} (n : ℤ) :
    ∫ t in (0 : ℝ)..π, mathieuMe ν t ((h : ℂ) ^ 2) * exp (-(I * ((ν : ℂ) + 2 * n) * t)) =
      π * mathieuMeCoeff ν ((h : ℂ) ^ 2) n := by
  have hf := hasSum_mathieuMe (intCast_ne_ofReal_of_not_int hν) (mathieuNormalSegment_ofReal hν h)
  have hs : Summable (fun m : ℤ => ‖mathieuMeCoeff ν ((h : ℂ) ^ 2) m‖) := by
    simpa only [mul_zero, exp_zero, mul_one] using (hf.1 0).1
  have H := integral_tsum_exp_series_mul_exp (ν := (ν : ℂ)) hs n
  exact (intervalIntegral.integral_congr fun t _ => by rw [← (hf.1 (t : ℂ)).2.tsum_eq]).trans H

/-- The real angular exponent has unit modulus. -/
private lemma norm_mathieuFourierFactor {ν : ℝ} (k : ℤ) (t : ℝ) :
    ‖exp (-(I * ((ν : ℂ) + 2 * k) * t))‖ = 1 := by
  rw [show -(I * ((ν : ℂ) + 2 * k) * t) = ((-(ν + 2 * k) * t : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

/-- The angular coefficient of the Mathieu cylinder kernel. -/
private def grafCoefficient (j : ℕ) (μ h z : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * mathieuCylExp j (μ + k) h z * besselJ k (h * exp (-z))

/-- After multiplying by the angular coefficient, a Graf mode is a radial term. -/
private lemma grafCoefficient_eq_crossTerm (j : ℕ) (ν z h : ℂ) (s k : ℤ) :
    (π : ℂ)⁻¹ * (grafCoefficient j (ν + 2 * s) h z k * (π * mathieuMeCoeff ν (h ^ 2) (s + k))) =
      (-1 : ℂ) ^ s * modMathieuTerm j ν z h s ((Equiv.addLeft s) k) := by
  have hs0 : (-1 : ℂ) ^ (s * 2) = 1 := by rw [mul_comm s 2, zpow_mul]; norm_num
  have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ (s + k) = (-1 : ℂ) ^ k := by
    rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show s + (s + k) = s * 2 + k by ring, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), hs0, one_mul]
  unfold modMathieuTerm grafCoefficient
  rw [show (Equiv.addLeft s) k = s + k by rfl, show s + k - s = k by omega]
  simp only [besselJExp_intCast, Int.cast_add]
  rw [show ν + (2 : ℂ) * s + k = ν + s + (s + k) by ring]
  have he : ∀ a b d : ℂ, (-1 : ℂ) ^ s * ((-1 : ℂ) ^ (s + k) * a * b * d) =
      (-1 : ℂ) ^ k * (a * b * d) := by
    intro a b d
    linear_combination (a * b * d) * hsign
  rw [he]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Termwise integration yields the radial Mathieu cross-product series. -/
private theorem integral_cyl_mathieuMe_of_fourier_coefficients {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {ν : ℝ}
    {h : ℝ} (hh : 0 < h) (hadm : ModMathieuAdmissible (ν : ℂ) (h : ℂ))
    (hc : Continuous (fun t : ℝ => mathieuMe ν t ((h : ℂ) ^ 2)))
    (hcoeff : ∀ n : ℤ, ∫ t in (0 : ℝ)..π, mathieuMe ν t ((h : ℂ) ^ 2) *
      exp (-(I * ((ν : ℂ) + 2 * n) * t)) = π * mathieuMeCoeff ν ((h : ℂ) ^ 2) n)
    (s : ℤ) {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..π, mathieuCylR j (ν + 2 * s) h z t *
        Complex.exp (-(I * (ν + 2 * s) * mathieuKernelPhi z t)) * mathieuMe ν t ((h : ℂ) ^ 2) =
      (-1 : ℂ) ^ s * mathieuMeCoeff ν ((h : ℂ) ^ 2) s * modMathieuM j ν z h := by
  let μ : ℂ := (ν : ℂ) + 2 * s
  let c := grafCoefficient j μ h z
  let p (t : ℝ) := mathieuMe ν t ((h : ℂ) ^ 2)
  have hsum (t : ℝ) := hasSum_mathieuCylR_fourier hj₁ hj₄ (ofReal_ne_zero.mpr hh.ne') μ hz t
  have hs : Summable fun k : ℤ => ‖c k‖ := by
    have H := (hsum 0).summable.norm
    simpa only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one, c, grafCoefficient] using H
  have hF (t : ℝ) (k : ℤ) : exp (-(I * (μ + 2 * k) * t)) =
      exp (-(I * ((ν : ℂ) + 2 * (s + k : ℤ)) * t)) := by
    congr 1
    unfold μ
    push_cast
    ring
  have hI := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π)
    (F := fun k : ℤ => fun t : ℝ => c k * exp (-(I * (μ + 2 * k) * t)) * p t)
    (f := fun t => mathieuCylR j μ h z t * exp (-(I * μ * mathieuKernelPhi z t)) * p t)
    (fun k t => ‖c k‖ * ‖p t‖)
    (fun k => ((continuous_const.mul (by fun_prop)).mul hc).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t _ => by rw [norm_mul, norm_mul, hF,
      norm_mathieuFourierFactor, mul_one])
    (ae_of_all _ fun t _ => hs.mul_right _)
    (by simpa only [tsum_mul_right] using
      (continuous_const.fun_mul hc.norm).intervalIntegrable (μ := volume) 0 π)
    (ae_of_all _ fun t _ => (hsum t).mul_right (p t))
  have he (k : ℤ) : (∫ t in (0 : ℝ)..π, c k * exp (-(I * (μ + 2 * k) * t)) * p t) =
      c k * ((π : ℂ) * mathieuMeCoeff ν ((h : ℂ) ^ 2) (s + k)) := by
    have H : (fun t : ℝ => c k * exp (-(I * (μ + 2 * k) * t)) * p t) =
        fun t => c k * (p t * exp (-(I * ((ν : ℂ) + 2 * (s + k : ℤ)) * t))) := by
      funext t
      rw [hF]
      ring
    rw [H, intervalIntegral.integral_const_mul]
    exact congrArg (c k * ·) (hcoeff (s + k))
  simp only [he] at hI
  have hI := hI.mul_left ((π : ℂ)⁻¹)
  have hcross := hasSum_modMathieuTerm j hj₁ hj₄ hadm
    (ofReal_ne_zero.mpr hh.ne') s z
  have hshift := ((Equiv.addLeft s).hasSum_iff).2 hcross
  have hsigned := hshift.mul_left ((-1 : ℂ) ^ s)
  have H := hI.unique
    (hsigned.congr_fun fun k => grafCoefficient_eq_crossTerm j (ν : ℂ) z (h : ℂ) s k)
  simpa only [mul_assoc] using H

/-- The noninteger-order product integral of DLMF 28.28.17. -/
private theorem integral_cyl_mathieuMe_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) {ν : ℝ}
    (hν : ∀ m : ℤ, (m : ℝ) ≠ ν) {h : ℝ} (hh : 0 < h) (s : ℤ) {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..π, mathieuCylR j (ν + 2 * s) h z t *
        Complex.exp (-(I * (ν + 2 * s) * mathieuKernelPhi z t)) * mathieuMe ν t ((h : ℂ) ^ 2) =
      (-1 : ℂ) ^ s * mathieuMeCoeff ν ((h : ℂ) ^ 2) s * modMathieuM j ν z h := by
  have hc : Continuous (fun t : ℝ => mathieuMe ν t ((h : ℂ) ^ 2)) :=
    ((isFloquetSolution_mathieuMe (intCast_ne_ofReal_of_not_int hν)
      (mathieuNormalSegment_ofReal hν h)).1.1.differentiable.continuous).comp continuous_ofReal
  exact integral_cyl_mathieuMe_of_fourier_coefficients hj₁ hj₄ hh
    (modMathieuAdmissible_ofReal_of_not_int hν h) hc
    (integral_mathieuMe_fourier_coefficient hν (h := h)) s hz

/-- Integer Floquet functions are continuous on the real axis. -/
private lemma continuous_mathieuMe_intCast (N : ℤ) {h : ℝ} :
    Continuous (fun t : ℝ => mathieuMe (N : ℂ) t ((h : ℂ) ^ 2)) := by
  rw [← ofReal_pow]
  by_cases hN : 0 ≤ N
  · lift N to ℕ using hN
    simp only [mathieuMe_natCast, Int.cast_natCast]
    exact continuous_const.mul
      ((isMathieuSolution_mathieuCe N (h ^ 2)).differentiable.continuous.comp continuous_ofReal)
  · obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≠ 0 ∧ N = -(n : ℤ) := ⟨(-N).toNat, by omega, by omega⟩
    simp only [mathieuMe_neg_natCast hn, Int.cast_neg, Int.cast_natCast]
    exact continuous_const.mul
      ((isMathieuSolution_mathieuSe n (h ^ 2)).differentiable.continuous.comp continuous_ofReal)

/-- The exponential projection at integer Floquet order. -/
private theorem integral_cyl_mathieuMe_int_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    (N : ℤ) {h : ℝ} (hh : 0 < h) (s : ℤ) {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..π, mathieuCylR j ((N : ℂ) + 2 * s) h z t *
        exp (-(I * ((N : ℂ) + 2 * s) * mathieuKernelPhi z t)) * mathieuMe N t ((h : ℂ) ^ 2) =
      (-1 : ℂ) ^ s * mathieuMeCoeff N ((h : ℂ) ^ 2) s * modMathieuM j N z h := by
  have hc : Continuous (fun t : ℝ => mathieuMe ((N : ℝ) : ℂ) t ((h : ℂ) ^ 2)) := by
    simpa only [ofReal_intCast] using continuous_mathieuMe_intCast N (h := h)
  have he (n : ℤ) : ∫ t in (0 : ℝ)..π, mathieuMe ((N : ℝ) : ℂ) t ((h : ℂ) ^ 2) *
      exp (-(I * (((N : ℝ) : ℂ) + 2 * n) * t)) =
        π * mathieuMeCoeff ((N : ℝ) : ℂ) ((h : ℂ) ^ 2) n := by
    rw [ofReal_intCast, mathieuMeCoeff_intCast_eq_integral]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  simpa only [ofReal_intCast] using integral_cyl_mathieuMe_of_fourier_coefficients hj₁ hj₄ hh
    (modMathieuAdmissible_ofReal (N : ℝ) h) hc he s hz

/-- Reflecting the angle exchanges the logarithmic shifts. -/
private lemma mathieu_kernel_reflection (z : ℂ) (t : ℝ) :
    mathieuKernelLogR z ((π - t : ℝ) : ℂ) = mathieuKernelLogR z t ∧
      mathieuKernelPhi z ((π - t : ℝ) : ℂ) = π - mathieuKernelPhi z t := by
  have hp : exp (-2 * (z - I * ((π - t : ℝ) : ℂ))) = exp (-2 * (z + I * t)) := by
    rw [ofReal_sub, show -2 * (z - I * ((π : ℂ) - t)) =
      -2 * (z + I * t) + 2 * π * I by ring, exp_add, exp_two_pi_mul_I, mul_one]
  have hq : exp (-2 * (z + I * ((π - t : ℝ) : ℂ))) = exp (-2 * (z - I * t)) := by
    rw [ofReal_sub, show -2 * (z + I * ((π : ℂ) - t)) =
      -2 * (z - I * t) + -(2 * π * I) by ring, exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
  constructor
  · rw [mathieuKernelLogR_def, mathieuKernelLogR_def, hp, hq, add_comm]
  · rw [mathieuKernelPhi_def, mathieuKernelPhi_def, hp, hq, ofReal_sub]
    ring

/-- The lifted cylinder argument is invariant under reflection about `π / 2`. -/
private lemma mathieuCylR_reflection (j : ℕ) (μ h z : ℂ) (t : ℝ) :
    mathieuCylR j μ h z ((π - t : ℝ) : ℂ) = mathieuCylR j μ h z t := by
  rw [mathieuCylR_def, mathieuCylR_def, (mathieu_kernel_reflection z t).1]

/-- The midpoint reflection multiplier for the even Mathieu eigenfunction. -/
private lemma mathieuCe_reflection (N : ℕ) (q t : ℝ) :
    mathieuCe N ((π - t : ℝ) : ℂ) q = (-1 : ℂ) ^ N * mathieuCe N t q := by
  rw [ofReal_sub, sub_eq_neg_add, mathieuCe_add_pi, mathieuCe_neg]

/-- The midpoint reflection multiplier for the odd Mathieu eigenfunction. -/
private lemma mathieuSe_reflection {N : ℕ} (hN : N ≠ 0) (q t : ℝ) :
    mathieuSe N ((π - t : ℝ) : ℂ) q = -((-1 : ℂ) ^ N) * mathieuSe N t q := by
  rw [ofReal_sub, sub_eq_neg_add, mathieuSe_add_pi hN, mathieuSe_neg, neg_mul, mul_neg]

/-- The integer kernel phase under midpoint reflection. -/
private lemma exp_mathieuKernelPhi_reflection (K : ℤ) (z : ℂ) (t : ℝ) :
    exp (-(I * K * mathieuKernelPhi z ((π - t : ℝ) : ℂ))) =
      (-1 : ℂ) ^ K * exp (I * K * mathieuKernelPhi z t) := by
  rw [(mathieu_kernel_reflection z t).2,
    show -(I * (K : ℂ) * (π - mathieuKernelPhi z t)) =
      -(I * (K : ℂ) * π) + I * K * mathieuKernelPhi z t by ring,
    exp_add, exp_neg_I_mul_intCast_mul_pi]

/-- The logarithmic kernel shifts are continuous in the real angle. -/
private lemma continuous_mathieuKernel_log_shift {z : ℂ} (hz : 0 < z.re) (ε : ℝ) :
    Continuous (fun t : ℝ => log (1 + exp (-2 * (z + I * ((ε * t : ℝ) : ℂ))))) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hnorm : ‖exp (-2 * (z + I * ((ε * t : ℝ) : ℂ)))‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    simp [mul_re, add_re]
    linarith
  have hc : Continuous (fun t : ℝ => 1 + exp (-2 * (z + I * ((ε * t : ℝ) : ℂ)))) := by
    fun_prop
  exact ContinuousAt.comp' (x := t)
    (Complex.hasDerivAt_log (one_add_mem_slitPlane_of_norm_lt_one hnorm)).continuousAt
    hc.continuousAt

/-- Continuity of the shift with the positive angular phase. -/
private lemma continuous_mathieuKernel_log_right {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => log (1 + exp (-2 * (z + I * (t : ℂ))))) := by
  simpa only [one_mul] using continuous_mathieuKernel_log_shift hz 1

/-- Continuity of the shift with the negative angular phase. -/
private lemma continuous_mathieuKernel_log_left {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => log (1 + exp (-2 * (z - I * (t : ℂ))))) := by
  simpa only [neg_one_mul, ofReal_neg, mul_neg, ← sub_eq_add_neg] using
    continuous_mathieuKernel_log_shift hz (-1)

/-- The kernel phase is continuous for positive real radial part. -/
private lemma continuous_mathieuKernelPhi {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => mathieuKernelPhi z t) := by
  simp only [mathieuKernelPhi_def]
  have h := (continuous_mathieuKernel_log_right hz).sub (continuous_mathieuKernel_log_left hz)
  exact continuous_ofReal.add (h.div_const _)

/-- The lifted cylinder kernel is continuous in the real angle. -/
private lemma continuous_mathieuCylR {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (K : ℂ) {h : ℂ}
    (hh : h ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => mathieuCylR j K h z t) := by
  obtain ⟨C, hC, hLift⟩ := cylinderFamily_lift hh hj₁ hj₄
  have hd : Differentiable ℂ (C K) :=
    fun w => (cylinderOnLog_recurrences K w C hC).2.differentiableAt
  have hLog : Continuous (fun t : ℝ => mathieuKernelLogR z t) := by
    simp only [mathieuKernelLogR_def]
    have h := (continuous_mathieuKernel_log_left hz).add (continuous_mathieuKernel_log_right hz)
    exact h.div_const _
  simp only [mathieuCylR_def, hLift]
  exact hd.continuous.comp ((hLog.const_add z).const_add (log h))

/-- The reflection average projects the exponential integral to its symmetric part. -/
private lemma integral_mathieuKernelPhase_average {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (K : ℤ)
    {h : ℂ} (hh : h ≠ 0) {z : ℂ} (hz : 0 < z.re) {g : ℝ → ℂ} (hg : Continuous g)
    {ε : ℂ} (hreflect : ∀ t : ℝ, (-1 : ℂ) ^ K * g (π - t) = ε * g t) :
    let F (t : ℝ) := mathieuCylR j K h z t * exp (-(I * K * mathieuKernelPhi z t)) * g t
    let G (t : ℝ) := mathieuCylR j K h z t *
      ((exp (-(I * K * mathieuKernelPhi z t)) + ε * exp (I * K * mathieuKernelPhi z t)) / 2) * g t
    (∫ t in (0 : ℝ)..π, F t) = (∫ t in (0 : ℝ)..π, G t) ∧
      (∫ t in (0 : ℝ)..π, G t) = 2 * ∫ t in (0 : ℝ)..π / 2, G t := by
  dsimp only
  let F (t : ℝ) := mathieuCylR j K h z t * exp (-(I * K * mathieuKernelPhi z t)) * g t
  let G (t : ℝ) := mathieuCylR j K h z t *
    ((exp (-(I * K * mathieuKernelPhi z t)) + ε * exp (I * K * mathieuKernelPhi z t)) / 2) * g t
  change (∫ t in (0 : ℝ)..π, F t) = (∫ t in (0 : ℝ)..π, G t) ∧
    (∫ t in (0 : ℝ)..π, G t) = 2 * ∫ t in (0 : ℝ)..π / 2, G t
  have havg (t : ℝ) : G t = (F t + F (π - t)) / 2 := by
    unfold F G
    rw [mathieuCylR_reflection, exp_mathieuKernelPhi_reflection]
    linear_combination -(mathieuCylR j K h z t * exp (I * K * mathieuKernelPhi z t) / 2) *
      hreflect t
  constructor
  · have hc : Continuous F := by
      unfold F
      exact ((continuous_mathieuCylR hj₁ hj₄ _ hh hz).mul
        (((continuous_mathieuKernelPhi hz).const_mul _).neg.cexp)).mul hg
    have hc' : Continuous (fun t : ℝ => F (π - t)) := hc.comp (continuous_const.sub continuous_id)
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π) F π
    rw [sub_self, sub_zero] at h
    simp only [havg, intervalIntegral.integral_div, intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h]
    ring
  · have hs (t : ℝ) : G (2 * (π / 2) - t) = G t := by
      rw [show (2 : ℝ) * (π / 2) = π by ring, havg, havg,
        show π - (π - t) = t by ring, add_comm]
    have h := intervalIntegral.integral_eq_two_smul_of_reflection G (T := π / 2)
      (by positivity) hs
    rw [show (2 : ℝ) * (π / 2) = π by ring, Complex.real_smul] at h
    exact_mod_cast h

/-- Reflection projects the exponential phase against `ce` to a cosine. -/
private lemma integral_mathieuKernelPhase_cos {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    {N : ℕ} {K : ℤ} (hK : ∃ k : ℤ, K = N + 2 * k) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        exp (-(I * K * mathieuKernelPhi z t)) * mathieuCe N t (h ^ 2)) =
      (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        cos (K * mathieuKernelPhi z t) * mathieuCe N t (h ^ 2)) ∧
    (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        cos (K * mathieuKernelPhi z t) * mathieuCe N t (h ^ 2)) =
      2 * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j K h z t *
        cos (K * mathieuKernelPhi z t) * mathieuCe N t (h ^ 2) := by
  have hp := neg_one_pow_mul_neg_one_zpow_eq_one hK
  rw [mul_comm] at hp
  have hc : Continuous (fun t : ℝ => mathieuCe N t (h ^ 2)) :=
    (isMathieuSolution_mathieuCe N (h ^ 2)).differentiable.continuous.comp continuous_ofReal
  have H := integral_mathieuKernelPhase_average hj₁ hj₄ K (ofReal_ne_zero.mpr hh.ne') hz hc
    (ε := 1) (fun t => by rw [mathieuCe_reflection, ← mul_assoc, hp])
  have he (t : ℝ) : (exp (-(I * K * mathieuKernelPhi z t)) +
      exp (I * K * mathieuKernelPhi z t)) / 2 = cos (K * mathieuKernelPhi z t) := by
    rw [Complex.cos, show I * (K : ℂ) * mathieuKernelPhi z t =
      (K : ℂ) * mathieuKernelPhi z t * I by ring, neg_mul, add_comm]
  simpa only [one_mul, he] using H

/-- Reflection projects the exponential phase against `se` to a sine. -/
private lemma integral_mathieuKernelPhase_sin {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    {N : ℕ} (hN : N ≠ 0) {K : ℤ} (hK : ∃ k : ℤ, K = N + 2 * k)
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        exp (-(I * K * mathieuKernelPhi z t)) * mathieuSe N t (h ^ 2)) =
      -I * (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        sin (K * mathieuKernelPhi z t) * mathieuSe N t (h ^ 2)) ∧
    (∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        sin (K * mathieuKernelPhi z t) * mathieuSe N t (h ^ 2)) =
      2 * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j K h z t *
        sin (K * mathieuKernelPhi z t) * mathieuSe N t (h ^ 2) := by
  have hp := neg_one_pow_mul_neg_one_zpow_eq_one hK
  have hc : Continuous (fun t : ℝ => mathieuSe N t (h ^ 2)) :=
    (isMathieuSolution_mathieuSe N (h ^ 2)).differentiable.continuous.comp continuous_ofReal
  have H := integral_mathieuKernelPhase_average hj₁ hj₄ K (ofReal_ne_zero.mpr hh.ne') hz hc
    (ε := -1) (fun t => by
      rw [mathieuSe_reflection hN, ← mul_assoc,
        show (-1 : ℂ) ^ K * -((-1 : ℂ) ^ N) = -1 by rw [mul_neg, mul_comm, hp]])
  have he (t : ℝ) : (exp (-(I * K * mathieuKernelPhi z t)) +
      -1 * exp (I * K * mathieuKernelPhi z t)) / 2 = -I * sin (K * mathieuKernelPhi z t) := by
    rw [Complex.sin, show I * (K : ℂ) * mathieuKernelPhi z t =
      (K : ℂ) * mathieuKernelPhi z t * I by ring, neg_mul]
    ring_nf
    rw [I_sq]
    ring
  dsimp only at H
  simp only [he,
    show ∀ a b c : ℂ, a * (-I * b) * c = -I * (a * b * c) from fun a b c => by ring,
    intervalIntegral.integral_const_mul] at H
  refine ⟨H.1, ?_⟩
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  rw [H.2]
  ring

/-- The integer Floquet coefficients in terms of the cosine coefficients. -/
private lemma mathieuMeCoeff_eq_fourierA {N K : ℕ} {s : ℤ} (hK : (K : ℤ) = N + 2 * s)
    (q : ℝ) :
    mathieuMeCoeff (N : ℂ) q s =
      (Real.sqrt 2 : ℂ) / 2 * mathieuEpsilon K * mathieuFourierA N K q := by
  have H := mathieuMeCoeff_natCast_eq_integral N q s
  rw [← hK, Int.cast_natCast, Int.cast_natCast] at H
  rw [H, mathieuEpsilon_def, mathieuFourierA_def]
  split <;> field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- The negative-integer Floquet coefficients in terms of the sine coefficients. -/
private lemma mathieuMeCoeff_eq_fourierB {N K : ℕ} (hN : N ≠ 0) {s : ℤ}
    (hK : (K : ℤ) = -(N : ℤ) + 2 * s) (q : ℝ) :
    mathieuMeCoeff (-(N : ℂ)) q s = -((Real.sqrt 2 : ℂ) / 2) * mathieuFourierB N K q := by
  have H := mathieuMeCoeff_neg_natCast_eq_integral hN q s
  rw [← hK, Int.cast_natCast, Int.cast_neg, Int.cast_natCast] at H
  rw [H, mathieuFourierB_def]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- The square of each integer-order parity multiplier is one. -/
private lemma mul_self_neg_one_pow (N : ℕ) : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The cosine projection at an arbitrary frequency of matching parity. -/
private theorem integral_cyl_mathieuCe_of_frequency {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    {N K : ℕ} {s : ℤ} (hK : (K : ℤ) = N + 2 * s) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    (2 / π : ℂ) * ∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        cos (K * mathieuKernelPhi z t) * mathieuCe N t (h ^ 2) =
      mathieuEpsilon K * (-1 : ℂ) ^ s * mathieuFourierA N K (h ^ 2) * radialMathieuMc j N z h := by
  have H := integral_cyl_mathieuMe_int_from_graf hj₁ hj₄ (N : ℤ) hh s hz
  have he : ((N : ℤ) : ℂ) + 2 * (s : ℂ) = ((K : ℤ) : ℂ) := by exact_mod_cast hK.symm
  rw [he, Int.cast_natCast, Int.cast_natCast, ← ofReal_pow] at H
  have hc := (integral_mathieuKernelPhase_cos hj₁ hj₄ ⟨s, hK⟩ hh hz).1
  simp only [Int.cast_natCast] at hc
  simp only [mathieuMe_natCast, mathieuMeCoeff_eq_fourierA hK,
    show ∀ a b c d : ℂ, a * b * (c * d) = c * (a * b * d) from fun a b c d => by ring,
    intervalIntegral.integral_const_mul, hc] at H
  rw [radialMathieuMc_def]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  apply mul_left_cancel₀ hs
  linear_combination 2 * H

/-- The sine projection at an arbitrary frequency of matching parity. -/
private theorem integral_cyl_mathieuSe_of_frequency {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    {N K : ℕ} (hN : N ≠ 0) {s : ℤ} (hK : (K : ℤ) = -(N : ℤ) + 2 * s)
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    (2 / π : ℂ) * ∫ t in (0 : ℝ)..π, mathieuCylR j K h z t *
        sin (K * mathieuKernelPhi z t) * mathieuSe N t (h ^ 2) =
      (-1 : ℂ) ^ (s + (N : ℤ)) * mathieuFourierB N K (h ^ 2) * radialMathieuMs j N z h := by
  have H := integral_cyl_mathieuMe_int_from_graf hj₁ hj₄ (-(N : ℤ)) hh s hz
  have he : ((-(N : ℤ)) : ℂ) + 2 * (s : ℂ) = ((K : ℤ) : ℂ) := by exact_mod_cast hK.symm
  simp only [Int.cast_neg, Int.cast_natCast] at H he
  rw [he, ← ofReal_pow] at H
  have hK' : ∃ k : ℤ, (K : ℤ) = N + 2 * k := ⟨s - N, by rw [hK]; ring⟩
  have hc := (integral_mathieuKernelPhase_sin hj₁ hj₄ hN hK' hh hz).1
  simp only [Int.cast_natCast] at hc
  simp only [mathieuMe_neg_natCast hN, mathieuMeCoeff_eq_fourierB hN hK,
    show ∀ a b c d : ℂ, a * b * (c * d) = c * (a * b * d) from fun a b c d => by ring,
    intervalIntegral.integral_const_mul, hc] at H
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_natCast, radialMathieuMs_def,
    show ∀ a b c d : ℂ, a * b * c * (b * d) = (b * b) * (a * c * d) from
      fun a b c d => by ring, mul_self_neg_one_pow, one_mul]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  apply mul_left_cancel₀ hs
  ring_nf at H
  rw [I_sq] at H
  linear_combination -2 * H

/-- The parity of a difference equals the parity of the sum. -/
private lemma neg_one_zpow_sub_natCast (ℓ m : ℕ) :
    (-1 : ℂ) ^ ((ℓ : ℤ) - m) = (-1 : ℂ) ^ (ℓ + m) := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), neg_one_zpow_neg,
    zpow_natCast, zpow_natCast, pow_add]

/-- The even-order cosine product integral of DLMF 28.28.20. -/
private theorem integral_cyl_mathieuCe_even_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    (ℓ m : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    2 / π * ∫ t in (0 : ℝ)..π, mathieuCylR j (2 * ℓ : ℕ) h z t *
        Complex.cos (2 * ℓ * mathieuKernelPhi z t) * mathieuCe (2 * m) t (h ^ 2) =
      mathieuEpsilon ℓ * (-1 : ℂ) ^ (ℓ + m) * mathieuFourierA (2 * m) (2 * ℓ) (h ^ 2) *
        radialMathieuMc j (2 * m) z h := by
  have hK : ((2 * ℓ : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) + 2 * ((ℓ : ℤ) - m) := by
    push_cast; ring
  have H := integral_cyl_mathieuCe_of_frequency hj₁ hj₄ hK hh hz
  have he : mathieuEpsilon (2 * ℓ) = mathieuEpsilon ℓ := by simp [mathieuEpsilon_def]
  simpa only [he, neg_one_zpow_sub_natCast, Nat.cast_mul, Nat.cast_ofNat] using H

/-- The odd-order cosine product integral of DLMF 28.28.21. -/
private theorem integral_cyl_mathieuCe_odd_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    (ℓ m : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    4 / π * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j (2 * ℓ + 1 : ℕ) h z t *
        Complex.cos ((2 * ℓ + 1) * mathieuKernelPhi z t) * mathieuCe (2 * m + 1) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierA (2 * m + 1) (2 * ℓ + 1) (h ^ 2) *
        radialMathieuMc j (2 * m + 1) z h := by
  have hK : ((2 * ℓ + 1 : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℤ) + 2 * ((ℓ : ℤ) - m) := by
    push_cast; ring
  have H := integral_cyl_mathieuCe_of_frequency hj₁ hj₄ hK hh hz
  have ht := (integral_mathieuKernelPhase_cos hj₁ hj₄ ⟨_, hK⟩ hh hz).2
  simp only [Int.cast_natCast] at ht
  have he : mathieuEpsilon (2 * ℓ + 1) = 1 := by simp [mathieuEpsilon_def]
  rw [ht, he, one_mul, neg_one_zpow_sub_natCast,
    show ∀ X : ℂ, 2 / π * (2 * X) = 4 / π * X from fun X => by ring] at H
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using H

/-- The odd-order sine product integral of DLMF 28.28.22. -/
private theorem integral_cyl_mathieuSe_odd_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    (ℓ m : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    4 / π * ∫ t in (0 : ℝ)..π / 2, mathieuCylR j (2 * ℓ + 1 : ℕ) h z t *
        Complex.sin ((2 * ℓ + 1) * mathieuKernelPhi z t) * mathieuSe (2 * m + 1) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierB (2 * m + 1) (2 * ℓ + 1) (h ^ 2) *
        radialMathieuMs j (2 * m + 1) z h := by
  have hN : 2 * m + 1 ≠ 0 := by omega
  have hK : ((2 * ℓ + 1 : ℕ) : ℤ) = -((2 * m + 1 : ℕ) : ℤ) + 2 * ((ℓ : ℤ) + m + 1) := by
    push_cast; ring
  have hK' : ((2 * ℓ + 1 : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℤ) + 2 * ((ℓ : ℤ) - m) := by
    push_cast; ring
  have H := integral_cyl_mathieuSe_of_frequency hj₁ hj₄ hN hK hh hz
  have ht := (integral_mathieuKernelPhase_sin hj₁ hj₄ hN ⟨_, hK'⟩ hh hz).2
  simp only [Int.cast_natCast] at ht
  have hs : ((ℓ : ℤ) + m + 1) + ((2 * m + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) + (ℓ + m : ℕ) := by
    push_cast; ring
  rw [ht, hs, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul] at H
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
    show ∀ X : ℂ, 2 / π * (2 * X) = 4 / π * X from fun X => by ring] using H

/-- The even-order sine product integral of DLMF 28.28.23. -/
private theorem integral_cyl_mathieuSe_even_from_graf {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4)
    (ℓ m : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    2 / π * ∫ t in (0 : ℝ)..π, mathieuCylR j (2 * ℓ + 2 : ℕ) h z t *
        Complex.sin ((2 * ℓ + 2) * mathieuKernelPhi z t) * mathieuSe (2 * m + 2) t (h ^ 2) =
      (-1 : ℂ) ^ (ℓ + m) * mathieuFourierB (2 * m + 2) (2 * ℓ + 2) (h ^ 2) *
        radialMathieuMs j (2 * m + 2) z h := by
  have hN : 2 * m + 2 ≠ 0 := by omega
  have hK : ((2 * ℓ + 2 : ℕ) : ℤ) = -((2 * m + 2 : ℕ) : ℤ) + 2 * ((ℓ : ℤ) + m + 2) := by
    push_cast; ring
  have H := integral_cyl_mathieuSe_of_frequency hj₁ hj₄ hN hK hh hz
  have hs : ((ℓ : ℤ) + m + 2) + ((2 * m + 2 : ℕ) : ℤ) = 2 * ((m : ℤ) + 2) + (ℓ + m : ℕ) := by
    push_cast; ring
  rw [hs, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul] at H
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using H

end DLMF.Mathieu
