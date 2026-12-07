/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Fourier.PoissonKernel
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert

import DLMFMathlib.Analysis.Fourier.L2Compatibility
import DLMFMathlib.Analysis.Fourier.Sign
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Poisson kernels and the real-line Riesz transform

The inverse Fourier transform of the damped phase gives the Poisson kernel. Multiplication by the
real-line Riesz symbol gives its conjugate. Skew adjointness then moves the Riesz transform from the
kernel to the data in the pairing of the two kernels with square-integrable functions.
-/

public noncomputable section

open Complex Filter FourierTransform MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Real

namespace Real

private def dampedFourierPhase (x y ξ : ℝ) : ℂ :=
  (Real.exp (-(2 * π * y * |ξ|)) : ℂ) * Complex.exp (-(2 * π * I * (ξ : ℂ) * (x : ℂ)))

/-- At height `y`, the conjugate Poisson kernel centered at `x` has value
`(t - x) / (π ((t - x)² + y²))` at `t`. -/
@[expose] def conjugatePoissonKernelLine (x y t : ℝ) : ℝ :=
  π⁻¹ * ((t - x) / ((t - x) ^ 2 + y ^ 2))

private lemma norm_dampedFourierPhase (x y ξ : ℝ) :
    ‖dampedFourierPhase x y ξ‖ = Real.exp (-(2 * π * y * |ξ|)) := by
  rw [dampedFourierPhase, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma dampedFourierPhase_integrable (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (dampedFourierPhase x y) := by
  have hc : Continuous (dampedFourierPhase x y) := by
    unfold dampedFourierPhase
    fun_prop
  refine (TauCeti.integrable_exp_neg_mul_abs (show 0 < 2 * π * y by positivity)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [norm_dampedFourierPhase]

private lemma dampedFourierPhase_memLp (x : ℝ) {y : ℝ} (hy : 0 < y) :
    MemLp (dampedFourierPhase x y) 2 := by
  have h := dampedFourierPhase_integrable x hy
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  have he (ξ : ℝ) : ‖dampedFourierPhase x y ξ‖ ^ 2 = Real.exp (-(4 * π * y * |ξ|)) := by
    rw [norm_dampedFourierPhase, pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [he] using (TauCeti.integrable_exp_neg_mul_abs (show 0 < 4 * π * y by positivity))

private lemma norm_rieszSymbol_one_le (ξ : ℝ) : ‖TauCeti.rieszSymbol (1 : ℝ) ξ‖ ≤ 1 := by
  rw [TauCeti.rieszSymbol_real, one_mul, norm_mul, norm_neg, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rcases Real.sign_apply_eq ξ with h | h | h <;> simp [h]

private lemma measurable_rieszSymbol_one : Measurable (TauCeti.rieszSymbol (1 : ℝ)) := by
  have hm : Measurable (Real.sign : ℝ → ℝ) := by
    unfold Real.sign
    exact measurable_const.ite measurableSet_Iio
      (measurable_const.ite measurableSet_Ioi measurable_const)
  have he : TauCeti.rieszSymbol (1 : ℝ) = fun ξ : ℝ => -I * (Real.sign ξ : ℂ) :=
    funext fun ξ => by rw [TauCeti.rieszSymbol_real, one_mul]
  rw [he]
  exact (continuous_ofReal.measurable.comp hm).const_mul (-I : ℂ)

private lemma dampedFourierPhase_mul_rieszSymbol_integrable (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * dampedFourierPhase x y ξ) := by
  have h := dampedFourierPhase_integrable x hy
  refine h.norm.mono' (measurable_rieszSymbol_one.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_rieszSymbol_one_le ξ)
    (norm_nonneg (dampedFourierPhase x y ξ))).trans_eq (one_mul _)

private lemma dampedFourierPhase_mul_rieszSymbol_memLp (x : ℝ) {y : ℝ} (hy : 0 < y) :
    MemLp (fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * dampedFourierPhase x y ξ) 2 := by
  have h := dampedFourierPhase_memLp x hy
  refine h.norm.mono' (measurable_rieszSymbol_one.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_rieszSymbol_one_le ξ)
    (norm_nonneg (dampedFourierPhase x y ξ))).trans_eq (one_mul _)

private lemma fourierInv_shifted_damped_eq (x t : ℝ) (M : ℝ → ℂ) :
    𝓕⁻ (fun ξ => M ξ * Complex.exp (-(2 * π * I * (ξ : ℂ) * (x : ℂ)))) t =
      𝓕⁻ M (t - x) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [smul_eq_mul, Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_sub]
  rw [mul_left_comm _ (M ξ), ← Complex.exp_add, mul_comm _ (M ξ)]
  congr 2
  push_cast
  ring

private lemma fourierInv_dampedFourierPhase_eq_poisson (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    𝓕⁻ (dampedFourierPhase x y) t = (Real.poissonKernelLine x y t : ℂ) := by
  have hν : 0 < (2 * π * y : ℝ) := by positivity
  change 𝓕⁻ (fun ξ => (Real.exp (-(2 * π * y * |ξ|)) : ℂ) *
    Complex.exp (-(2 * π * I * (ξ : ℂ) * (x : ℂ)))) t = _
  rw [fourierInv_shifted_damped_eq x t]
  have he : 𝓕⁻ (fun ξ : ℝ => (Real.exp (-(2 * π * y * |ξ|)) : ℂ)) (t - x) =
      ((2 * (2 * π * y) / ((2 * π * y) ^ 2 + (2 * π * (t - x)) ^ 2) : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq_fourier_neg, TauCeti.fourier_exp_neg_mul_abs hν]
    rw [show 2 * π * (-(t - x)) = -(2 * π * (t - x)) by ring, neg_sq]
  rw [he, Real.poissonKernelLine]
  congr 1
  have hp := Real.pi_ne_zero
  have hden : 0 < (t - x) ^ 2 + y ^ 2 := by positivity
  field_simp [hp, hden.ne']
  ring

private lemma fourierInv_dampedFourierPhase_mul_rieszSymbol_eq_conjugatePoisson
    (x t : ℝ) {y : ℝ} (hy : 0 < y) :
    𝓕⁻ (fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * dampedFourierPhase x y ξ) t =
      (Real.conjugatePoissonKernelLine x y t : ℂ) := by
  let M : ℝ → ℂ := fun ξ => (Real.sign ξ : ℂ) * (Real.exp (-(2 * π * y * |ξ|)) : ℂ)
  have he : (fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * dampedFourierPhase x y ξ) =
      fun ξ => (-I * M ξ) * cexp (-(2 * π * I * (ξ : ℂ) * (x : ℂ))) := by
    funext ξ
    rw [TauCeti.rieszSymbol_real, one_mul, dampedFourierPhase]
    simp only [M, mul_assoc]
  rw [he, fourierInv_shifted_damped_eq x t]
  have hmul (M : ℝ → ℂ) (z : ℝ) :
      𝓕⁻ (fun ξ => -I * M ξ) z = -I * 𝓕⁻ M z := by
    rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [smul_eq_mul]
    ring
  rw [hmul]
  change -I * 𝓕⁻ (fun ξ : ℝ => (Real.sign ξ : ℂ) * (Real.exp (-(2 * π * y * |ξ|)) : ℂ))
    (t - x) = _
  rw [Real.fourierInv_sign_mul_exp_neg_two_pi_mul_abs hy, conjugatePoissonKernelLine,
    ofReal_mul, ofReal_inv]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ]
  linear_combination -(( (t - x) / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I_sq

open scoped InnerProductSpace

private lemma fourierInv_mul_rieszSymbol_eq_rieszTransform {D : ℝ → ℂ}
    (hD : MemLp D 2) (hS : MemLp (fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * D ξ) 2) :
    TauCeti.rieszTransform ℂ (1 : ℝ) (𝓕⁻ (hD.toLp D)) = 𝓕⁻ (hS.toLp _) := by
  refine (fourierInv_fourier_eq (F := Lp ℂ 2 (volume : Measure ℝ)) _).symm.trans ?_
  congr 1
  rw [TauCeti.fourier_rieszTransform, fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (hD.toLp D),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hD.coeFn_toLp, hS.coeFn_toLp] with ξ hmul hm hd hs
  rw [hmul]
  change (TauCeti.rieszSymbolLp (1 : ℝ)) ξ • (hD.toLp D) ξ = (hS.toLp _) ξ
  rw [hm, hd, hs, smul_eq_mul]

/-- The conjugate Poisson integral of `L²` data is the Poisson integral of the negative
real-line Riesz transform. -/
theorem integral_conjugatePoissonKernelLine_mul_eq_poissonKernelLine_mul_neg_rieszTransform
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ t, (Real.conjugatePoissonKernelLine x y t : ℂ) * f t =
      ∫ t, (Real.poissonKernelLine x y t : ℂ) * (-TauCeti.rieszTransform ℂ (1 : ℝ) f) t := by
  let D := dampedFourierPhase x y
  let S := fun ξ => TauCeti.rieszSymbol (1 : ℝ) ξ * D ξ
  have hD := dampedFourierPhase_memLp x hy
  have hS := dampedFourierPhase_mul_rieszSymbol_memLp x hy
  let P : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hD.toLp D)
  let Q : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hS.toLp S)
  have hP : ⇑P =ᵐ[volume] (fun t => (Real.poissonKernelLine x y t : ℂ)) := by
    refine ((dampedFourierPhase_integrable x hy).coeFn_fourierInv_toLp hD).mono fun t ht => ?_
    exact ht.trans (fourierInv_dampedFourierPhase_eq_poisson x t hy)
  have hQ : ⇑Q =ᵐ[volume] (fun t => (Real.conjugatePoissonKernelLine x y t : ℂ)) := by
    refine ((dampedFourierPhase_mul_rieszSymbol_integrable x hy).coeFn_fourierInv_toLp hS).mono
      fun t ht => ?_
    exact ht.trans (fourierInv_dampedFourierPhase_mul_rieszSymbol_eq_conjugatePoisson x t hy)
  let R := TauCeti.rieszTransform ℂ (1 : ℝ)
  have hRQ : R P = Q := fourierInv_mul_rieszSymbol_eq_rieszTransform hD hS
  have ha := ContinuousLinearMap.adjoint_inner_right R P f
  rw [hRQ, show ContinuousLinearMap.adjoint R = -R from TauCeti.adjoint_rieszTransform _] at ha
  simp only [neg_apply, L2.inner_def] at ha
  calc
    _ = ∫ t, ⟪Q t, f t⟫_ℂ := by
      refine integral_congr_ae (hQ.mono fun t ht => ?_)
      dsimp only
      rw [ht, RCLike.inner_apply]
      simp only [conj_ofReal, mul_comm (f t)]
    _ = ∫ t, ⟪P t, (-R f) t⟫_ℂ := ha.symm
    _ = _ := by
      refine integral_congr_ae (hP.mono fun t ht => ?_)
      dsimp only
      rw [ht, RCLike.inner_apply, conj_ofReal, mul_comm]

/-- The complex-valued Poisson kernel at positive height belongs to `L²`. -/
theorem memLp_ofReal_poissonKernelLine (x : ℝ) {y : ℝ} (hy : 0 < y) :
    MemLp ((fun t => (Real.poissonKernelLine x y t : ℂ))) 2 := by
  have hD := dampedFourierPhase_memLp x hy
  let P : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hD.toLp _)
  exact (Lp.memLp P).ae_eq (((dampedFourierPhase_integrable x hy).coeFn_fourierInv_toLp
    hD).mono fun t ht => ht.trans (fourierInv_dampedFourierPhase_eq_poisson x t hy))

/-- The complex-valued conjugate Poisson kernel at positive height belongs to `L²`. -/
theorem memLp_ofReal_conjugatePoissonKernelLine (x : ℝ) {y : ℝ} (hy : 0 < y) :
    MemLp ((fun t => (Real.conjugatePoissonKernelLine x y t : ℂ))) 2 := by
  have hS := dampedFourierPhase_mul_rieszSymbol_memLp x hy
  let Q : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hS.toLp _)
  have hi := dampedFourierPhase_mul_rieszSymbol_integrable x hy
  exact (Lp.memLp Q).ae_eq ((hi.coeFn_fourierInv_toLp hS).mono fun t ht =>
    ht.trans (fourierInv_dampedFourierPhase_mul_rieszSymbol_eq_conjugatePoisson x t hy))

end Real
