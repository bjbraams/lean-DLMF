/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Modified.LaplaceRepresentation
import all DLMF.Mathieu.Modified.CrossConnection.RadialAndMonodromy
import all DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Modified.Connection
import DLMF.Mathieu.Modified.Equation
import DLMF.Mathieu.Modified.Wronskians
import DLMF.Mathieu.SecondSolutions.Normalization
import DLMF.Mathieu.Basic.Properties
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary transforms of even Mathieu functions

The Laplace integral approaches the imaginary axis from the open right half-plane.
The radial connection formulas identify its cosine and sine parts.
-/

noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Real ComplexConjugate

namespace DLMF.Mathieu.LaplaceBoundary

/-- An even nonnegative order satisfies the order restriction of the Laplace formula. -/
private theorem order_ne_negNat (n k : ℕ) : ((2 * n : ℕ) : ℝ) ≠ -(k + 1 : ℝ) := by
  intro he
  have _H : 0 ≤ ((2 * n : ℕ) : ℝ) := by positivity
  linarith

/-- The even integer-order modified Mathieu function is integrable. -/
private theorem integrable_modMathieuCe_even (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun t : ℝ => modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ))
      (Ioi 0) := by
  have H := (isModMathieuSolution_modMathieuCe_of_real_order (h := h)
    (order_ne_negNat n)).integrableOn_Ioi_ofReal hh
  simpa only [ofReal_natCast, ← ofReal_pow] using H


/-- Real-axis continuity of the even modified Mathieu solution. -/
private theorem continuous_modMathieuCe_even (n : ℕ) (h : ℝ) :
    Continuous (fun t : ℝ => modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) := by
  have H := (isMathieuSolution_mathieuCe (2 * n) (h ^ 2)).differentiable.continuous
  simp_rw [modMathieuCe_natCast]
  exact H.comp (continuous_const.mul continuous_ofReal)
/-- Dominated convergence to the boundary of the upper right half strip. -/
private theorem tendsto_boundaryLaplaceIntegral (n : ℕ) {h : ℝ} (hh : 0 < h) {y : ℝ}
    (hy : 0 < y) (hy' : y < π) :
    Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ),
      Complex.exp (2 * I * h * Complex.cosh ((x : ℂ) + I * y) * Real.cosh t) *
        modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioi (0 : ℝ),
        Complex.exp (2 * I * h * Complex.cosh (((0 : ℝ) : ℂ) + I * y) * Real.cosh t) *
          modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ))) := by
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  let z (x : ℝ) := (x : ℂ) + I * y
  let f (x t : ℝ) := Complex.exp (2 * I * h * Complex.cosh (z x) * Real.cosh t) * w t
  have hw : Continuous w := continuous_modMathieuCe_even n h
  have hzRe (x : ℝ) : (z x).re = x := by simp [z, mul_re]
  have hzIm (x : ℝ) : (z x).im = y := by simp [z, mul_im]
  have hwi : IntegrableOn w (Ioi 0) := integrable_modMathieuCe_even n hh
  have hfc (x : ℝ) : Continuous (f x) := by
    unfold f
    fun_prop
  change Tendsto (fun x => ∫ t in Ioi (0 : ℝ), f x t) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ t in Ioi (0 : ℝ), f 0 t))

  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖)
    (Eventually.of_forall fun x => (hfc x).aestronglyMeasurable) ?_ hwi.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ae_of_all _ fun t => by
      change ‖Complex.exp _ * w t‖ ≤ ‖w t‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_exp_cosh_le_one hh.le (by rw [hzRe]; exact hx.le)
          (by rw [hzIm]; exact hy.le) (by rw [hzIm]; exact hy'.le) t)
  · exact ae_of_all _ fun t =>
        (show Continuous (fun x => f x t) by unfold f z; fun_prop).continuousWithinAt

/-- The outgoing Laplace formula has a dominated limit on the positive imaginary axis. -/
private theorem analyticBoundary_eq (n : ℕ) {h : ℝ} (hh : 0 < h) {y : ℝ}
    (hy : 0 < y) (hy' : y < π) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * I * h * (Real.cos y : ℂ) * Real.cosh t) *
        modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ) =
      (-1 : ℂ) ^ n * (π * I / 2) * mathieuCe (2 * n) 0 (h ^ 2) *
        radialMathieuMc 3 (2 * n) (I * y) h := by
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  let z (x : ℝ) := (x : ℂ) + I * y
  let f (x t : ℝ) := Complex.exp (2 * I * h * Complex.cosh (z x) * Real.cosh t) * w t
  have hzRe (x : ℝ) : (z x).re = x := by simp [z, mul_re]
  have hzIm (x : ℝ) : (z x).im = y := by simp [z, mul_im]

  have hT : Tendsto (fun x => ∫ t in Ioi (0 : ℝ), f x t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioi (0 : ℝ), f 0 t)) :=
    tendsto_boundaryLaplaceIntegral n hh hy hy'
  have hQ : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hAdm : ModMathieuAdmissible (2 * n : ℕ) h :=
    Or.inr ⟨⟨((2 * n : ℕ) : ℤ), by simp⟩, by rw [← ofReal_pow]; exact ofReal_im _⟩
  have hMc : Continuous (fun x : ℝ => radialMathieuMc 3 (2 * n) (z x) h) := by
    unfold radialMathieuMc
    have H := (isModMathieuSolution_modMathieuM 3 (by decide) (by decide) hAdm hQ).differentiable
    exact H.continuous.comp (show Continuous z by unfold z; fun_prop)
  have hexp : Complex.exp (I * (2 * n : ℕ) * π / 2) = (-1 : ℂ) ^ n := by
    rw [show I * ((2 * n : ℕ) : ℂ) * π / 2 = n * (π * I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hEq : (fun x => ∫ t in Ioi (0 : ℝ), f x t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x => (-1 : ℂ) ^ n * (π * I / 2) * mathieuCe (2 * n) 0 (h ^ 2) *
        radialMathieuMc 3 (2 * n) (z x) h) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have H := integral_exp_cosh_modMathieuCe_of_im_mem_Ioo (ν := (2 * n : ℕ))
      (order_ne_negNat n) hh (z := z x) (by rwa [hzRe]) (by rw [hzIm]; exact ⟨hy, hy'⟩)
    rw [ofReal_natCast, hexp, ← ofReal_pow, modMathieuCe_natCast, mul_zero,
      ← radialMathieuMc_def] at H
    simpa only [f, w, mul_comm ((π : ℂ) * I / 2), ofReal_cosh] using H
  have hLim : Tendsto (fun x => (-1 : ℂ) ^ n * (π * I / 2) *
      mathieuCe (2 * n) 0 (h ^ 2) * radialMathieuMc 3 (2 * n) (z x) h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℂ) ^ n * (π * I / 2) *
        mathieuCe (2 * n) 0 (h ^ 2) * radialMathieuMc 3 (2 * n) (z 0) h)) :=
    hMc.continuousWithinAt.const_mul _
  have hR := tendsto_nhds_unique (hT.congr' hEq) hLim
  have hz0 : z 0 = I * y := by simp [z]
  have hCosh : Complex.cosh (I * y) = (Real.cos y : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  simpa only [f, w, hz0, hCosh] using hR

/-- The even angular solution is real at real arguments. -/
private theorem conj_mathieuCe_real (n : ℕ) (q x : ℝ) :
    conj (mathieuCe n x q) = mathieuCe n x q := by
  rw [mathieuCe, map_mul, conj_ofReal, conj_mathieuWI_ofReal]

/-- The second angular solution is real at real arguments. -/
private theorem conj_mathieuFe_real (n : ℕ) (q x : ℝ) :
    conj (mathieuFe n x q) = mathieuFe n x q := by
  by_cases h : n = 0 ∧ q = 0 <;>
    simp [mathieuFe, h, conj_mathieuWII_ofReal]

/-- The secular coefficient of the second angular solution is real. -/
private theorem conj_mathieuFeC (n : ℕ) (q : ℝ) :
    conj (mathieuFeC n q) = mathieuFeC n q := by
  by_cases h : n = 0 ∧ q = 0
  · simp [mathieuFeC, h]
  · have hI := conj_mathieuWI_ofReal (mathieuA n q) q π
    have hII := conj_mathieuWII_ofReal (mathieuA n q) q π
    simp only [mathieuFeC, h, ite_false, mathieuFeMu, map_div₀, map_mul, conj_ofReal, hI, hII]

/-- For nonzero parameter the second angular solution is odd. -/
private theorem mathieuFe_neg_of_nonzero (n : ℕ) {q : ℝ} (hq : q ≠ 0) (z : ℂ) :
    mathieuFe n (-z) q = -mathieuFe n z q := by
  simp [mathieuFe, hq, mathieuWII_neg, mul_neg]

/-- The modified even solution is real at real arguments. -/
private theorem conj_modMathieuCe_even (n : ℕ) (q x : ℝ) :
    conj (modMathieuCe (2 * n : ℕ) x q) = modMathieuCe (2 * n : ℕ) x q := by
  have H := mathieuWI_conj (mathieuA (2 * n) q) q (-(I * (x : ℂ)))
  simp only [conj_ofReal, map_neg, map_mul, conj_I, neg_mul, neg_neg,
    mathieuWI_neg] at H
  rw [modMathieuCe_natCast, mathieuCe, map_mul, conj_ofReal, ← H]

/-- The radial connection formula on the imaginary axis. -/
private theorem radialMathieuMc_three_imaginary (n : ℕ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (π * I / 2) * mathieuCe n 0 (h ^ 2) * radialMathieuMc 3 n (I * y) h =
      -(π / 2) * radialMathieuMc 2 n 0 h * mathieuCe n y (h ^ 2) +
      I * ((π / 2) * radialMathieuMc 1 n 0 h *
        (mathieuCe n y (h ^ 2) - 2 / (π * mathieuFeC n (h ^ 2)) * mathieuFe n y (h ^ 2))) := by
  have hadm : ModMathieuAdmissible (n : ℂ) h :=
    Or.inr ⟨⟨(n : ℤ), by simp⟩, by rw [← ofReal_pow]; exact ofReal_im _⟩
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have H := modMathieuM_three (z := I * (y : ℂ)) hadm hh'
  have hQ : h ^ 2 ≠ 0 := by positivity
  have hFeZero : mathieuFe n 0 (h ^ 2) = 0 := by
    have h := mathieuFe_neg_of_nonzero n hQ 0
    rw [neg_zero] at h
    linear_combination h / 2
  have hI : I * (I * (y : ℂ)) = -(y : ℂ) := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  change radialMathieuMc 3 n (I * y) h =
    radialMathieuMc 1 n (I * y) h + I * radialMathieuMc 2 n (I * y) h at H
  rw [H, radialMathieuMc_two_eq n hh (I * y), radialMathieuMc_one_eq n hh (I * y),
    radialMathieuMc_two_eq n hh 0, radialMathieuMc_one_eq n hh 0, modMathieuFe_def,
    modMathieuFe_def, modMathieuCe_natCast, modMathieuCe_natCast, hI, mathieuCe_neg,
    mathieuFe_neg_of_nonzero n hQ, mul_zero, hFeZero]
  simp only [mul_zero, add_zero, mul_neg, neg_mul, neg_neg]
  ring_nf
  rw [I_pow_three, I_sq]
  ring1

/-- The sine or cosine transform of the even modified Mathieu solution. -/
private def trigTransform (g : ℝ → ℝ) (n : ℕ) (h y : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (g (2 * h * Real.cos y * Real.cosh t) : ℂ) *
    modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)

/-- Bounded continuous trigonometric kernels give continuous transforms. -/
private theorem continuous_trigTransform {g : ℝ → ℝ} (hg : Continuous g)
    (hbound : ∀ t, |g t| ≤ 1) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Continuous (trigTransform g n h) := by
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  have hw : Continuous w := continuous_modMathieuCe_even n h
  refine continuous_iff_continuousAt.2 fun y =>
    tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖) ?_ ?_
      (integrable_modMathieuCe_even n hh).norm ?_
  · refine Eventually.of_forall fun x => (show Continuous (fun t : ℝ =>
        (g (2 * h * Real.cos x * Real.cosh t) : ℂ) * w t) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ae_of_all _ fun t => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound _)
  · exact ae_of_all _ fun t => (show Continuous (fun x : ℝ =>
      (g (2 * h * Real.cos x * Real.cosh t) : ℂ) * w t) by fun_prop).continuousAt

/-- The exponential kernel of a continuous real phase has unit norm. -/
private theorem integrable_exp_mul_modMathieuCe_even (n : ℕ) {h : ℝ} (hh : 0 < h)
    {r : ℝ → ℝ} (hr : Continuous r) :
    IntegrableOn (fun t : ℝ => Complex.exp ((r t : ℂ) * I) *
      modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) (Ioi 0) := by
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  change IntegrableOn (fun t => Complex.exp ((r t : ℂ) * I) * w t) (Ioi 0)
  apply Integrable.mono (integrable_modMathieuCe_even n hh)
  · apply (Continuous.aestronglyMeasurable _)
    exact (Complex.continuous_exp.comp ((continuous_ofReal.comp hr).mul_const I)).mul
      (continuous_modMathieuCe_even n h)
  · exact ae_of_all _ fun t => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The trigonometric integrals are the real and imaginary parts of the exponential integral. -/
private theorem expIntegral_parts (n : ℕ) {h : ℝ} (hh : 0 < h)
    {r : ℝ → ℝ} (hr : Continuous r) {realValue imaginaryValue : ℂ}
    (H : (∫ t in Ioi (0 : ℝ), Complex.exp ((r t : ℂ) * I) *
      modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) = realValue + I * imaginaryValue)
    (hRealVal : conj realValue = realValue) (hImagVal : conj imaginaryValue = imaginaryValue) :
    (∫ t in Ioi (0 : ℝ), (Real.cos (r t) : ℂ) *
      modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) = realValue ∧
    (∫ t in Ioi (0 : ℝ), (Real.sin (r t) : ℂ) *
      modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)) = imaginaryValue := by
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  change (∫ t in Ioi (0 : ℝ), Complex.exp ((r t : ℂ) * I) * w t) =
    realValue + I * imaginaryValue at H
  have hF : IntegrableOn (fun t => Complex.exp ((r t : ℂ) * I) * w t) (Ioi 0) :=
    integrable_exp_mul_modMathieuCe_even n hh hr
  have hC (t : ℝ) : ((Complex.exp ((r t : ℂ) * I) * w t).re : ℂ) =
      (Real.cos (r t) : ℂ) * w t := by
    have hv : w t = ((w t).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (conj_modMathieuCe_even n (h ^ 2) t)).symm
    conv => lhs; rw [hv]
    conv => rhs; rw [hv]
    simp [Complex.exp_mul_I, Complex.mul_re, Complex.mul_im]
  have hS (t : ℝ) : ((Complex.exp ((r t : ℂ) * I) * w t).im : ℂ) =
      (Real.sin (r t) : ℂ) * w t := by
    have hv : w t = ((w t).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (conj_modMathieuCe_even n (h ^ 2) t)).symm
    conv => lhs; rw [hv]
    conv => rhs; rw [hv]
    simp [Complex.exp_mul_I, Complex.mul_re, Complex.mul_im]
  constructor
  · change (∫ t in Ioi (0 : ℝ), (Real.cos (r t) : ℂ) * w t) = realValue
    have hr : (∫ t in Ioi (0 : ℝ), (Complex.exp ((r t : ℂ) * I) * w t).re) =
        (∫ t in Ioi (0 : ℝ), Complex.exp ((r t : ℂ) * I) * w t).re := integral_re hF
    simp_rw [← hC]
    rw [integral_complex_ofReal, hr, H]
    simp only [add_re, mul_re, I_re, I_im, zero_mul, one_mul,
      Complex.conj_eq_iff_im.mp hImagVal, sub_zero, add_zero]
    exact Complex.conj_eq_iff_re.mp hRealVal
  · change (∫ t in Ioi (0 : ℝ), (Real.sin (r t) : ℂ) * w t) = imaginaryValue
    have hi : (∫ t in Ioi (0 : ℝ), (Complex.exp ((r t : ℂ) * I) * w t).im) =
        (∫ t in Ioi (0 : ℝ), Complex.exp ((r t : ℂ) * I) * w t).im := integral_im hF
    simp_rw [← hS]
    rw [integral_complex_ofReal, hi, H]
    simp only [add_im, mul_im, I_re, I_im, zero_mul, one_mul,
      Complex.conj_eq_iff_im.mp hRealVal, zero_add]
    exact Complex.conj_eq_iff_re.mp hImagVal
/-- The normalization in the sine transformation follows from the value of the first radial mode. -/
private theorem sineTransform_coefficient (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (-1 : ℂ) ^ n * ((π / 2) * radialMathieuMc 1 (2 * n) 0 h) =
      π * mathieuFourierA (2 * n) 0 (h ^ 2) / (2 * mathieuCe (2 * n) (π / 2) (h ^ 2)) := by
  rw [radialMathieuMc_one_even_zero n hh]
  have hn : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        (π * mathieuFourierA (2 * n) 0 (h ^ 2) / (2 * mathieuCe (2 * n) (π / 2) (h ^ 2))) := by
      ring1
    _ = _ := by rw [hn, one_mul]

/-- The real and imaginary parts of the boundary Laplace integral. -/
private theorem trigTransform_split (n : ℕ) {h : ℝ} (hh : 0 < h) {y : ℝ}
    (hy : 0 < y) (hy' : y < π) :
    trigTransform Real.cos n h y =
      (-1 : ℂ) ^ (n + 1) * (π / 2) * radialMathieuMc 2 (2 * n) 0 h *
        mathieuCe (2 * n) y (h ^ 2) ∧
    trigTransform Real.sin n h y =
      π * mathieuFourierA (2 * n) 0 (h ^ 2) / (2 * mathieuCe (2 * n) (π / 2) (h ^ 2)) *
        (mathieuCe (2 * n) y (h ^ 2) -
          (2 / (π * mathieuFeC (2 * n) (h ^ 2))) * mathieuFe (2 * n) y (h ^ 2)) := by
  let r (t : ℝ) := 2 * h * Real.cos y * Real.cosh t
  let w (t : ℝ) := modMathieuCe (2 * n : ℕ) t ((h ^ 2 : ℝ) : ℂ)
  let realValue : ℂ := (-1 : ℂ) ^ n * (-(π / 2) * radialMathieuMc 2 (2 * n) 0 h *
    mathieuCe (2 * n) y (h ^ 2))
  let imaginaryValue : ℂ := (-1 : ℂ) ^ n * ((π / 2) * radialMathieuMc 1 (2 * n) 0 h *
    (mathieuCe (2 * n) y (h ^ 2) -
      2 / (π * mathieuFeC (2 * n) (h ^ 2)) * mathieuFe (2 * n) y (h ^ 2)))
  have ht := analyticBoundary_eq n hh hy hy'
  have he (t : ℝ) : 2 * I * h * (Real.cos y : ℂ) * Real.cosh t = (r t : ℂ) * I := by
    unfold r
    push_cast
    ring1
  simp_rw [he] at ht
  rw [mul_assoc ((-1 : ℂ) ^ n) _, mul_assoc ((-1 : ℂ) ^ n) _,
    radialMathieuMc_three_imaginary (2 * n) hh y] at ht
  have H : ∫ t in Ioi (0 : ℝ), Complex.exp ((r t : ℂ) * I) * w t =
      realValue + I * imaginaryValue := by
    convert ht using 1
    unfold realValue imaginaryValue
    ring1
  have hM : (radialMathieuMc 1 (2 * n) 0 h).im = 0 ∧
      (radialMathieuMc 2 (2 * n) 0 h).im = 0 := by
    simpa [radialMathieuMc, ofReal_natCast, ofReal_zero] using
      modMathieuM_one_two_real (ν := (2 * n : ℕ)) hh 0
  have hReal := conj_eq_iff_im.mpr hM.2
  have hImaginary := conj_eq_iff_im.mpr hM.1
  have hRealVal : conj realValue = realValue := by
    simp [realValue, hReal, conj_mathieuCe_real, map_ofNat]
  have hImagVal : conj imaginaryValue = imaginaryValue := by
    simp [imaginaryValue, hImaginary, conj_mathieuCe_real, conj_mathieuFe_real,
      conj_mathieuFeC, map_ofNat]
  have hr : Continuous r := by unfold r; fun_prop
  obtain ⟨hA, hB⟩ := expIntegral_parts n hh hr H hRealVal hImagVal
  constructor
  · change (∫ t in Ioi (0 : ℝ), (Real.cos (r t) : ℂ) * w t) = _
    rw [hA, pow_succ]
    dsimp only [realValue]
    ring1
  · change (∫ t in Ioi (0 : ℝ), (Real.sin (r t) : ℂ) * w t) = _
    rw [hB]
    dsimp only [imaginaryValue]
    rw [← mul_assoc, sineTransform_coefficient n hh]

/-- The cosine transform extends by continuity and periodicity (DLMF 28.28.15). -/
private theorem cosineTransform (n : ℕ) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    trigTransform Real.cos n h y =
      (-1 : ℂ) ^ (n + 1) * (π / 2) * radialMathieuMc 2 (2 * n) 0 h *
        mathieuCe (2 * n) y (h ^ 2) := by
  let rhs (x : ℝ) := (-1 : ℂ) ^ (n + 1) * (π / 2) * radialMathieuMc 2 (2 * n) 0 h *
    mathieuCe (2 * n) x (h ^ 2)
  have hc : Continuous rhs := by
    have H := (isMathieuSolution_mathieuCe (2 * n) (h ^ 2)).differentiable.continuous
    unfold rhs
    fun_prop
  have he : Set.EqOn (trigTransform Real.cos n h) rhs (Ioo 0 π) :=
    fun x hx => (trigTransform_split n hh hx.1 hx.2).1
  have H := he.closure (continuous_trigTransform Real.continuous_cos Real.abs_cos_le_one n hh) hc
  rw [closure_Ioo Real.pi_pos.ne] at H
  have hl : Function.Periodic (trigTransform Real.cos n h) π := by
    intro x
    simp only [trigTransform, Real.cos_add_pi, mul_neg, Real.cos_neg, neg_mul]
  have hr : Function.Periodic rhs π := by
    intro x
    simp only [rhs, ofReal_add, mathieuCe_even_add_pi]
  have hm := toIcoMod_mem_Ico' Real.pi_pos y
  have hhMod : toIcoMod Real.pi_pos 0 y = toIcoMod Real.pi_pos 0 y := rfl
  obtain ⟨k, hk⟩ := ((toIcoMod_eq_iff Real.pi_pos).mp hhMod).2
  change trigTransform Real.cos n h y = rhs y
  calc
    trigTransform Real.cos n h y = trigTransform Real.cos n h (toIcoMod Real.pi_pos 0 y) :=
      (congrArg (trigTransform Real.cos n h) hk).trans ((hl.zsmul k) _)
    _ = rhs (toIcoMod Real.pi_pos 0 y) := H (Ico_subset_Icc_self hm)
    _ = rhs y := ((congrArg rhs hk).trans ((hr.zsmul k) _)).symm

/-- The sine transform extends by continuity and reflection (DLMF 28.28.16). -/
private theorem sineTransform (n : ℕ) {h : ℝ} (hh : 0 < h) {y : ℝ} {σ : ℂ}
    (hσ : (σ = 1 ∧ 0 ≤ y ∧ y ≤ π) ∨ (σ = -1 ∧ -π ≤ y ∧ y ≤ 0)) :
    trigTransform Real.sin n h y =
      π * mathieuFourierA (2 * n) 0 (h ^ 2) / (2 * mathieuCe (2 * n) (π / 2) (h ^ 2)) *
        (mathieuCe (2 * n) y (h ^ 2) -
          σ * (2 / (π * mathieuFeC (2 * n) (h ^ 2))) * mathieuFe (2 * n) y (h ^ 2)) := by
  let rhs (x : ℝ) := π * mathieuFourierA (2 * n) 0 (h ^ 2) /
      (2 * mathieuCe (2 * n) (π / 2) (h ^ 2)) *
    (mathieuCe (2 * n) x (h ^ 2) -
      (2 / (π * mathieuFeC (2 * n) (h ^ 2))) * mathieuFe (2 * n) x (h ^ 2))
  have hQ : h ^ 2 ≠ 0 := by positivity
  have hc : Continuous rhs := by
    have H := (isMathieuSolution_mathieuCe (2 * n) (h ^ 2)).differentiable.continuous
    have hF := (isMathieuSolution_mathieuFe (n := 2 * n) (fun ⟨_, hq⟩ => hQ hq))
      |>.differentiable |>.continuous
    unfold rhs
    fun_prop
  have he : Set.EqOn (trigTransform Real.sin n h) rhs (Ioo 0 π) :=
    fun x hx => (trigTransform_split n hh hx.1 hx.2).2
  have H := he.closure (continuous_trigTransform Real.continuous_sin Real.abs_sin_le_one n hh) hc
  rw [closure_Ioo Real.pi_pos.ne] at H
  rcases hσ with ⟨rfl, hy₀, hyπ⟩ | ⟨rfl, hyπ, hy₀⟩
  · simpa only [rhs, one_mul] using H (x := y) ⟨hy₀, hyπ⟩
  · have hs : trigTransform Real.sin n h (-y) = trigTransform Real.sin n h y := by
      simp only [trigTransform, Real.cos_neg]
    have hy : -y ∈ Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
    rw [← hs, H hy]
    dsimp only [rhs]
    rw [ofReal_neg, mathieuCe_neg, mathieuFe_neg_of_nonzero (2 * n) hQ]
    ring1

end DLMF.Mathieu.LaplaceBoundary
