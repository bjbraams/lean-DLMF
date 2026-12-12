/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.Gaussian
import DLMF.AlgebraicAnalytic.Transforms.Fourier
import DLMF.AlgebraicAnalytic.Fourier.Series
public import DLMF.Coulomb.Energy.Basic
public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.SphericalKernel
public import DLMF.Airy.Basic.Definitions
import DLMF.Airy.SchwartzKernel
import DLMFMathlib.Analysis.Fourier.DirichletKernel
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Integral representations of the Dirac delta

The kernels of DLMF §1.17(ii) act on test functions by integration. The limits
include Fourier, Bessel, Coulomb and Airy representations.
-/

public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Distributions

namespace DLMF.AlgebraicAnalytic

/-! ## §1.17(ii): integral representations -/

/-- DLMF 1.17.8 (Fourier inversion in the normalization of 1.14.1, 1.14.4):
`(2π)⁻¹ ∫ e^{-iat} (∫ φ(x) e^{itx} dx) dt = φ(a)` for `φ` integrable, continuous, with
integrable Fourier transform. -/
@[dlmf 1.17.E8]
theorem fourierTransform_inversion_integral {φ : ℝ → ℂ} (hφ : Integrable φ) (hc : Continuous φ)
    (hF : Integrable fun t : ℝ => ∫ x, φ x * exp (I * t * x)) (a : ℝ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, exp (-(I * a * t)) * ∫ x, φ x * exp (I * t * x) =
      φ a := by
  have hFT : Integrable (fourierTransform φ) := hF.const_mul _
  have hi := (fourierTransform_inversion hc hφ hFT a).symm
  simp only [fourierTransform] at hi
  simp_rw [mul_assoc] at hi
  rw [integral_const_mul] at hi
  have hnorm : (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) = (1 / (2 * Real.pi) : ℂ) := by
    rw [← mul_inv, ← pow_two, ← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [← mul_assoc, hnorm] at hi
  convert hi using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mul_comm (cexp _)]
  congr 2 <;> ring

/-- DLMF 1.17.10: `(2π)⁻¹ ∫ e^{-t²/(4n)} e^{i(x-a)t} dt = √(n/π) e^{-n(x-a)²}` for `n > 0`. -/
@[dlmf 1.17.E10]
theorem gaussian_fourier_eq {n : ℝ} (hn : 0 < n) (x a : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * (x - a) * t) =
      ((Real.sqrt (n / Real.pi) * Real.exp (-(n * (x - a) ^ 2)) : ℝ) : ℂ) := by
  have hb : (-(1 / (4 * n : ℂ))).re < 0 := by
    have : (1 / (4 * n : ℂ)) = ((1 / (4 * n) : ℝ) : ℂ) := by push_cast; ring
    rw [this, neg_re, ofReal_re]
    have : 0 < 1 / (4 * n) := by positivity
    linarith
  have h := integral_cexp_quadratic hb (I * (x - a)) 0
  have e : (fun t : ℝ => (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * (x - a) * t)) =
      fun t : ℝ => cexp (-(1 / (4 * n : ℂ)) * t ^ 2 + I * (x - a) * t + 0) := by
    ext t
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e, h]
  have hn' : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have h1 : ((Real.pi : ℂ) / -(-(1 / (4 * (n : ℂ))))) = ((4 * Real.pi * n : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : (0 : ℂ) - (I * (x - a)) ^ 2 / (4 * -(1 / (4 * (n : ℂ)))) =
      ((-(n * (x - a) ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [I_sq]
    ring
  have h4 : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, h4, ← ofReal_cpow (by positivity), ← ofReal_exp, ← Real.sqrt_eq_rpow]
  have hπ : 0 < Real.pi := Real.pi_pos
  have h5 : Real.sqrt (4 * Real.pi * n) = 2 * Real.pi * Real.sqrt (n / Real.pi) := by
    rw [show 4 * Real.pi * n = (2 * Real.pi) ^ 2 * (n / Real.pi) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h5]
  push_cast
  field_simp

/-- DLMF 1.17.11 (with 1.17.10 and 1.17.5): `δₙ(x - a) = (2π)⁻¹ ∫ e^{-t²/(4n)} e^{i(x-a)t} dt`
is the Gaussian delta sequence, hence a delta sequence. -/
@[dlmf 1.17.E11]
theorem isDeltaSequence_gaussian_fourier :
    IsDeltaSequence fun n y => if n = 0 then 0 else (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (Real.exp (-(t ^ 2 / (4 * n))) : ℂ) * exp (I * y * t) := by
  intro φ hφ hcs a
  refine (isDeltaSequence_gaussian φ hφ hcs a).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ite_false]
  have := gaussian_fourier_eq (n := (n : ℝ)) (by positivity) (x - a) 0
  push_cast at this ⊢
  simp only [sub_zero] at this
  rw [this]
  simp [gaussianDeltaSeq]

/-- `(2/π) ∫₀^R cos(xt) cos(at) dt` as a sum of two Dirichlet kernels, `x ≠ ±a`. -/
private lemma two_div_pi_integral_cos_mul_cos {x a : ℝ} (h1 : x - a ≠ 0) (h2 : x + a ≠ 0)
    (R : ℝ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..R, Real.cos (x * t) * Real.cos (a * t) =
      Real.sin (R * (a - x)) / (Real.pi * (a - x)) +
        Real.sin (R * (-a - x)) / (Real.pi * (-a - x)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin ((x - a) * t) / (2 * (x - a)) +
      Real.sin ((x + a) * t) / (2 * (x + a))) (Real.cos (x * t) * Real.cos (a * t)) t := by
    intro t _
    have e1 := ((hasDerivAt_id t).const_mul (x - a)).sin.div_const (2 * (x - a))
    have e2 := ((hasDerivAt_id t).const_mul (x + a)).sin.div_const (2 * (x + a))
    convert e1.add e2 using 1
    · rfl
    simp only [id]
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun t => Real.cos (x * t) *
      Real.cos (a * t)).intervalIntegrable _ _)]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : a - x ≠ 0 := fun h => h1 (by linarith)
  have h4 : -a - x ≠ 0 := fun h => h2 (by linarith)
  rw [show Real.sin (R * (a - x)) = -Real.sin ((x - a) * R) by rw [← Real.sin_neg]; ring_nf,
    show Real.sin (R * (-a - x)) = -Real.sin ((x + a) * R) by rw [← Real.sin_neg]; ring_nf]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  field_simp
  ring

/-- `(2/π) ∫₀^R sin(xt) sin(at) dt` as a difference of two Dirichlet kernels, `x ≠ ±a`. -/
private lemma two_div_pi_integral_sin_mul_sin {x a : ℝ} (h1 : x - a ≠ 0) (h2 : x + a ≠ 0)
    (R : ℝ) :
    2 / Real.pi * ∫ t in (0 : ℝ)..R, Real.sin (x * t) * Real.sin (a * t) =
      Real.sin (R * (a - x)) / (Real.pi * (a - x)) -
        Real.sin (R * (-a - x)) / (Real.pi * (-a - x)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => Real.sin ((x - a) * t) / (2 * (x - a)) -
      Real.sin ((x + a) * t) / (2 * (x + a))) (Real.sin (x * t) * Real.sin (a * t)) t := by
    intro t _
    have e1 := ((hasDerivAt_id t).const_mul (x - a)).sin.div_const (2 * (x - a))
    have e2 := ((hasDerivAt_id t).const_mul (x + a)).sin.div_const (2 * (x + a))
    convert e1.sub e2 using 1
    · rfl
    simp only [id]
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun t => Real.sin (x * t) *
      Real.sin (a * t)).intervalIntegrable _ _)]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : a - x ≠ 0 := fun h => h1 (by linarith)
  have h4 : -a - x ≠ 0 := fun h => h2 (by linarith)
  rw [show Real.sin (R * (a - x)) = -Real.sin ((x - a) * R) by rw [← Real.sin_neg]; ring_nf,
    show Real.sin (R * (-a - x)) = -Real.sin ((x + a) * R) by rw [← Real.sin_neg]; ring_nf]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  field_simp
  ring

/-- Integrability of a test function against the Dirichlet kernel. -/
private lemma integrable_mul_dirichlet {φ : ℝ → ℂ} (hi : Integrable φ) (R b : ℝ) :
    Integrable fun x => φ x * ((Real.sin (R * (b - x)) / (Real.pi * (b - x)) : ℝ) : ℂ) := by
  refine hi.mul_bdd (c := |R| / Real.pi) (by fun_prop : Measurable fun x : ℝ =>
    ((Real.sin (R * (b - x)) / (Real.pi * (b - x)) : ℝ) : ℂ)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  rcases eq_or_ne (b - x) 0 with h | h
  · rw [h]; simp only [abs_zero, mul_zero, div_zero]; positivity
  rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
  have := Real.abs_sin_le_abs (x := R * (b - x))
  rw [abs_mul] at this
  nlinarith [Real.pi_pos, abs_nonneg (b - x), abs_nonneg R]

/-- DLMF 1.17.9 and 1.17.12: `δ(x - a) = (2π)⁻¹ ∫ e^{i(x-a)t} dt`, in the sense
`lim_{R→∞} ∫ ((2π)⁻¹ ∫_{-R}^{R} e^{i(x-a)t} dt) φ(x) dx = φ(a)` for test functions `φ`. -/
@[dlmf 1.17.E9, dlmf 1.17.E12]
theorem tendsto_fourier_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ x : ℝ, ((1 / (2 * Real.pi) : ℂ) *
      ∫ t in -R..R, exp (I * (x - a) * t)) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  refine (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi
    ((hφ.1.differentiable (by simp)) a)).congr fun R => ?_
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.2 hx
  have h := intervalIntegral_cexp_mul_I_symm hxa R
  rw [show (fun t : ℝ => cexp (((x - a : ℝ) : ℂ) * I * t)) =
    fun t : ℝ => cexp (I * (x - a) * t) from funext fun t => by push_cast; ring_nf] at h
  rw [h]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (a : ℂ) - x ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hx)
  have h2 : (x : ℂ) - a ≠ 0 := by exact_mod_cast hxa
  rw [show Real.sin (R * (a - x)) = -Real.sin (R * (x - a)) by
    rw [← Real.sin_neg]; ring_nf]
  push_cast
  field_simp
  ring

/-- DLMF 1.17.12_1: `δ(x - a) = (2/π) ∫_0^∞ cos(xt) cos(at) dt` for `x, a > 0`. -/
@[dlmf 1.17.E12_1]
theorem tendsto_cos_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, Real.cos (x * t) * Real.cos (a * t) : ℝ) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφa : φ (-a) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hφ.2.2 h; simp only [mem_Ioi] at this; linarith
  have h := (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd a)).add
    (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd (-a)))
  rw [hφa, add_zero] at h
  refine h.congr fun R => ?_
  rw [← integral_add (integrable_mul_dirichlet hi R a) (integrable_mul_dirichlet hi R (-a)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume (-a)] with x hx1 hx2
  rw [two_div_pi_integral_cos_mul_cos (sub_ne_zero.2 hx1) (fun h => hx2 (by linarith)) R]
  push_cast
  ring

/-- DLMF 1.17.12_2: `δ(x - a) = (2/π) ∫_0^∞ sin(xt) sin(at) dt` for `x, a > 0`. -/
@[dlmf 1.17.E12_2]
theorem tendsto_sin_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ}
    (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, Real.sin (x * t) * Real.sin (a * t) : ℝ) * φ x) atTop (𝓝 (φ a)) := by
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hφa : φ (-a) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := hφ.2.2 h; simp only [mem_Ioi] at this; linarith
  have h := (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd a)).sub
    (Real.tendsto_integral_mul_sin_div_of_differentiableAt hi (hd (-a)))
  rw [hφa, sub_zero] at h
  refine h.congr fun R => ?_
  rw [← integral_sub (integrable_mul_dirichlet hi R a) (integrable_mul_dirichlet hi R (-a)),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume (-a)] with x hx1 hx2
  rw [two_div_pi_integral_sin_mul_sin (sub_ne_zero.2 hx1) (fun h => hx2 (by linarith)) R]
  push_cast
  ring

/-- DLMF 1.17.13: `δ(x - a) = x ∫_0^∞ t J_ν(xt) J_ν(at) dt` for `ℜν > -1`, `x, a > 0`
(Hankel inversion), with Mathlib's `Complex.besselJ`. -/
@[dlmf 1.17.E13]
theorem tendsto_bessel_kernel {ν : ℂ} (hν : -1 < ν.re) {φ : ℝ → ℂ}
    (hφ : IsTestFunctionOn (Ioi 0) φ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((x : ℂ) *
      ∫ t in (0 : ℝ)..R, (t : ℂ) * Complex.besselJ ν (x * t) * Complex.besselJ ν (a * t)) *
        φ x) atTop (𝓝 (φ a)) := by
  sorry

/-- DLMF 1.17.14: `δ(x - a) = (2xa/π) ∫_0^∞ t² 𝗃_ℓ(xt) 𝗃_ℓ(at) dt` for `x, a > 0`, with the
spherical Bessel function `sphericalJ` of `DLMF.Core.Basic`. -/
@[dlmf 1.17.E14]
theorem tendsto_sphericalBessel_kernel (ℓ : ℕ) {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), ((2 * x * a / Real.pi : ℝ) *
      ∫ t in (0 : ℝ)..R, (t : ℂ) ^ 2 * Bessel.sphericalJ ℓ (x * t) * Bessel.sphericalJ ℓ (a * t)) *
        φ x) atTop (𝓝 (φ a)) := by
  exact Bessel.tendsto_sphericalBessel_kernel_of_sin
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn ha ℓ
    (tendsto_sin_kernel hφ ha)

/-- DLMF 1.17.15: `δ(x - a) = ∫_0^∞ s(x, ℓ; r) s(a, ℓ; r) dr` for energies `x, a > 0`, with the
energy-normalized Coulomb function `coulombEnergyS` (DLMF 33.14.9). Its amplitude
`(π x^{1/2})^{-1/2}` at large `r` (the energy normalization of DLMF §33.14) makes the kernel
represent `δ(x - a)` in the energy variable. The limit is tested against a test function `φ`
on `(0, ∞)`. -/
@[dlmf 1.17.E15]
theorem tendsto_coulomb_kernel (ℓ : ℕ) {φ : ℝ → ℂ} (hφ : IsTestFunctionOn (Ioi 0) φ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ x in Ioi (0 : ℝ), (∫ r in (0 : ℝ)..R,
      DLMF.Coulomb.coulombEnergyS x ℓ r * DLMF.Coulomb.coulombEnergyS a ℓ r) * φ x) atTop
      (𝓝 (φ a)) := by
  sorry

/-- DLMF 1.17.16: `δ(x - a) = ∫_{-∞}^{∞} Ai(t - x) Ai(t - a) dt`, in the weak sense: the
truncated kernels `∫_{-R}^{R} Ai(t - x) Ai(t - a) dt`, tested against a test function `φ` on `ℝ`,
tend to `φ(a)` as `R → ∞`. For `x ≠ a` the truncated kernel itself oscillates boundedly as
`R → ∞` and has no limit, so only the tested limit is asserted. -/
@[dlmf 1.17.E16]
theorem tendsto_airy_kernel {φ : ℝ → ℂ} (hφ : IsTestFunctionOn univ φ) (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ x : ℝ, (∫ t in -R..R,
      DLMF.Airy.airyAi (t - x) * DLMF.Airy.airyAi (t - a)) * φ x) atTop (𝓝 (φ a)) := by
  simpa [Complex.ofReal_sub] using Airy.tendsto_airy_kernel_schwartz (hφ.2.1.toSchwartzMap hφ.1) a

end DLMF.AlgebraicAnalytic
