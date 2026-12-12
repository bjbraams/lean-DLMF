/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.YIntegralRep
public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Integral.Improper
import DLMF.Gamma.ShiftedLineBounds
import DLMF.Struve.Poisson
import DLMF.Struve.SeriesAndEquations
import DLMF.Bessel.Asymptotics
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Poisson and trigonometric integrals of Struve functions

Poisson and Laplace integral representations of the Struve functions (DLMF 11.5.1–11.5.6) and
the sine-transform representation of `L_ν` (DLMF 11.5.7).

## Main results

* `struveH_trig_integral`, `struveH_integral`, `struveL_trig_integral`: DLMF 11.5.1 and
  11.5.6.
* `struveK_laplace`, `struveK_zero_laplace`: DLMF 11.5.2–11.5.3.
* `struveM_integral`, `struveM_zero_integral`: DLMF 11.5.4–11.5.5.
* `struveL_fourier`: DLMF 11.5.7.

## Implementation notes

`struveK_laplace` retains the reciprocal-Gamma prefactor at exceptional orders.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Struve

open DLMF.Bessel

/-- Identity under the stated parameter and domain assumptions: `struveH ν z =
2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2)) * ∫ θ : ℝ in 0..π/2, sin (z*Real.cos θ)*(Real.sin θ :
ℂ)^(2*ν)`. -/
@[dlmf 11.5.E1]
theorem struveH_trig_integral {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH ν z = 2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) * ∫ θ : ℝ in 0..π / 2,
        sin (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) := by
  rw [struveH_eq_poisson hν (slitPlane_ne_zero hz),
    integral_poissonWeight_eq_trig ν (fun t => sin (z * t))]

/-- Identity under the stated parameter and domain assumptions: `struveL ν z =
2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2)) * ∫ θ : ℝ in 0..π/2, sinh (z*Real.cos θ)*(Real.sin θ :
ℂ)^(2*ν)`. -/
@[dlmf 11.5.E6]
theorem struveL_trig_integral {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL ν z = 2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) * ∫ θ : ℝ in 0..π / 2,
        sinh (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) := by
  rw [struveL_eq_poisson hν (slitPlane_ne_zero hz),
    integral_poissonWeight_eq_trig ν (fun t => sinh (z * t))]

/-- Identity under the stated parameter and domain assumptions: `struveH ν z =
2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2)) * ∫ t : ℝ in 0..1, (1-t^2:ℂ)^(ν-1/2)*sin (z*t)`. -/
@[dlmf 11.5.E1]
theorem struveH_integral {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH ν z = 2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) * ∫ t : ℝ in 0..1,
        (1 - t ^ 2:ℂ) ^ (ν - 1 / 2) * sin (z * t) := by
  exact struveH_eq_poisson hν (slitPlane_ne_zero hz)

/-- Laplace representation retaining the reciprocal-gamma prefactor at exceptional orders. -/
@[dlmf 11.5.E2]
theorem struveK_laplace (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasIntegralAtTop (fun t : ℝ =>
        2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2))*exp (-z*t)*(1+t^2:ℂ)^(ν-1/2)) 0 (struveK ν z) := by
  -- `DLMF.Bessel.struveK_eq_besselYLaplace` (contour rotation plus downward induction in `ν`)
  have h := intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_yLaplaceKernel ν hz).const_mul (2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2))))
    tendsto_id
  rw [integral_const_mul, show 2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) *
    ∫ a in Ioi (0:ℝ), yLaplaceKernel ν z a = besselYLaplace ν z from rfl,
    ← struveK_eq_besselYLaplace ν hz] at h
  have hc := continuous_yLaplaceKernel ν z
  refine ⟨fun R _ => ?_, h.congr fun R => ?_⟩
  · simpa only [yLaplaceKernel, mul_assoc] using
      (hc.const_mul (2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)))).intervalIntegrable 0 R
  · simp only [id, yLaplaceKernel, mul_assoc]

/-- The real hyperbolic sine tends to infinity. -/
theorem tendsto_real_sinh_atTop : Tendsto Real.sinh atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun _ hx => Real.self_le_sinh_iff.mpr hx)
    tendsto_id

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => 2/π*exp (-z*Real.sinh
t)) 0 (struveK 0 z)`. -/
@[dlmf 11.5.E3]
theorem struveK_zero_laplace {z : ℂ} (hz : 0 < z.re) :
    HasIntegralAtTop (fun t : ℝ => 2 / π * exp (-z * Real.sinh t)) 0 (struveK 0 z) := by
  -- DLMF 11.5.2 at `ν = 0` with the substitution `t = sinh u`
  set c : ℂ := 2 * (z / 2) ^ (0:ℂ) / (Real.sqrt π * Gamma (0 + 1 / 2))
  have hc : c = (2 / π : ℂ) := by
    simp only [c]
    rw [cpow_zero, zero_add, Complex.Gamma_one_half_eq_sqrt, ← ofReal_mul,
      Real.mul_self_sqrt Real.pi_pos.le]; ring
  have h := intervalIntegral_tendsto_integral_Ioi 0
    ((integrableOn_yLaplaceKernel 0 hz).const_mul c) tendsto_real_sinh_atTop
  rw [integral_const_mul, show c * ∫ a in Ioi (0:ℝ), yLaplaceKernel 0 z a = besselYLaplace 0 z
    from rfl, ← struveK_eq_besselYLaplace 0 hz] at h
  refine ⟨fun R _ => Continuous.intervalIntegrable (by fun_prop) 0 R, h.congr fun R => ?_⟩
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := R) (f := Real.sinh)
    (f' := Real.cosh) (g := fun t => c * yLaplaceKernel 0 z t)
    (fun x _ => Real.hasDerivAt_sinh x) Real.continuous_cosh.continuousOn
    ((continuous_yLaplaceKernel 0 z).const_mul c)
  rw [Real.sinh_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Function.comp, yLaplaceKernel, hc, real_smul]
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  have h1 : (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) ^ ((0:ℂ) - 1 / 2) = ((Real.cosh u)⁻¹ : ℝ) := by
    rw [show (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) = ((Real.cosh u ^ 2 : ℝ) : ℂ) by
      rw [Real.cosh_sq]; push_cast; ring,
      show ((0:ℂ) - 1 / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hch.le]
    norm_num [Real.rpow_neg_one]
  have h2 : ((Real.cosh u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hch.ne'
  rw [h1, ofReal_inv]; field_simp

/-- Identity under the stated parameter and domain assumptions: `struveM ν z =
-2*(z/2)^ν/(Real.sqrt π*Gamma (ν+1/2)) * ∫ t : ℝ in 0..1, exp (-z*t)*(1-t^2:ℂ)^(ν-1/2)`. -/
@[dlmf 11.5.E4]
theorem struveM_integral {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ∈ slitPlane) :
    struveM ν z = -2 * (z / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) * ∫ t : ℝ in 0..1,
        exp (-z * t) * (1 - t ^ 2:ℂ) ^ (ν - 1 / 2) := by
  exact struveM_eq_poisson hν hz

/-- Two continuous functions on `ℂ` that agree on the slit plane agree everywhere. -/
theorem eq_of_continuous_of_eqOn_slitPlane {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ z ∈ slitPlane, f z = g z) (z : ℂ) : f z = g z := by
  have hd : Dense slitPlane := by
    intro z
    by_cases hz : z ∈ slitPlane
    · exact subset_closure hz
    · have ht : Tendsto (fun n : ℕ => z + I * ((1:ℂ) / (n + 1))) atTop (𝓝 z) := by
        have : Tendsto (fun n : ℕ => (1:ℂ) / (n + 1)) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
        simpa using (this.const_mul I).const_add z
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
      have hzim : z.im = 0 := by
        by_contra hne; exact hz (Or.inr hne)
      apply Or.inr
      have : ((1:ℂ) / (n + 1)) = ((1 / (n + 1:ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, hzim]
      positivity
  exact congrFun (hf.ext_on hd hg h) z

/-- `I₀` is entire. -/
theorem continuous_besselI_zero : Continuous (besselI 0) := by
  have he : besselI 0 = fun z => regularizedHGFun (∅ : Multiset ℂ) {0 + 1} (z ^ 2 / 4) := by
    funext z; rw [besselI, cpow_zero, one_mul]
  rw [he]
  have hF : Differentiable ℂ (regularizedHGFun (∅ : Multiset ℂ) {(0:ℂ) + 1}) :=
    fun w => (analyticAt_regularizedHGFun_of_card_le (by simp) w).differentiableAt
  exact (hF.comp (by fun_prop)).continuous

/-- Identity under the stated parameter and domain assumptions: `struveM 0 z = -2/π * ∫ θ : ℝ in
0..π/2, exp (-z*Real.cos θ)`. -/
@[dlmf 11.5.E5]
theorem struveM_zero_integral (z : ℂ) :
    struveM 0 z = -2 / π * ∫ θ : ℝ in 0..π / 2, exp (-z * Real.cos θ) := by
  refine eq_of_continuous_of_eqOn_slitPlane (f := struveM 0)
    (g := fun z => -2 / π * ∫ θ : ℝ in 0..π / 2, exp (-z * Real.cos θ)) ?_ ?_ (fun z hz => ?_) z
  · have h1 : Continuous (struveL 0) := by
      simpa using (differentiable_struveL_natCast 0).continuous
    exact h1.sub continuous_besselI_zero
  · refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) _ _
  · rw [struveM_eq_poisson (by norm_num) hz]
    have := integral_poissonWeight_eq_trig 0 (fun t => exp (-z * t))
    rw [show (∫ t : ℝ in 0..1, exp (-z * t) * (1 - t ^ 2:ℂ) ^ ((0:ℂ) - 1 / 2)) =
      ∫ t : ℝ in 0..1, (1 - (t:ℂ) ^ 2) ^ ((0:ℂ) - 1 / 2) * exp (-z * t) from
      intervalIntegral.integral_congr fun t _ => by ring, this]
    simp only [mul_zero, cpow_zero, mul_one, zero_add]
    rw [Complex.Gamma_one_half_eq]
    have hs : (π:ℂ) ^ (1 / 2:ℂ) = (Real.sqrt π : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
    have hp : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = π := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hs, hp]

/-! ### The sine transform of `(1+t²)^{ν-1/2}` (DLMF 11.5.7) -/
/-- `(±i x/2)^w = (x/2)^w e^{±iπw/2}` for `x > 0`. -/
theorem SineTransform.cpow_I_mul {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (I * x / 2) ^ w = ((x : ℂ) / 2) ^ w * exp (I * w * π / 2) := by
  have hx2 : ((x : ℂ) / 2) ≠ 0 := by
    exact div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
  have harg : arg ((x : ℂ) / 2) = 0 := by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring]
    exact arg_ofReal_of_nonneg (by positivity)
  have hc := DLMF.Confluent.cpow_mul_exp_mul_I hx2 (α := π / 2)
    (by rw [harg]; linarith [Real.pi_pos]) (by rw [harg]; linarith [Real.pi_pos]) w
  rw [exp_pi_div_two_mul_I'] at hc
  rw [show I * (x : ℂ) / 2 = (x : ℂ) / 2 * I by ring, hc]
  congr 2
  push_cast; ring

/-- `(-i x/2)^w = (x/2)^w e^{-iπw/2}` for `x > 0`. -/
theorem SineTransform.cpow_neg_I_mul {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (-I * x / 2) ^ w = ((x : ℂ) / 2) ^ w * exp (-(I * w * π / 2)) := by
  have hx2 : ((x : ℂ) / 2) ≠ 0 := by
    exact div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
  have harg : arg ((x : ℂ) / 2) = 0 := by
    rw [show ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) by push_cast; ring]
    exact arg_ofReal_of_nonneg (by positivity)
  have hc := DLMF.Confluent.cpow_mul_exp_mul_I hx2 (α := -(π / 2))
    (by rw [harg]; linarith [Real.pi_pos]) (by rw [harg]; linarith [Real.pi_pos]) w
  rw [exp_neg_pi_div_two_mul_I'] at hc
  rw [show -I * (x : ℂ) / 2 = (x : ℂ) / 2 * -I by ring, hc]
  congr 2
  push_cast; ring

/-- `(x/2)^ν (i x/2)^{-ν} = e^{-iπν/2}`. -/
theorem SineTransform.ratio_I {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((x : ℂ) / 2) ^ ν * (I * x / 2) ^ (-ν) = exp (-(I * ν * π / 2)) := by
  have hx2 : ((x : ℂ) / 2) ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
  rw [SineTransform.cpow_I_mul hx, cpow_neg, ← mul_assoc, mul_inv_cancel₀ (by
    rw [Ne, cpow_eq_zero_iff]; tauto)]
  ring_nf

/-- `(x/2)^ν (-i x/2)^{-ν} = e^{iπν/2}`. -/
theorem SineTransform.ratio_neg_I {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((x : ℂ) / 2) ^ ν * (-I * x / 2) ^ (-ν) = exp (I * ν * π / 2) := by
  have hx2 : ((x : ℂ) / 2) ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
  rw [SineTransform.cpow_neg_I_mul hx, cpow_neg, ← mul_assoc, mul_inv_cancel₀ (by
    rw [Ne, cpow_eq_zero_iff]; tauto)]
  ring_nf

/-- The Struve `H` series at `i x` is the Struve `L` series at `x`. -/
theorem SineTransform.core_I (ν : ℂ) (x : ℝ) : struveHCore ν (I * x) = struveLCore ν x := by
  rw [struveHCore, struveLCore]
  refine tsum_congr fun n => ?_
  rw [pow_mul, pow_mul, show (I * x / 2) ^ 2 = -(((x : ℂ) / 2) ^ 2) by ring_nf; rw [I_sq]; ring,
    neg_pow (((x : ℂ) / 2) ^ 2), ← mul_assoc, ← mul_pow]
  norm_num

/-- The Struve `H` series at `-i x` is the Struve `L` series at `x`. -/
theorem SineTransform.core_neg_I (ν : ℂ) (x : ℝ) : struveHCore ν (-I * x) = struveLCore ν x := by
  rw [struveHCore, struveLCore]
  refine tsum_congr fun n => ?_
  rw [pow_mul, pow_mul, show (-I * x / 2) ^ 2 = -(((x : ℂ) / 2) ^ 2) by ring_nf; rw [I_sq]; ring,
    neg_pow (((x : ℂ) / 2) ^ 2), ← mul_assoc, ← mul_pow]
  norm_num

/-- `H_ν(i x) = i e^{iπν/2} L_ν(x)` for `x > 0`. -/
private theorem SineTransform.H_I {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    struveH ν (I * x) = I * exp (I * ν * π / 2) * struveL ν x := by
  rw [struveH, struveL, SineTransform.core_I, SineTransform.cpow_I_mul hx]
  rw [show I * (ν + 1) * π / 2 = I * ν * π / 2 + π / 2 * I by ring, exp_add,
    show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_pi_div_two_mul_I']
  ring

/-- `H_ν(-i x) = -i e^{-iπν/2} L_ν(x)` for `x > 0`. -/
private theorem SineTransform.H_neg_I {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    struveH ν (-I * x) = -I * exp (-(I * ν * π / 2)) * struveL ν x := by
  rw [struveH, struveL, SineTransform.core_neg_I, SineTransform.cpow_neg_I_mul hx]
  rw [show -(I * (ν + 1) * π / 2) = -(I * ν * π / 2) + (-(π / 2) : ℝ) * I by push_cast; ring,
    exp_add, exp_neg_pi_div_two_mul_I']
  ring

/-- `J_μ(i x) = e^{iπμ/2} I_μ(x)` for `x > 0`. -/
private theorem SineTransform.J_I {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    besselJ μ (I * x) = exp (I * μ * π / 2) * besselI μ x := by
  have hz : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have harg : arg (I * (x : ℂ)) = π / 2 := by rw [mul_comm, arg_real_mul I hx, arg_I]
  have h := besselI_neg_I_mul hz (by rw [harg]; linarith [Real.pi_pos]) μ
  rw [show -I * (I * (x : ℂ)) = x by ring_nf; rw [I_sq]; ring] at h
  rw [h, ← mul_assoc, ← exp_add]
  simp

/-- `J_μ(-i x) = e^{-iπμ/2} I_μ(x)` for `x > 0`. -/
private theorem SineTransform.J_neg_I {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    besselJ μ (-I * x) = exp (-(I * μ * π / 2)) * besselI μ x := by
  have hz : -I * (x : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hx.ne')
  have harg : arg (-I * (x : ℂ)) = -(π / 2) := by rw [mul_comm, arg_real_mul _ hx, arg_neg_I]
  have h := besselI_I_mul hz (by rw [harg]; linarith [Real.pi_pos]) μ
  rw [show I * (-I * (x : ℂ)) = x by ring_nf; rw [I_sq]; ring] at h
  rw [h, ← mul_assoc, ← exp_add]
  simp

/-- `i x` lies in the slit plane for `x > 0`. -/
theorem SineTransform.mem_slitPlane_I {x : ℝ} (hx : 0 < x) : I * (x : ℂ) ∈ slitPlane := by
  right; simp [hx.ne']

/-- `-i x` lies in the slit plane for `x > 0`. -/
theorem SineTransform.mem_slitPlane_neg_I {x : ℝ} (hx : 0 < x) : -I * (x : ℂ) ∈ slitPlane := by
  right; simp [hx.ne']

/-- `e^{iπν/2} Y_ν(-ix) - e^{-iπν/2} Y_ν(ix) = -2i I_{-ν}(x)` for all orders `ν`. -/
private theorem SineTransform.Y {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    exp (I * ν * π / 2) * besselY ν (-I * x) - exp (-(I * ν * π / 2)) * besselY ν (I * x) =
      -2 * I * besselI (-ν) x := by
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun μ => exp (I * μ * π / 2) * besselY μ (-I * x) -
      exp (-(I * μ * π / 2)) * besselY μ (I * x))
    (g := fun μ => -2 * I * besselI (-μ) x) ?_ ?_ (fun c hc => ?_)
  · exact ((by fun_prop : Continuous fun μ : ℂ => exp (I * μ * π / 2)).continuousAt.mul
      (continuousAt_besselY_order (fun μ => μ) continuous_id ν
        (SineTransform.mem_slitPlane_neg_I hx))).sub
      ((by fun_prop : Continuous fun μ : ℂ => exp (-(I * μ * π / 2))).continuousAt.mul
      (continuousAt_besselY_order (fun μ => μ) continuous_id ν (SineTransform.mem_slitPlane_I hx)))
  · exact continuousAt_const.mul (continuousAt_besselI_order (fun μ => -μ) continuous_neg ν
      (by simpa using ofReal_mem_slitPlane.mpr hx))
  · have hc' := Complex.forall_of_mem_integerComplement hc
    have hs : sin (c * π) ≠ 0 := by
      rw [Ne, Complex.sin_eq_zero_iff]
      rintro ⟨k, hk⟩
      exact hc' k (by
        have := Real.pi_pos
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr this.ne'
        field_simp at hk; exact hk)
    rw [besselY_eq_of_not_int hc', besselY_eq_of_not_int hc', besselD, besselD,
      SineTransform.J_I hx, SineTransform.J_neg_I hx, SineTransform.J_I hx,
          SineTransform.J_neg_I hx]
    have hsin : sin (c * π) = (exp (I * c * π) - exp (-(I * c * π))) / (2 * I) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero), Complex.sin]; ring_nf; rw [I_sq]; ring_nf
    rw [hsin]
    have e1 : exp (I * c * π) = exp (I * c * π / 2) * exp (I * c * π / 2) := by
      rw [← exp_add]; ring_nf
    have e2 : exp (-(I * c * π)) = exp (-(I * c * π / 2)) * exp (-(I * c * π / 2)) := by
      rw [← exp_add]; ring_nf
    have e3 : exp (I * c * π / 2) * exp (-(I * c * π / 2)) = 1 := by
      rw [← exp_add]; simp
    rw [e1, e2]
    rw [show -(I * -c * π / 2) = I * c * π / 2 by ring, show I * -c * π / 2 =
                                                    -(I * c * π / 2) by ring]
    set E := exp (I * c * π / 2)
    set F := exp (-(I * c * π / 2))
    have hd : E * E - F * F ≠ 0 := by
      intro h; apply hs; rw [hsin, e1, e2, h]; simp
    have hd2 : E ^ 2 - F ^ 2 ≠ 0 := by rwa [sq, sq]
    field_simp
    ring_nf

/-- The boundary value of the regularized sine transform, DLMF 11.5.7. -/
theorem SineTransform.value {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    1 / (2 * I) * (((x : ℂ) / 2) ^ ν * (-I * x / 2) ^ (-ν) * struveK ν (-I * x) -
      ((x : ℂ) / 2) ^ ν * (I * x / 2) ^ (-ν) * struveK ν (I * x)) =
      besselI (-ν) x - struveL ν x := by
  rw [SineTransform.ratio_neg_I hx, SineTransform.ratio_I hx, struveK, struveK,
      SineTransform.H_I hx,
    SineTransform.H_neg_I hx]
  have hY := SineTransform.Y hx ν
  have e3 : exp (I * ν * π / 2) * exp (-(I * ν * π / 2)) = 1 := by rw [← exp_add]; simp
  set Ym := besselY ν (-I * x)
  set Yp := besselY ν (I * x)
  field_simp
  linear_combination (-(1:ℂ)) * hY + (-2 * I * struveL ν x) * e3

/-- `1 + t²` as a real cast. -/
theorem SineTransform.one_add_sq (t : ℝ) : (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

/-- `1 + t²` lies in the slit plane. -/
theorem SineTransform.mem_slitPlane (t : ℝ) : (1 + (t : ℂ) ^ 2) ∈ slitPlane := by
  rw [SineTransform.one_add_sq]; exact ofReal_mem_slitPlane.mpr (by positivity)

/-- `t ↦ (1+t²)^w` is continuous. -/
theorem SineTransform.continuous_cpow (w : ℂ) : Continuous fun t : ℝ => (1 + (t : ℂ) ^ 2) ^ w :=
  (by fun_prop : Continuous fun t : ℝ => 1 + (t : ℂ) ^ 2).cpow continuous_const
    SineTransform.mem_slitPlane

/-- `‖(1+t²)^w‖ = (1+t²)^{re w}`. -/
theorem SineTransform.norm_cpow (w : ℂ) (t : ℝ) : ‖(1 + (t : ℂ) ^ 2) ^ w‖ = (1 + t ^ 2) ^ w.re := by
  rw [SineTransform.one_add_sq, norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- Derivative of `t ↦ (1+t²)^w`. -/
theorem SineTransform.hasDerivAt_cpow (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + (t : ℂ) ^ 2) ^ w)
      (w * (1 + (t : ℂ) ^ 2) ^ (w - 1) * (2 * t)) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * (t : ℂ)) (t : ℂ) := by
    simpa using ((hasDerivAt_pow 2 (t : ℂ)).const_add 1)
  have h2 := (h1.cpow_const (c := w) (SineTransform.mem_slitPlane t)).comp_ofReal
  simpa using h2

/-- `(1+t²)^s → 0` as `t → ∞` for `s < 0`. -/
theorem SineTransform.tendsto_rpow {s : ℝ} (hs : s < 0) :
    Tendsto (fun t : ℝ => (1 + t ^ 2) ^ s) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := -s) (by linarith)).comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (two_ne_zero (α := ℕ))))
  simpa [Function.comp_def] using h

/-- `t (1+t²)^{s-1}` is integrable on `(0, ∞)` for `s < 0`. -/
theorem SineTransform.integrableOn {s : ℝ} (hs : s < 0) :
    IntegrableOn (fun t : ℝ => t * (1 + t ^ 2) ^ (s - 1)) (Ioi 0) := by
  have hG : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 + t ^ 2) ^ s)
      (-(2 * s) * (t * (1 + t ^ 2) ^ (s - 1))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    have h2 := (h1.rpow_const (p := s) (Or.inl (by positivity))).neg
    convert h2 using 1; ring
  have hi := integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -(1 + t ^ 2) ^ s)
    (l := -0) ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).rpow_const
      (fun _ => Or.inl (by positivity))).neg.continuousWithinAt hG
    (fun t ht => mul_nonneg (by linarith) (mul_nonneg (le_of_lt ht) (by positivity)))
    (SineTransform.tendsto_rpow hs).neg
  have := hi.const_mul (-(2 * s))⁻¹
  have hs0 : s ≠ 0 := hs.ne
  refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
  field_simp

/-- Existence of the improper integral `∫₀^∞ (1+t²)^a sin(xt) dt` for `re a < 0`. -/
theorem SineTransform.exists {a : ℂ} (ha : a.re < 0) {x : ℝ} (hx : 0 < x) :
    ∃ L, Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (1 + (t : ℂ) ^ 2) ^ a * Real.sin (x * t))
      atTop (𝓝 L) := by
  set u' : ℝ → ℂ := fun t => a * (1 + (t : ℂ) ^ 2) ^ (a - 1) * (2 * t)
  set v : ℝ → ℂ := fun t => -(Real.cos (x * t) : ℂ) / x
  have hv : ∀ t : ℝ, HasDerivAt v (Real.sin (x * t) : ℂ) t := by
    intro t
    have h := (((Real.hasDerivAt_cos (x * t)).comp t
      ((hasDerivAt_id t).const_mul x)).ofReal_comp).neg.div_const (x : ℂ)
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    convert h using 1
    · funext y; simp [v]
    · push_cast; field_simp
  have hu'c : Continuous u' := by
    have := SineTransform.continuous_cpow (a - 1)
    fun_prop
  have hibp : ∀ X : ℝ, ∫ t in (0 : ℝ)..X, (1 + (t : ℂ) ^ 2) ^ a * Real.sin (x * t) =
      (1 + (X : ℂ) ^ 2) ^ a * v X - (1 + ((0 : ℝ) : ℂ) ^ 2) ^ a * v 0 -
        ∫ t in (0 : ℝ)..X, u' t * v t := by
    intro X
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => SineTransform.hasDerivAt_cpow a t) (fun t _ => hv t)
      (hu'c.intervalIntegrable _ _)
      ((continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        |>.intervalIntegrable _ _)
  have hgi : IntegrableOn (fun t => u' t * v t) (Ioi 0) := by
    refine ((SineTransform.integrableOn ha).const_mul (2 * ‖a‖ / x)).mono' ?_ ?_
    · exact (hu'c.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [u', v, norm_mul, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
        SineTransform.norm_cpow, norm_ofNat]
      have hc : |Real.cos (x * t)| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_of_pos hx, abs_of_pos (show (0:ℝ) < t from ht)]
      have hre : (a - 1).re = a.re - 1 := by simp
      rw [hre]
      have h0 : 0 ≤ ‖a‖ * (1 + t ^ 2) ^ (a.re - 1) * (2 * t) / x := by
        have := le_of_lt (show (0:ℝ) < t from ht); positivity
      calc ‖a‖ * (1 + t ^ 2) ^ (a.re - 1) * (2 * t) * (|Real.cos (x * t)| / x)
          ≤ ‖a‖ * (1 + t ^ 2) ^ (a.re - 1) * (2 * t) * (1 / x) := by
            gcongr
            have := le_of_lt (show (0:ℝ) < t from ht); positivity
        _ = 2 * ‖a‖ / x * (t * (1 + t ^ 2) ^ (a.re - 1)) := by ring
  have hb : Tendsto (fun X : ℝ => (1 + (X : ℂ) ^ 2) ^ a * v X) atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℝ => (1 + X ^ 2) ^ a.re / x) atTop (𝓝 0) := by
      simpa using (SineTransform.tendsto_rpow ha).div_const x
    refine squeeze_zero_norm (fun X => ?_) hlim
    simp only [v, norm_mul, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
        SineTransform.norm_cpow]
    rw [abs_of_pos hx]
    have hc : |Real.cos (x * X)| ≤ 1 := Real.abs_cos_le_one _
    calc (1 + X ^ 2) ^ a.re * (|Real.cos (x * X)| / x) ≤ (1 + X ^ 2) ^ a.re * (1 / x) := by
          gcongr
      _ = _ := by ring
  refine ⟨0 - (1 + ((0 : ℝ) : ℂ) ^ 2) ^ a * v 0 - ∫ t in Ioi 0, u' t * v t, ?_⟩
  have := (hb.sub (tendsto_const_nhds (x := (1 + ((0 : ℝ) : ℂ) ^ 2) ^ a * v 0))).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hgi tendsto_id)
  exact this.congr fun X => (hibp X).symm

/-- The regularized integrand splits into two Laplace kernels. -/
theorem SineTransform.regularized_eq (ν C : ℂ) (x ε t : ℝ) :
    Real.exp (-(ε * t)) • (C * (1 + (t : ℂ) ^ 2) ^ (ν - 1 / 2) * Real.sin (x * t)) =
      C / (2 * I) * (yLaplaceKernel ν (ε - I * x) t - yLaplaceKernel ν (ε + I * x) t) := by
  rw [yLaplaceKernel, yLaplaceKernel, Complex.real_smul, ofReal_exp, ofReal_sin, Complex.sin]
  rw [show -((ε : ℂ) - I * x) * t = -(ε * t : ℝ) + (x * t : ℝ) * I by push_cast; ring,
    show -((ε : ℂ) + I * x) * t = -(ε * t : ℝ) + -((x * t : ℝ) * I) by push_cast; ring,
    exp_add, exp_add]
  push_cast
  rw [show -(↑x * ↑t * I) = -(x * t : ℂ) * I by ring]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `C ∫ e^{-zt}(1+t²)^{ν-1/2} dt = (x/2)^ν (z/2)^{-ν} K_ν(z)` for `re z > 0`. -/
theorem SineTransform.laplace (ν : ℂ) (x : ℝ) {z : ℂ} (hz : 0 < z.re) :
    2 * ((x : ℂ) / 2) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) *
      ∫ t in Ioi (0 : ℝ), yLaplaceKernel ν z t =
      ((x : ℂ) / 2) ^ ν * (z / 2) ^ (-ν) * struveK ν z := by
  have hz0 : z / 2 ≠ 0 := div_ne_zero (fun h => by simp [h] at hz) two_ne_zero
  have hp : (z / 2) ^ ν ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  rw [struveK_eq_besselYLaplace ν hz, besselYLaplace, cpow_neg]
  field_simp

/-- `ε ↦ (x/2)^ν ((ε + w)/2)^{-ν} K_ν(ε + w)` is continuous at `0` for `w ∈ slitPlane`. -/
theorem SineTransform.continuousAt (ν : ℂ) (x : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    ContinuousAt (fun ε : ℝ => ((x : ℂ) / 2) ^ ν * ((ε + w) / 2) ^ (-ν) * struveK ν (ε + w)) 0 := by
  have hw2 : w / 2 ∈ slitPlane := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring]
    rcases hw with h | h
    · left; simpa using h
    · right; simpa using h
  have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) + w) 0 := by fun_prop
  have h1 : ContinuousAt (fun z : ℂ => (z / 2) ^ (-ν)) w :=
    (continuousAt_id.div_const 2).cpow continuousAt_const hw2
  have h2 : ContinuousAt (struveK ν) w := (analyticOnNhd_struveK ν w hw).continuousAt
  exact (continuousAt_const.mul (h1.comp_of_eq hc (by simp))).mul (h2.comp_of_eq hc (by simp))

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => 2*(x/2:ℂ)^ν/(Real.sqrt
π*Gamma (ν+1/2))*(1+t^2:ℂ)^(ν-1/2)*Real.sin (x*t)) 0 (besselI (-ν) x-struveL ν x)`. -/
@[dlmf 11.5.E7]
theorem struveL_fourier {ν : ℂ} (hν : ν.re < 1 / 2) {x : ℝ} (hx : 0 < x) :
    HasIntegralAtTop (fun t : ℝ =>
        2*(x/2:ℂ)^ν/(Real.sqrt π*Gamma (ν+1/2))*(1+t^2:ℂ)^(ν-1/2)*Real.sin (x*t)) 0
        (besselI (-ν) x - struveL ν x) := by
  set C : ℂ := 2 * (x / 2:ℂ) ^ ν / (Real.sqrt π * Gamma (ν + 1 / 2)) with hC
  set f : ℝ → ℂ := fun t => C * (1 + t ^ 2:ℂ) ^ (ν - 1 / 2) * Real.sin (x * t) with hf
  have hfc : Continuous f := by
    have := SineTransform.continuous_cpow (ν - 1 / 2)
    simp only [f]; fun_prop
  have hfi : ∀ b, IntervalIntegrable f volume 0 b := fun b => hfc.intervalIntegrable _ _
  obtain ⟨L0, hL0⟩ := SineTransform.exists (a := ν - 1 / 2) (by simp; linarith) hx
  have hL : Tendsto (fun R => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 (C * L0)) := by
    refine (hL0.const_mul C).congr fun R => ?_
    simp only [f, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  have hint : ∀ ε > (0 : ℝ), IntegrableOn (fun t => Real.exp (-(ε * t)) • f t) (Ioi 0) := by
    intro ε hε
    have h1 := integrableOn_yLaplaceKernel ν (z := ε - I * x) (by simpa using hε)
    have h2 := integrableOn_yLaplaceKernel ν (z := ε + I * x) (by simpa using hε)
    refine IntegrableOn.congr_fun ((h1.sub h2).const_mul (C / (2 * I))) (fun t _ => ?_)
      measurableSet_Ioi
    exact (SineTransform.regularized_eq ν C x ε t).symm
  set G : ℝ → ℂ := fun ε => ∫ t in Ioi (0 : ℝ), Real.exp (-(ε * t)) • f t
  have hG : ∀ ε > (0 : ℝ), G ε = 1 / (2 * I) *
      (((x : ℂ) / 2) ^ ν * ((ε + -I * x) / 2) ^ (-ν) * struveK ν (ε + -I * x) -
        ((x : ℂ) / 2) ^ ν * ((ε + I * x) / 2) ^ (-ν) * struveK ν (ε + I * x)) := by
    intro ε hε
    have h1 := integrableOn_yLaplaceKernel ν (z := ε - I * x) (by simpa using hε)
    have h2 := integrableOn_yLaplaceKernel ν (z := ε + I * x) (by simpa using hε)
    simp only [G]
    rw [integral_congr_ae (g := fun t => C / (2 * I) *
      (yLaplaceKernel ν (ε - I * x) t - yLaplaceKernel ν (ε + I * x) t))
      (Eventually.of_forall fun t => SineTransform.regularized_eq ν C x ε t),
      integral_const_mul, integral_sub h1 h2]
    rw [show (ε : ℂ) + -I * x = ε - I * x by ring]
    rw [← SineTransform.laplace ν x (z := ε - I * x) (by simpa using hε),
      ← SineTransform.laplace ν x (z := ε + I * x) (by simpa using hε)]
    simp only [C]
    ring
  have hM : Tendsto G (𝓝[>] 0) (𝓝 (besselI (-ν) x - struveL ν x)) := by
    rw [← SineTransform.value hx ν]
    have hc := (SineTransform.continuousAt ν x (SineTransform.mem_slitPlane_neg_I hx)).sub
      (SineTransform.continuousAt ν x (SineTransform.mem_slitPlane_I hx))
    have hc' := (hc.const_mul (1 / (2 * I))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert hc'.congr' ?_ using 2
    · simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hG ε hε).symm
  have hLM := MeasureTheory.eq_of_tendsto_abel hfc.continuousOn hfi hL
    (fun ε hε => intervalIntegral_tendsto_integral_Ioi 0 (hint ε hε) tendsto_id) hM
  rw [hLM] at hL
  exact ⟨fun R _ => hfi R, hL⟩

end DLMF.Struve
end
