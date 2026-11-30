/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
import DLMF.Confluent.Basic.KummerProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import TauCeti.Analysis.SpecialFunctions.Dawson

/-!
# Error, Dawson and Fresnel functions: basic properties (DLMF §7.2)

Values, derivatives, entireness, power series and real restrictions of the functions defined
in `DLMF.Confluent.Basic.ErrorFunctions` and `DLMF.ErrorFunctions.Basic.Functions`.

## Main results

* `erf_zero`: `erf 0 = 0`.
* `erf_eq_integral`, `erf_complex_segment_integral`: `erf z = (2/√π) ∫₀^z e^{-t²} dt`
  (DLMF 7.2.1), on the real line and along the segment.
* `erf_ofReal`, `erfc_ofReal`: on real arguments `erf` and `erfc` agree with TauCeti's
  `TauCeti.Real.erf` and `TauCeti.Real.erfc`.
* `hasDerivAt_erf_complex`, `hasDerivAt_dawsonF_complex`, `hasDerivAt_fresnelC_complex`,
  `hasDerivAt_fresnelS_complex`: the derivatives.
* `differentiable_erf_complex`, `faddeevaW_entire`, `dawsonF_entire`, `fresnelC_entire`,
  `fresnelS_entire`, `fresnelTail_entire`, `fresnelAuxiliaryFComplex_entire`,
  `fresnelAuxiliaryGComplex_entire`: these functions are entire (DLMF §7.2).
* `fresnelC_hasSum`, `fresnelS_hasSum`: the power series of `C(z)` and `S(z)`
  (DLMF 7.6.4, 7.6.6).
* `dawsonF_ofReal`, `fresnelC_ofReal`, `fresnelS_ofReal`, `fresnelAuxiliaryFComplex_ofReal`,
  `fresnelAuxiliaryGComplex_ofReal`: agreement with the real-variable definitions.
* `dawsonF_eq_dawson`: `dawsonF` is TauCeti's `TauCeti.dawson`.
* `iteratedErfc_neg_one`: the initial repeated integral `i⁻¹ erfc z = (2/√π) e^{-z²}`.
* `Real.voigt_symmetry`: the parity of the Voigt functions in `x` (DLMF 7.19.6).

## Implementation notes

The integral representations DLMF 7.2.2–7.2.4, 7.2.6 and 7.2.12 and the bounds of `erf` and
`erfc` are in `DLMF.ErrorFunctions.AnalyticProperties`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- Integral representation `erf z = (2/√π) ∫_0^z e^{-t²} dt`. -/
@[dlmf 7.2.E1]
theorem erf_eq_integral (z : ℝ) :
    erf z =
      (2 : ℂ) / (Real.sqrt π : ℂ) *
        ∫ t : ℝ in (0 : ℝ)..z, Complex.exp (-(t : ℂ) ^ 2) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (0 : ℝ) z) => (hasDerivAt_gaussianPrimitive (x : ℂ)).comp_ofReal)
    (show IntervalIntegrable (fun t : ℝ => exp (-(t : ℂ) ^ 2)) MeasureTheory.volume 0 z from
      Continuous.intervalIntegrable (by fun_prop) _ _)
  simpa [erf, mul_assoc] using congrArg (fun w : ℂ => (2 : ℂ) / Real.sqrt π * w) hi.symm

/-- The complex error function on real inputs agrees with TauCeti's real error function. -/
theorem erf_ofReal (x : ℝ) : erf x = (TauCeti.Real.erf x : ℂ) := by
  rw [erf_eq_integral, TauCeti.Real.erf_def]
  push_cast
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext t
  simp

/-- The complex complementary error function restricts to TauCeti's real complement. -/
theorem erfc_ofReal (x : ℝ) : erfc x = (TauCeti.Real.erfc x : ℂ) := by
  simp [erfc, erf_ofReal, TauCeti.Real.erfc_def]

/-- `erf'(z) = (2/√π) e^{-z²}` for complex `z` (DLMF 7.10.1 with `n = 0`). -/
theorem hasDerivAt_erf_complex (z : ℂ) :
    HasDerivAt erf (2/Real.sqrt π*exp (-z^2)) z := by
  have he : erf = fun w : ℂ => (2/(Real.sqrt π:ℂ))*(w*kummerM (1/2) (3/2) (-w^2)) := by
    funext w
    unfold erf
    ring
  rw [he]
  exact (hasDerivAt_gaussianPrimitive z).const_mul _

/-- The error function is entire. -/
@[fun_prop] theorem differentiable_erf_complex : Differentiable ℂ erf :=
  fun z => (hasDerivAt_erf_complex z).differentiableAt

/-- `C'(z) = cos(πz²/2)` for complex `z`. -/
theorem hasDerivAt_fresnelC_complex (z : ℂ) :
    HasDerivAt fresnelC (cos (π*z^2/2)) z :=
  hasDerivAt_primitive (by fun_prop) z

/-- `S'(z) = sin(πz²/2)` for complex `z`. -/
theorem hasDerivAt_fresnelS_complex (z : ℂ) :
    HasDerivAt fresnelS (sin (π*z^2/2)) z :=
  hasDerivAt_primitive (by fun_prop) z

/-- The Maclaurin series `C(z) = ∑ₙ (-1)ⁿ (π/2)^{2n} z^{4n+1} / ((2n)! (4n+1))` (DLMF 7.6.4),
for all complex `z`. -/
@[dlmf 7.6.E4]
theorem fresnelC_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (-1 : ℂ)^n*(π/2)^(2*n+0)*z^(4*n+1)/((2*n+0).factorial*(4*n+1 : ℂ)))
      (fresnelC z) := by
  have hs (w : ℂ) : HasSum (fun n : ℕ =>
      ((-1:ℂ)^n*(π/2:ℂ)^(2*n+0)/(2*n+0).factorial)*w^(2*(2*n+0)))
      (cos (π*w^2/2)) := by
    convert Complex.hasSum_cos (π*w^2/2) using 1
    funext n
    simp only [Nat.add_zero,div_pow,mul_pow,← pow_mul]
    ring
  have h := hasSum_primitive_monomials
    (fun n : ℕ=>(-1:ℂ)^n*(π/2:ℂ)^(2*n+0)/(2*n+0).factorial)
    (fun n=>2*(2*n+0)) hs z
  change HasSum _ (fresnelC z) at h
  refine h.congr_fun fun n=>?_
  rw [show 2*(2*n+0)+1=4*n+1 by omega]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The Maclaurin series `S(z) = ∑ₙ (-1)ⁿ (π/2)^{2n+1} z^{4n+3} / ((2n+1)! (4n+3))`
(DLMF 7.6.6), for all complex `z`. -/
@[dlmf 7.6.E6]
theorem fresnelS_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (-1 : ℂ)^n*(π/2)^(2*n+1)*z^(4*n+3)/((2*n+1).factorial*(4*n+3 : ℂ)))
      (fresnelS z) := by
  have hs (w : ℂ) : HasSum (fun n : ℕ =>
      ((-1:ℂ)^n*(π/2:ℂ)^(2*n+1)/(2*n+1).factorial)*w^(2*(2*n+1)))
      (sin (π*w^2/2)) := by
    convert Complex.hasSum_sin (π*w^2/2) using 1
    funext n
    simp only [div_pow, mul_pow, ← pow_mul]
    ring
  have h := hasSum_primitive_monomials
    (fun n : ℕ=>(-1:ℂ)^n*(π/2:ℂ)^(2*n+1)/(2*n+1).factorial)
    (fun n=>2*(2*n+1)) hs z
  change HasSum _ (fresnelS z) at h
  refine h.congr_fun fun n=>?_
  rw [show 2*(2*n+1)+1=4*n+3 by omega]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Dawson's integral satisfies `F'(z) = 1 - 2z F(z)` (DLMF 7.10.2 with `n = 1`). -/
theorem hasDerivAt_dawsonF_complex (z : ℂ) :
    HasDerivAt dawsonF (1-2*z*dawsonF z) z := by
  have hd := (((hasDerivAt_id z).pow 2).neg.cexp).mul
    (hasDerivAt_primitive (by fun_prop : Differentiable ℂ (fun t : ℂ => exp (t^2))) z)
  have he : exp (-z^2)*exp (z^2)=1 := by rw [← Complex.exp_add]; simp
  refine hd.congr_deriv ?_
  dsimp [dawsonF]
  linear_combination he

/-- The Faddeeva function `w(z)` is entire (DLMF §7.2(i)). -/
theorem faddeevaW_entire :
    Differentiable ℂ faddeevaW := by
  unfold faddeevaW erfc
  fun_prop

/-- Dawson's integral `F(z)` is entire (DLMF §7.2(ii)). -/
theorem dawsonF_entire :
    Differentiable ℂ dawsonF := by
  exact fun z => (hasDerivAt_dawsonF_complex z).differentiableAt

/-- The Fresnel integral `C(z)` is entire (DLMF §7.2(iv)). -/
theorem fresnelC_entire :
    Differentiable ℂ fresnelC := by
  exact differentiable_primitive (by fun_prop)

/-- The Fresnel integral `S(z)` is entire (DLMF §7.2(iv)). -/
theorem fresnelS_entire :
    Differentiable ℂ fresnelS := by
  exact differentiable_primitive (by fun_prop)

/-- The Fresnel tail `ℱ(z)` is entire (DLMF §7.2(iv)). -/
theorem fresnelTail_entire :
    Differentiable ℂ fresnelTail := by
  unfold fresnelTail
  exact ((differentiable_const _).sub fresnelC_entire).sub (fresnelS_entire.const_mul I)

/-- The auxiliary Fresnel function `f(z)` is entire (DLMF §7.2(iv)). -/
theorem fresnelAuxiliaryFComplex_entire :
    Differentiable ℂ fresnelAuxiliaryFComplex := by
  unfold fresnelAuxiliaryFComplex
  exact (((differentiable_const (1/2:ℂ)).sub fresnelS_entire).mul (by fun_prop)).sub
    (((differentiable_const (1/2:ℂ)).sub fresnelC_entire).mul (by fun_prop))

/-- The auxiliary Fresnel function `g(z)` is entire (DLMF §7.2(iv)). -/
theorem fresnelAuxiliaryGComplex_entire :
    Differentiable ℂ fresnelAuxiliaryGComplex := by
  unfold fresnelAuxiliaryGComplex
  exact (((differentiable_const (1/2:ℂ)).sub fresnelC_entire).mul (by fun_prop)).add
    (((differentiable_const (1/2:ℂ)).sub fresnelS_entire).mul (by fun_prop))

/-- On the real line Dawson's integral is the real `Real.dawsonF`. -/
theorem dawsonF_ofReal (x : ℝ) :
    dawsonF x = (Real.dawsonF x : ℂ) := by
  rw [dawsonF, primitive_ofReal, Real.dawsonF, Complex.ofReal_mul,
    ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]

/-- On the real line `C` is the real Fresnel integral `Real.fresnelC`. -/
theorem fresnelC_ofReal (x : ℝ) :
    fresnelC x = (Real.fresnelC x : ℂ) := by
  rw [fresnelC, primitive_ofReal, Real.fresnelC, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  push_cast
  rfl

/-- On the real line `S` is the real Fresnel integral `Real.fresnelS`. -/
theorem fresnelS_ofReal (x : ℝ) :
    fresnelS x = (Real.fresnelS x : ℂ) := by
  rw [fresnelS, primitive_ofReal, Real.fresnelS, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  push_cast
  rfl

/-- On the real line `f` is the real auxiliary function `fresnelAuxiliaryF`. -/
theorem fresnelAuxiliaryFComplex_ofReal (x : ℝ) :
    fresnelAuxiliaryFComplex x = (fresnelAuxiliaryF x : ℂ) := by
  simp only [fresnelAuxiliaryFComplex, fresnelAuxiliaryF, fresnelC_ofReal, fresnelS_ofReal]
  push_cast
  rfl

/-- On the real line `g` is the real auxiliary function `fresnelAuxiliaryG`. -/
theorem fresnelAuxiliaryGComplex_ofReal (x : ℝ) :
    fresnelAuxiliaryGComplex x = (fresnelAuxiliaryG x : ℂ) := by
  simp only [fresnelAuxiliaryGComplex, fresnelAuxiliaryG, fresnelC_ofReal, fresnelS_ofReal]
  push_cast
  rfl

/-- Dawson's integral `dawsonF` is TauCeti's `TauCeti.dawson`: both are
`e^{-z²} ∫₀^z e^{t²} dt` along the segment from `0` to `z` (DLMF 7.2.5). -/
theorem dawsonF_eq_dawson (z : ℂ) : dawsonF z = TauCeti.dawson z := by
  rw [dawsonF, TauCeti.dawson_def, primitive, segmentIntegral, sub_zero,
    ← intervalIntegral.integral_const_mul]
  simp only [zero_add]

/-- `erf z = (2/√π) ∫₀^z e^{-t²} dt` for complex `z`, the integral along the segment from `0` to
`z` (DLMF 7.2.1). -/
@[dlmf 7.2.E1]
theorem erf_complex_segment_integral (z : ℂ) :
    erf z = 2/Real.sqrt π*primitive (fun t => exp (-t^2)) z := by
  have h := primitive_eq_sub hasDerivAt_gaussianPrimitive z
  simp only [zero_mul, sub_zero] at h
  rw [h, erf]
  ring

/-- The repeated integral of index `-1` is the Gaussian `(2/√π) e^{-z²}` (DLMF 7.18.1). -/
@[simp]
theorem iteratedErfc_neg_one (z : ℂ) : iteratedErfc (-1) z = 2/Real.sqrt π*exp (-z^2) := by
  simp [iteratedErfc]

/-- The Voigt functions are even and odd in `x`: `U(-x,t) = U(x,t)` and `V(-x,t) = -V(x,t)`
(DLMF 7.19.6). -/
@[dlmf 7.19.E6]
theorem Real.voigt_symmetry (x : ℝ) {t : ℝ} :
    Real.voigtU (-x) t=Real.voigtU x t ∧ Real.voigtV (-x) t = -Real.voigtV x t := by
  constructor
  · rw [Real.voigtU, Real.voigtU, ← integral_neg_eq_self]
    congr 1; congr 1; funext y
    rw [show -x - -y = -(x-y) by ring, neg_sq, neg_sq]
  · rw [Real.voigtV, Real.voigtV, ← integral_neg_eq_self, ← mul_neg, ← integral_neg]
    congr 1; congr 1; funext y
    rw [show -(-x - -y)^2 = -(x-y)^2 by ring, neg_sq]
    ring

end DLMF.Confluent
