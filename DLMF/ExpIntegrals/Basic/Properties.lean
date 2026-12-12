/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Core.Basic
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import DLMFMathlib.Analysis.Complex.FactorialSeries
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Exponential, sine and cosine integrals: basic properties (DLMF §6.2)

Power series, entireness, symmetries, the segment-integral definitions of DLMF §6.2 and the
derivatives of the functions defined in `DLMF.ExpIntegrals.Basic.Functions`.

## Main results

* `hasSum_expIntegralEin`, `hasSum_sinIntegral`, `hasSum_cosIntegralCin`: the power series
  (DLMF 6.6.4, 6.6.5).
* `differentiable_expIntegralEin`, `differentiable_sinIntegral`, `differentiable_cosIntegralCin`,
  `differentiable_sinhIntegral`: these functions are entire.
* `expIntegralEin_ofReal`, `sinIntegral_ofReal`, `cosIntegralCin_ofReal`, `cosIntegral_ofReal`:
  agreement with the real-variable definitions.
* `sinIntegral_neg`, `cosIntegralCin_neg`, `expIntegralEin_mul_I`, `sinIntegral_mul_I`,
  `cosIntegralCin_mul_I`: parity and rotation by `i`.
* `expIntegralEin_segment_integral`, `sinIntegral_segment_integral`,
  `cosIntegralCin_segment_integral`, `sinhIntegral_segment_integral`,
  `coshIntegral_segment_integral`: the integral definitions (DLMF 6.2.3, 6.2.9, 6.2.12, 6.2.15,
  6.2.16).
* `hasDerivAt_expIntegralEin`, `hasDerivAt_sinIntegral`,
  `hasDerivAt_cosIntegralCin`, `hasDerivAt_cosIntegral`: the derivatives.
* `sinIntegral_eq_auxiliary`, `cosIntegral_eq_auxiliary`, `hasDerivAt_sinIntegralAuxiliaryF`,
  `hasDerivAt_sinIntegralAuxiliaryG`: the auxiliary functions `f`, `g` (DLMF 6.2.19–6.2.21).
* `LogIntegralPrincipalValue.hasDerivAt_logIntegralLi`: `li'(x) = 1/log x` for `x > 0`, `x ≠ 1`.
* `Real.logIntegralLi_eq_logIntegralLi_two_add_logIntegral`: `li(x) = li(2) + Li(x)` for
  `x > 1`, the bridge to TauCeti's offset logarithmic integral `TauCeti.Real.logIntegral`.

## Implementation notes

The relations to `E₁`, `Ei` and the integral form of `li` (DLMF 6.2.1, 6.2.2, 6.2.4–6.2.8) and
the limits at infinity are in `DLMF.ExpIntegrals.AnalyticProperties`.
-/

public noncomputable section
open Complex Filter Set MeasureTheory DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- The series with terms `(fun k : ℕ => (-1 : ℂ)^k*z^(k+1)/((k+1).factorial*(k+1 : ℂ)))`
converges to `(expIntegralEin z)`. -/
@[dlmf 6.6.E4]
theorem hasSum_expIntegralEin (z : ℂ) :
    HasSum (fun k : ℕ => (-1 : ℂ)^k*z^(k+1)/((k+1).factorial*(k+1 : ℂ))) (expIntegralEin z) := by
  simpa only [expIntegralEin, sinIntegral, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using
    (summable_factorial_div_nat (c := fun k => (-1:ℂ)^k)
    (d := fun k => k+1) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega) z).hasSum

/-- The series with terms `(fun k : ℕ => (-1 : ℂ)^k*z^(2*k+1)/((2*k+1).factorial*(2*k+1 : ℂ)))`
converges to `(sinIntegral z)`. -/
@[dlmf 6.6.E5]
theorem hasSum_sinIntegral (z : ℂ) :
    HasSum (fun k : ℕ => (-1 : ℂ)^k*z^(2*k+1)/((2*k+1).factorial*(2*k+1 : ℂ))) (sinIntegral z) := by
  simpa only [expIntegralEin, sinIntegral, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] using
    (summable_factorial_div_nat (c := fun k => (-1:ℂ)^k)
    (d := fun k => 2*k+1) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega) z).hasSum

/-- The function `Ein` (DLMF 6.2.3) is entire: its defining power series converges on `ℂ`. -/
theorem differentiable_expIntegralEin :
    Differentiable ℂ expIntegralEin := by
  unfold expIntegralEin
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    differentiable_tsum_factorial_div_nat (c := fun k => (-1 : ℂ)^k)
    (d := fun k => k+1) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega)

/-- The function `Si` (DLMF 6.2.9) is entire: its defining power series converges on `ℂ`. -/
theorem differentiable_sinIntegral :
    Differentiable ℂ sinIntegral := by
  unfold sinIntegral
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    differentiable_tsum_factorial_div_nat (c := fun k => (-1 : ℂ)^k)
    (d := fun k => 2*k+1) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega)

/-- The function `Cin` (DLMF 6.2.12) is entire: its defining power series converges on `ℂ`. -/
theorem differentiable_cosIntegralCin :
    Differentiable ℂ cosIntegralCin := by
  unfold cosIntegralCin
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    differentiable_tsum_factorial_div_nat (c := fun k => (-1 : ℂ)^k)
    (d := fun k => 2*k+2) (by intro k; simp)
    (by intro i j hij; dsimp at hij; omega) (by intro k; omega)

/-- The function `Shi` (DLMF 6.2.15) is entire: its defining power series converges on `ℂ`. -/
theorem differentiable_sinhIntegral :
    Differentiable ℂ sinhIntegral := by
  unfold sinhIntegral
  simpa only [one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (differentiable_tsum_factorial_div_nat (c := fun _ => (1 : ℂ))
      (d := fun k => 2*k+1) (by intro k; simp)
      (by intro i j hij; dsimp at hij; omega) (by intro k; omega))

/-- Agreement with the existing real-variable definition. -/
theorem expIntegralEin_ofReal (x : ℝ) :
    expIntegralEin x = (Real.expIntegralEin x : ℂ) := by
  rw [← (Complex.hasSum_ofReal.mpr (Real.hasSum_expIntegralEin x)).tsum_eq]
  unfold expIntegralEin
  apply tsum_congr
  intro k
  push_cast
  ring

/-- Agreement with the existing real-variable definition. -/
theorem sinIntegral_ofReal (x : ℝ) :
    sinIntegral x = (Real.sinIntegral x : ℂ) := by
  rw [← (Complex.hasSum_ofReal.mpr (Real.hasSum_sinIntegral x)).tsum_eq]
  unfold sinIntegral
  apply tsum_congr
  intro k
  push_cast
  ring

/-- Agreement with the existing real-variable definition. -/
theorem cosIntegralCin_ofReal (x : ℝ) :
    cosIntegralCin x = (Real.cosIntegralCin x : ℂ) := by
  rw [← (Complex.hasSum_ofReal.mpr (Real.hasSum_cosIntegralCin x)).tsum_eq]
  unfold cosIntegralCin
  apply tsum_congr
  intro k
  push_cast
  ring

/-- For real `x > 0` the complex cosine integral on the principal branch agrees with the real
cosine integral: `Ci(x) = Real.cosIntegral x`. -/
theorem cosIntegral_ofReal {x : ℝ} (hx : 0 < x) :
    cosIntegral x = (Real.cosIntegral x : ℂ) := by
  rw [cosIntegral, cosIntegralCin_ofReal, ← Complex.ofReal_log hx.le, Real.cosIntegral]
  push_cast
  ring

/-- The sine integral is odd: `Si(-z) = -Si(z)` for all complex `z`. -/
theorem sinIntegral_neg (z : ℂ) :
    sinIntegral (-z) = -sinIntegral z := by
  unfold sinIntegral
  rw [← tsum_neg]
  apply tsum_congr
  intro k
  rw [neg_pow z, show (-1:ℂ)^(2*k+1) = -1 by simp [pow_add, pow_mul]]
  ring

/-- The entire function `Cin` is even: `Cin(-z) = Cin(z)` for all complex `z`. -/
theorem cosIntegralCin_neg (z : ℂ) :
    cosIntegralCin (-z) = cosIntegralCin z := by
  unfold cosIntegralCin
  apply tsum_congr
  intro k
  rw [neg_pow z, show (-1:ℂ)^(2*k+2) = 1 by simp [pow_add, pow_mul], one_mul]

/-- The Cin series converges absolutely at every complex argument. -/
theorem hasSum_cosIntegralCin (z : ℂ) :
    HasSum (fun k : ℕ => (-1:ℂ)^k*z^(2*k+2)/((2*k+2).factorial*(2*k+2:ℂ))) (cosIntegralCin z) := by
  simpa only [cosIntegralCin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (summable_factorial_div_nat (c := fun k => (-1:ℂ)^k) (d := fun k => 2*k+2)
      (by intro k; simp) (by intro i j hij; dsimp at hij; omega) (by intro k; omega) z).hasSum

/-- Separating even and odd terms of Ein at a rotated argument gives Cin and Si. -/
theorem expIntegralEin_mul_I (z : ℂ) : expIntegralEin (I*z)=cosIntegralCin z+I*sinIntegral z := by
  let F : ℕ → ℂ := fun k => (-1:ℂ)^k*(I*z)^(k+1)/((k+1).factorial*(k+1:ℂ))
  have he : HasSum (fun k => F (2*k)) (I*sinIntegral z) := by
    refine ((hasSum_sinIntegral z).mul_left I).congr_fun fun k => ?_
    dsimp [F]
    rw [mul_pow, pow_add I, show I^(2*k)=(-1:ℂ)^k by rw [pow_mul, I_sq]]
    simp only [pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast
    ring
  have ho : HasSum (fun k => F (2*k+1)) (cosIntegralCin z) := by
    refine (hasSum_cosIntegralCin z).congr_fun fun k => ?_
    dsimp [F]
    rw [show 2*k+1+1=2*k+2 by omega, mul_pow,
      show I^(2*k+2)=(-1:ℂ)^(k+1) by rw [show 2*k+2=2*(k+1) by ring, pow_mul, I_sq],
      pow_succ (-1:ℂ)]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    push_cast
    ring
  have hs := (hasSum_expIntegralEin (I*z)).unique (he.even_add_odd ho)
  simpa only [add_comm] using hs

/-- Rotation of the sine integral into the entire hyperbolic sine integral. -/
theorem sinIntegral_mul_I (z : ℂ) : sinIntegral (I*z)=I*sinhIntegral z := by
  unfold sinIntegral sinhIntegral
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [mul_pow,show I^(2*k+1)=(-1:ℂ)^k*I by rw [pow_add,pow_mul,I_sq,pow_one]]
  have hs : (-1:ℂ)^k*(-1:ℂ)^k=1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  calc
    _ = ((-1:ℂ)^k*(-1:ℂ)^k)*(I*z^(2*k+1)/((2*k+1).factorial*(2*k+1:ℂ))) := by ring
    _ = _ := by rw [hs]; ring

/-- Rotation of Cin expresses the nonlogarithmic part of the hyperbolic cosine integral. -/
theorem cosIntegralCin_mul_I (z : ℂ) :
    cosIntegralCin (I*z)= -(∑' k : ℕ, z^(2*k+2)/((2*k+2).factorial*(2*k+2:ℂ))) := by
  unfold cosIntegralCin
  rw [← tsum_neg]
  apply tsum_congr
  intro k
  rw [mul_pow,show I^(2*k+2)= -(-1:ℂ)^k by
    rw [show 2*k+2=2*(k+1) by ring,pow_mul,I_sq,pow_succ]; ring]
  have hs : (-1:ℂ)^k*(-1:ℂ)^k=1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  calc
    _ = ((-1:ℂ)^k*(-1:ℂ)^k)*(-z^(2*k+2)/((2*k+2).factorial*(2*k+2:ℂ))) := by ring
    _ = _ := by rw [hs]; ring

/-- The integral representation of `Ein` (DLMF 6.2.3): `Ein(z) = ∫₀^z (1 - e^{-t})/t dt`, the
integral taken along the segment from `0` to `z`, for all complex `z`. -/
@[dlmf 6.2.E3]
theorem expIntegralEin_segment_integral (z : ℂ) :
    expIntegralEin z = primitive (fun t => (1-exp (-t))/t) z := by
  let F : ℂ → ℂ := fun t : ℂ=>1-exp (-t)
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hF0 : F 0=0 := by simp [F]
  have hd := differentiable_dslope_entire hF 0
  have he : expIntegralEin=primitive (dslope F 0) := by
    apply eq_of_differentiable_of_eqOn_pos_reals differentiable_expIntegralEin
      (differentiable_primitive hd)
    intro x hx
    rw [expIntegralEin_ofReal,primitive_dslope_zero hF0,primitive_ofReal,Real.expIntegralEin,
      ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht=>?_)
    rw [uIoc_of_le hx.le] at ht
    dsimp [F]
    simp
  rw [he,primitive_dslope_zero hF0]

/-- The integral representation of the sine integral (DLMF 6.2.9): `Si(z) = ∫₀^z sin t / t dt`
along the segment from `0` to `z`, for all complex `z`. -/
@[dlmf 6.2.E9]
theorem sinIntegral_segment_integral (z : ℂ) :
    sinIntegral z = primitive (fun t => sin t/t) z := by
  let F : ℂ → ℂ := Complex.sin
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hF0 : F 0=0 := by simp [F]
  have hd := differentiable_dslope_entire hF 0
  have he : sinIntegral=primitive (dslope F 0) := by
    apply eq_of_differentiable_of_eqOn_pos_reals differentiable_sinIntegral
      (differentiable_primitive hd)
    intro x hx
    rw [sinIntegral_ofReal,primitive_dslope_zero hF0,primitive_ofReal,Real.sinIntegral,
      ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht=>?_)
    rw [uIoc_of_le hx.le] at ht
    dsimp [F]
    rw [Real.sinc_of_ne_zero (ne_of_gt ht.1)]; push_cast; rfl
  rw [he,primitive_dslope_zero hF0]

/-- The integral representation of `Cin` (DLMF 6.2.12): `Cin(z) = ∫₀^z (1 - cos t)/t dt` along the
segment from `0` to `z`, for all complex `z`. -/
@[dlmf 6.2.E12]
theorem cosIntegralCin_segment_integral (z : ℂ) :
    cosIntegralCin z = primitive (fun t => (1-cos t)/t) z := by
  let F : ℂ → ℂ := fun t : ℂ=>1-cos t
  have hF : Differentiable ℂ F := by dsimp [F]; fun_prop
  have hF0 : F 0=0 := by simp [F]
  have hd := differentiable_dslope_entire hF 0
  have he : cosIntegralCin=primitive (dslope F 0) := by
    apply eq_of_differentiable_of_eqOn_pos_reals differentiable_cosIntegralCin
      (differentiable_primitive hd)
    intro x hx
    rw [cosIntegralCin_ofReal,primitive_dslope_zero hF0,primitive_ofReal,Real.cosIntegralCin,
      ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht=>?_)
    rw [uIoc_of_le hx.le] at ht
    dsimp [F]
    simp
  rw [he,primitive_dslope_zero hF0]

/-- The integral representation of the hyperbolic sine integral (DLMF 6.2.15):
`Shi(z) = ∫₀^z sinh t / t dt` along the segment from `0` to `z`, for all complex `z`. -/
@[dlmf 6.2.E15]
theorem sinhIntegral_segment_integral (z : ℂ) :
    sinhIntegral z = primitive (fun t => sinh t/t) z := by
  have h := sinIntegral_mul_I z
  rw [sinIntegral_segment_integral] at h
  have he : primitive (fun t => sin t/t) (I*z)=I*primitive (fun t=>sinh t/t) z := by
    simp only [primitive,segmentIntegral,sub_zero,zero_add]
    have hf : (fun t : ℝ => sin ((t:ℂ)*(I*z))/((t:ℂ)*(I*z)))=
        (fun t : ℝ => sinh ((t:ℂ)*z)/((t:ℂ)*z)) := by
      funext t
      rw [show (t:ℂ)*(I*z)=((t:ℂ)*z)*I by ring,Complex.sin_mul_I]
      field_simp
    rw [hf]
    ring
  rw [he] at h
  exact (mul_left_cancel₀ I_ne_zero h).symm

/-- The hyperbolic cosine integral (DLMF 6.2.16): `Chi(z) = γ + log z + ∫₀^z (cosh t - 1)/t dt`,
with the principal logarithm and the integral along the segment from `0` to `z`. -/
@[dlmf 6.2.E16]
theorem coshIntegral_segment_integral (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z +
        primitive (fun t => (cosh t-1)/t) z := by
  have h := cosIntegralCin_mul_I z
  rw [cosIntegralCin_segment_integral] at h
  have he : primitive (fun t => (1-cos t)/t) (I*z)= -primitive (fun t=>(cosh t-1)/t) z := by
    simp only [primitive,segmentIntegral,sub_zero,zero_add]
    have hf : (fun t : ℝ => (1-cos ((t:ℂ)*(I*z)))/((t:ℂ)*(I*z)))=
        (fun t : ℝ => I*((cosh ((t:ℂ)*z)-1)/((t:ℂ)*z))) := by
      funext t
      rw [show (t:ℂ)*(I*z)=((t:ℂ)*z)*I by ring,Complex.cos_mul_I]
      field_simp
      ring_nf
      simp [I_sq]
    rw [hf,intervalIntegral.integral_const_mul,←mul_assoc,show I*z*I= -z by ring_nf; simp [I_sq]]
    ring
  rw [he] at h
  unfold coshIntegral
  linear_combination h

/-- The entire sine integral differentiates to `sin z / z` away from the origin. -/
theorem hasDerivAt_sinIntegral {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt sinIntegral (sin z/z) z := by
  rw [funext sinIntegral_segment_integral]
  exact hasDerivAt_primitive_div_self Complex.differentiable_sin (by simp) hz

/-- The entire complementary cosine integral differentiates to `(1 - cos z)/z` away from the
origin. -/
theorem hasDerivAt_cosIntegralCin {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt cosIntegralCin ((1-cos z)/z) z := by
  rw [funext cosIntegralCin_segment_integral]
  exact hasDerivAt_primitive_div_self (F := fun t => 1-cos t) (by fun_prop) (by simp) hz

/-- The principal cosine integral differentiates to `cos z / z` on the slit plane. -/
theorem hasDerivAt_cosIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt cosIntegral (cos z/z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_cosIntegralCin hz0).neg.add (Complex.hasDerivAt_log hz)).add_const
    (Real.eulerMascheroniConstant : ℂ)
  have he : cosIntegral = fun w => -cosIntegralCin w + log w + Real.eulerMascheroniConstant := rfl
  rw [he]
  convert h using 1
  field_simp
  ring

/-- The complementary exponential integral differentiates to `(1 - e^{-z})/z` off the origin. -/
theorem hasDerivAt_expIntegralEin {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt expIntegralEin ((1-exp (-z))/z) z := by
  rw [funext expIntegralEin_segment_integral]
  exact hasDerivAt_primitive_div_self (F := fun t => 1-exp (-t)) (by fun_prop) (by simp) hz

/-- The sine integral in terms of the auxiliary functions (DLMF 6.2.19):
`Si(z) = π/2 - f(z) cos z - g(z) sin z` for all complex `z`. -/
@[dlmf 6.2.E19]
theorem sinIntegral_eq_auxiliary (z : ℂ) :
    sinIntegral z = π/2 - sinIntegralAuxiliaryF z * cos z - sinIntegralAuxiliaryG z * sin z := by
  have h := Complex.sin_sq_add_cos_sq z
  unfold sinIntegralAuxiliaryF sinIntegralAuxiliaryG sinIntegralTail
  linear_combination -(sinIntegral z-π/2)*h

/-- The cosine integral in terms of the auxiliary functions (DLMF 6.2.20):
`Ci(z) = f(z) sin z - g(z) cos z` for all complex `z` (with the principal branch of `Ci`). -/
@[dlmf 6.2.E20]
theorem cosIntegral_eq_auxiliary (z : ℂ) :
    cosIntegral z = sinIntegralAuxiliaryF z * sin z - sinIntegralAuxiliaryG z * cos z := by
  have h := Complex.sin_sq_add_cos_sq z
  unfold sinIntegralAuxiliaryF sinIntegralAuxiliaryG
  linear_combination -(cosIntegral z)*h

/-- At `z`, the function `sinIntegralAuxiliaryF` has derivative `(-sinIntegralAuxiliaryG z)`. -/
@[dlmf 6.2.E21]
theorem hasDerivAt_sinIntegralAuxiliaryF {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxiliaryF (-sinIntegralAuxiliaryG z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hC := hasDerivAt_cosIntegral hz
  have hS : HasDerivAt sinIntegralTail (sin z/z) z :=
      (hasDerivAt_sinIntegral hz0).sub_const _
  have h := (hC.mul (Complex.hasDerivAt_sin z)).sub (hS.mul (Complex.hasDerivAt_cos z))
  have he : sinIntegralAuxiliaryF = fun w => cosIntegral w * sin w -
      sinIntegralTail w * cos w := rfl
  rw [he]
  convert h using 1
  unfold sinIntegralAuxiliaryG
  field_simp
  ring

/-- At `z`, the function `sinIntegralAuxiliaryG` has derivative `(sinIntegralAuxiliaryF z - 1/z)`.
-/
@[dlmf 6.2.E21]
theorem hasDerivAt_sinIntegralAuxiliaryG {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt sinIntegralAuxiliaryG (sinIntegralAuxiliaryF z - 1/z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hC := hasDerivAt_cosIntegral hz
  have hS : HasDerivAt sinIntegralTail (sin z/z) z :=
      (hasDerivAt_sinIntegral hz0).sub_const _
  have h := (hC.neg.mul (Complex.hasDerivAt_cos z)).sub (hS.mul (Complex.hasDerivAt_sin z))
  have he : sinIntegralAuxiliaryG = fun w => -cosIntegral w * cos w -
      sinIntegralTail w * sin w := rfl
  rw [he]
  convert h using 1
  have h1 := Complex.sin_sq_add_cos_sq z
  unfold sinIntegralAuxiliaryF
  simp only [Pi.neg_apply]
  field_simp
  linear_combination h1


/-- `li(t) = γ + log|log t| - Ein(-log t)`. -/
theorem LogIntegralPrincipalValue.logIntegralLi_eq (t : ℝ) : Real.logIntegralLi t =
    Real.eulerMascheroniConstant + Real.log (Real.log t) - Real.expIntegralEin (-Real.log t) := by
  rw [Real.logIntegralLi, Real.expIntegralEi, Real.log_abs,
    show -((Real.log t : ℝ) : ℂ) = ((-Real.log t : ℝ) : ℂ) by push_cast; ring,
    expIntegralEin_ofReal, ofReal_re]

/-- The real `Ein` differentiates to `(1 - e^{-t})/t` off the origin. -/
theorem LogIntegralPrincipalValue.hasDerivAt_ein {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt Real.expIntegralEin ((1 - Real.exp (-t)) / t) t := by
  have h := (hasDerivAt_expIntegralEin (z := (t : ℂ))
      (by exact_mod_cast ht)).real_of_complex
  have hf : (fun y : ℝ => (expIntegralEin (y : ℂ)).re) = Real.expIntegralEin := by
    funext y; rw [expIntegralEin_ofReal, ofReal_re]
  rw [hf] at h
  convert h using 1
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]

/-- `li' = 1/log` on `(0, ∞) \ {1}`. -/
theorem LogIntegralPrincipalValue.hasDerivAt_logIntegralLi {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    HasDerivAt Real.logIntegralLi (1 / Real.log t) t := by
  have hl : Real.log t ≠ 0 := by
    intro h; rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact ht1 h; linarith]
  rw [funext LogIntegralPrincipalValue.logIntegralLi_eq]
  have h1 := ((Real.hasDerivAt_log ht.ne').log hl).const_add Real.eulerMascheroniConstant
  have h2 := (LogIntegralPrincipalValue.hasDerivAt_ein (neg_ne_zero.mpr hl)).comp t
      (Real.hasDerivAt_log ht.ne').neg
  refine (h1.sub h2).congr_deriv ?_
  rw [neg_neg, Real.exp_log ht]
  field_simp
  ring

/-- For `x > 1`, `li(x) = li(2) + Li(x)`, where `Li(x) = ∫₂ˣ dt / log t` is TauCeti's
`TauCeti.Real.logIntegral`. -/
theorem Real.logIntegralLi_eq_logIntegralLi_two_add_logIntegral {x : ℝ} (hx : 1 < x) :
    Real.logIntegralLi x = Real.logIntegralLi 2 + TauCeti.Real.logIntegral x := by
  have hsub : ∀ t ∈ Set.uIcc 2 x, 1 < t := fun t ht => by
    rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2]
  have hderiv : ∀ t ∈ Set.uIcc 2 x, HasDerivAt Real.logIntegralLi (Real.log t)⁻¹ t := fun t ht => by
    simpa [one_div] using LogIntegralPrincipalValue.hasDerivAt_logIntegralLi
        (by linarith [hsub t ht])
        (hsub t ht).ne'
  have hint : IntervalIntegrable (fun t => (Real.log t)⁻¹) MeasureTheory.volume 2 x := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ ?_ fun t ht => ?_)
    · exact Real.continuousOn_log.mono fun t ht => (by linarith [hsub t ht] : (0 : ℝ) < t).ne'
    · exact (Real.log_pos (hsub t ht)).ne'
  rw [TauCeti.Real.logIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

end DLMF.Confluent
