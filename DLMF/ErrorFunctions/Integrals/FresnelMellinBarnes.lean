/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ErrorFunctions.Basic.Functions
public import Mathlib.Analysis.MellinTransform
import DLMF.ErrorFunctions.Integrals.GaussianAndCauchy
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import ToMathlib.Analysis.SpecialFunctions.Pow
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import DLMF.ErrorFunctions.IntegralTools
import DLMF.Bessel.KMellin
import DLMF.ErrorFunctions.Relations
import DLMF.ErrorFunctions.AnalyticProperties
import DLMF.Confluent.Relations
import DLMF.Confluent.RelationsBessel
import DLMF.Gamma.MellinBarnes
import Mathlib.Analysis.MellinInversion
import DLMF.Gamma.BetaFunction.ParameterIntegrals
import DLMF.Gamma.VerticalBounds
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.ErrorFunctions.Basic.Properties

/-!
# Mellin–Barnes integrals of Fresnel functions

The kernels and Mellin–Barnes integrals of the Fresnel functions.

## Main definitions

* `FresnelMellinBarnes.auxiliaryFunction`: the Fresnel auxiliary functions `f` and `g` on the real
  line.
* `FresnelMellinBarnes.integrand`, `FresnelMellinBarnes.gammaProduct`: the Mellin–Barnes integrand
  of DLMF 7.7.13–7.7.14 and its Gamma product.

## Main results

* `FresnelMellinBarnes.mellin_auxiliaryFunction`: the Mellin transforms of the Fresnel auxiliary
  functions.

-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

/-! ### Mellin–Barnes integrals for the auxiliary Fresnel functions (DLMF 7.7.13–14)

The Laplace forms 7.7.10–11 and the Gaussian Mellin transform give the Mellin transform of
`X ↦ f(2 X^{1/4}/√π)` and `X ↦ g(2 X^{1/4}/√π)`; Mellin inversion
(`mellinInv_mellin_eq`) gives 7.7.13–14 on the positive axis, and analytic continuation in
`1/z` (`DLMF.Gamma.differentiableOn_integral_mul_cpow`) extends them to `|arg z| < π/2`. -/

section FresnelMellinBarnes

/-- `∫₀^∞ t^{2a-1}/(t²+1) dt = Γ(a) Γ(1-a)/2` for `0 < Re a < 1`. -/
theorem FresnelMellinBarnes.integral_cpow_div {a : ℂ} (h0 : 0 < a.re) (h1 : a.re < 1) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (2 * a - 1) / ((t : ℂ) ^ 2 + 1) = Gamma a * Gamma (1 - a) / 2 := by
  have h1a : 0 < (1 - a).re := by simp; linarith
  have hb := DLMF.Gamma.beta_on_Ioi (a := a) (b := 1 - a)
  rw [show a + (1 - a) = 1 by ring] at hb
  simp only [cpow_one] at hb
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral h0 h1a
  rw [show a + (1 - a) = 1 by ring, Complex.Gamma_one, one_mul] at hG
  have h := integral_comp_rpow_Ioi
    (fun u : ℝ => (1 / 2 : ℂ) * ((u : ℂ) ^ (a - 1) / (1 + (u : ℂ)))) (p := 2) two_ne_zero
  rw [integral_const_mul, hb, ← hG] at h
  rw [show Gamma a * Gamma (1 - a) / 2 = 1 / 2 * (Gamma a * Gamma (1 - a)) by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    DLMF.Bessel.BesselKMellin.ofReal_sq_cpow hx, real_smul]
  have hd : (1 : ℂ) + ((x ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 + x ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hd' : (x : ℂ) ^ 2 + 1 ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + 1 := by positivity
    exact_mod_cast this.ne'
  have e : (x : ℂ) * (x : ℂ) ^ (2 * (a - 1)) = (x : ℂ) ^ (2 * a - 1) := by
    conv_lhs => arg 1; rw [← cpow_one (x : ℂ)]
    rw [← cpow_add _ _ hx0]; ring_nf
  push_cast
  rw [add_comm (1 : ℂ) ((x : ℂ) ^ 2), ← e]
  field_simp

/-- Integrability of `t^q/(t²+1)` on `(0, ∞)` for `-1 < q < 1`, a case of TauCeti's
`TauCeti.integrableOn_rpow_div_sq_add_sq`. -/
theorem FresnelMellinBarnes.integrableOn_rpow_div {q : ℝ} (h0 : -1 < q) (h1 : q < 1) :
    IntegrableOn (fun t : ℝ => t ^ q / (t ^ 2 + 1)) (Ioi 0) := by
  simpa using TauCeti.integrableOn_rpow_div_sq_add_sq (s := q + 1) (by linarith) (by linarith)
    one_ne_zero

/-- The Fresnel auxiliary functions `f` (`aux = false`) and `g` (`aux = true`). -/
@[expose]
def FresnelMellinBarnes.auxiliaryFunction (aux : Bool) (z : ℂ) : ℂ := if aux then
    fresnelAuxiliaryGComplex z else
    fresnelAuxiliaryFComplex z

/-- The kernel of the double integral for the Mellin transform of the auxiliary functions. -/
@[expose]
def FresnelMellinBarnes.kernel (k : ℕ) (w : ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ ((k : ℂ) - 1 / 2) / ((p.1 : ℂ) ^ 2 + 1) *
    ((p.2 : ℂ) ^ (w - 1) * exp (-(((π * p.1 / 2 : ℝ) : ℂ) * (p.2 : ℂ) ^ 2)))

/-- The Mellin–Barnes kernel is measurable on `(0, ∞)²`. -/
theorem FresnelMellinBarnes.measurable_kernel (k : ℕ) (w : ℂ) : Measurable
    (FresnelMellinBarnes.kernel k w) := by
  unfold FresnelMellinBarnes.kernel; fun_prop

/-- The inner `x`-integral of the norm of the Mellin–Barnes kernel, in closed form through
`Γ(Re w/2)`, for `Re w > 0` and `t > 0`. -/
theorem FresnelMellinBarnes.norm_inner (k : ℕ) {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, ‖FresnelMellinBarnes.kernel k w (t, x)‖ =
      (π / 2) ^ (-w.re / 2) * (1 / 2) * Real.Gamma (w.re / 2) *
        (t ^ ((k : ℝ) - 1 / 2 - w.re / 2) / (t ^ 2 + 1)) := by
  have hb : (0 : ℝ) < π * t / 2 := by positivity
  simp only [FresnelMellinBarnes.kernel, norm_mul]
  rw [integral_const_mul, DLMF.Bessel.BesselKMellin.norm_integral_gaussian hw hb, norm_div,
    norm_cpow_eq_rpow_re_of_pos ht]
  have hd : ‖(t : ℂ) ^ 2 + 1‖ = t ^ 2 + 1 := by
    rw [show (t : ℂ) ^ 2 + 1 = ((t ^ 2 + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hd, show π * t / 2 = (π / 2) * t by ring, Real.mul_rpow (by positivity) ht.le]
  have hre : ((k : ℂ) - 1 / 2).re = (k : ℝ) - 1 / 2 := by simp
  rw [hre]
  rw [show (k : ℝ) - 1 / 2 - w.re / 2 = ((k : ℝ) - 1 / 2) + (-w.re / 2) by ring,
    Real.rpow_add ht]
  norm_num
  ring

/-- The Mellin–Barnes kernel is integrable on `(0, ∞)²` for `k ≤ 1` and `0 < Re w < 2k + 1`. -/
theorem FresnelMellinBarnes.integrable_kernel {k : ℕ} (hk : k ≤ 1) {w : ℂ} (hw : 0 < w.re)
    (hw1 : w.re < 2 * k + 1) :
    Integrable (FresnelMellinBarnes.kernel k w) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  refine (integrable_prod_iff
      (FresnelMellinBarnes.measurable_kernel k w).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    have hb : (0 : ℝ) < π * t / 2 := by positivity
    simp only [FresnelMellinBarnes.kernel]
    exact (DLMF.Bessel.BesselKMellin.integrableOn_gaussian hw hb).const_mul _
  · refine IntegrableOn.congr_fun ((FresnelMellinBarnes.integrableOn_rpow_div
        (q := (k : ℝ) - 1 / 2 - w.re / 2)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)).const_mul
      ((π / 2) ^ (-w.re / 2) * (1 / 2) * Real.Gamma (w.re / 2))) (fun t ht => ?_) measurableSet_Ioi
    exact (FresnelMellinBarnes.norm_inner k hw ht).symm

/-- For `x > 0`, `x^{w-1}` times the auxiliary Fresnel function (`f` or `g`) is the `t`-integral of
the Mellin–Barnes kernel, by DLMF 7.7.10–7.7.11. -/
theorem FresnelMellinBarnes.pointwise (aux : Bool) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (w - 1) • FresnelMellinBarnes.auxiliaryFunction aux x = 1 / (π * Real.sqrt 2) *
      ∫ t : ℝ in Ioi 0, FresnelMellinBarnes.kernel (if aux then 1 else 0) w (t, x) := by
  have harg : |arg (x : ℂ)| ≤ π / 4 := by
    rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have h := ErrorFunctionIntegrals.fresnelAuxiliary_laplace aux harg
  rw [smul_eq_mul, FresnelMellinBarnes.auxiliaryFunction, h]
  rw [← mul_assoc, mul_comm ((x : ℂ) ^ (w - 1)), mul_assoc, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [FresnelMellinBarnes.kernel]
  have e : exp (-↑π * (x : ℂ) ^ 2 * ↑t / 2) = exp (-(((π * t / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) := by
    congr 1; push_cast; ring
  rw [e]; ring

/-- The inner `x`-integral of the Mellin–Barnes kernel: for `Re w > 0` and `t > 0` it is
`(2/π)^{w/2} Γ(w/2)/2 · t^{2(k/2 + 1/4 - w/4) - 1}/(t² + 1)`. -/
theorem FresnelMellinBarnes.inner (k : ℕ) {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, FresnelMellinBarnes.kernel k w (t, x) =
      ((2 / π : ℝ) : ℂ) ^ (w / 2) * Gamma (w / 2) / 2 *
        ((t : ℂ) ^ (2 * ((k : ℂ) / 2 + 1 / 4 - w / 4) - 1) / ((t : ℂ) ^ 2 + 1)) := by
  have hb : (0 : ℝ) < π * t / 2 := by positivity
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  simp only [FresnelMellinBarnes.kernel]
  rw [integral_const_mul, DLMF.Bessel.BesselKMellin.integral_gaussian hw hb]
  have e1 : (1 / ((π * t / 2 : ℝ) : ℂ)) = ((2 / π : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e1, mul_cpow_ofReal_nonneg (by positivity) (inv_nonneg.mpr ht.le), ofReal_inv,
    inv_cpow_ofReal_nonneg ht.le, ← cpow_neg]
  have e2 : (t : ℂ) ^ ((k : ℂ) - 1 / 2) * (t : ℂ) ^ (-(w / 2)) =
      (t : ℂ) ^ (2 * ((k : ℂ) / 2 + 1 / 4 - w / 4) - 1) := by
    rw [← cpow_add _ _ ht0]; ring_nf
  rw [← e2]
  ring

/-- The Mellin transform of the auxiliary Fresnel function `f` (or `g`) at `w`, for
`0 < Re w < 2k + 1` (`k = 0` for `f`, `1` for `g`), in closed form through Gamma functions. -/
theorem FresnelMellinBarnes.mellin_auxiliaryFunction (aux : Bool) {w : ℂ} (hw : 0 < w.re)
    (hw1 : w.re < 2 * ((if aux then 1 else 0 : ℕ) : ℝ) + 1) :
    MellinConvergent (fun x : ℝ => FresnelMellinBarnes.auxiliaryFunction aux x) w ∧
      mellin (fun x : ℝ => FresnelMellinBarnes.auxiliaryFunction aux x) w = 1 / (π * Real.sqrt 2) *
        (((2 / π : ℝ) : ℂ) ^ (w / 2) * Gamma (w / 2) / 2 *
          (Gamma (((if aux then 1 else 0 : ℕ) : ℂ) / 2 + 1 / 4 - w / 4) *
            Gamma (1 - (((if aux then 1 else 0 : ℕ) : ℂ) / 2 + 1 / 4 - w / 4)) / 2)) := by
  set k : ℕ := if aux then 1 else 0 with hkdef
  have hk : k ≤ 1 := by simp only [k]; split_ifs <;> norm_num
  have hint := FresnelMellinBarnes.integrable_kernel hk hw hw1
  have hpt := fun x (hx : x ∈ Ioi (0 : ℝ)) => FresnelMellinBarnes.pointwise aux w hx
  refine ⟨IntegrableOn.congr_fun ((hint.integral_prod_right).const_mul (1 / (π * Real.sqrt 2)))
    (fun x hx => (hpt x hx).symm) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hswap := integral_integral_swap (f := fun t x => FresnelMellinBarnes.kernel k w (t, x)) hint
  rw [← hswap, setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      FresnelMellinBarnes.inner k hw ht,
    integral_const_mul]
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have ha0 : 0 < ((k : ℂ) / 2 + 1 / 4 - w / 4).re := by
    simp [div_ofNat_re]; linarith
  have ha1 : ((k : ℂ) / 2 + 1 / 4 - w / 4).re < 1 := by
    simp [div_ofNat_re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [FresnelMellinBarnes.integral_cpow_div ha0 ha1]

/-- The Gamma product of the Mellin–Barnes integrands of DLMF 7.7.13–14. -/
@[expose]
def FresnelMellinBarnes.gammaProduct (b : ℝ) (s : ℂ) : ℂ :=
  Gamma s * Gamma (s + 1 / 2) * Gamma (s + b) * Gamma (1 - b - s)

/-- The Gamma product of the Fresnel Mellin–Barnes integrand is continuous along `Re s = c`, for
`0 < c`, `0 < c + b` and `c < 1 - b`. -/
theorem FresnelMellinBarnes.continuous_gammaProduct {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) :
    Continuous fun y : ℝ => FresnelMellinBarnes.gammaProduct b (c + y * I) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  unfold FresnelMellinBarnes.gammaProduct
  refine ((ContinuousAt.mul ?_ ?_).mul ?_).mul ?_
  · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp [hc])).comp (by fun_prop)
  · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp; linarith)).comp (by fun_prop)
  · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp; linarith)).comp (by fun_prop)
  · exact (DLMF.Gamma.continuousAt_Gamma_of_re_pos (by simp; linarith)).comp (by fun_prop)

/-- Exponential decay `≤ C (1 + |y|)^K e^{-2π|y|}` of the Gamma product of the Fresnel Mellin–Barnes
integrand along the line `Re s = c`, for `0 < c`, `0 < c + b` and `c < 1 - b`. -/
theorem FresnelMellinBarnes.bound_gammaProduct {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ y : ℝ,
      ‖FresnelMellinBarnes.gammaProduct b (c + y * I)‖ ≤ C * (1 + |y|) ^ K *
          Real.exp (-(2 * π * |y|)) := by
  obtain ⟨C₁, K₁, h₁⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le hc 0
  obtain ⟨C₂, K₂, h₂⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le (x := c + 1 / 2) (by linarith) 0
  obtain ⟨C₃, K₃, h₃⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le (x := c + b) hcb 0
  obtain ⟨C₄, K₄, h₄⟩ := DLMF.Gamma.exists_norm_Gamma_shift_le (x := 1 - b - c) (by linarith) 0
  refine ⟨C₁ * C₂ * C₃ * C₄, K₁ + K₂ + K₃ + K₄, fun y => ?_⟩
  have e₁ : (c : ℂ) + y * I = ((c : ℝ) : ℂ) + I * (((0 : ℝ) : ℂ) + (y : ℂ)) := by push_cast; ring
  have e₂ : (c : ℂ) + y * I + 1 / 2 = ((c + 1 / 2 : ℝ) : ℂ) + I * (((0 : ℝ) : ℂ) + (y : ℂ)) := by
    push_cast; ring
  have e₃ : (c : ℂ) + y * I + b = ((c + b : ℝ) : ℂ) + I * (((0 : ℝ) : ℂ) + (y : ℂ)) := by
    push_cast; ring
  have e₄ : 1 - (b : ℂ) - (c + y * I) = ((1 - b - c : ℝ) : ℂ) + I *
      (((0 : ℝ) : ℂ) + ((-y : ℝ) : ℂ)) := by
    push_cast; ring
  have b₁ := h₁ y; have b₂ := h₂ y; have b₃ := h₃ y; have b₄ := h₄ (-y)
  rw [← e₁] at b₁; rw [← e₂] at b₂; rw [← e₃] at b₃; rw [← e₄, abs_neg] at b₄
  unfold FresnelMellinBarnes.gammaProduct
  rw [norm_mul, norm_mul, norm_mul]
  have hE : Real.exp (-(2 * π * |y|)) = Real.exp (-(π * |y|) / 2) * Real.exp (-(π * |y|) / 2) *
      Real.exp (-(π * |y|) / 2) * Real.exp (-(π * |y|) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hE]
  have p₁ := (norm_nonneg _).trans b₁
  have p₂ := (norm_nonneg _).trans b₂
  have p₃ := (norm_nonneg _).trans b₃
  calc _ ≤ (C₁ * (1 + |y|) ^ K₁ * Real.exp (-(π * |y|) / 2)) *
        (C₂ * (1 + |y|) ^ K₂ * Real.exp (-(π * |y|) / 2)) *
        (C₃ * (1 + |y|) ^ K₃ * Real.exp (-(π * |y|) / 2)) *
        (C₄ * (1 + |y|) ^ K₄ * Real.exp (-(π * |y|) / 2)) := by
          gcongr
    _ = _ := by rw [pow_add, pow_add, pow_add]; ring

/-- The Gamma product of the Fresnel Mellin–Barnes integrand is integrable along `Re s = c`, for
`0 < c`, `0 < c + b` and `c < 1 - b`. -/
theorem FresnelMellinBarnes.integrable_gammaProduct {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) :
    Integrable fun y : ℝ => FresnelMellinBarnes.gammaProduct b (c + y * I) := by
  obtain ⟨C, K, hC⟩ := FresnelMellinBarnes.bound_gammaProduct hc hcb hcb1
  refine ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg
      (by positivity : 0 < 2 * π) K).const_mul
    C).mono' (FresnelMellinBarnes.continuous_gammaProduct hc hcb hcb1).aestronglyMeasurable
    (Eventually.of_forall fun y => (hC y).trans (le_of_eq (by ring)))

/-- The auxiliary function in the Mellin variable `X = (π x²/4)²`. -/
@[expose]
def FresnelMellinBarnes.rescaledAuxiliaryFunction (aux : Bool) : ℝ → ℂ :=
  fun X => FresnelMellinBarnes.auxiliaryFunction aux (((2 / Real.sqrt π * X ^ (1 / 4 : ℝ) : ℝ)) : ℂ)

/-- `(2π)^{3/2} = 2π √2 √π`. -/
theorem FresnelMellinBarnes.two_pi_cpow :
    (2 * π : ℂ) ^ (3 / 2 : ℂ) = 2 * π * ((Real.sqrt 2 * Real.sqrt π : ℝ) : ℂ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have e : (2 * π : ℂ) ^ (3 / 2 : ℂ) = (((2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow h2π]; push_cast; rfl
  rw [e, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  push_cast; ring

/-- The Mellin transform of the rescaled auxiliary Fresnel function at `s`, for
`0 < Re s < k/2 + 1/4`, is `(2π)^{-3/2}` times the Gamma product. -/
theorem FresnelMellinBarnes.mellin_rescaledAuxiliaryFunction (aux : Bool) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s.re < ((if aux then 1 else 0 : ℕ) : ℝ) / 2 + 1 / 4) :
    MellinConvergent (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) s ∧
      mellin (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) s = ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ *
        FresnelMellinBarnes.gammaProduct (3 / 4 - ((if aux then 1 else 0 : ℕ) : ℝ) / 2) s := by
  set k : ℕ := if aux then 1 else 0 with hkdef
  set f : ℝ → ℂ := fun x => FresnelMellinBarnes.auxiliaryFunction aux x with hf
  set F : ℝ → ℂ := fun u => f (2 / Real.sqrt π * u) with hF
  have hgF : FresnelMellinBarnes.rescaledAuxiliaryFunction aux = fun X => F (X ^ (1 / 4 : ℝ)) := rfl
  set w : ℂ := s / ((1 / 4 : ℝ) : ℂ) with hw
  have hw4 : w = 4 * s := by rw [hw]; push_cast; field_simp
  have hwre : 0 < w.re := by rw [hw4]; simp; linarith
  have hwre1 : w.re < 2 * (k : ℝ) + 1 := by rw [hw4]; simp; linarith
  obtain ⟨hconv, hval⟩ := FresnelMellinBarnes.mellin_auxiliaryFunction aux hwre hwre1
  have hsq : (0 : ℝ) < 2 / Real.sqrt π := by positivity
  refine ⟨?_, ?_⟩
  · rw [hgF, MellinConvergent.comp_rpow (by norm_num), ← hw]
    exact (MellinConvergent.comp_mul_left hsq).mpr hconv
  rw [hgF, mellin_comp_rpow, ← hw, hF, mellin_comp_mul_left _ _ hsq, hval, hw4]
  -- Gamma algebra
  have hdup := Complex.Gamma_mul_Gamma_add_half s
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsp : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hP : (2 : ℂ) ^ (2 * s) ≠ 0 := by rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  have hE : ((2 / Real.sqrt π : ℝ) : ℂ) ^ (-(4 * s)) * ((2 / π : ℝ) : ℂ) ^ (4 * s / 2) *
      (2 : ℂ) ^ (2 * s) = 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow_eq_exp hsq,
      Complex.ofReal_cpow_eq_exp (by positivity), Complex.ofReal_cpow_eq_exp two_pos,
          ← exp_add, ← exp_add,
      Real.log_div (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_div (by norm_num) Real.pi_ne_zero, Real.log_sqrt Real.pi_pos.le]
    rw [← exp_zero]; congr 1; push_cast; ring
  have h12 : (2 : ℂ) ^ (1 - 2 * s) = 2 / (2 : ℂ) ^ (2 * s) := by
    rw [cpow_sub _ _ two_ne_zero, cpow_one]
  have hsqrt : ((Real.sqrt π : ℝ) : ℂ) = ↑√π := rfl
  rw [h12] at hdup
  have ha1 : (1 : ℂ) - ((k : ℂ) / 2 + 1 / 4 - 4 * s / 4) = s + ((3 / 4 - (k : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have ha2 : (k : ℂ) / 2 + 1 / 4 - 4 * s / 4 = 1 - ((3 / 4 - (k : ℝ) / 2 : ℝ) : ℂ) - s := by
    push_cast; ring
  rw [ha1, ha2, FresnelMellinBarnes.two_pi_cpow, show 4 * s / 2 = 2 * s by ring]
  rw [show 4 * s / 2 = 2 * s by ring] at hE
  unfold FresnelMellinBarnes.gammaProduct
  simp only [smul_eq_mul, abs_div, abs_one, Nat.abs_ofNat, Complex.real_smul]
  generalize ((2 / Real.sqrt π : ℝ) : ℂ) ^ (-(4 * s)) = A at hE ⊢
  generalize ((2 / π : ℝ) : ℂ) ^ (2 * s) = B at hE ⊢
  generalize (2 : ℂ) ^ (2 * s) = P at hE hP hdup ⊢
  have hB : B = 1 / (A * P) := by
    have hA : A ≠ 0 := by rintro rfl; simp at hE
    field_simp; linear_combination hE
  subst hB
  have hA : A ≠ 0 := by rintro rfl; simp at hE
  rw [hdup]
  field_simp
  push_cast
  ring

/-- Differentiability of the indicated parameterized function:
`Differentiable ℂ (FresnelMellinBarnes.auxiliaryFunction aux)`. -/
lemma FresnelMellinBarnes.differentiable_auxiliaryFunction (aux : Bool) : Differentiable ℂ
    (FresnelMellinBarnes.auxiliaryFunction aux) := by
  unfold FresnelMellinBarnes.auxiliaryFunction; cases aux
  · exact differentiable_fresnelAuxiliaryFComplex
  · exact differentiable_fresnelAuxiliaryGComplex

/-- The Mellin–Barnes integrand of DLMF 7.7.13–14. -/
@[expose]
def FresnelMellinBarnes.integrand (b c : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  exp (-((c : ℂ) + y * I) * (2 * log (π : ℂ) - log 16 + 4 * log z)) *
      FresnelMellinBarnes.gammaProduct b (c + y * I)

/-- For real `x > 0` and `0 < c < k/2 + 1/4`, the Mellin–Barnes integrand is integrable along the
line `Re s = c`, and its integral is the Mellin inversion of the auxiliary Fresnel function. -/
theorem FresnelMellinBarnes.integral_integrand_real (aux : Bool) {c : ℝ} (hc : 0 < c)
    (hc1 : c < ((if aux then 1 else 0 : ℕ) : ℝ) / 2 + 1 / 4) {x : ℝ} (hx : 0 < x) :
    Integrable (FresnelMellinBarnes.integrand (3 / 4 - ((if aux then 1 else 0 : ℕ) : ℝ) / 2) c x) ∧
      ∫ y : ℝ, FresnelMellinBarnes.integrand (3 / 4 - ((if aux then 1 else 0 : ℕ) : ℝ) / 2) c x y =
        2 * π * (2 * π : ℂ) ^ (3 / 2 : ℂ) * FresnelMellinBarnes.auxiliaryFunction aux x := by
  set k : ℕ := if aux then 1 else 0 with hkdef
  set b : ℝ := 3 / 4 - (k : ℝ) / 2 with hb
  have hk : (k : ℝ) ≤ 1 := by simp only [k]; split_ifs <;> norm_num
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcb : 0 < c + b := by rw [hb]; linarith
  have hcb1 : c < 1 - b := by rw [hb]; linarith
  set X : ℝ := (π * x ^ 2 / 4) ^ 2 with hX
  have hX0 : 0 < X := by positivity
  -- the point `X` corresponds to `x`
  have hgX : FresnelMellinBarnes.rescaledAuxiliaryFunction aux X =
      FresnelMellinBarnes.auxiliaryFunction aux x := by
    unfold FresnelMellinBarnes.rescaledAuxiliaryFunction
    congr 2
    have h1 : X ^ (1 / 4 : ℝ) = Real.sqrt π * x / 2 := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hx.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1]
    have : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  -- the power `X^{-s}`
  have hlog : Real.log X = 2 * Real.log π - Real.log 16 + 4 * Real.log x := by
    rw [hX, Real.log_pow, Real.log_div (by positivity) (by norm_num), Real.log_mul
      Real.pi_ne_zero (by positivity), Real.log_pow, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  have hpow : ∀ y : ℝ, ((X : ℝ) : ℂ) ^ (-((c : ℂ) + y * I)) =
      exp (-((c : ℂ) + y * I) * (2 * log (π : ℂ) - log 16 + 4 * log (x : ℂ))) := by
    intro y
    rw [Complex.ofReal_cpow_eq_exp hX0, hlog, ← ofReal_log Real.pi_pos.le, ← ofReal_log hx.le,
      show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num)]
    congr 1; push_cast; ring
  -- Mellin inversion
  have hconv := (FresnelMellinBarnes.mellin_rescaledAuxiliaryFunction aux (s := (c : ℂ))
      (by simpa using hc)
      (by have h := hc1; rw [hkdef] at h; simpa using h)).1
  have hmel : ∀ y : ℝ, mellin (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) ((c : ℂ) + y * I)
      =
      ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ * FresnelMellinBarnes.gammaProduct b (c + y * I) := fun y =>
    (FresnelMellinBarnes.mellin_rescaledAuxiliaryFunction aux (s := (c : ℂ) + y * I)
        (by simpa using hc)
        (by have h := hc1; rw [hkdef] at h; simpa using h)).2
  have hGint := FresnelMellinBarnes.integrable_gammaProduct hc hcb hcb1
  have hvert : VerticalIntegrable (mellin (FresnelMellinBarnes.rescaledAuxiliaryFunction aux)) c :=
      by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact hGint.const_mul _
  have hcont : ContinuousAt (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) X := by
    unfold FresnelMellinBarnes.rescaledAuxiliaryFunction
    refine (FresnelMellinBarnes.differentiable_auxiliaryFunction aux).continuous.continuousAt.comp
        ?_
    refine continuous_ofReal.continuousAt.comp ?_
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hX0.ne')).const_mul _
  have hinv := mellinInv_mellin_eq c (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) hX0 hconv
      hvert hcont
  rw [mellinInv, hgX] at hinv
  have hEeq : ∀ y : ℝ, (X : ℂ) ^ (-((c : ℂ) + y * I)) •
      mellin (FresnelMellinBarnes.rescaledAuxiliaryFunction aux) ((c : ℂ) + y * I) =
      ((2 * π : ℂ) ^ (3 / 2 : ℂ))⁻¹ * FresnelMellinBarnes.integrand b c x y := by
    intro y; rw [hmel, smul_eq_mul, hpow, FresnelMellinBarnes.integrand]; ring
  simp_rw [hEeq] at hinv
  rw [integral_const_mul] at hinv
  -- integrability
  have hEint : Integrable (FresnelMellinBarnes.integrand b c x) := by
    have hc' : Continuous (FresnelMellinBarnes.integrand b c x) := by
      unfold FresnelMellinBarnes.integrand
      exact (by fun_prop : Continuous fun y : ℝ => exp (-((c : ℂ) + y * I) *
        (2 * log (π : ℂ) - log 16 + 4 * log (x : ℂ))))|>.mul
            (FresnelMellinBarnes.continuous_gammaProduct hc hcb hcb1)
    refine (hGint.norm.const_mul (X ^ (-c))).mono' hc'.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [FresnelMellinBarnes.integrand, ← hpow, norm_mul, norm_cpow_eq_rpow_re_of_pos hX0]
    simp
  refine ⟨hEint, ?_⟩
  have h2π : ((2 * π : ℂ) ^ (3 / 2 : ℂ)) ≠ 0 := by
    rw [FresnelMellinBarnes.two_pi_cpow]
    have : (0 : ℝ) < Real.sqrt 2 * Real.sqrt π := by positivity
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) (ofReal_ne_zero.mpr this.ne')
  rw [← hinv, real_smul]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- An absolutely integrable function has a convergent whole-line improper integral. -/
theorem FresnelMellinBarnes.hasIntegralWholeLine {f : ℝ → ℂ} (hf : Integrable f) :
    HasIntegralWholeLine f (∫ y, f y) :=
  hasIntegralWholeLine_of_integrable hf

/-- The function `(FresnelMellinBarnes.integrand b c z)` is continuous. -/
theorem FresnelMellinBarnes.continuous_integrand {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) (z : ℂ) :
    Continuous (FresnelMellinBarnes.integrand b c z) := by
  unfold FresnelMellinBarnes.integrand
  exact (by fun_prop : Continuous fun y : ℝ => exp (-((c : ℂ) + y * I) *
    (2 * log (π : ℂ) - log 16 + 4 * log z))).mul
        (FresnelMellinBarnes.continuous_gammaProduct hc hcb hcb1)

/-- `Im(2 ln π - ln 16 + 4 ln z) = 4 ph z`. -/
theorem FresnelMellinBarnes.im_logArgument (z : ℂ) : (2 * log (π : ℂ) - log 16 + 4 * log z).im =
    4 * arg z := by
  have h1 : (log (π : ℂ)).im = 0 := by
    rw [log_im, arg_ofReal_of_nonneg Real.pi_pos.le]
  have h2 : (log (16 : ℂ)).im = 0 := by
    rw [log_im, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
  simp [h1, h2, log_im]

/-- Absolute integrability of the Mellin–Barnes integrand in the sector `|arg z| < π/2`. -/
theorem FresnelMellinBarnes.integrable_integrand {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) {z : ℂ}
    (hz : |arg z| < π / 2) : Integrable (FresnelMellinBarnes.integrand b c z) := by
  obtain ⟨C, K, hC⟩ := FresnelMellinBarnes.bound_gammaProduct hc hcb hcb1
  set A : ℂ := 2 * log (π : ℂ) - log 16 + 4 * log z with hA
  have hAim : |A.im| < 2 * π := by
    rw [hA, FresnelMellinBarnes.im_logArgument, abs_mul]; norm_num; linarith
  have hpos : 0 < 2 * π - |A.im| := by linarith
  refine (((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hpos K).const_mul
    (C * Real.exp (-(c * A.re))))).mono'
        (FresnelMellinBarnes.continuous_integrand hc hcb hcb1 z).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [FresnelMellinBarnes.integrand, ← hA, norm_mul, norm_exp]
  have hre : (-((c : ℂ) + y * I) * A).re = -(c * A.re) + y * A.im := by
    simp [mul_re]
  rw [hre]
  have hy : y * A.im ≤ |A.im| * |y| := by
    rw [mul_comm]; exact (le_abs_self _).trans (by rw [abs_mul])
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0).trans (by simp))
  calc Real.exp (-(c * A.re) + y * A.im) * ‖FresnelMellinBarnes.gammaProduct b (c + y * I)‖
      ≤ (Real.exp (-(c * A.re)) * Real.exp (|A.im| * |y|)) *
          (C * (1 + |y|) ^ K * Real.exp (-(2 * π * |y|))) := by
        rw [← Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hC y) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = C * Real.exp (-(c * A.re)) * ((1 + |y|) ^ K * Real.exp (-((2 * π - |A.im|) * |y|))) := by
        have : Real.exp (|A.im| * |y|) * Real.exp (-(2 * π * |y|)) =
            Real.exp (-((2 * π - |A.im|) * |y|)) := by rw [← Real.exp_add]; ring_nf
        calc _ = C * Real.exp (-(c * A.re)) * (1 + |y|) ^ K *
              (Real.exp (|A.im| * |y|) * Real.exp (-(2 * π * |y|))) := by ring
          _ = _ := by rw [this]; ring

/-- The rescaled Mellin–Barnes amplitude, in the form used by
`DLMF.Gamma.differentiableOn_integral_mul_cpow`. -/
@[expose]
def FresnelMellinBarnes.rescaledAmplitude (b c : ℝ) (y : ℝ) : ℂ :=
  exp (-((c : ℂ) + (y / 4 : ℝ) * I) * (2 * log (π : ℂ) - log 16)) *
    FresnelMellinBarnes.gammaProduct b (c + (y / 4 : ℝ) * I)

/-- For `Re z > 0`, the Mellin–Barnes integrand at `y` is the rescaled amplitude at `4y` times
`z^{-(4c + 4iy)}`. -/
theorem FresnelMellinBarnes.integrand_eq {b c : ℝ} {z : ℂ} (hz : 0 < z.re) (y : ℝ) :
    FresnelMellinBarnes.integrand b c z y = FresnelMellinBarnes.rescaledAmplitude b c (4 * y) *
        z⁻¹ ^ (((4 * c : ℝ) : ℂ) + I * ((4 * y : ℝ) : ℂ)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have harg : z.arg ≠ π := by
    intro h
    have := (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  rw [FresnelMellinBarnes.integrand, FresnelMellinBarnes.rescaledAmplitude,
      cpow_def_of_ne_zero (inv_ne_zero hz0), log_inv z harg,
    show (4 * y / 4 : ℝ) = y by ring]
  have he : exp (-((c : ℂ) + y * I) * (2 * log (π : ℂ) - log 16 + 4 * log z)) =
      exp (-((c : ℂ) + y * I) * (2 * log (π : ℂ) - log 16)) *
        exp (-log z * (((4 * c : ℝ) : ℂ) + I * ((4 * y : ℝ) : ℂ))) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [he]; ring

/-- For `Re z > 0`, the integral of the Mellin–Barnes integrand over `ℝ` is `1/4` of the integral of
the rescaled amplitude times `z^{-(4c + iy)}`. -/
theorem FresnelMellinBarnes.integral_integrand_eq {b c : ℝ} {z : ℂ} (hz : 0 < z.re) :
    ∫ y, FresnelMellinBarnes.integrand b c z y =
      (1 / 4 : ℂ) * ∫ y, FresnelMellinBarnes.rescaledAmplitude b c y *
          z⁻¹ ^ (((4 * c : ℝ) : ℂ) + I * (y : ℂ)) := by
  simp_rw [FresnelMellinBarnes.integrand_eq hz]
  rw [Measure.integral_comp_mul_left (fun y : ℝ =>
    FresnelMellinBarnes.rescaledAmplitude b c y * z⁻¹ ^ (((4 * c : ℝ) : ℂ) + I * (y : ℂ))) 4]
  rw [real_smul]; norm_num

/-- Exponential decay `≤ C (1 + |y|)^K e^{-π|y|/2}` of the rescaled Mellin–Barnes amplitude, for
`0 < c`, `0 < c + b` and `c < 1 - b`. -/
theorem FresnelMellinBarnes.bound_rescaledAmplitude {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) :
    ∃ C : ℝ, ∃ K : ℕ, ∀ y : ℝ,
      ‖FresnelMellinBarnes.rescaledAmplitude b c y‖ ≤ C * (1 + |y|) ^ K *
          Real.exp (-(π * |y|) / 2) := by
  obtain ⟨C, K, hC⟩ := FresnelMellinBarnes.bound_gammaProduct hc hcb hcb1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0).trans (by simp))
  set r : ℝ := 2 * Real.log π - Real.log 16
  have hA : (2 * log (π : ℂ) - log 16) = (r : ℂ) := by
    rw [← ofReal_log Real.pi_pos.le, show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
      ← ofReal_log (by norm_num)]
    simp only [r]; push_cast; ring
  refine ⟨C * Real.exp (-(c * r)), K, fun y => ?_⟩
  rw [FresnelMellinBarnes.rescaledAmplitude, hA, norm_mul, norm_exp]
  have hre : (-((c : ℂ) + ((y / 4 : ℝ) : ℂ) * I) * (r : ℂ)).re = -(c * r) := by
    simp [mul_re]
  rw [hre]
  have h1 := hC (y / 4)
  have hy : |y / 4| = |y| / 4 := by rw [abs_div]; norm_num
  rw [hy] at h1
  have hK : (1 + |y| / 4) ^ K ≤ (1 + |y|) ^ K :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y]) K
  have he : Real.exp (-(2 * π * (|y| / 4))) = Real.exp (-(π * |y|) / 2) := by ring_nf
  rw [he] at h1
  calc Real.exp (-(c * r)) * ‖FresnelMellinBarnes.gammaProduct b (c + ((y / 4 : ℝ) : ℂ) * I)‖
      ≤ Real.exp (-(c * r)) * (C * (1 + |y|) ^ K * Real.exp (-(π * |y|) / 2)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        gcongr
    _ = _ := by ring

/-- The function `(FresnelMellinBarnes.rescaledAmplitude b c)` is continuous. -/
theorem FresnelMellinBarnes.continuous_rescaledAmplitude {b c : ℝ} (hc : 0 < c) (hcb : 0 < c + b)
    (hcb1 : c < 1 - b) :
    Continuous (FresnelMellinBarnes.rescaledAmplitude b c) := by
  unfold FresnelMellinBarnes.rescaledAmplitude
  refine Continuous.mul (by fun_prop) ?_
  exact (FresnelMellinBarnes.continuous_gammaProduct hc hcb hcb1).comp (continuous_id.div_const 4)

end FresnelMellinBarnes

end DLMF.Confluent

end
