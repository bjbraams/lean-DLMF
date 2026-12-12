/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ExpIntegrals.Basic.Functions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.ExpIntegrals.TransformTools.QuadraticMoments
import DLMF.ExpIntegrals.TransformTools.LaplaceAndFourier
import DLMF.ExpIntegrals.Representations
import DLMF.ExpIntegrals.Asymptotics
import DLMFMathlib.Topology.Order.ZeroEnumeration
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Gamma.GaussDigamma
import DLMF.ExpIntegrals.Basic.Properties
import Mathlib.Analysis.Real.Pi.Bounds
import DLMF.Confluent.Basic.ExponentialIntegralSeries
import DLMF.ExpIntegrals.RealZeros

/-!
# Transforms, integrals, sums and recurrences (DLMF §§6.14–6.18)

Laplace and other integrals of the exponential and trigonometric integrals (DLMF §6.14), sums of
`Ci` and `si` at multiples of `π` (DLMF §6.15), and Acton's recurrences for computing the auxiliary
integrals (DLMF §6.18). The zeros of `Ei`, `Ci` and `si` (DLMF §6.13) live in
`DLMF.ExpIntegrals.RealZeros`.

## Main definitions

* `expIntActonA`, `expIntActonB`, `expIntActonC`: Acton's auxiliary integrals (DLMF 6.18.1).

## Main results

* `expIntE1_laplace`, `cosIntegral_laplace`, `sinIntegralTail_laplace`: Laplace transforms
  (DLMF 6.14.1–6.14.3).
* `expIntE1_squared_integral`, `cosIntegral_fourier_integral`, `trigIntegral_squared_integrals`,
  `trigIntegral_product_integral`: DLMF 6.14.4–6.14.7.
* `hasSum_cosIntegral_pi_mul`, `hasSum_sinIntegralTail_pi_mul_div`,
  `hasSum_neg_one_pow_mul_cosIntegral_two_pi_mul`,
  `hasSum_neg_one_pow_mul_sinIntegralTail_two_pi_mul_div`: DLMF 6.15.1–6.15.4.
* `expIntActon_initial`, `expIntActon_recurrence`: Acton's initial values and recurrences
  (DLMF §6.18(ii), 6.18.2).

## Implementation notes

The transforms, integrals and sums of §§6.14–6.15 use the results of
`DLMF.ExpIntegrals.TransformTools`; the sums use Binet's formulas DLMF 5.9.10 and 5.9.15 from
the Gamma area.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

/-- Laplace transform of `E₁` (DLMF 6.14.1): for `ℜa > -1`,
`∫₀^∞ e^{-at} E₁(t) dt = ln(1 + a)/a`, with the value `1` at `a = 0`. -/
@[dlmf 6.14.E1]
theorem expIntE1_laplace {a : ℂ} (ha : -1 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*expIntegralE 1 t) = if a=0 then 1 else log (1+a)/a :=
  (ExpIntegralTransforms.laplace_E1 ha).2

/-- Laplace transform of `Ci` (DLMF 6.14.2): for `ℜa > 0`,
`∫₀^∞ e^{-at} Ci(t) dt = -ln(1 + a²)/(2a)`, with the principal logarithm. -/
@[dlmf 6.14.E2]
theorem cosIntegral_laplace {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*cosIntegral t) = -log (1+a^2)/(2*a) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  obtain ⟨hE, hEv⟩ := ExpIntegralTransforms.laplace_E1 (a := a) (by linarith)
  rw [ite_eq_right_iff.2 (fun h => absurd h ha0)] at hEv
  set F : ℝ → ℝ → ℂ := fun t u => (((Real.cos (t * u) - Real.exp (-(t * u))) / u : ℝ) : ℂ)
  have hFm : Measurable (Function.uncurry F) := by
    simp only [F]; unfold Function.uncurry; fun_prop
  have hFb : ∀ t u : ℝ, 0 < t → u ∈ Ioc (0:ℝ) 1 → ‖F t u‖ ≤ 1 * (1 + t ^ 2) :=
    fun t u ht hu => ExpIntegralTransforms.ein_cin_bound ht hu
  have hrep : ∀ t ∈ Ioi (0:ℝ), exp (-a*t)*cosIntegral t =
      (cexp (-a * t) * ∫ u in (0:ℝ)..1, F t u) - cexp (-a * t) * expIntegralE 1 t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    simp only [F]
    rw [cosIntegral_ofReal ht0, expIntegralE_one_eq_Ein ht0, intervalIntegral.integral_ofReal,
      ← ExpIntegralTransforms.ein_sub_cin_eq ht0.le, Real.cosIntegral]
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrep,
      integral_sub (ExpIntegralTransforms.integrable_unitInterval ha hFm hFb) hE,
    hEv, ExpIntegralTransforms.integral_swap_unitInterval ha hFm hFb]
  have hin : ∫ u in (0:ℝ)..1, ∫ t in Ioi (0:ℝ), cexp (-a * t) * F t u =
      ∫ u in (0:ℝ)..1, (a / (a ^ 2 + (u:ℂ) ^ 2) - 1 / (a + u)) / u := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
    have hc : 0 < (a + u).re := by simp; linarith [hu.1]
    have he : ∀ t : ℝ, cexp (-a * t) * F t u =
        (cexp (-a * t) * ((Real.cos (t * u) : ℝ) : ℂ) - cexp (-(a + u) * t)) * (u:ℂ)⁻¹ := by
      intro t
      simp only [F]
      push_cast
      rw [show -(a + u) * (t:ℂ) = -a * t + -(t * u) by ring, Complex.exp_add]
      ring
    simp_rw [he]
    have hcos : IntegrableOn
        (fun t : ℝ => cexp (-a * t) * ((Real.cos (t * u) : ℝ) : ℂ)) (Ioi 0) := by
      refine (ExpIntegralTransforms.integrableOn_exp_neg ha).norm.mono' (by fun_prop)
          (Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    rw [integral_mul_const, integral_sub hcos (ExpIntegralTransforms.integrableOn_exp_neg hc),
        ExpIntegralTransforms.laplace_cos ha,
      ExpIntegralTransforms.integral_exp_neg hc]
    field_simp
  rw [hin, ExpIntegralTransforms.integral_ci_kernel ha]
  field_simp
  ring

/-- Laplace transform of `si` (DLMF 6.14.3): for `ℜa > 0`,
`∫₀^∞ e^{-at} si(t) dt = -arctan(a)/a`. -/
@[dlmf 6.14.E3]
theorem sinIntegralTail_laplace {a : ℂ} (ha : 0 < a.re) :
    (∫ t : ℝ in Ioi 0, exp (-a*t)*sinIntegralTail t) = -arctan a/a := by
  obtain ⟨hi, hv⟩ := ExpIntegralTransforms.laplace_sinIntegral ha
  have he : ∀ t : ℝ, exp (-a*t)*sinIntegralTail t =
      cexp (-a * t) * (Real.sinIntegral t : ℂ) - (π / 2 : ℂ) * cexp (-a * t) := fun t => by
    rw [sinIntegralTail, sinIntegral_ofReal]; ring
  simp_rw [he]
  rw [integral_sub hi ((ExpIntegralTransforms.integrableOn_exp_neg ha).const_mul _),
      integral_const_mul, hv,
    ExpIntegralTransforms.integral_exp_neg ha]
  have : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  field_simp
  ring

/-- DLMF 6.14.4: `∫₀^∞ E₁(t)² dt = 2 ln 2`. -/
@[dlmf 6.14.E4]
theorem expIntE1_squared_integral  :
    (∫ t : ℝ in Ioi 0, expIntegralE 1 t^2) = 2*Real.log 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => ((ExpIntegralTransforms.realE1 t ^ 2 : ℝ) : ℂ))
    (fun t ht => by rw [ExpIntegralTransforms.E1_ofReal (show (0:ℝ) < t from ht)]; push_cast; rfl),
    integral_complex_ofReal, ExpIntegralTransforms.integral_realE1_sq]
  push_cast; ring

/-- Horizontal-ray integral representation: `HasIntegralAtTop (fun t : ℝ => cos t*cosIntegral t) 0
(-π/4) ∧ HasIntegralAtTop (fun t : ℝ => sin t*sinIntegralTail t) 0 (-π/4)`. -/
@[dlmf 6.14.E5]
theorem cosIntegral_fourier_integral  :
    HasIntegralAtTop (fun t : ℝ => cos t*cosIntegral t) 0 (-π/4) ∧
        HasIntegralAtTop (fun t : ℝ => sin t*sinIntegralTail t) 0 (-π/4) := by
  constructor
  · have h := (continuous_ofReal.tendsto _).comp
        ExpIntegralTransforms.tendsto_integral_cos_mul_cosIntegral
    rw [show (-π/4 : ℂ) = ((-(π/4) : ℝ) : ℂ) by push_cast; ring]
    refine ⟨fun R hR => ?_, h.congr' ?_⟩
    · have hreal := ExpIntegralTransforms.intervalIntegrable_cos_mul_cosIntegral R
      have hcast : IntervalIntegrable
          (fun t : ℝ => ((Real.cos t * Real.cosIntegral t : ℝ) : ℂ)) volume 0 R :=
        ⟨hreal.1.ofReal, hreal.2.ofReal⟩
      refine hcast.congr fun t ht => ?_
      rw [uIoc_of_le hR] at ht
      rw [cosIntegral_ofReal ht.1]
      push_cast
      rfl
    · filter_upwards [eventually_ge_atTop 0] with R hR
      rw [Function.comp_apply, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hR] at ht
      rw [cosIntegral_ofReal ht.1]; push_cast; ring
  · have h := (continuous_ofReal.tendsto _).comp
        ExpIntegralTransforms.tendsto_integral_sin_mul_sinIntegralTail
    rw [show (-π/4 : ℂ) = ((-(π/4) : ℝ) : ℂ) by push_cast; ring]
    have hc := continuous_ofReal.comp ExpIntegralTransforms.continuous_sinIntegralTail
    refine ⟨fun R _ => ?_, h.congr' (Eventually.of_forall fun R => ?_)⟩
    · have he (t : ℝ) : ((Real.sinIntegral t - π / 2 : ℝ) : ℂ) = sinIntegralTail t := by
        simp only [sinIntegralTail, sinIntegral_ofReal]
        push_cast
        rfl
      have hc' : Continuous (fun t : ℝ => sinIntegralTail t) := by
        simpa only [Function.comp_def, he] using hc
      exact (Continuous.mul (by fun_prop) hc').intervalIntegrable 0 R
    · rw [Function.comp_apply, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [sinIntegralTail, sinIntegral_ofReal]; push_cast; ring

/-- DLMF 6.14.6: `∫₀^∞ Ci(t)² dt = ∫₀^∞ si(t)² dt = π/2`. -/
@[dlmf 6.14.E6]
theorem trigIntegral_squared_integrals  :
    (∫ t : ℝ in Ioi 0, cosIntegral t^2) = π/2 ∧ (∫ t : ℝ in Ioi 0, sinIntegralTail t^2) = π/2 := by
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun t : ℝ => ((Real.cosIntegral t ^ 2 : ℝ) : ℂ))
      (fun t ht => by simp only [cosIntegral_ofReal (show (0:ℝ) < t from ht)]; push_cast; rfl),
      integral_complex_ofReal, ExpIntegralTransforms.integral_cosIntegral_sq]
    push_cast; ring
  · rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => (((Real.sinIntegral t - π / 2) ^ 2 : ℝ) : ℂ))
      (fun t _ => by simp only [sinIntegralTail, sinIntegral_ofReal]; push_cast; ring),
      integral_complex_ofReal, ExpIntegralTransforms.integral_sinIntegralTail_sq]
    push_cast; ring

/-- DLMF 6.14.7: `∫₀^∞ Ci(t) si(t) dt = ln 2`. -/
@[dlmf 6.14.E7]
theorem trigIntegral_product_integral  :
    (∫ t : ℝ in Ioi 0, cosIntegral t*sinIntegralTail t) = Real.log 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => ((Real.cosIntegral t * (Real.sinIntegral t - π / 2) : ℝ) : ℂ))
      (fun t ht => by
        simp only [cosIntegral_ofReal (show (0:ℝ) < t from ht), sinIntegralTail,
            sinIntegral_ofReal];
            push_cast; ring),
      integral_complex_ofReal, ExpIntegralTransforms.integral_cosIntegral_mul_sinIntegralTail]

/-- The series with terms `(fun n : ℕ => cosIntegral (π*(n+1 : ℂ)))` converges to `((Real.log
2-Real.eulerMascheroniConstant)/2)`. -/
@[dlmf 6.15.E1]
theorem hasSum_cosIntegral_pi_mul  :
    HasSum (fun n : ℕ => cosIntegral (π*(n+1 : ℂ)))
        ((Real.log 2-Real.eulerMascheroniConstant)/2) := by
  have h := ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryG Real.pi_pos
  rw [ExpIntegralTransforms.integral_fermi Real.pi_pos,
      ExpIntegralTransforms.binetKernel_eq Real.pi_pos one_pos,
    ExpIntegralTransforms.binetKernel_eq (by positivity : 0 < 2 * π) one_pos,
    show 1 * π / (2 * π) = 1 / 2 by field_simp, show 1 * (2 * π) / (2 * π) = 1 by field_simp,
    Gamma.Real.digamma_one_div_two, Real.digamma_one, Real.log_one,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]] at h
  have h' := Complex.hasSum_ofReal.2 h
  convert h' using 1
  · funext n
    have hx : 0 < π * ((n:ℝ) + 1) := by positivity
    rw [show (π : ℂ) * ((n:ℂ) + 1) = ((π * ((n:ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      cosIntegral_ofReal hx, ExpIntegralTransforms.cosIntegral_of_sin_eq_zero hx (by
        rw [mul_comm, show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.sin_nat_mul_pi _),
      mul_comm π, show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.cos_nat_mul_pi]
    push_cast; ring
  · push_cast; ring

/-- The series with terms `(fun n : ℕ => sinIntegralTail (π*(n+1 : ℂ))/(n+1 : ℂ))` converges to
`(π/2*(Real.log π-1))`. -/
@[dlmf 6.15.E2]
theorem hasSum_sinIntegralTail_pi_mul_div  :
    HasSum (fun n : ℕ => sinIntegralTail (π*(n+1 : ℂ))/(n+1 : ℂ)) (π/2*(Real.log π-1)) := by
  have h := ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryF Real.pi_pos
  rw [ExpIntegralTransforms.integral_log_eq' Real.pi_pos,
      ExpIntegralTransforms.arctanKernel_eq Real.pi_pos,
    ExpIntegralTransforms.arctanKernel_eq (by positivity : 0 < 2 * π),
    show π / (2 * π) = 1 / 2 by field_simp, show 2 * π / (2 * π) = 1 by field_simp,
    Real.Gamma_one_half_eq, Real.Gamma_one, Real.log_one, Real.log_sqrt Real.pi_pos.le,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv],
    Real.log_mul (by norm_num) Real.pi_pos.ne'] at h
  have h' := Complex.hasSum_ofReal.2 h
  convert h' using 1
  · funext n
    have hx : 0 < π * ((n:ℝ) + 1) := by positivity
    have hn : π * ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * π := by push_cast; ring
    rw [show (π : ℂ) * ((n:ℂ) + 1) = ((π * ((n:ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      sinIntegralTail, sinIntegral_ofReal,
      show ((Real.sinIntegral (π * ((n:ℝ) + 1)) : ℂ) - π / 2) =
        ((Real.sinIntegral (π * ((n:ℝ) + 1)) - π / 2 : ℝ) : ℂ) by push_cast; ring,
      ExpIntegralTransforms.sinIntegralTail_of_sin_eq_zero hx
          (by rw [hn]; exact Real.sin_nat_mul_pi _),
      hn, Real.cos_nat_mul_pi]
    push_cast; ring
  · field_simp
    push_cast; ring

/-- The series with terms `(fun n : ℕ => (-1 : ℂ)^(n+1)*cosIntegral (2*π*(n+1 : ℂ)))` converges to
`(1-Real.log 2-Real.eulerMascheroniConstant/2)`. -/
@[dlmf 6.15.E3]
theorem hasSum_neg_one_pow_mul_cosIntegral_two_pi_mul  :
    HasSum (fun n : ℕ => (-1 : ℂ)^(n+1)*cosIntegral (2*π*(n+1 : ℂ)))
        (1-Real.log 2-Real.eulerMascheroniConstant/2) := by
  have hc : 0 < 2 * π := by positivity
  have h := ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryG hc
  rw [ExpIntegralTransforms.integral_fermi hc, ExpIntegralTransforms.binetKernel_eq hc one_pos,
    ExpIntegralTransforms.binetKernel_eq (by positivity : 0 < 2 * (2 * π)) one_pos,
    show 1 * (2 * π) / (2 * π) = 1 by field_simp, show 1 * (2 * (2 * π)) / (2 * π) =
                                        2 by field_simp,
    ExpIntegralTransforms.digamma_two, Real.digamma_one, Real.log_one] at h
  have h' := Complex.hasSum_ofReal.2 h
  convert h' using 1
  · funext n
    have hx : 0 < 2 * π * ((n:ℝ) + 1) := by positivity
    have hn : 2 * π * ((n:ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) * π := by push_cast; ring
    rw [show (2 : ℂ) * π * ((n:ℂ) + 1) = ((2 * π * ((n:ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      cosIntegral_ofReal hx, ExpIntegralTransforms.cosIntegral_of_sin_eq_zero hx
          (by rw [hn]; exact Real.sin_nat_mul_pi _),
      hn, Real.cos_nat_mul_pi, pow_mul]
    push_cast; ring
  · push_cast; ring

/-- The series with terms `(fun n : ℕ => (-1 : ℂ)^(n+1)*sinIntegralTail (2*π*(n+1 : ℂ))/(n+1 : ℂ))`
converges to `(π*(3/2*Real.log 2-1))`. -/
@[dlmf 6.15.E4]
theorem hasSum_neg_one_pow_mul_sinIntegralTail_two_pi_mul_div  :
    HasSum (fun n : ℕ => (-1 : ℂ)^(n+1)*sinIntegralTail (2*π*(n+1 : ℂ))/(n+1 : ℂ))
        (π*(3/2*Real.log 2-1)) := by
  have hc : 0 < 2 * π := by positivity
  have h := ExpIntegralTransforms.hasSum_realSinIntegralAuxiliaryF hc
  rw [ExpIntegralTransforms.integral_log_eq' hc, ExpIntegralTransforms.arctanKernel_eq hc,
    ExpIntegralTransforms.arctanKernel_eq (by positivity : 0 < 2 * (2 * π)),
    show 2 * π / (2 * π) = 1 by field_simp, show 2 * (2 * π) / (2 * π) = 2 by field_simp,
    Real.Gamma_two, Real.Gamma_one, Real.log_one] at h
  have h' := Complex.hasSum_ofReal.2 h
  convert h' using 1
  · funext n
    have hx : 0 < 2 * π * ((n:ℝ) + 1) := by positivity
    have hn : 2 * π * ((n:ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) * π := by push_cast; ring
    rw [show (2 : ℂ) * π * ((n:ℂ) + 1) = ((2 * π * ((n:ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      sinIntegralTail, sinIntegral_ofReal,
      show ((Real.sinIntegral (2 * π * ((n:ℝ) + 1)) : ℂ) - π / 2) =
        ((Real.sinIntegral (2 * π * ((n:ℝ) + 1)) - π / 2 : ℝ) : ℂ) by push_cast; ring,
      ExpIntegralTransforms.sinIntegralTail_of_sin_eq_zero hx
          (by rw [hn]; exact Real.sin_nat_mul_pi _),
      hn, Real.cos_nat_mul_pi, pow_mul]
    push_cast; ring
  · field_simp
    push_cast; ring

/-- Acton auxiliary integral. -/
@[expose,
  dlmf 6.18.E1]
def expIntActonA (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ)^1*exp (-z*t)/((t : ℂ)^2+1) * ((t : ℂ)^2/(1+(t : ℂ)^2))^n

/-- Acton auxiliary integral. -/
@[expose,
  dlmf 6.18.E1]
def expIntActonB (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ)^0*exp (-z*t)/((t : ℂ)^2+1) * ((t : ℂ)^2/(1+(t : ℂ)^2))^n

/-- Acton auxiliary integral. -/
@[expose,
  dlmf 6.18.E1]
def expIntActonC (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ)^0*exp (-z*t)/1 * ((t : ℂ)^2/(1+(t : ℂ)^2))^n

/-- Initial normalization in DLMF §6.18(ii). -/
theorem expIntActon_initial {z : ℂ} (hz : 0 < z.re) :
    expIntActonB 0 z=sinIntegralAuxiliaryF z ∧ expIntActonA 0 z=sinIntegralAuxiliaryG z ∧
        expIntActonC 0 z=1/z := by
  obtain ⟨hf, hg⟩ := ExpIntegralAuxiliary.laplace_Ioi hz
  refine ⟨?_, ?_, ?_⟩
  · rw [expIntActonB, hf]; simp
  · rw [expIntActonA, hg]; simp only [pow_zero, mul_one, pow_one]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  · rw [expIntActonC]
    have := (laplace_nat_pow hz 0).2
    simpa using this

/-- A bounded continuous real weight against `e^{-zt}`, `Re z > 0`, is integrable on `(0,∞)`. -/
theorem integrableOn_cexp_mul_bounded {z : ℂ} (hz : 0 < z.re) {g : ℝ → ℝ} (hg : Continuous g)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → |g t| ≤ K) :
    IntegrableOn (fun t : ℝ => exp (-z*t)*(g t : ℂ)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz).const_mul K) ?_ ?_
  · exact (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp hg)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-z*(t:ℂ)).re = -z.re*t := by simp
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK t (le_of_lt ht)) (Real.exp_pos _).le

/-- `e^{-zt}` times a bounded real weight tends to zero, `Re z > 0`. -/
theorem tendsto_cexp_mul_bounded {z : ℂ} (hz : 0 < z.re) {g : ℝ → ℝ}
    {K : ℝ} (hK : ∀ t, 0 ≤ t → |g t| ≤ K) :
    Tendsto (fun t : ℝ => exp (-z*t)*(g t : ℂ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => K*Real.exp (-(z.re*t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hz)).const_mul K
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-z*(t:ℂ)).re = -(z.re*t) := by simp
  rw [hre, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK t ht) (Real.exp_pos _).le

/-- Integration by parts on `(0,∞)` against `e^{-zt}` for a real weight vanishing at zero. -/
theorem integral_cexp_mul_deriv {z : ℂ} (hz : 0 < z.re) {u v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : Continuous v) (h0 : u 0 = 0)
    {K : ℝ} (hK : ∀ t, 0 ≤ t → |u t| ≤ K) {K' : ℝ} (hK' : ∀ t, 0 ≤ t → |v t| ≤ K') :
    (∫ t in Ioi (0:ℝ), exp (-z*t)*(v t : ℂ)) = z*∫ t in Ioi (0:ℝ), exp (-z*t)*(u t : ℂ) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-z*t)*(u t : ℂ))
      (exp (-z*t)*(v t : ℂ) + (-z)*(exp (-z*t)*(u t : ℂ))) t := by
    have he : HasDerivAt (fun t : ℝ => exp (-z*t)) (exp (-z*t)*(-z)) t := by
      have := ((hasDerivAt_id (t:ℂ)).const_mul (-z)).cexp.comp_ofReal
      simpa using this
    convert he.mul (hu t).ofReal_comp using 1
    ring
  have hi1 := integrableOn_cexp_mul_bounded hz hv hK'
  have hi2 := (integrableOn_cexp_mul_bounded hz hc hK).const_mul (-z)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun t _ => hd t) (hi1.add hi2) (tendsto_cexp_mul_bounded hz hK)
  rw [integral_add hi1 hi2, integral_const_mul, h0] at h
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h
  linear_combination h

/-- Acton's recurrences (DLMF 6.18.2) for the auxiliary integrals `Aₙ, Bₙ, Cₙ` of 6.18.1: for
`ℜz > 0` and `n ≥ 1`, `A_{n-1} = Aₙ + z Cₙ/(2n)`, `B_{n-1} = (2n Bₙ + z A_{n-1})/(2n - 1)` and
`C_{n-1} = Cₙ + B_{n-1}`. -/
@[dlmf 6.18.E2]
theorem expIntActon_recurrence {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 1 ≤ n) :
    expIntActonA (n-1) z=expIntActonA n z+z/(2*n)*expIntActonC n z ∧
        expIntActonB (n-1) z=(2*n*expIntActonB n z+z*expIntActonA (n-1) z)/(2*n-1) ∧
        expIntActonC (n-1) z=expIntActonC n z+expIntActonB (n-1) z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let W : ℝ → ℝ := fun t => t^2/(1+t^2)
  let P : ℝ → ℝ := fun t => 1/(t^2+1)
  let Q : ℝ → ℝ := fun t => t/(t^2+1)
  have hpos (t : ℝ) : 0 < t^2+1 := by positivity
  have hpos' (t : ℝ) : 0 < 1+t^2 := by positivity
  have hW (t : ℝ) : |W t| ≤ 1 := by
    simp only [W]; rw [abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (hpos' t),
      div_le_one (hpos' t)]; linarith
  have hP (t : ℝ) : |P t| ≤ 1 := by
    simp only [P]; rw [abs_div, abs_one, abs_of_pos (hpos t), div_le_one (hpos t)]
    nlinarith [sq_nonneg t]
  have hQ (t : ℝ) : |Q t| ≤ 1 := by
    simp only [Q]; rw [abs_div, abs_of_pos (hpos t), div_le_one (hpos t)]
    nlinarith [sq_nonneg (|t|-1), sq_abs t, abs_nonneg t]
  have hWk (k : ℕ) (t : ℝ) : |W t^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hW t)
  have hb (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) (k : ℕ) (t : ℝ) : |f t*W t^k| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (f t), abs_nonneg (W t^k), hf t, hWk k t]
  have hcW : Continuous W := by
    exact Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos' t).ne'
  have hcP : Continuous P := Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos t).ne'
  have hcQ : Continuous Q := Continuous.div (by fun_prop) (by fun_prop) fun t => (hpos t).ne'
  -- rewrite the three integrals with real weights
  have hA (k : ℕ) : expIntActonA k z = ∫ t in Ioi (0:ℝ), exp (-z*t)*((Q t*W t^k : ℝ) : ℂ) := by
    unfold expIntActonA
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Q, W]; push_cast; ring
  have hB (k : ℕ) : expIntActonB k z = ∫ t in Ioi (0:ℝ), exp (-z*t)*((P t*W t^k : ℝ) : ℂ) := by
    unfold expIntActonB
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [P, W]; push_cast; ring
  have hC (k : ℕ) : expIntActonC k z = ∫ t in Ioi (0:ℝ), exp (-z*t)*((W t^k : ℝ) : ℂ) := by
    unfold expIntActonC
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [W]; push_cast; ring
  have iA (k : ℕ) : IntegrableOn (fun t : ℝ => exp (-z*t)*((Q t*W t^k : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_cexp_mul_bounded hz (g := fun t => Q t*W t^k) (hcQ.mul (hcW.pow k))
      (fun t _ => hb Q hQ k t)
  have iB (k : ℕ) : IntegrableOn (fun t : ℝ => exp (-z*t)*((P t*W t^k : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_cexp_mul_bounded hz (g := fun t => P t*W t^k) (hcP.mul (hcW.pow k))
      (fun t _ => hb P hP k t)
  have iC (k : ℕ) : IntegrableOn (fun t : ℝ => exp (-z*t)*((W t^k : ℝ) : ℂ)) (Ioi 0) :=
    integrableOn_cexp_mul_bounded hz (g := fun t => W t^k) (hcW.pow k) (fun t _ => hWk k t)
  have hw0 (t : ℝ) : HasDerivAt W (2*t/(1+t^2)^2) t := by
    have h := (hasDerivAt_pow 2 t).div ((hasDerivAt_pow 2 t).const_add 1) (hpos' t).ne'
    refine h.congr_deriv ?_
    field_simp
    push_cast
    ring
  have hq0 (t : ℝ) : HasDerivAt Q ((1-t^2)/(t^2+1)^2) t := by
    have h := (hasDerivAt_id t).div ((hasDerivAt_pow 2 t).add_const 1) (hpos t).ne'
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    push_cast
    ring
  have hm1 : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  refine ⟨?_, ?_, ?_⟩
  · -- integration by parts against W^(m+1)
    have hd (t : ℝ) : HasDerivAt (fun t => W t^(m+1))
        (2*(m+1)*(Q t*W t^m) - 2*(m+1)*(Q t*W t^(m+1))) t := by
      refine ((hw0 t).pow (m+1)).congr_deriv ?_
      have h1 : 1+t^2 ≠ 0 := (hpos' t).ne'
      have h2 : t^2+1 ≠ 0 := (hpos t).ne'
      simp only [Q, W, Nat.add_sub_cancel, div_pow]
      field_simp
      push_cast
      ring
    have hv : Continuous (fun t => 2*(m+1)*(Q t*W t^m) - 2*(m+1)*(Q t*W t^(m+1))) := by
      have := hcQ; have := hcW; fun_prop
    have h := integral_cexp_mul_deriv hz hd hv (by simp [W]) (fun t _ => hWk (m+1) t)
      (K' := 2*(m+1)+2*(m+1)) (fun t _ => by
        refine le_trans (abs_sub _ _) (add_le_add ?_ ?_) <;>
        · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*(m+1))]
          exact mul_le_of_le_one_right (by positivity) (hb Q hQ _ t))
    have hs : (∫ t in Ioi (0:ℝ),
        exp (-z*t)*(((2*(m+1)*(Q t*W t^m) - 2*(m+1)*(Q t*W t^(m+1))) : ℝ) : ℂ)) =
        2*(m+1)*expIntActonA m z - 2*(m+1)*expIntActonA (m+1) z := by
      rw [hA, hA, ← integral_const_mul, ← integral_const_mul, ← integral_sub
        ((iA m).const_mul _) ((iA (m+1)).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast; ring
    rw [hs, ← hC] at h
    push_cast at hm1 ⊢
    field_simp
    linear_combination h
  · -- integration by parts against Q W^m
    have hd (t : ℝ) : HasDerivAt (fun t => Q t*W t^m)
        ((2*m+1)*(P t*W t^m) - (2*m+2)*(P t*W t^(m+1))) t := by
      refine ((hq0 t).mul ((hw0 t).pow m)).congr_deriv ?_
      have h1 : 1+t^2 ≠ 0 := (hpos' t).ne'
      have h2 : t^2+1 ≠ 0 := (hpos t).ne'
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp only [P, W, Pi.pow_apply, pow_zero, zero_add, pow_one, div_pow];
            field_simp; ring
      · obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
        simp only [P, Q, W, Nat.add_sub_cancel, Pi.pow_apply, div_pow]
        field_simp
        push_cast
        ring
    have hv : Continuous (fun t => (2*m+1)*(P t*W t^m) - (2*m+2)*(P t*W t^(m+1))) := by
      have := hcP; have := hcW; fun_prop
    have h := integral_cexp_mul_deriv hz hd hv (by simp [Q]) (fun t _ => hb Q hQ m t)
      (K' := (2*m+1)+(2*m+2)) (fun t _ => by
        refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*m+1)]
          exact mul_le_of_le_one_right (by positivity) (hb P hP _ t)
        · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*m+2)]
          exact mul_le_of_le_one_right (by positivity) (hb P hP _ t))
    have hs : (∫ t in Ioi (0:ℝ),
        exp (-z*t)*((((2*m+1)*(P t*W t^m) - (2*m+2)*(P t*W t^(m+1))) : ℝ) : ℂ)) =
        (2*m+1)*expIntActonB m z - (2*m+2)*expIntActonB (m+1) z := by
      rw [hB, hB, ← integral_const_mul, ← integral_const_mul, ← integral_sub
        ((iB m).const_mul _) ((iB (m+1)).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast; ring
    rw [hs, ← hA] at h
    have h2 : (2*((m+1:ℕ):ℂ)-1) ≠ 0 := by
      push_cast
      intro h0; have := congrArg Complex.re h0; simp at this;
          linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    rw [eq_div_iff h2]
    push_cast
    linear_combination h
  · rw [hC, hC, hB, ← integral_add (iC (m+1)) (iB m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have : W t^m = W t^(m+1) + P t*W t^m := by
      have h1 : 1+t^2 ≠ 0 := (hpos' t).ne'
      have h2 : t^2+1 ≠ 0 := (hpos t).ne'
      simp only [W, P, div_pow]; field_simp; ring
    rw [← mul_add, ← Complex.ofReal_add, ← this]

end DLMF.Confluent
