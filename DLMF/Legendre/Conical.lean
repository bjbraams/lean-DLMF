/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.Conical.Stieltjes
public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Legendre.IntegralRepresentations.Ferrers
import DLMF.Legendre.Singularities
import DLMF.Legendre.BoundaryAsymptotics
import DLMF.Legendre.BoundaryLimits
import DLMF.Legendre.Connections
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Hypergeometric.Saalschutz
import ToMathlib.Analysis.SpecialFunctions.Pow
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMF.Legendre.SchlafliMehlerIntegral
import DLMF.Legendre.IntegralRepresentations.Exterior
import DLMF.Gamma.SpecialValues
import DLMFMathlib.Analysis.Fourier.L1Inversion
import DLMFMathlib.MeasureTheory.Integral.HalfLine
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Conical functions, Mehler–Fock transforms and special identities

The conical functions `𝖯^{-μ}_{-1/2+iτ}(x)` and Dunster's companion `𝖰̂^{-μ}_{-1/2+iτ}(x)`:
their differential equation, connection formulas, Wronskians, behaviour at the singularities,
Mehler's integral, power series, positivity and the generalized Mehler–Fock transform
(DLMF 14.20.1–14.20.14). The definitions `conicalP` and `conicalQHat` are in
`DLMF.Legendre.Basic.Associated`.

## Main definitions

* `mehlerFockTransform`, `mehlerFockInverse`: the generalized Mehler–Fock transform and its
  inverse (DLMF 14.20.11–14.20.12).

## Main results

* `conical_ode`: the conical differential equation DLMF 14.20.1.
* `conicalQHat_connection`: DLMF 14.20.3.
* `conical_wronskian`, `conicalQHat_wronskian`: the Wronskians DLMF 14.20.4–14.20.5.
* `conical_associated_connection`: DLMF 14.20.6 for `x > 1`.
* `conical_singular_7`, `conical_singular_8`: the behaviour at `x = 1`, DLMF 14.20.7–14.20.8.
* `conical_mehler_integral`: Mehler's integral DLMF 14.20.9.
* `conical_power_series`: the power series DLMF 14.20.10.
* `conical_positive`: positivity (DLMF §14.20(v)).
* `conical_stieltjes_integral`, `conical_product_transform`: DLMF 14.20.13–14.20.14.

## Implementation notes

Several statements hold on wider parameter ranges than DLMF's `τ, μ ≥ 0` (for example
`conical_wronskian` for all real `τ, μ`). The singular endpoint `θ = π` is excluded from the
convergence assertion of DLMF 14.20.10. The product transform uses the Fourier transforms
of the Mehler kernel and a differentiated hyperbolic-cosine profile, followed by an elementary
Abel integral.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped FourierTransform Real Topology Nat
open DLMF.Core

namespace DLMF.Legendre

/-- DLMF 14.20.1: for `μ, τ ≥ 0`, the conical function `w = 𝖯^{-μ}_{-1/2+iτ}(x)` satisfies `(1-x²)
w'' - 2x w' - (τ² + 1/4 + μ²/(1-x²)) w = 0` on `-1 < x < 1`. -/
@[dlmf 14.20.E1]
theorem conical_ode (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)*iteratedDeriv 2 (conicalP τ μ) x-2*x*deriv (conicalP τ μ)
        x-(τ^2+1/4+μ^2/(1-x^2):ℂ)*conicalP τ μ x=0 := by
  have h := ferrersP_ode (-1/2+I*τ) (-(μ:ℂ)) hx
  have e : conicalP τ μ = ferrersP (-1/2+I*τ) (-(μ:ℂ)) := rfl
  rw [e]
  linear_combination h + (-(τ:ℂ)^2 * ferrersP (-1/2+I*τ) (-(μ:ℂ)) x) * I_sq

/-- The conical Ferrers function is real-valued on `(-1,1)`. -/
theorem conicalP_ofReal_re (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ((conicalP τ μ x).re : ℂ) = conicalP τ μ x := by
  rw [Complex.conj_eq_iff_re.mp]
  show (starRingEnd ℂ) (ferrersP (-1/2+I*τ) (-(μ:ℂ)) x) = ferrersP (-1/2+I*τ) (-(μ:ℂ)) x
  rw [ferrersP_conj _ _ hx]
  have e1 : (starRingEnd ℂ) (-1/2+I*(τ:ℂ)) = -(-1/2+I*τ)-1 := by
    apply Complex.ext
    · simp [map_ofNat]; norm_num
    · simp [map_ofNat]
  have e2 : (starRingEnd ℂ) (-(μ:ℂ)) = -(μ:ℂ) := by simp
  rw [e1, e2, ferrers_connection_5 _ _ hx]

/-- Differentiability of the conical function on `(-1,1)`. -/
theorem conicalP_differentiableAt (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    DifferentiableAt ℝ (conicalP τ μ) x :=
  (((hasDerivAt_ferrersEven _ _ hx).const_mul _).add ((hasDerivAt_ferrersOdd _ _ hx).const_mul _)
    ).differentiableAt.congr_of_eventuallyEq
    ((ferrersP_eqOn_even_odd _ _).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))

/-- DLMF 14.20.3: for real `τ` and `μ ≥ 0` (DLMF: `τ ≥ 0`; excluding `τ = 0` with `μ` a positive
half-odd integer) and `-1 < x < 1`,
`𝖰̂^{-μ}_{-1/2+iτ}(x) = (π e^{-τπ} sin(μπ) sinh(τπ) 𝖯^{-μ}_{-1/2+iτ}(x) + π (e^{-τπ} cos²(μπ) +
sinh(τπ)) 𝖯^{-μ}_{-1/2+iτ}(-x))/(2(cosh²(τπ) - sin²(μπ)))`. -/
@[dlmf 14.20.E3]
theorem conicalQHat_connection {τ μ : ℝ} (hμ : 0 ≤ μ) (hex : τ ≠ 0 ∨ ∀ n : ℕ, μ ≠ n+1/2) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    conicalQHat τ μ x=π*Real.exp (-τ*π)*Real.sin (μ*π)*Real.sinh
        (τ*π)/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))*conicalP τ μ
        x+π*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
        (τ*π))/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))*conicalP τ μ (-x) := by
  have hxm : -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  set ν : ℂ := -1/2+I*τ with hν
  have hreg1 : LegendreQRegular ν (μ:ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    simp [hν] at this
    linarith
  have hreg2 : LegendreQRegular ν (-(μ:ℂ)) := by
    intro n hn
    have hr := congrArg Complex.re hn
    have hi := congrArg Complex.im hn
    simp [hν] at hr hi
    rcases hex with h | h
    · exact h hi
    · exact h n (by linarith)
  have h10 := ferrers_connection_10 ν (μ:ℂ) hreg1 hreg2 hx
  have hw : (ν-μ)*π = ((-(μ*π) - π/2 : ℝ):ℂ) + ((τ*π:ℝ):ℂ)*I := by rw [hν]; push_cast; ring
  have hsw : sin ((ν-μ)*π) = ((-(Real.cos (μ*π)*Real.cosh (τ*π))):ℝ) +
      (-(Real.sin (μ*π)*Real.sinh (τ*π)):ℝ)*I := by
    rw [hw, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_neg, Real.sin_neg]
    simp only [ofReal_neg, ofReal_mul]; ring
  have hcw : cos ((ν-μ)*π) = (-(Real.sin (μ*π)*Real.cosh (τ*π)):ℝ) +
      (Real.cos (μ*π)*Real.sinh (τ*π):ℝ)*I := by
    rw [hw, Complex.cos_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_neg, Real.sin_neg]
    simp only [ofReal_neg, ofReal_mul]; ring
  have he : exp (μ*π*I) = (Real.cos (μ*π):ℂ) + (Real.sin (μ*π):ℂ)*I := by
    rw [show (μ:ℂ)*π*I = ((μ*π:ℝ):ℂ)*I by push_cast; ring, exp_mul_I, ← ofReal_sin, ← ofReal_cos]
  have hexp : Real.exp (-τ*π) = Real.cosh (τ*π) - Real.sinh (τ*π) := by
    rw [show -τ*π = -(τ*π) by ring, Real.cosh_eq, Real.sinh_eq]; ring
  have hc0 : τ = 0 → Real.cos (μ*π) ≠ 0 := by
    intro h0 hc0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc0
    have hk' : μ = k + 1/2 := by
      have := Real.pi_pos
      field_simp at hk; linarith
    rcases hex with h | h
    · exact h h0
    · have hk0 : (0:ℤ) ≤ k := by
        have : (-1:ℝ) < k := by linarith
        exact_mod_cast (show (-1:ℤ) < k by exact_mod_cast this)
      apply h k.toNat
      rw [hk']; congr 1; exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  have hS0 : τ ≠ 0 → Real.sinh (τ*π) ≠ 0 := by
    intro h; rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero h Real.pi_ne_zero
  unfold conicalQHat
  rw [← conicalP_ofReal_re τ μ hx, ← conicalP_ofReal_re τ μ hxm]
  have hp : ferrersP ν (-(μ:ℂ)) x = (conicalP τ μ x).re := (conicalP_ofReal_re τ μ hx).symm
  have hq : ferrersP ν (-(μ:ℂ)) (-x) = (conicalP τ μ (-x)).re := (conicalP_ofReal_re τ μ hxm).symm
  rw [hp, hq, hsw, hcw] at h10
  rw [he, hexp]
  generalize (conicalP τ μ x).re = p at h10 ⊢
  generalize (conicalP τ μ (-x)).re = q at h10 ⊢
  generalize ferrersQ ν (-(μ:ℂ)) x = Q at h10 ⊢
  have pyth : Real.sin (μ*π)^2+Real.cos (μ*π)^2 = 1 := Real.sin_sq_add_cos_sq _
  have hyp : Real.cosh (τ*π)^2 - Real.sinh (τ*π)^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hC : 1 ≤ Real.cosh (τ*π) := Real.one_le_cosh _
  generalize Real.cos (μ*π) = c at *
  generalize Real.sin (μ*π) = s at *
  generalize Real.cosh (τ*π) = C at *
  generalize Real.sinh (τ*π) = S at *
  have hD : 0 < C^2 - s^2 := by
    by_cases h0 : τ = 0
    · nlinarith [sq_pos_of_ne_zero (hc0 h0), sq_nonneg S]
    · nlinarith [sq_pos_of_ne_zero (hS0 h0), sq_nonneg c]
  have hPi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have key : (((-(c*C)):ℝ) + (-(s*S):ℝ)*I) * ((-(c*C):ℝ) - (-(s*S):ℝ)*I) = ((C^2-s^2:ℝ):ℂ) := by
    have e : ((c*C)^2 + (s*S)^2 : ℝ) = C^2-s^2 := by linear_combination C^2*pyth - s^2*hyp
    rw [← e]; apply Complex.ext <;>
        simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
        I_re, I_im] <;> ring
  have h2 : (2/π*(C^2-s^2:ℝ):ℂ) * Q = (((-(s*C):ℝ) + (c*S:ℝ)*I) * p - q) *
      ((-(c*C):ℝ) - (-(s*S):ℝ)*I) := by
    linear_combination ((-(c*C):ℝ) - (-(s*S):ℝ)*I) * h10 - (2/π*Q) * key
  have hQ : Q = ((π/2/(C^2-s^2) : ℝ):ℂ) *
      ((((-(s*C):ℝ) + (c*S:ℝ)*I) * p - q) * ((-(c*C):ℝ) - (-(s*S):ℝ)*I)) := by
    rw [← h2]
    have : ((C^2-s^2:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
    push_cast at this ⊢
    field_simp
  have hre : (((c:ℂ) + (s:ℂ)*I) * Q).re = π/2/(C^2-s^2) *
      ((-(c^2*C+s^2*S))*(-(s*C*p)-q) - c*s*(S-C)*(c*S*p)) := by
    rw [hQ]; simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
        I_re, I_im]; ring
  rw [hre]
  have hfin : π/2/(C^2-s^2) * ((-(c^2*C+s^2*S))*(-(s*C*p)-q) - c*s*(S-C)*(c*S*p)) - π/2*s*p
      - (π*(C-S)*s*S/(2*(C^2-s^2))*p + π*((C-S)*c^2+S)/(2*(C^2-s^2))*q)
      = π/(2*(C^2-s^2)) * (p*((s*S*C+s)*(s^2+c^2-1) + s*(c^2-1)*(C^2-S^2-1)) +
          q*(S*(s^2+c^2-1))) := by
    field_simp; ring
  rw [show s^2+c^2-1 = 0 by linarith, show C^2-S^2-1 = 0 by linarith] at hfin
  have : π/2/(C^2-s^2) * ((-(c^2*C+s^2*S))*(-(s*C*p)-q) - c*s*(S-C)*(c*S*p)) - π/2*s*p
      = π*(C-S)*s*S/(2*(C^2-s^2))*p + π*((C-S)*c^2+S)/(2*(C^2-s^2))*q := by linarith [hfin]
  rw [← sub_eq_zero]
  have h3 := congrArg (fun r : ℝ => (r:ℂ)) this
  push_cast at h3 ⊢
  linear_combination h3

/-- DLMF 14.20.4: for real `τ, μ` (DLMF: `τ, μ ≥ 0`) and `-1 < x < 1`,
`𝒲{𝖯^{-μ}_{-1/2+iτ}(x), 𝖯^{-μ}_{-1/2+iτ}(-x)} = 2/(|Γ(μ+1/2+iτ)|² (1-x²))`. -/
@[dlmf 14.20.E4]
theorem conical_wronskian (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ODE.wronskian (conicalP τ μ) (fun x => conicalP τ μ (-x))
        x=2/((‖Gamma (μ+1/2+I*τ)‖^2:ℂ)*(1-x^2)) := by
  show ODE.wronskian (fun x => ferrersP (-1/2+I*τ) (-(μ:ℂ)) x)
    (fun x => ferrersP (-1/2+I*τ) (-(μ:ℂ)) (-x)) x = _
  rw [ferrers_wronskian_3 _ _ hx]
  congr 2
  rw [show (μ:ℂ)-(-1/2+I*τ) = (starRingEnd ℂ) ((μ:ℂ)+1/2+I*τ) by simp [map_ofNat]; ring,
    show -1/2+I*(τ:ℂ)+μ+1 = (μ:ℂ)+1/2+I*τ by ring, Gamma_conj, mul_comm, mul_conj,
    normSq_eq_norm_sq]
  push_cast; ring

/-- DLMF 14.20.5: for real `τ` and `μ ≥ 0` (DLMF: `τ ≥ 0`; excluding `τ = 0` with `μ` a positive
half-odd integer) and `-1 < x < 1`,
`𝒲{𝖯^{-μ}_{-1/2+iτ}, 𝖰̂^{-μ}_{-1/2+iτ}}(x) = π (e^{-τπ} cos²(μπ) + sinh(τπ))/(|Γ(μ+1/2+iτ)|²
(cosh²(τπ) - sin²(μπ)) (1-x²))`. -/
@[dlmf 14.20.E5]
theorem conicalQHat_wronskian {τ μ : ℝ} (hμ : 0 ≤ μ) (hex : τ ≠ 0 ∨ ∀ n : ℕ, μ ≠ n+1/2) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ODE.wronskian (conicalP τ μ) (conicalQHat τ μ)
        x=π*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
        (τ*π))/((‖Gamma (μ+1/2+I*τ)‖^2:ℂ)*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2)*(1-x^2)) := by
  set A : ℂ := π*Real.exp (-τ*π)*Real.sin (μ*π)*Real.sinh
      (τ*π)/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))
  set B : ℂ := π*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
      (τ*π))/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))
  have hev : conicalQHat τ μ =ᶠ[nhds x] fun y => A*conicalP τ μ y+B*conicalP τ μ (-y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact conicalQHat_connection hμ hex hy
  have hxm : -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd1 : DifferentiableAt ℝ (conicalP τ μ) x := conicalP_differentiableAt τ μ hx
  have hd2 : DifferentiableAt ℝ (fun y => conicalP τ μ (-y)) x :=
    (conicalP_differentiableAt τ μ hxm).comp x differentiableAt_id.neg
  have hW := conical_wronskian τ μ hx
  unfold ODE.wronskian at hW ⊢
  have hder : deriv (fun y => A*conicalP τ μ y+B*conicalP τ μ (-y)) x =
      A*deriv (conicalP τ μ) x + B*deriv (fun y => conicalP τ μ (-y)) x :=
    ((hd1.hasDerivAt.const_mul A).add (hd2.hasDerivAt.const_mul B)).deriv
  rw [hev.deriv_eq, hev.eq_of_nhds, hder]
  have hW' : conicalP τ μ x * deriv (fun x => conicalP τ μ (-x)) x - conicalP τ μ (-x) *
      deriv (conicalP τ μ) x =
      2 / (↑‖Gamma (↑μ + 1 / 2 + I * ↑τ)‖ ^ 2 * (1 - ↑x ^ 2)) := hW
  have hfin : B * (2 / (↑‖Gamma (↑μ + 1 / 2 + I * ↑τ)‖ ^ 2 * (1 - ↑x ^ 2))) =
      π*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
          (τ*π))/((‖Gamma (μ+1/2+I*τ)‖^2:ℂ)*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2)*(1-x^2)) := by
    simp only [B]
    generalize ((Real.cosh (τ*π):ℂ)^2-(Real.sin (μ*π):ℂ)^2) = D
    generalize ((‖Gamma (μ+1/2+I*τ)‖:ℂ)^2) = G
    generalize (1-(x:ℂ)^2) = X
    ring
  rw [← hfin]
  linear_combination B * hW'

/-- DLMF 14.20.6: for `τ > 0`, `μ ≥ 0` and `x > 1`, `P^{-μ}_{-1/2+iτ}(x) = i e^{-μπi}/(sinh(τπ)
|Γ(μ+1/2+iτ)|²) (Q^μ_{-1/2+iτ}(x) - Q^μ_{-1/2-iτ}(x))`. -/
@[dlmf 14.20.E6]
theorem conical_associated_connection {τ μ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 1 < x) :
    associatedP (-1/2+I*τ) (-μ) x=I*exp
        (-μ*π*I)/(Real.sinh (τ*π)*(‖Gamma (μ+1/2+I*τ)‖^2:ℂ))*(associatedQ (-1/2+I*τ) μ x-associatedQ
        (-1/2-I*τ) μ x) := by
  have hz : (x:ℂ)-1 ∈ slitPlane := by
    rw [show (x:ℂ)-1 = ((x-1:ℝ):ℂ) by push_cast; ring]; exact Or.inl (by simp; linarith)
  have h12 := associated_connection_12 (-1/2+I*τ) μ hz
  rw [show -(-1/2+I*(τ:ℂ))-1 = -1/2-I*τ by ring, show (μ:ℂ)-(-1/2+I*τ) = μ+1/2-I*τ by ring,
    show -1/2+I*(τ:ℂ)+μ+1 = μ+1/2+I*τ by ring] at h12
  have hr1 : LegendreQRegular (-1/2+I*τ) μ := legendreQRegular_of_im_ne_zero (by simp; exact hτ.ne')
  have hr2 : LegendreQRegular (-1/2-I*τ) μ := legendreQRegular_of_im_ne_zero (by simp; exact hτ.ne')
  rw [olverQ_normalization hr1, olverQ_normalization hr2] at h12
  rw [show -1/2+I*(τ:ℂ)+μ+1 = μ+1/2+I*τ by ring, show -1/2-I*(τ:ℂ)+μ+1 = μ+1/2-I*τ by ring] at h12
  have hc : (μ:ℂ)+1/2-I*τ = (starRingEnd ℂ) ((μ:ℂ)+1/2+I*τ) := by simp [map_ofNat]; ring
  have hn : ((‖Gamma (μ+1/2+I*τ)‖^2 : ℝ) : ℂ) = Gamma (μ+1/2+I*τ)*Gamma (μ+1/2-I*τ) := by
    rw [hc, Gamma_conj, mul_conj, normSq_eq_norm_sq]
  have hcos : cos ((-1/2+I*τ)*π) = I*Real.sinh (τ*π) := by
    rw [show (-1/2+I*(τ:ℂ))*π = (τ*π)*I - π/2 by ring, cos_sub_pi_div_two, sin_mul_I]
    push_cast; ring
  have hG1 : Gamma (μ+1/2+I*τ) ≠ 0 := Gamma_ne_zero (fun n hn => by
    have := congrArg Complex.im hn; simp at this; exact hτ.ne' this)
  have hG2 : Gamma (μ+1/2-I*τ) ≠ 0 := Gamma_ne_zero (fun n hn => by
    have := congrArg Complex.im hn; simp at this; exact hτ.ne' this)
  have hsh : (Real.sinh (τ*π):ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [hcos] at h12
  have hn' : (‖Gamma (μ+1/2+I*τ)‖^2:ℂ) = Gamma (μ+1/2+I*τ)*Gamma (μ+1/2-I*τ) := by
    rw [← hn]; push_cast; ring
  rw [hn', div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hsh (mul_ne_zero hG1 hG2))]
  have h12' : I*(Real.sinh (τ*π):ℂ)*associatedP (-1/2+I*τ) (-μ)
      x*(Gamma (μ+1/2+I*τ)*Gamma (μ+1/2-I*τ)) =
      exp (-μ*π*I)*(associatedQ (-1/2-I*τ) μ x-associatedQ (-1/2+I*τ) μ x) := by
    rw [h12]
    generalize Gamma (μ+1/2+I*τ) = G1 at hG1 ⊢
    generalize Gamma (μ+1/2-I*τ) = G2 at hG2 ⊢
    field_simp
    ring
  linear_combination (-I)*h12' + ((Real.sinh (τ*π):ℂ)*associatedP (-1/2+I*τ) (-μ) x*
    (Gamma (μ+1/2+I*τ)*Gamma (μ+1/2-I*τ)))*I_sq

/-! ### Boundary behaviour at `x = 1⁻` -/

/-- `π sin(μπ)/Γ(1-μ) = Γ(μ) sin²(μπ)` for `μ > 0`, including integer `μ`. -/
theorem ConicalBoundary.pi_mul_sin_div_Gamma_one_sub {μ : ℝ} (hμ : 0 < μ) :
    π * Real.sin (μ*π) * (Real.Gamma (1-μ))⁻¹ = Real.Gamma μ * Real.sin (μ*π)^2 := by
  by_cases h : Real.Gamma (1-μ) = 0
  · obtain ⟨m, hm⟩ := (Real.Gamma_eq_zero_iff _).mp h
    have hs : Real.sin (μ*π) = 0 := by
      rw [show μ = ((m+1:ℕ):ℝ) by push_cast; linarith, Real.sin_nat_mul_pi]
    rw [hs]; ring
  · have hr := Real.Gamma_mul_Gamma_one_sub μ
    have hG := Real.Gamma_pos_of_pos hμ
    have hs : Real.sin (π*μ) ≠ 0 := by
      intro hs; rw [hs, div_zero] at hr
      exact h ((mul_eq_zero.mp hr).resolve_left hG.ne')
    rw [mul_comm π μ] at hs hr
    rw [eq_div_iff hs] at hr
    set s := Real.sin (μ*π)
    field_simp
    linear_combination -hr

/-- `(1-x²)^{μ/2} 𝖯^μ_ν(x) → 2^μ/Γ(1-μ)` as `x → 1⁻`, for every `μ`. -/
theorem ConicalBoundary.tendsto_ferrersP (ν μ : ℂ) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^(μ/2) * ferrersP ν μ x) (𝓝[<] 1)
      (𝓝 ((2:ℂ)^μ * (Gamma (1-μ))⁻¹)) := by
  have hc : ContinuousAt (fun x : ℝ => (1+(x:ℂ))^μ *
      regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-(x:ℂ))/2)) 1 :=
    (ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))).mul
      (continuousAt_regularizedGaussHypergeometric_half_one _ _ _)
  have h1 : (1+((1:ℝ):ℂ))^μ * regularizedGaussHypergeometric (ν+1) (-ν) (1-μ) ((1-((1:ℝ):ℂ))/2) =
      (2:ℂ)^μ * (Gamma (1-μ))⁻¹ := by
    rw [show (1-((1:ℝ):ℂ))/2 = 0 by simp, regularizedGaussHypergeometric_at_zero]; norm_num
  rw [← h1]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have h0 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  simp only [ferrersP]
  rw [← mul_assoc]
  congr 1
  rw [show (1-(x:ℂ)^2) = ((1-x^2:ℝ):ℂ) by push_cast; ring,
    ← mul_cpow_ofReal_nonneg (by nlinarith) (by positivity), ← ofReal_mul,
    show (1-x^2)*((1+x)/(1-x)) = (1+x)^2 by field_simp; ring,
    Complex.ofReal_cpow_eq_exp (by positivity), show (1:ℂ)+x = ((1+x:ℝ):ℂ) by push_cast; ring,
    Complex.ofReal_cpow_eq_exp h0, Real.log_pow]
  push_cast; ring_nf

/-- `(1-x²)^{μ/2} 𝖯^{-μ}_ν(-x) → 2^μ Γ(μ)/(Γ(μ-ν)Γ(μ+ν+1))` as `x → 1⁻`, for `Re μ > 0`. -/
theorem ConicalBoundary.tendsto_ferrersP_neg (ν : ℂ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^((μ:ℂ)/2) * ferrersP ν (-(μ:ℂ)) (-x)) (𝓝[<] 1)
      (𝓝 ((2:ℂ)^(μ:ℂ) * (Gamma (μ:ℂ) * ((Gamma ((μ:ℂ)-ν))⁻¹ * (Gamma ((μ:ℂ)+ν+1))⁻¹)))) := by
  have hF := BoundaryAsymptotics.tendsto_regularizedGaussHypergeometric_one (a := ν+1) (b := -ν)
      (c := 1-(-(μ:ℂ)))
    (by simp only [sub_re, neg_re, add_re, one_re, ofReal_re]; linarith)
  rw [show 1-(-(μ:ℂ))-(ν+1)-(-ν) = (μ:ℂ) by ring, show 1-(-(μ:ℂ))-(ν+1) = (μ:ℂ)-ν by ring,
    show 1-(-(μ:ℂ))-(-ν) = (μ:ℂ)+ν+1 by ring] at hF
  have hτ : Tendsto (fun x : ℝ => (1+x)/2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun x : ℝ => (1+x)/2) (𝓝 1) (𝓝 ((1+1)/2)) :=
        ((continuous_const.add continuous_id).div_const 2).tendsto 1
      rw [show ((1:ℝ)+1)/2 = 1 by norm_num] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1); show (1+x)/2 < 1; linarith
  have hc : Tendsto (fun x : ℝ => (1+(x:ℂ))^(μ:ℂ)) (𝓝[<] 1) (𝓝 ((2:ℂ)^(μ:ℂ))) := by
    have : ContinuousAt (fun x : ℝ => (1+(x:ℂ))^(μ:ℂ)) 1 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by norm_num))
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [show (1+((1:ℝ):ℂ)) = 2 by norm_num] at h
  refine (hc.mul (hF.comp hτ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have h0 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  simp only [ferrersP, Function.comp]
  rw [show (1-((-x:ℝ):ℂ))/2 = (((1+x)/2:ℝ):ℂ) by push_cast; ring,
    show (1 + -x) / (1 - -x) = (1-x)/(1+x) by ring, ← mul_assoc]
  congr 1
  rw [show (1-(x:ℂ)^2) = ((1-x^2:ℝ):ℂ) by push_cast; ring, show (1:ℂ)+x =
                                            ((1+x:ℝ):ℂ) by push_cast; ring,
    Complex.ofReal_cpow_eq_exp h0, Complex.ofReal_cpow_eq_exp (by nlinarith),
        Complex.ofReal_cpow_eq_exp (by positivity), ← exp_add,
    show 1-x^2 = (1-x)*(1+x) by ring, Real.log_mul h2.ne' h0.ne', Real.log_div h2.ne' h0.ne']
  congr 1; push_cast; ring

/-- DLMF 14.20.7: for `τ ≥ 0` and `μ > 0` (excluding `τ = 0` with `μ` a positive half-odd integer),
`𝖰̂^{μ}_{-1/2+iτ}(x) ~ (Γ(μ)/2) (2/(1-x))^{μ/2}` as `x → 1⁻`. -/
@[dlmf 14.20.E7]
theorem conical_singular_7 {τ μ : ℝ} (hμ : 0 < μ) :
    (fun x : ℝ => conicalQHat τ (-1*μ) x) ~[𝓝[<] (1:ℝ)]
        (fun x : ℝ => Gamma (μ:ℂ)/2*(2/(1-x):ℂ)^((μ:ℂ)/2)) := by
  set ν : ℂ := -1/2+I*τ with hνdef
  have hreg : LegendreQRegular ν (μ:ℂ) := fun n hn => by
    have := congrArg Complex.re hn; simp [hνdef] at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hQ := BoundaryAsymptotics.ferrersQ_tendsto hreg (by simpa using hμ)
  have hP := ConicalBoundary.tendsto_ferrersP ν μ
  set E : ℂ := exp ((((-1*μ)*π:ℝ):ℂ)*I)
  set c : ℂ := ((π/2*Real.sin (μ*π):ℝ):ℂ)
  have hF : Tendsto (fun x : ℝ => (((E * ((1-(x:ℂ)^2)^((μ:ℂ)/2) * ferrersQ ν μ x)).re:ℝ):ℂ) +
      c * ((1-(x:ℂ)^2)^((μ:ℂ)/2) * ferrersP ν μ x)) (𝓝[<] 1)
      (𝓝 ((((E * (2^((μ:ℂ)-1) * Gamma (μ:ℂ) * cos ((μ:ℂ)*π))).re:ℝ):ℂ) +
        c * ((2:ℂ)^(μ:ℂ) * (Gamma (1-(μ:ℂ)))⁻¹))) :=
    ((continuous_ofReal.comp continuous_re).continuousAt.tendsto.comp (hQ.const_mul E)).add
      (hP.const_mul c)
  have hval : (((E * (2^((μ:ℂ)-1) * Gamma (μ:ℂ) * cos ((μ:ℂ)*π))).re:ℝ):ℂ) +
      c * ((2:ℂ)^(μ:ℂ) * (Gamma (1-(μ:ℂ)))⁻¹) = 2^((μ:ℂ)-1) * Gamma (μ:ℂ) := by
    have e1 : (2:ℂ)^((μ:ℂ)-1) = (((2:ℝ)^(μ-1):ℝ):ℂ) := by
      rw [ofReal_cpow (by norm_num)]; push_cast; ring_nf
    have e2 : (2:ℂ)^(μ:ℂ) = (((2:ℝ)^μ:ℝ):ℂ) := by rw [ofReal_cpow (by norm_num)]; push_cast; ring_nf
    have e3 : Gamma (1-(μ:ℂ)) = ((Real.Gamma (1-μ):ℝ):ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
    have e4 : cos ((μ:ℂ)*π) = ((Real.cos (μ*π):ℝ):ℂ) := by push_cast; ring_nf
    rw [e1, e2, e3, e4, Complex.Gamma_ofReal, show (((2:ℝ)^(μ-1):ℝ):ℂ) * ((Real.Gamma μ:ℝ):ℂ) *
      ((Real.cos (μ*π):ℝ):ℂ) =
          (((2:ℝ)^(μ-1) * Real.Gamma μ * Real.cos (μ*π):ℝ):ℂ) by push_cast; ring,
      mul_comm E, re_ofReal_mul, exp_ofReal_mul_I_re]
    have h2 : (2:ℝ)^μ = 2 * 2^(μ-1) := by
      rw [show μ = (μ-1)+1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]; ring_nf
    have hr := ConicalBoundary.pi_mul_sin_div_Gamma_one_sub hμ
    have hr' : (π:ℂ) * sin ((μ:ℂ)*π) * ((Real.Gamma (1-μ):ℝ):ℂ)⁻¹ =
        ((Real.Gamma μ:ℝ):ℂ) * sin ((μ:ℂ)*π)^2 := by
      have := congrArg (fun r : ℝ => (r:ℂ)) hr; push_cast at this; exact this
    simp only [c]
    push_cast
    rw [h2]
    push_cast
    rw [show cos (-1*(μ:ℂ)*π) = cos ((μ:ℂ)*π) by
      rw [show -1*(μ:ℂ)*π = -((μ:ℂ)*π) by ring, Complex.cos_neg]]
    linear_combination (((2:ℝ)^(μ-1):ℝ):ℂ) * hr' +
      (((2:ℝ)^(μ-1):ℝ):ℂ) * ((Real.Gamma μ:ℝ):ℂ) * Complex.sin_sq_add_cos_sq ((μ:ℂ)*π)
  have hu : Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^((μ:ℂ)/2) * conicalQHat τ (-1*μ) x) (𝓝[<] 1)
      (𝓝 (2^((μ:ℂ)-1) * Gamma (μ:ℂ))) := by
    rw [← hval]
    refine hF.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    have h0 : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2]
    have hr : (1-(x:ℂ)^2)^((μ:ℂ)/2) = (((1-x^2)^(μ/2):ℝ):ℂ) := by
      rw [ofReal_cpow h0]; push_cast; ring_nf
    unfold conicalQHat conicalP
    rw [show -(((-1*μ:ℝ)):ℂ) = (μ:ℂ) by push_cast; ring,
      show (((-1*μ:ℝ)):ℂ)*π*I = (((-1*μ)*π:ℝ):ℂ)*I by push_cast; ring, hr]
    rw [mul_left_comm E, re_ofReal_mul]
    simp only [c, E, ← hνdef]
    rw [show Real.sin ((-1*μ)*π) = -Real.sin (μ*π) by
      rw [show (-1*μ)*π = -(μ*π) by ring, Real.sin_neg]]
    push_cast; ring
  have hK : (2:ℂ)^((μ:ℂ)-1) * Gamma (μ:ℂ) ≠ 0 :=
    mul_ne_zero (by simp) (Gamma_ne_zero_of_re_pos (by simpa using hμ))
  have := BoundaryAsymptotics.isEquivalent_of_tendsto hu
      (BoundaryAsymptotics.tendsto_weight_left (μ:ℂ)) hK (by simp)
  refine this.congr_right (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (2:ℂ)^((μ:ℂ)-1) * Gamma (μ:ℂ) / 2^(μ:ℂ) = (2:ℂ)^((μ:ℂ)-1) / 2^(μ:ℂ) *
      Gamma (μ:ℂ) by ring,
    BoundaryAsymptotics.two_cpow_sub_one_div]
  ring

/-- DLMF 14.20.8: for `τ ≥ 0` and `μ > 0` (excluding `τ = 0` with `μ` a positive half-odd integer),
`𝖰̂^{-μ}_{-1/2+iτ}(x) ~ π Γ(μ) (e^{-τπ} cos²(μπ) + sinh(τπ))/(2(cosh²(τπ) - sin²(μπ))
|Γ(μ+1/2+iτ)|²) (2/(1-x))^{μ/2}` as `x → 1⁻`. -/
@[dlmf 14.20.E8]
theorem conical_singular_8 {τ μ : ℝ} (hτ : 0 ≤ τ) (hμ : 0 < μ) (hex : τ ≠ 0 ∨ ∀ n : ℕ, μ ≠ n+1/2) :
    (fun x : ℝ => conicalQHat τ (1*μ) x) ~[𝓝[<] (1:ℝ)]
        (fun x : ℝ => π*Gamma
        (μ:ℂ)*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
        (τ*π))/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2)*(‖Gamma
        (μ+1/2+I*τ)‖^2:ℂ))*(2/(1-x):ℂ)^((μ:ℂ)/2)) := by
  set ν : ℂ := -1/2+I*τ with hνdef
  set A : ℂ := π*Real.exp (-τ*π)*Real.sin (μ*π)*Real.sinh
      (τ*π)/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))
  set B : ℂ := π*(Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh
      (τ*π))/(2*((Real.cosh (τ*π))^2-(Real.sin (μ*π))^2))
  -- first term tends to zero
  have h1 : Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^((μ:ℂ)/2) * conicalP τ μ x) (𝓝[<] 1) (𝓝 0) := by
    have hP := ConicalBoundary.tendsto_ferrersP ν (-(μ:ℂ))
    have hz : Tendsto (fun x : ℝ => (((1-x^2)^μ:ℝ):ℂ)) (𝓝[<] 1) (𝓝 0) := by
      have : ContinuousAt (fun x : ℝ => (((1-x^2)^μ:ℝ):ℂ)) 1 :=
        continuous_ofReal.continuousAt.comp ((Real.continuousAt_rpow_const _ _ (Or.inr hμ.le)).comp
          (by fun_prop))
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [show (1:ℝ)-1^2 = 0 by norm_num, Real.zero_rpow hμ.ne', ofReal_zero] at h
    have := hz.mul hP
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    have h0 : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    simp only [conicalP, ← hνdef]
    rw [← mul_assoc]; congr 1
    rw [show (1-(x:ℂ)^2) = ((1-x^2:ℝ):ℂ) by push_cast; ring, Complex.ofReal_cpow_eq_exp h0,
      Complex.ofReal_cpow_eq_exp h0, ofReal_cpow h0.le, Complex.ofReal_cpow_eq_exp h0, ← exp_add]
    congr 1; ring
  have h2 := ConicalBoundary.tendsto_ferrersP_neg ν hμ
  have hsum : Tendsto (fun x : ℝ => (1-(x:ℂ)^2)^((μ:ℂ)/2) * conicalQHat τ (1*μ) x) (𝓝[<] 1)
      (𝓝 (A*0 + B*((2:ℂ)^(μ:ℂ) *
          (Gamma (μ:ℂ) * ((Gamma ((μ:ℂ)-ν))⁻¹ * (Gamma ((μ:ℂ)+ν+1))⁻¹))))) := by
    refine ((h1.const_mul A).add (h2.const_mul B)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
    rw [one_mul, conicalQHat_connection hμ.le hex hx]
    simp only [conicalP, ← hνdef, A, B]
    ring
  simp only [mul_zero, zero_add] at hsum
  set N : ℝ := Real.exp (-τ*π)*(Real.cos (μ*π))^2+Real.sinh (τ*π) with hNdef
  set D : ℝ := (Real.cosh (τ*π))^2-(Real.sin (μ*π))^2 with hDdef
  have hcos : τ = 0 → Real.cos (μ*π) ≠ 0 := by
    intro h0
    have hh : ∀ n : ℕ, μ ≠ n+1/2 := hex.resolve_left (fun h => h h0)
    have := BoundaryAsymptotics.cos_ne_zero (μ := (μ:ℂ)) (by simpa using hμ)
      (fun n hn => hh n (by have := congrArg Complex.re hn; simpa using this))
    intro hc; apply this;
        rw [show (μ:ℂ)*π = ((μ*π:ℝ):ℂ) by push_cast; ring, ← ofReal_cos, hc, ofReal_zero]
  have hN : 0 < N := by
    rcases eq_or_lt_of_le hτ with h0 | hpos
    · rw [hNdef, ← h0]; simp only
          [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.sinh_zero, add_zero]
      have := hcos h0.symm
      positivity
    · have := Real.sinh_pos_iff.mpr (mul_pos hpos Real.pi_pos)
      have : 0 ≤ Real.exp (-τ*π)*(Real.cos (μ*π))^2 := by positivity
      linarith
  have hD : 0 < D := by
    rcases eq_or_lt_of_le hτ with h0 | hpos
    · rw [hDdef, ← h0]; simp only [zero_mul, Real.cosh_zero, one_pow]
      have := hcos h0.symm
      have h1 := Real.sin_sq_add_cos_sq (μ*π)
      have : 0 < Real.cos (μ*π)^2 := by positivity
      linarith
    · have h1 : 1 < Real.cosh (τ*π) := Real.one_lt_cosh.mpr (mul_pos hpos Real.pi_pos).ne'
      have h2 := Real.sin_sq_le_one (μ*π)
      nlinarith
  have hB : B = ((π*N/(2*D):ℝ):ℂ) := by simp only [B, hNdef, hDdef]; push_cast; ring
  have hB0 : B ≠ 0 := by rw [hB]; exact ofReal_ne_zero.mpr (by positivity)
  have hre1 : 0 < ((μ:ℂ)-ν).re := by simp [hνdef]; linarith
  have hre2 : 0 < ((μ:ℂ)+ν+1).re := by simp [hνdef]; linarith
  have hG1 := Gamma_ne_zero_of_re_pos hre1
  have hG2 := Gamma_ne_zero_of_re_pos hre2
  have hGm : Gamma (μ:ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hμ)
  have hK : B*((2:ℂ)^(μ:ℂ) *
      (Gamma (μ:ℂ) * ((Gamma ((μ:ℂ)-ν))⁻¹ * (Gamma ((μ:ℂ)+ν+1))⁻¹))) ≠ 0 := by
    refine mul_ne_zero hB0 (mul_ne_zero (by simp) (mul_ne_zero hGm (mul_ne_zero ?_ ?_))) <;>
      exact inv_ne_zero (by assumption)
  have := BoundaryAsymptotics.isEquivalent_of_tendsto hsum
      (BoundaryAsymptotics.tendsto_weight_left (μ:ℂ)) hK (by simp)
  refine this.congr_right (Eventually.of_forall fun x => ?_)
  have hg : Gamma ((μ:ℂ)-ν) * Gamma ((μ:ℂ)+ν+1) = (‖Gamma ((μ:ℂ)+1/2+I*τ)‖:ℂ)^2 := by
    rw [show (μ:ℂ)+ν+1 = (μ:ℂ)+1/2+I*τ by rw [hνdef]; ring,
      show (μ:ℂ)-ν = (starRingEnd ℂ) ((μ:ℂ)+1/2+I*τ) by
        apply Complex.ext <;> simp [hνdef]; norm_num,
      Complex.Gamma_conj, Complex.conj_mul']
  have h2 : (2:ℂ)^(μ:ℂ) ≠ 0 := by simp
  simp only
  rw [show B*((2:ℂ)^(μ:ℂ) * (Gamma (μ:ℂ) * ((Gamma ((μ:ℂ)-ν))⁻¹ * (Gamma ((μ:ℂ)+ν+1))⁻¹))) / 2^(μ:ℂ)
      = B * Gamma (μ:ℂ) / (Gamma ((μ:ℂ)-ν) * Gamma ((μ:ℂ)+ν+1)) by field_simp, hg, hB]
  have eN : ((Real.exp (-τ*π):ℂ)*(Real.cos (μ*π):ℂ)^2+(Real.sinh (τ*π):ℂ)) = (N:ℂ) := by
    simp only [hNdef]; push_cast; ring
  have eD : ((Real.cosh (τ*π):ℂ)^2-(Real.sin (μ*π):ℂ)^2) = (D:ℂ) := by
    simp only [hDdef]; push_cast; ring
  rw [eN, eD]
  push_cast
  ring

/-- DLMF 14.20.9 (Mehler's integral): for real `τ` and `0 < θ < π`, `𝖯_{-1/2+iτ}(cos θ) = (2/π) ∫₀^θ
cosh(τt)/√(2(cos t - cos θ)) dt`. -/
@[dlmf 14.20.E9]
theorem conical_mehler_integral (τ : ℝ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    conicalP τ 0 (Real.cos θ)=2/π*∫ t : ℝ in 0..θ,
        (Real.cosh (τ*t)/Real.sqrt (2*(Real.cos t-Real.cos θ)):ℂ) := by
  have h := ferrersP_mehler_dirichlet (μ := 0) (by norm_num) (-1/2+I*τ) h0 hπ
  rw [conicalP, show -((0:ℝ):ℂ) = 0 by simp, h]
  have hG : Gamma (1/2) = (Real.sqrt π : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [show (1:ℂ)/2 - 0 = 1/2 by ring, hG]
  simp only [cpow_zero, one_div, zero_add, mul_one]
  have hint : ∫ t : ℝ in 0..θ, cos ((-1/2+I*τ+2⁻¹)*t)/(Real.cos t-Real.cos θ:ℂ)^(2⁻¹:ℂ) =
      ∫ t : ℝ in 0..θ, (Real.sqrt 2 : ℂ) *
        (Real.cosh (τ*t)/Real.sqrt (2*(Real.cos t-Real.cos θ)):ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h0.le] at ht
    have hc : 0 ≤ Real.cos t - Real.cos θ := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi ht.1 hπ.le ht.2; linarith
    have e1 : (-1/2+I*τ+2⁻¹)*(t:ℂ) = (τ*t:ℂ)*I := by ring
    have e2 : ((Real.cos t - Real.cos θ : ℝ):ℂ)^(2⁻¹:ℂ) =
        ((Real.sqrt (Real.cos t - Real.cos θ) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hc]; push_cast; ring_nf
    rw [e1, Complex.cos_mul_I, show (Real.cos t:ℂ) - Real.cos θ = ((Real.cos t - Real.cos θ:ℝ):ℂ)
      by push_cast; ring, e2, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    rcases hc.eq_or_lt with h | h
    · rw [← h]; simp
    · have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
      have h3 : (Real.sqrt (Real.cos t - Real.cos θ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h).ne'
      field_simp
  rw [hint, intervalIntegral.integral_const_mul]
  set J := ∫ t : ℝ in 0..θ, (Real.cosh (τ*t)/Real.sqrt (2*(Real.cos t-Real.cos θ)):ℂ)
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hp : (Real.sqrt π : ℂ) * Real.sqrt π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hp0 : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  linear_combination J * (π:ℂ) * hs - 2 * J * hp

/-- The conical Pochhammer product `(1/2+iτ)ₖ(1/2-iτ)ₖ = ∏ (4τ²+(2j+1)²)/4ᵏ`. -/
theorem pochhammer_conical (τ : ℝ) (k : ℕ) :
    pochhammer (1/2+I*τ) k * pochhammer (1/2-I*τ) k =
        (∏ j ∈ Finset.range k, (4*τ^2+(2*j+1)^2:ℂ))/4^k := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, Finset.prod_range_succ, pow_succ,
      show pochhammer (1/2+I*τ) k * (1/2+I*τ+k) * (pochhammer (1/2-I*τ) k * (1/2-I*τ+k)) =
        (pochhammer (1/2+I*τ) k * pochhammer (1/2-I*τ) k) * ((1/2+I*τ+k)*(1/2-I*τ+k)) by ring, ih]
    have : (1/2+I*τ+k)*(1/2-I*τ+k) = (4*τ^2+(2*k+1)^2:ℂ)/4 := by
      linear_combination (-(τ:ℂ)^2) * I_sq
    rw [this]; field_simp; ring

/-- The singular endpoint θ=π is excluded from a finite-valued convergence assertion. -/
@[dlmf 14.20.E10]
theorem conical_power_series (τ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    HasSum (fun k : ℕ =>
        (∏ j ∈ Finset.range k,
        (4*τ^2+(2*j+1)^2:ℂ))/(4^k*(k.factorial:ℂ)^2)*(Real.sin (θ/2):ℂ)^(2*k))
        (conicalP τ 0 (Real.cos θ)) := by
  have hs : (1-(Real.cos θ:ℂ))/2 = (Real.sin (θ/2):ℂ)^2 := by
    have h1 := Real.cos_two_mul (θ/2)
    have h2 := Real.sin_sq_add_cos_sq (θ/2)
    rw [show 2*(θ/2) = θ by ring] at h1
    have h3 : (Real.cos θ:ℂ) = 1 - 2*(Real.sin (θ/2):ℂ)^2 := by
      exact_mod_cast (by linear_combination h1 + 2*h2 : Real.cos θ = 1 - 2*Real.sin (θ/2)^2)
    rw [h3]; ring
  have hw : ‖(Real.sin (θ/2):ℂ)^2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : Real.sin (θ/2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : 0 ≤ Real.sin (θ/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith
  have h := hasSum_regularizedGaussHypergeometricFun_coeff (1/2+I*τ) (1/2-I*τ) 1 hw
  have e : conicalP τ 0 (Real.cos θ) =
      regularizedGaussHGFun (1/2+I*τ) (1/2-I*τ) 1 ((Real.sin (θ/2):ℂ)^2) := by
    unfold conicalP ferrersP
    rw [hs, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw]
    simp only [ofReal_zero, neg_zero, zero_div, cpow_zero, one_mul, sub_zero]
    congr 1 <;> ring
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [pochhammer_conical, add_comm (1:ℂ), Gamma_nat_eq_factorial, ← pow_mul]
  field_simp

/-- Positivity stated in DLMF 14.20(v). -/
theorem conical_positive (τ : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    0 < (conicalP τ 0 (Real.cos θ)).re := by
  have h := Complex.reCLM.hasSum (conical_power_series τ h0 hπ)
  set g : ℕ → ℝ := fun k => (∏ j ∈ Finset.range k, (4*τ^2+(2*j+1)^2))/(4^k*(k.factorial:ℝ)^2)*
    (Real.sin (θ/2))^(2*k) with hg
  have he : ∀ k : ℕ, Complex.reCLM
      ((∏ j ∈ Finset.range k, (4*τ^2+(2*j+1)^2:ℂ))/(4^k*(k.factorial:ℂ)^2)*
      (Real.sin (θ/2):ℂ)^(2*k)) = g k := by
    intro k
    have : ((∏ j ∈ Finset.range k, (4*τ^2+(2*j+1)^2:ℂ))/(4^k*(k.factorial:ℂ)^2)*
      (Real.sin (θ/2):ℂ)^(2*k)) = ((g k : ℝ) : ℂ) := by simp only [hg]; push_cast; rfl
    rw [this]; simp
  simp only [he] at h
  have hnn : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]
    refine mul_nonneg (div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)) ?_
    rw [pow_mul]; positivity
  have h1 := le_hasSum h 0 (fun j _ => hnn j)
  simp [hg] at h1
  simpa using lt_of_lt_of_le one_pos h1

/-- DLMF 14.20.11: the generalized Mehler–Fock transform `f(τ) = (τ/π) sinh(τπ) Γ(1/2-μ+iτ)
Γ(1/2-μ-iτ) ∫₁^∞ P^μ_{-1/2+iτ}(x) g(x) dx`, taken as an improper integral at `+∞`. -/
@[expose,
  dlmf 14.20.E11]
def mehlerFockTransform (μ : ℝ) (g : ℝ → ℂ) (τ : ℝ) : ℂ :=
  τ/π*Real.sinh (τ*π)*Gamma (1/2-μ+I*τ)*Gamma (1/2-μ-I*τ)*improperAtTop
      (fun x : ℝ => associatedP (-1/2+I*τ) μ x*g x) 1

/-- The defining equation of `mehlerFockTransform`. -/
theorem mehlerFockTransform_def (μ : ℝ) (g : ℝ → ℂ) (τ : ℝ) :
    mehlerFockTransform μ g τ =
      τ/π*Real.sinh (τ*π)*Gamma (1/2-μ+I*τ)*Gamma (1/2-μ-I*τ)*improperAtTop
          (fun x : ℝ => associatedP (-1/2+I*τ) μ x*g x) 1 := rfl

/-- DLMF 14.20.12: the inverse Mehler–Fock transform `g(x) = ∫₀^∞ P^μ_{-1/2+iτ}(x) f(τ) dτ`, taken
as an improper integral at `+∞`. -/
@[expose,
  dlmf 14.20.E12]
def mehlerFockInverse (μ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  improperAtTop (fun τ : ℝ => associatedP (-1/2+I*τ) μ x*f τ) 0

/-- The defining equation of `mehlerFockInverse`. -/
theorem mehlerFockInverse_def (μ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    mehlerFockInverse μ f x = improperAtTop (fun τ : ℝ => associatedP (-1/2+I*τ) μ x*f τ) 0 := rfl

/-- DLMF 14.20.13: for real `τ` and `x > 1`, the improper integral `(cosh(τπ)/π) ∫₁^∞
P_{-1/2+iτ}(t)/(x+t) dt` converges to `P_{-1/2+iτ}(x)`. -/
@[dlmf 14.20.E13]
theorem conical_stieltjes_integral (τ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasIntegralAtTop (fun t : ℝ => Real.cosh (τ*π)/π*associatedP (-1/2+I*τ) 0 t/(x+t)) 1
        (associatedP (-1/2+I*τ) 0 x) := by
  exact ConicalStieltjes.hasIntegralAtTop τ hx

namespace ConicalProductTransform

/-- Conical degree with real part negative one half. -/
private def degree (τ : ℝ) : ℂ := -1 / 2 + I * τ

/-- Angular frequency corresponding to the Fourier variable. -/
private def frequency (ξ : ℝ) : ℝ := 2 * Real.pi * ξ

/-! The Mehler representation expresses the exterior conical function of the second kind
as the Fourier transform of a kernel supported above `arcosh x`. -/

/-- Inverse square-root kernel supported above the inverse hyperbolic cosine. -/
private def rayKernel (x : ℝ) : ℝ → ℂ :=
  (Ioi (Real.arcosh x)).indicator fun t =>
    (Real.sqrt (2 * (Real.cosh t - x)) : ℂ)⁻¹

/-- Integrability of the Mehler ray kernel. -/
private theorem integrable_rayKernel {x : ℝ} (hx : 1 < x) : Integrable (rayKernel x) := by
  rw [rayKernel, integrable_indicator_iff measurableSet_Ioi]
  have h := (mehlerRepresentation_ofReal (-1 / 2 : ℂ) (by norm_num) hx).1
  convert h using 1
  funext t
  rw [show -( (-1 / 2 : ℂ) + 1 / 2) = 0 by ring, zero_mul, exp_zero, one_div]

/-- Fourier transform of the Mehler kernel. -/
private theorem fourier_rayKernel {x : ℝ} (hx : 1 < x) (ξ : ℝ) :
    𝓕 (rayKernel x) ξ = associatedQ (degree (frequency ξ)) 0 x := by
  let ν := degree (frequency ξ)
  have hν : -1 < ν.re := by simp [ν, degree]; norm_num
  have hr := (mehlerRepresentation_ofReal ν hν hx).2
  have he (t : ℝ) : exp (↑(-2 * Real.pi * t * ξ) * I) • rayKernel x t =
      (Ioi (Real.arcosh x)).indicator
        (fun v => exp (-(ν + 1 / 2) * v) / (Real.sqrt (2 * (Real.cosh v - x)) : ℂ)) t := by
    by_cases ht : t ∈ Ioi (Real.arcosh x)
    · simp only [rayKernel, indicator_of_mem ht, smul_eq_mul, div_eq_mul_inv]
      congr 2
      unfold ν degree frequency
      push_cast
      ring
    · simp only [rayKernel, indicator_of_notMem ht, smul_zero]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  exact hr.symm

/-- Gamma norm identity with a hyperbolic sine factor. -/
private theorem sinh_mul_Gamma_norm_eq (τ : ℝ) :
    Real.sinh (τ * Real.pi) * ‖Gamma (1 / 2 + I * τ)‖ ^ 2 = Real.pi * Real.tanh (τ * Real.pi) := by
  rw [(DLMF.Gamma.Gamma_half_add_mul_I τ).2, Real.tanh_eq_sinh_div_cosh, mul_comm Real.pi τ]
  ring

/-- Difference of second-kind conical functions at opposite frequencies. -/
private theorem associatedQ_degree_difference {x τ : ℝ} (hx : 1 < x) (hτ : 0 < τ) :
    associatedQ (degree (-τ)) 0 x - associatedQ (degree τ) 0 x =
      I * (Real.pi * Real.tanh (τ * Real.pi) : ℝ) * associatedP (degree τ) 0 x := by
  have h := conical_associated_connection (μ := 0) hτ hx
  simp only [ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one, zero_add] at h
  have hn := sinh_mul_Gamma_norm_eq τ
  have he : degree (-τ) = -1 / 2 - I * τ := by simp [degree]; ring
  rw [he]
  have hnorm : (Real.sinh (τ * Real.pi) : ℂ) * (‖Gamma (1 / 2 + I * τ)‖ ^ 2 : ℝ) =
      (Real.pi * Real.tanh (τ * Real.pi) : ℝ) := by exact_mod_cast hn
  rw [ofReal_pow] at hnorm
  rw [hnorm] at h
  have htanh : 0 < Real.tanh (τ * Real.pi) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hτ Real.pi_pos)) (Real.cosh_pos _)
  have hne : ((Real.pi * Real.tanh (τ * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos Real.pi_pos htanh).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hne] at h
  rw [degree]
  linear_combination (norm := ring_nf) -(I : ℂ) * h
  rw [Complex.I_sq]
  ring

/-! The cosine integral for the first kind gives the Fourier transform of a smooth even profile.
Its derivative has an integrable transform by the connection between the two kinds. -/

/-- Inverse square root of the shifted hyperbolic cosine. -/
private def coshProfile (y t : ℝ) : ℂ :=
  ((y + Real.cosh t) ^ (-1 / 2 : ℝ) : ℝ)

/-- Derivative formula for the inverse square-root profile. -/
private def coshProfileDerivative (y t : ℝ) : ℂ :=
  ((-1 / 2 : ℝ) * Real.sinh t * (y + Real.cosh t) ^ (-3 / 2 : ℝ) : ℝ)

/-- Hyperbolic cosine dominates half the exponential of the absolute argument. -/
private theorem half_exp_abs_le_cosh (t : ℝ) :
    Real.exp |t| / 2 ≤ Real.cosh t := by
  have hcosh : Real.cosh |t| = Real.cosh t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, Real.cosh_neg]
  rw [← hcosh, Real.cosh_eq]
  linarith [Real.exp_pos (-|t|)]

/-- Exponential majorant for the shifted profile. -/
private theorem norm_coshProfile_le {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    ‖coshProfile y t‖ ≤ Real.sqrt 2 * Real.exp (- (1 / 2 * |t|)) := by
  have hpos : 0 < Real.exp |t| / 2 := half_pos (Real.exp_pos _)
  have hcosh := half_exp_abs_le_cosh t
  have hyc : 0 < y + Real.cosh t := by linarith
  rw [coshProfile, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hyc.le _)]
  calc
    _ ≤ (Real.exp |t| / 2) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
    _ = _ := by
      rw [Real.div_rpow (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_mul,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, ← Real.sqrt_eq_rpow,
        mul_comm (Real.exp _)]
      congr 2
      ring

/-- Continuity of the shifted profile. -/
private theorem continuous_coshProfile {y : ℝ} (hy : 0 ≤ y) : Continuous (coshProfile y) :=
  continuous_ofReal.comp (Continuous.rpow_const (by fun_prop)
    (fun t => Or.inl (add_pos_of_nonneg_of_pos hy (Real.cosh_pos t)).ne'))

/-- Integrability of the shifted profile. -/
private theorem integrable_coshProfile {y : ℝ} (hy : 0 ≤ y) : Integrable (coshProfile y) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt 2)).mono' (continuous_coshProfile hy).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_coshProfile_le hy)

/-- Differentiate the shifted inverse square root. -/
private theorem hasDerivAt_coshProfile {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    HasDerivAt (coshProfile y) (coshProfileDerivative y t) t := by
  have hpos := add_pos_of_nonneg_of_pos hy (Real.cosh_pos t)
  have h := ((Real.hasDerivAt_cosh t).const_add y).rpow_const (p := -1 / 2)
    (Or.inl hpos.ne')
  convert h.ofReal_comp using 1
  · rfl
  · apply congrArg Complex.ofReal
    change (-1 / 2 : ℝ) * Real.sinh t * _ =
      Real.sinh t * (-1 / 2 : ℝ) * (y + Real.cosh t) ^ (-1 / 2 - 1 : ℝ)
    rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by ring]
    ring

/-- Exponential majorant for the profile derivative. -/
private theorem norm_coshProfileDerivative_le {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    ‖coshProfileDerivative y t‖ ≤ (1 / 2) * ‖coshProfile y t‖ := by
  have hpos := add_pos_of_nonneg_of_pos hy (Real.cosh_pos t)
  have hp := Real.rpow_nonneg hpos.le (-3 / 2)
  have hs : |Real.sinh t| ≤ Real.cosh t := by
    refine le_of_sq_le_sq ?_ (Real.cosh_pos _).le
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [coshProfileDerivative, coshProfile, norm_real, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  rw [abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0), neg_div, neg_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ (y + Real.cosh t) * (y + Real.cosh t) ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    _ = _ := by
      have h := Real.rpow_add hpos (1 : ℝ) (-3 / 2)
      rw [Real.rpow_one, show (1 + -3 / 2 : ℝ) = -1 / 2 by ring] at h
      simpa only [sub_eq_add_neg, neg_div] using h.symm

/-- Integrability of the profile derivative. -/
private theorem integrable_coshProfileDerivative {y : ℝ} (hy : 0 ≤ y) :
    Integrable (coshProfileDerivative y) := by
  refine ((integrable_coshProfile hy).norm.const_mul (1 / 2)).mono'
    ?_ ?_
  · have hc : Continuous (fun t : ℝ => (y + Real.cosh t) ^ (-3 / 2 : ℝ)) :=
      Continuous.rpow_const (by fun_prop)
        (fun t => Or.inl (add_pos_of_nonneg_of_pos hy (Real.cosh_pos t)).ne')
    have hg : Continuous (coshProfileDerivative y) :=
      continuous_ofReal.comp ((continuous_const.mul Real.continuous_sinh).mul hc)
    exact hg.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_coshProfileDerivative_le hy)

/-- Gamma at one half is the square root of π. -/
private theorem gamma_half_eq_sqrt_pi :
    Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  rfl

/-- Identify the complex power integrand with the real profile. -/
private theorem inv_cpow_cosh_eq_coshProfile {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    (((y : ℂ) + (Real.cosh t : ℂ)) ^ (1 / 2 : ℂ))⁻¹ = coshProfile y t := by
  have ht : 0 ≤ y + Real.cosh t := add_nonneg hy (Real.cosh_pos t).le
  rw [← Complex.ofReal_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow ht, ← Complex.ofReal_inv, ← Real.rpow_neg ht]
  congr 2
  ring

/-- Simplify the constant in the hyperbolic cosine integral. -/
private theorem coshIntegral_prefactor (τ : ℝ) :
    (Real.sqrt 2 : ℂ) * Gamma (1 / 2 : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * Gamma (degree τ + 1) * Gamma (-degree τ)) =
      (Real.sqrt 2 : ℂ) * Real.cosh (τ * Real.pi) / Real.pi := by
  let ν := degree τ
  change _ / ((_ : ℂ) * Gamma (ν + 1) * Gamma (-ν)) = _
  have hp : Gamma (ν + 1) * Gamma (-ν) = ((Real.pi / Real.cosh (τ * Real.pi) : ℝ) : ℂ) := by
    rw [show ν + 1 = 1 / 2 + I * τ by unfold ν degree; ring,
      show -ν = 1 / 2 - I * τ by unfold ν degree; ring]
    have hn := (DLMF.Gamma.Gamma_half_add_mul_I τ).2
    rw [mul_comm Real.pi τ] at hn
    exact (DLMF.Gamma.Gamma_half_add_mul_I τ).1.trans (by exact_mod_cast hn)
  rw [gamma_half_eq_sqrt_pi, mul_assoc, hp, ofReal_div]
  have hcosh : (Real.cosh (τ * Real.pi) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hcosh, hpi, ofReal_ne_zero.mpr Real.pi_pos.ne']

/-- Cosine transform of the shifted profile. -/
private theorem integral_coshProfile_mul_cos {y : ℝ} (hy : 1 < y) (τ : ℝ) :
    (∫ t in Ioi (0 : ℝ), (Real.cos (τ * t) : ℂ) * coshProfile y t) =
      ((Real.pi / (Real.sqrt 2 * Real.cosh (τ * Real.pi)) : ℝ) : ℂ) *
        associatedP (degree τ) 0 y := by
  let ν := degree τ
  let K : ℝ → ℂ := fun t => (Real.cos (τ * t) : ℂ) * coshProfile y t
  let c : ℂ := (Real.sqrt 2 : ℂ) * Real.cosh (τ * Real.pi) / Real.pi
  have hA : 0 < (0 - ν).re := by simp [ν, degree]; norm_num
  have hB : -1 < ((0 : ℂ) + ν).re := by simp [ν, degree]; norm_num
  have h := associatedP_cosh_integral hA hB hy
  simp only [zero_add, add_zero, zero_sub, neg_zero, zero_div, cpow_zero, mul_one] at h
  have hcosh (t : ℝ) : Complex.cosh ((ν + 1 / 2) * t) = (Real.cos (τ * t) : ℂ) := by
    rw [show (ν + 1 / 2) * t = ((τ * t : ℝ) : ℂ) * I by dsimp [ν, degree]; push_cast; ring,
      Complex.cosh_mul_I, Complex.ofReal_cos]
  have hy0 : 0 ≤ y := by linarith
  have hInt : Integrable K := by
    refine (integrable_coshProfile hy0).norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        |>.mul (continuous_coshProfile hy0)).aestronglyMeasurable
    · simp only [K, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  let rawIntegrand (t : ℝ) : ℂ :=
    (Real.sqrt 2 : ℂ) * Gamma (1 / 2 : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * Gamma (ν + 1) * Gamma (-ν)) *
      Complex.cosh ((ν + 1 / 2) * t) / (((y : ℂ) + (Real.cosh t : ℂ)) ^ (1 / 2 : ℂ))
  change HasIntegralAtTop rawIntegrand 0 (associatedP ν 0 y) at h
  have heq : rawIntegrand = fun t => c * K t := by
    funext t
    dsimp only [rawIntegrand, K]
    rw [coshIntegral_prefactor, hcosh, div_eq_mul_inv, inv_cpow_cosh_eq_coshProfile hy0, mul_assoc]
  rw [heq] at h
  have h' := hasIntegralAtTop_of_integrableOn ((hInt.const_mul c).integrableOn (s := Ioi (0 : ℝ)))
  have he := tendsto_nhds_unique h.2 h'.2
  rw [integral_const_mul] at he
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc : c ≠ 0 :=
    div_ne_zero (mul_ne_zero hsqrt (ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))
      (ofReal_ne_zero.mpr Real.pi_pos.ne')
  change _ = _ * associatedP ν 0 y
  rw [he, ← mul_assoc, show ((Real.pi / (Real.sqrt 2 * Real.cosh (τ * Real.pi)) : ℝ) : ℂ) =
    c⁻¹ by
      push_cast [c]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring,
    inv_mul_cancel₀ hc, one_mul]

/-- Reduce the Fourier transform to a cosine transform by evenness. -/
private theorem fourier_coshProfile_eq_cos {y : ℝ} (hy : 0 ≤ y) (ξ : ℝ) :
    𝓕 (coshProfile y) ξ =
      2 * ∫ t in Ioi (0 : ℝ), (Real.cos (frequency ξ * t) : ℂ) * coshProfile y t := by
  let ψ : ℝ → ℂ := fun t => exp (-((frequency ξ * t : ℝ) : ℂ) * I) * coshProfile y t
  have hψ : Integrable ψ := by
    refine (integrable_coshProfile hy).norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hcont : Continuous fun t : ℝ => exp (-((frequency ξ * t : ℝ) : ℂ) * I) := by fun_prop
      exact (hcont.mul (continuous_coshProfile hy)).aestronglyMeasurable
    · have hnorm : ‖exp (-((frequency ξ * t : ℝ) : ℂ) * I)‖ = 1 := by
        rw [norm_exp_mul_I, neg_im, ofReal_im, neg_zero, neg_zero, Real.exp_zero]
      dsimp only [ψ]
      rw [norm_mul, hnorm, one_mul]
  have hψeq : 𝓕 (coshProfile y) ξ = ∫ t, ψ t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ψ, frequency, smul_eq_mul, ← ofReal_neg]
    congr 3
    ring_nf
  rw [hψeq, integral_eq_integral_Ioi_add_neg hψ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have he : coshProfile y (-t) = coshProfile y t := by simp only [coshProfile, Real.cosh_neg]
  simp only [ψ, he, mul_neg, ofReal_neg, neg_neg, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos]
  ring

/-- Fourier transform of the profile in terms of a conical function. -/
private theorem fourier_coshProfile {y : ℝ} (hy : 1 < y) (ξ : ℝ) :
    𝓕 (coshProfile y) ξ =
      ((Real.sqrt 2 * Real.pi / Real.cosh (frequency ξ * Real.pi) : ℝ) : ℂ) *
        associatedP (degree (frequency ξ)) 0 y := by
  rw [fourier_coshProfile_eq_cos (by linarith : 0 ≤ y), integral_coshProfile_mul_cos hy,
    ← mul_assoc]
  congr 1
  rw [← ofReal_ofNat, ← ofReal_mul]
  congr 1
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Fourier transform of the derivative via the frequency multiplier. -/
private theorem fourier_coshProfileDerivative {y : ℝ} (hy : 1 < y) (ξ : ℝ) :
    𝓕 (coshProfileDerivative y) ξ =
      I * (frequency ξ : ℂ) *
        ((Real.sqrt 2 * Real.pi / Real.cosh (frequency ξ * Real.pi) : ℝ) : ℂ) *
        associatedP (degree (frequency ξ)) 0 y := by
  have hy0 : 0 ≤ y := by linarith
  have hd : deriv (coshProfile y) = coshProfileDerivative y := by
    funext t
    exact (hasDerivAt_coshProfile hy0 t).deriv
  have hf := Real.fourier_deriv (integrable_coshProfile hy0)
    (fun t => (hasDerivAt_coshProfile hy0 t).differentiableAt)
    (hd.symm ▸ integrable_coshProfileDerivative hy0)
  rw [hd] at hf
  rw [hf]
  simp only [smul_eq_mul, fourier_coshProfile hy, frequency,
    ofReal_mul, ofReal_ofNat]
  ring

/-- Reflection negates angular frequency. -/
private theorem frequency_neg (ξ : ℝ) : frequency (-ξ) = -frequency ξ := by
  simp only [frequency, mul_neg]

/-- Positive Fourier variables give positive angular frequencies. -/
private theorem frequency_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < frequency ξ := by
  unfold frequency
  positivity

/-- The conical function of the first kind is even in frequency. -/
private theorem associatedP_degree_neg {y : ℝ} (hy : 1 < y) (τ : ℝ) :
    associatedP (degree (-τ)) 0 y = associatedP (degree τ) 0 y := by
  rw [show degree (-τ) = -degree τ - 1 by unfold degree; push_cast; ring]
  exact associatedP_reflect_degree _ _ (LaplaceIntegrals.one_lt_mem hy)

/-- The transformed profile derivative is odd. -/
private theorem fourier_coshProfileDerivative_neg {y : ℝ} (hy : 1 < y) (ξ : ℝ) :
    𝓕 (coshProfileDerivative y) (-ξ) = -(𝓕 (coshProfileDerivative y) ξ) := by
  simp only [fourier_coshProfileDerivative hy, frequency_neg, neg_mul, Real.cosh_neg,
    associatedP_degree_neg hy, ofReal_neg, mul_neg]

/-- Exponential bound for division by a hyperbolic sine. -/
private theorem div_sinh_le_exponential {τ : ℝ} (hτ : 0 < τ) :
    τ / Real.sinh (τ * Real.pi) ≤ (2 / Real.pi) * Real.exp (-(τ * Real.pi / 2)) := by
  have ht : 0 < τ * Real.pi / 2 := half_pos (mul_pos hτ Real.pi_pos)
  have hc := half_exp_abs_le_cosh (τ * Real.pi / 2)
  rw [abs_of_pos ht] at hc
  have hs : τ * Real.pi / 2 ≤ Real.sinh (τ * Real.pi / 2) :=
    Real.self_le_sinh_iff.mpr ht.le
  have hsh : (τ * Real.pi / 2) * Real.exp (τ * Real.pi / 2) ≤ Real.sinh (τ * Real.pi) := by
    conv_rhs => rw [show τ * Real.pi = 2 * (τ * Real.pi / 2) by ring, Real.sinh_two_mul]
    have h := mul_le_mul hs hc (half_pos (Real.exp_pos _)).le (Real.sinh_nonneg_iff.mpr ht.le)
    linarith
  rw [div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos hτ Real.pi_pos))]
  calc
    _ = ((2 / Real.pi) * Real.exp (-(τ * Real.pi / 2))) *
        ((τ * Real.pi / 2) * Real.exp (τ * Real.pi / 2)) := by
      rw [Real.exp_neg]
      field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsh (by positivity)

/-- Decay bound for the transformed profile derivative. -/
private theorem norm_fourier_coshProfileDerivative_le {y ξ : ℝ} (hy : 1 < y) (hξ : 0 < ξ) :
    ‖𝓕 (coshProfileDerivative y) ξ‖ ≤
      (4 * Real.sqrt 2 * (∫ t, ‖rayKernel y t‖) / Real.pi) *
        Real.exp (-(Real.pi ^ 2 * ξ)) := by
  let τ := frequency ξ
  let M := ∫ t, ‖rayKernel y t‖
  have hτ : 0 < τ := frequency_pos hξ
  have hsh : 0 < Real.sinh (τ * Real.pi) := Real.sinh_pos_iff.mpr (mul_pos hτ Real.pi_pos)
  have hQ (w : ℝ) : ‖associatedQ (degree (frequency w)) 0 y‖ ≤ M := by
    rw [← fourier_rayKernel hy]
    exact Real.norm_fourier_le_integral_norm _ _
  have hQdiff : ‖associatedQ (degree (-τ)) 0 y - associatedQ (degree τ) 0 y‖ ≤ 2 * M := by
    have := (norm_sub_le _ _).trans (add_le_add (by simpa only [frequency_neg] using hQ (-ξ))
      (hQ ξ))
    simpa only [two_mul] using this
  have he : (Real.sinh (τ * Real.pi) : ℂ) * 𝓕 (coshProfileDerivative y) ξ =
      (Real.sqrt 2 : ℂ) * τ * (associatedQ (degree (-τ)) 0 y - associatedQ (degree τ) 0 y) := by
    rw [fourier_coshProfileDerivative hy, associatedQ_degree_difference hy hτ,
      Real.tanh_eq_sinh_div_cosh]
    simp only [ofReal_div, ofReal_mul]
    unfold τ
    ring
  have hnorm := congrArg norm he
  simp only [norm_mul, norm_real, Real.norm_of_nonneg hsh.le, Real.norm_of_nonneg hτ.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  calc
    _ ≤ (Real.sqrt 2 * (2 * M)) * (τ / Real.sinh (τ * Real.pi)) := by
      rw [← mul_div_assoc, le_div_iff₀ hsh, mul_comm _ (Real.sinh _), hnorm]
      calc
        _ ≤ Real.sqrt 2 * τ * (2 * M) := mul_le_mul_of_nonneg_left hQdiff (by positivity)
        _ = _ := by ring
    _ ≤ (Real.sqrt 2 * (2 * M)) * ((2 / Real.pi) * Real.exp (-(τ * Real.pi / 2))) :=
      mul_le_mul_of_nonneg_left (div_sinh_le_exponential hτ) (by positivity)
    _ = _ := by
      rw [show τ * Real.pi / 2 = Real.pi ^ 2 * ξ by unfold τ frequency; ring]
      ring

/-- Integrability of the transformed derivative. -/
private theorem integrable_fourier_coshProfileDerivative {y : ℝ} (hy : 1 < y) :
    Integrable (𝓕 (coshProfileDerivative y)) := by
  let C := 4 * Real.sqrt 2 * (∫ t, ‖rayKernel y t‖) / Real.pi
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
      Real.pi_pos.le
  have hfcont : Continuous (𝓕 (coshProfileDerivative y)) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_coshProfileDerivative (by linarith : 0 ≤ y))
  refine ((TauCeti.integrable_exp_neg_mul_abs (sq_pos_of_pos Real.pi_pos)).const_mul C).mono'
    hfcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have he : ‖𝓕 (coshProfileDerivative y) ξ‖ = ‖𝓕 (coshProfileDerivative y) |ξ|‖ := by
    rcases le_or_gt 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, fourier_coshProfileDerivative_neg hy, norm_neg]
  rw [he]
  rcases eq_or_lt_of_le (abs_nonneg ξ) with h | h
  · rw [← h, fourier_coshProfileDerivative hy, frequency, mul_zero, ofReal_zero, mul_zero,
      zero_mul, zero_mul, norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact hC
  · exact norm_fourier_coshProfileDerivative_le hy h

/-! An elementary primitive evaluates the pairing of the ray kernel and the profile derivative. -/

/-- Primitive for the Abel integral of the two kernels. -/
private def abelPrimitive (x y t : ℝ) : ℝ :=
  Real.sqrt (1 - (x + y) / (y + Real.cosh t)) / (Real.sqrt 2 * (x + y))

/-- Product of the ray kernel and the negated profile derivative on the ray. -/
private def abelDerivative (x y t : ℝ) : ℝ :=
  (Real.sqrt (2 * (Real.cosh t - x)))⁻¹ *
    (Real.sinh t / 2 * (y + Real.cosh t) ^ (-3 / 2 : ℝ))

/-- Differentiate the Abel primitive above the lower endpoint. -/
private theorem hasDerivAt_abelPrimitive {x y t : ℝ} (hx : 1 < x) (hy : 1 < y)
    (ht : Real.arcosh x < t) :
    HasDerivAt (abelPrimitive x y) (abelDerivative x y t) t := by
  let a := x + y
  let u := Real.cosh t - x
  let v := y + Real.cosh t
  have ha : 0 < a := by unfold a; linarith
  have ht0 := (Real.arcosh_nonneg hx.le).trans ht.le
  have hcosh : x < Real.cosh t := by
    rw [← Real.cosh_arcosh hx.le, Real.cosh_lt_cosh,
      abs_of_nonneg (Real.arcosh_nonneg hx.le), abs_of_nonneg ht0]
    exact ht
  have hu : 0 < u := sub_pos.mpr hcosh
  have hv : 0 < v := by unfold v; linarith
  have he : 1 - a / v = u / v := by
    rw [sub_div' hv.ne', one_mul]
    congr 1
    unfold a u v
    ring
  have hpos : 0 < 1 - a / v := he ▸ div_pos hu hv
  have hquot := (hasDerivAt_const t a).div ((Real.hasDerivAt_cosh t).const_add y) hv.ne'
  have hinner := (hasDerivAt_const t (1 : ℝ)).sub hquot
  have hderiv := (hinner.sqrt hpos.ne').div_const (Real.sqrt 2 * a)
  convert hderiv using 1
  · rfl
  · unfold abelDerivative
    change _ = (0 - (0 * v - a * Real.sinh t) / v ^ 2) /
        (2 * Real.sqrt (1 - a / v)) / (Real.sqrt 2 * a)
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hpower : v ^ (-3 / 2 : ℝ) = Real.sqrt v / v ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hv]
      norm_num
    rw [he, Real.sqrt_div hu.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hpower]
    field_simp [ha.ne', hv.ne', hs, hsu, hsv]
    change Real.sinh t * a * Real.sqrt u = Real.sqrt u * _
    ring

/-- Continuity of the Abel primitive up to the lower endpoint. -/
private theorem continuous_abelPrimitive {x y : ℝ} (hy : 1 < y) :
    Continuous (abelPrimitive x y) := by
  unfold abelPrimitive
  have h : Continuous (fun t => y + Real.cosh t) := by fun_prop
  have hyc (t : ℝ) : y + Real.cosh t ≠ 0 := by linarith [Real.cosh_pos t]
  exact ((continuous_const.sub (continuous_const.div h hyc)).sqrt).div_const _

/-- Limit of the Abel primitive at infinity. -/
private theorem tendsto_abelPrimitive {x y : ℝ} :
    Tendsto (abelPrimitive x y) atTop (𝓝 (1 / (Real.sqrt 2 * (x + y)))) := by
  have hcosh : Tendsto Real.cosh atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun t => Real.exp t / 2)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [abs_of_nonneg ht] using half_exp_abs_le_cosh t
    · simp only [div_eq_mul_inv, mul_comm (Real.exp _)]
      exact Real.tendsto_exp_atTop.const_mul_atTop (by norm_num)
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ y hcosh)
  have h₁ : Tendsto (fun t => 1 - (x + y) / (y + Real.cosh t)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (h.const_mul (x + y)) :
        Tendsto _ _ (𝓝 (1 - (x + y) * 0)))
  unfold abelPrimitive
  simpa only [Real.sqrt_one] using h₁.sqrt.div_const (Real.sqrt 2 * (x + y))

/-- Evaluate the ray kernel paired with the profile derivative. -/
private theorem integral_rayKernel_mul_coshProfileDerivative {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (∫ t, rayKernel x t * coshProfileDerivative y t) =
      -(1 / (Real.sqrt 2 * (x + y)) : ℝ) := by
  have hnonneg : ∀ t ∈ Ioi (Real.arcosh x), 0 ≤ abelDerivative x y t := by
    intro t ht
    have ht0 := (Real.arcosh_nonneg hx.le).trans (mem_Ioi.mp ht).le
    have hs := Real.sinh_nonneg_iff.mpr ht0
    have hc : 0 ≤ y + Real.cosh t := by linarith [Real.cosh_pos t]
    unfold abelDerivative
    positivity
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (continuous_abelPrimitive hy).continuousAt.continuousWithinAt
    (fun t ht => hasDerivAt_abelPrimitive hx hy (mem_Ioi.mp ht)) hnonneg tendsto_abelPrimitive
  have hzero : abelPrimitive x y (Real.arcosh x) = 0 := by
    unfold abelPrimitive
    rw [Real.cosh_arcosh hx.le, add_comm y x, div_self (by linarith : x + y ≠ 0),
      sub_self, Real.sqrt_zero, zero_div]
  rw [hzero, sub_zero] at h
  have he (t : ℝ) : rayKernel x t * coshProfileDerivative y t =
      (Ioi (Real.arcosh x)).indicator (fun s => -(abelDerivative x y s : ℂ)) t := by
    by_cases ht : t ∈ Ioi (Real.arcosh x)
    · simp only [rayKernel, coshProfileDerivative, abelDerivative, indicator_of_mem ht,
        ofReal_mul, ofReal_inv, ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat]
      ring
    · simp only [rayKernel, indicator_of_notMem ht, zero_mul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, integral_neg, integral_complex_ofReal, h]

/-! Bilinear Parseval and the connection formula turn the pairing into the product transform. -/

/-- Weighted product of two first-kind conical functions. -/
private def productIntegrand (x y τ : ℝ) : ℂ :=
  Real.pi * τ * Real.tanh (τ * Real.pi) / Real.cosh (τ * Real.pi) *
    associatedP (degree τ) 0 x * associatedP (degree τ) 0 y

/-- Product of the reflected ray transform and the transformed profile derivative. -/
private def fourierProduct (x y ξ : ℝ) : ℂ :=
  𝓕 (rayKernel x) (-ξ) * 𝓕 (coshProfileDerivative y) ξ

/-- Constant relating the paired Fourier integrand to the conical product. -/
private def foldScale : ℂ := -(Real.sqrt 2 * Real.pi : ℝ)

/-- The constant in the frequency pairing is nonzero. -/
private theorem foldScale_ne_zero : foldScale ≠ 0 := by
  unfold foldScale
  exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    Real.pi_pos).ne')

/-- Pair opposite Fourier frequencies to obtain the conical product. -/
private theorem fourierProduct_add_neg {x y ξ : ℝ} (hx : 1 < x) (hy : 1 < y) (hξ : 0 < ξ) :
    fourierProduct x y ξ + fourierProduct x y (-ξ) =
      foldScale * productIntegrand x y (frequency ξ) := by
  unfold fourierProduct
  rw [neg_neg, fourier_coshProfileDerivative_neg hy, mul_neg, ← sub_eq_add_neg, ← sub_mul]
  simp only [fourier_rayKernel hx, frequency_neg]
  rw [associatedQ_degree_difference hx (frequency_pos hξ),
    fourier_coshProfileDerivative hy]
  unfold foldScale productIntegrand
  simp only [ofReal_div, ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Integrability of the product of Fourier transforms. -/
private theorem integrable_fourierProduct {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    Integrable (fourierProduct x y) := by
  have hc : Continuous (𝓕 (rayKernel x)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_rayKernel hx)
  exact (integrable_fourier_coshProfileDerivative hy).bdd_mul
    (hc.comp continuous_neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => Real.norm_fourier_le_integral_norm _ (-ξ))

/-- Transfer integrability from paired Fourier frequencies to the positive axis. -/
private theorem integrableOn_of_fourier_fold {F f : ℝ → ℂ} (hF : Integrable F)
    (heq : ∀ ξ ∈ Ioi (0 : ℝ), F ξ + F (-ξ) = foldScale * f (frequency ξ)) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  have hneg : Integrable (fun ξ => F (-ξ)) :=
    (volume.measurePreserving_neg).integrable_comp_of_integrable hF
  have hpair : IntegrableOn (fun ξ => F ξ + F (-ξ)) (Ioi (0 : ℝ)) :=
    (hF.add hneg).integrableOn
  have hscaled : IntegrableOn (fun ξ => foldScale * f (frequency ξ)) (Ioi (0 : ℝ)) :=
    hpair.congr_fun heq measurableSet_Ioi
  have hbase : Integrable (fun ξ => f (frequency ξ)) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr foldScale_ne_zero) _).mp hscaled
  have hscale : IntegrableOn (fun ξ => f ((2 * Real.pi) * ξ)) (Ioi (0 : ℝ)) := hbase
  have hequiv := integrableOn_Ioi_comp_mul_left_iff f 0
    (a := 2 * Real.pi) (by positivity)
  simpa only [mul_zero] using hequiv.mp hscale

/-- Integrability of the weighted conical product on the positive axis. -/
private theorem integrableOn_productIntegrand {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntegrableOn (productIntegrand x y) (Ioi 0) :=
  integrableOn_of_fourier_fold (F := fourierProduct x y) (f := productIntegrand x y)
    (integrable_fourierProduct hx hy) fun _ hξ => fourierProduct_add_neg hx hy (mem_Ioi.mp hξ)

/-- Evaluate the product of Fourier transforms by the Abel integral. -/
private theorem integral_fourierProduct {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    (∫ ξ, fourierProduct x y ξ) =
      foldScale * ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi 0, productIntegrand x y τ := by
  rw [integral_eq_integral_Ioi_add_neg (integrable_fourierProduct hx hy)]
  calc
    _ = ∫ ξ in Ioi 0, foldScale * productIntegrand x y (frequency ξ) :=
      setIntegral_congr_fun measurableSet_Ioi fun ξ hξ =>
        fourierProduct_add_neg hx hy (mem_Ioi.mp hξ)
    _ = _ := by
      rw [integral_const_mul]
      simp only [frequency]
      rw [integral_comp_mul_left_Ioi _ _ (by positivity)]
      simp only [mul_zero, Complex.real_smul, ofReal_inv, ← mul_assoc]

/-- Improper integral formula for the weighted conical product. -/
private theorem hasIntegralAtTop {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    HasIntegralAtTop (productIntegrand x y) 0 (1 / (y + x : ℂ)) := by
  have h := Real.integral_mul_eq_integral_fourier_neg_mul
    (integrable_rayKernel hx) (integrable_coshProfileDerivative (by linarith : 0 ≤ y))
    (integrable_fourier_coshProfileDerivative hy)
  change _ = ∫ ξ, fourierProduct x y ξ at h
  rw [integral_rayKernel_mul_coshProfileDerivative hx hy, integral_fourierProduct hx hy] at h
  have hc : (((2 * Real.pi : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (mul_pos two_pos Real.pi_pos).ne')
  have heq : (∫ τ in Ioi 0, productIntegrand x y τ) = 1 / (y + x : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero foldScale_ne_zero hc)
    rw [← h]
    unfold foldScale
    push_cast
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (x : ℂ) + y ≠ 0 := by exact_mod_cast (by linarith : x + y ≠ 0)
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [add_comm (y : ℂ) x]
    field_simp [hne, hp, ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    ring_nf
    rw [hs]
  rw [← heq]
  exact hasIntegralAtTop_of_integrableOn (integrableOn_productIntegrand hx hy)

end ConicalProductTransform

/-- DLMF 14.20.14: for `x, y > 1`, the improper integral `∫₀^∞ π τ tanh(τπ)/cosh(τπ) P_{-1/2+iτ}(x)
P_{-1/2+iτ}(y) dτ` converges to `1/(x+y)`. -/
@[dlmf 14.20.E14]
theorem conical_product_transform {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    HasIntegralAtTop (fun τ : ℝ =>
        π*τ*Real.tanh (τ*π)/Real.cosh (τ*π)*associatedP (-1/2+I*τ) 0 x*associatedP (-1/2+I*τ) 0 y) 0
        (1/(y+x:ℂ)) := by
  exact ConicalProductTransform.hasIntegralAtTop hx hy

end DLMF.Legendre
