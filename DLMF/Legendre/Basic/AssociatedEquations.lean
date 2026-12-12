/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The associated Legendre equation for `P^μ_ν` and the conical equation

## Main results

* `hasDerivAt_associatedP_form`: the derivative of the hypergeometric form of `P^μ_ν`.
* `associatedP_ode`: `P^μ_ν` satisfies the associated Legendre equation DLMF 14.2.2 (14.21.1)
  on `ℂ ∖ (-∞, 1]`.
* `conical_ode`: the conical differential equation DLMF 14.20.1.
-/

public section

open Complex Filter Set DLMF.Hypergeometric
open scoped Topology Real

namespace DLMF.Legendre

/-- `z ∉ (-∞, 1]` implies `z ∉ (-∞, -1]`. -/
theorem one_add_mem_slitPlane_of_sub_one {z : ℂ} (hz : z - 1 ∈ slitPlane) : 1 + z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left; simp at h ⊢; linarith
  · right; simpa using h

/-- The logarithmic gauge derivative for associated P, before imposing its degree parameters. -/
theorem hasDerivAt_associatedP_form (a b c μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    HasDerivAt (fun w : ℂ =>
        exp (μ/2*(log (w+1)-log (w-1)))*regularizedGaussHypergeometric a b c ((1-w)/2))
      (μ/(1-z^2)*(exp (μ/2*(log (z+1)-log (z-1)))*regularizedGaussHypergeometric a b c ((1-z)/2))-
        a*b/2*(exp (μ/2*(log (z+1)-log (z-1)))*regularizedGaussHypergeometric (a+1) (b+1) (c+1)
            ((1-z)/2))) z := by
  have hp : z+1 ∈ slitPlane := by simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz
  have hm0 := slitPlane_ne_zero hz
  have hp0 := slitPlane_ne_zero hp
  have he := (((hasDerivAt_id z).add_const 1).clog hp).sub
    (((hasDerivAt_id z).sub_const 1).clog hz)
  have hE := (he.const_mul (μ/2)).cexp
  have hG := hasDerivAt_regularizedGaussHypergeometric_half a b c
      (one_add_mem_slitPlane_of_sub_one hz)
  refine (hE.mul hG).congr_deriv ?_
  simp only [id_eq, Pi.sub_apply]
  have hne : 1-z^2 ≠ 0 := by
    intro h
    have hfac : (z-1)*(z+1)=0 := by linear_combination -h
    exact (mul_ne_zero hm0 hp0) hfac
  field_simp
  ring

/-- DLMF 14.2.2 / 14.21.1: for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `w = P^μ_ν(z)` satisfies the
associated Legendre equation `(1-z²) w'' - 2z w' + (ν(ν+1) - μ²/(1-z²)) w = 0`. -/
@[dlmf 14.2.E2, dlmf 14.21.E1]
theorem associatedP_ode (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    (1-z^2)*iteratedDeriv 2 (associatedP ν μ) z-2*z*deriv (associatedP ν μ)
        z+(ν*(ν+1)-μ^2/(1-z^2))*associatedP ν μ z=0 := by
  have hd (w : ℂ) (hw : w-1 ∈ slitPlane) := hasDerivAt_associatedP_form (ν+1) (-ν) (1-μ) μ hw
  have hev : deriv (associatedP ν μ) =ᶠ[𝓝 z] fun w =>
      μ/(1-w^2)*(exp (μ/2*(log (w+1)-log (w-1)))*regularizedGaussHypergeometric (ν+1) (-ν)
          (1-μ) ((1-w)/2))-
        (ν+1)*(-ν)/2*(exp (μ/2*(log (w+1)-log (w-1)))*regularizedGaussHypergeometric
            (ν+1+1) (-ν+1) (1-μ+1)
            ((1-w)/2)) := by
    filter_upwards [Complex.isOpen_setOf_sub_one_mem_slitPlane.mem_nhds hz] with w hw
    exact (hd w hw).deriv
  have hm0 := slitPlane_ne_zero hz
  have hp0 := slitPlane_ne_zero (one_add_mem_slitPlane_of_sub_one hz)
  have hne : 1-z^2 ≠ 0 := by
    intro h
    have hfac : (z-1)*(1+z)=0 := by linear_combination -h
    exact (mul_ne_zero hm0 hp0) hfac
  have hq : HasDerivAt (fun w : ℂ => μ/(1-w^2)) (μ*(2*z/(1-z^2)^2)) z := by
    convert ((((hasDerivAt_pow 2 z).const_sub 1).inv hne).const_mul μ) using 1
    · funext w
      simp [div_eq_mul_inv]
    · field_simp
      ring
  have h2 := (hq.mul (hd z hz)).sub
    ((hasDerivAt_associatedP_form (ν+1+1) (-ν+1) (1-μ+1) μ hz).const_mul ((ν+1)*(-ν)/2))
  have h2' : HasDerivAt (fun w : ℂ =>
      μ/(1-w^2)*(exp (μ/2*(log (w+1)-log (w-1)))*regularizedGaussHypergeometric (ν+1) (-ν)
          (1-μ) ((1-w)/2))-
        (ν+1)*(-ν)/2*(exp (μ/2*(log (w+1)-log (w-1)))*regularizedGaussHypergeometric
            (ν+1+1) (-ν+1) (1-μ+1)
            ((1-w)/2))) _ z :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
  have hd0 : HasDerivAt (associatedP ν μ) _ z := hd z hz
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, h2'.deriv, hd0.deriv]
  have hode := regularizedGaussHypergeometric_ode (ν+1) (-ν) (1-μ)
    (mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz))
  simp only [pochhammer, ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one] at hode
  simp only [associatedP]
  rw [show ν+1+1=ν+2 by ring, show -ν+1+1=-ν+2 by ring,
    show 1-μ+1+1=1-μ+2 by ring]
  generalize exp (μ/2*(log (z+1)-log (z-1)))=A
  field_simp
  ring_nf at hode ⊢
  linear_combination (4*(1-z^2)*A)*hode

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

end DLMF.Legendre
