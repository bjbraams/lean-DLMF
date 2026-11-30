/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
public import DLMFMathlib.Analysis.ODE.Wronskian
public import DLMF.Bessel.Basic.Definitions

import DLMFMathlib.Analysis.ODE.EulerEquation
import DLMF.Bessel.Basic.Equation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Spherical radial bases at positive and zero frequency

Temme, *Special Functions* (1996), §10.2.2, pp. 261–263. The radial equation
`r² R'' + 2r R' + (k²r² - l(l+1)) R = 0` of the separated Helmholtz equation in spherical
coordinates has the fundamental pair `r^{-1/2} J_{l+1/2}(kr)`, `r^{-1/2} Y_{l+1/2}(kr)` for
`k > 0`, and `r^l`, `r^{-l-1}` for `k = 0`. The Wronskians keep the radius factor, in the form
needed by the fundamental-pair theorem of `DLMFMathlib.Analysis.ODE.Wronskian`.

## Main results

* `spherical_radial_bessel_pair`: smoothness, the radial equation and the Wronskian
  `2/(π r²)` of the Bessel pair.
* `spherical_radial_power_pair`: the same for the power pair, with Wronskian
  `-(2l + 1)/r²`.
-/

public noncomputable section
open Complex Filter Set
open scoped Topology
namespace DLMF.WaveEquation

/-- A holomorphic function has the same first derivative upon restriction to a real interval. -/
private lemma deriv_ofReal_restriction {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticAt ℂ F r) : deriv (fun x : ℝ => F x) r = deriv F (r : ℂ) :=
  hF.differentiableAt.hasDerivAt.comp_ofReal.deriv

/-- The second derivatives agree wherever the complex function is holomorphic along
the real interval. -/
private lemma iteratedDeriv_two_ofReal_restriction {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticAt ℂ F r)
    (he : ∀ᶠ x : ℝ in 𝓝 r, AnalyticAt ℂ F x) :
    iteratedDeriv 2 (fun x : ℝ => F x) r = deriv (deriv F) (r : ℂ) := by
  have h := he.mono fun _ hx => deriv_ofReal_restriction hx
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  exact (hF.deriv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq h).deriv

/-- Restricting a holomorphic function to the real axis preserves smoothness. -/
private lemma contDiffAt_ofReal_restriction {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticAt ℂ F r) : ContDiffAt ℝ 2 (fun x : ℝ => F x) r :=
  (hF.contDiffAt.restrict_scalars (𝕜 := ℝ)).comp r Complex.ofRealCLM.contDiff.contDiffAt

/-- The first two derivatives under the weighted radial change of variables. -/
private lemma radialBessel_derivatives {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (k c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (hkz : k * z ∈ slitPlane) :
    let v := fun w : ℂ => w ^ c * F (k * w)
    AnalyticAt ℂ v z ∧
    deriv v z = (c * z ^ (c - 1)) * F (k * z) + z ^ c * (k * deriv F (k * z)) ∧
    deriv (deriv v) z =
      (c * (c - 1) * z ^ (c - 1 - 1)) * F (k * z) +
      2 * (c * z ^ (c - 1)) * (k * deriv F (k * z)) +
      z ^ c * (k ^ 2 * deriv (deriv F) (k * z)) := by
  let W := fun w : ℂ => w ^ c
  let G := fun w : ℂ => F (k * w)
  let v := fun w : ℂ => W w * G w
  have hlin (w : ℂ) : HasDerivAt (fun w : ℂ => k * w) k w := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul k
  have hG (w : ℂ) (hw : k * w ∈ slitPlane) :
      HasDerivAt G (k * deriv F (k * w)) w := by
    simpa only [G, Function.comp_def, mul_comm] using
      (hF _ hw).differentiableAt.hasDerivAt.comp w (hlin w)
  have hD (w : ℂ) (hw : w ∈ slitPlane) (hkw : k * w ∈ slitPlane) :
      deriv v w = (c * w ^ (c - 1)) * F (k * w) + w ^ c * (k * deriv F (k * w)) :=
    ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.mul (hG w hkw)).deriv
  have hD' : deriv v =ᶠ[𝓝 z] fun w =>
      (c * w ^ (c - 1)) * F (k * w) + w ^ c * (k * deriv F (k * w)) := by
    have hlin' : Continuous (fun w : ℂ => k * w) := by fun_prop
    filter_upwards [isOpen_slitPlane.mem_nhds hz,
      hlin'.continuousAt (isOpen_slitPlane.mem_nhds hkz)] with w hw hw'
    exact hD w hw hw'
  have hDD : HasDerivAt (fun w : ℂ => k * deriv F (k * w))
      (k ^ 2 * deriv (deriv F) (k * z)) z := by
    have h := (((hF _ hkz).deriv.differentiableAt.hasDerivAt).comp z (hlin z)).const_mul k
    exact h.congr_deriv (by ring)
  have h1 := ((Complex.hasStrictDerivAt_cpow_const (c := c - 1) hz).hasDerivAt.const_mul c).mul
    (hG z hkz)
  have h2 := (Complex.hasStrictDerivAt_cpow_const (c := c) hz).hasDerivAt.mul hDD
  have hf2 := (h1.add h2).congr_of_eventuallyEq hD'
  exact ⟨(analyticAt_id.cpow analyticAt_const hz).mul
    ((hF _ hkz).comp (analyticAt_const.mul analyticAt_id)), hD z hz hkz,
    hf2.deriv.trans (by ring)⟩

/-- The radial change of variables turns Bessel's equation into the spherical radial equation. -/
private lemma radialBessel_equation {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F slitPlane) (l : ℕ) (k : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (hkz : k * z ∈ slitPlane)
    (hODE : (k * z) ^ 2 * deriv (deriv F) (k * z) + (k * z) * deriv F (k * z) +
      ((k * z) ^ 2 - ((l : ℂ) + 1 / 2) ^ 2) * F (k * z) = 0) :
    let v := fun w : ℂ => w ^ (-1 / 2 : ℂ) * F (k * w)
    z ^ 2 * deriv (deriv v) z + 2 * z * deriv v z +
      ((k * z) ^ 2 - (l : ℂ) * (l + 1)) * v z = 0 := by
  dsimp only
  have h := radialBessel_derivatives hF k (-1 / 2) hz hkz
  rw [h.2.1, h.2.2]
  have hz0 := slitPlane_ne_zero hz
  have hS₁ : z ^ ((-1 / 2 : ℂ) - 1) = z ^ (-1 / 2 : ℂ) / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
  have hS₂ : z ^ ((-1 / 2 : ℂ) - 1 - 1) = z ^ (-1 / 2 : ℂ) / z / z := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one, hS₁]
  rw [hS₁, hS₂]
  linear_combination (norm := skip) z ^ (-1 / 2 : ℂ) * hODE
  field_simp [hz0]
  ring

/-- The positive-frequency spherical radial Bessel pair is smooth, solves the
separated equation and has Wronskian `2/(π r²)`, Temme §10.2.2. -/
theorem spherical_radial_bessel_pair (l : ℕ) {k : ℝ} (hk : 0 < k) :
    let f : ℝ → ℂ := fun r => (r : ℂ) ^ (-1 / 2 : ℂ) *
      Complex.besselJ (l + 1 / 2) (k * r)
    let g : ℝ → ℂ := fun r => (r : ℂ) ^ (-1 / 2 : ℂ) *
      DLMF.Bessel.besselY (l + 1 / 2) (k * r)
    ContDiffOn ℝ 2 f (Ioi 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧ ∀ r : ℝ, 0 < r →
      (r : ℂ) ^ 2 * iteratedDeriv 2 f r + 2 * r * deriv f r +
        ((k * r : ℝ) ^ 2 - (l : ℂ) * (l + 1)) * f r = 0 ∧
      (r : ℂ) ^ 2 * iteratedDeriv 2 g r + 2 * r * deriv g r +
        ((k * r : ℝ) ^ 2 - (l : ℂ) * (l + 1)) * g r = 0 ∧
      ODE.wronskian f g r = 2 / (Real.pi * (r : ℂ) ^ 2) := by
  let ν : ℂ := l + 1 / 2
  let J := Complex.besselJ ν
  let Y := DLMF.Bessel.besselY ν
  let R (F : ℂ → ℂ) (z : ℂ) := z ^ (-1 / 2 : ℂ) * F ((k : ℂ) * z)
  have hJ : AnalyticOnNhd ℂ J slitPlane := fun _ hz => Complex.analyticAt_besselJ ν hz
  have hY : AnalyticOnNhd ℂ Y slitPlane := by
    apply DifferentiableOn.analyticOnNhd ?_ isOpen_slitPlane
    exact fun _ hz => (DLMF.Bessel.hasDerivAt_besselY ν hz).differentiableAt.differentiableWithinAt
  have hslit {r : ℝ} (hr : 0 < r) : (k : ℂ) * r ∈ slitPlane := by
    rw [← Complex.ofReal_mul]
    exact ofReal_mem_slitPlane.mpr (mul_pos hk hr)
  have hdata {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F slitPlane) {r : ℝ} (hr : 0 < r) :
      AnalyticAt ℂ (R F) r :=
    (radialBessel_derivatives hF k (-1 / 2) (ofReal_mem_slitPlane.mpr hr) (hslit hr)).1
  have hcont {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F slitPlane) :
      ContDiffOn ℝ 2 (fun r : ℝ => R F r) (Ioi 0) :=
    fun _ hr => (contDiffAt_ofReal_restriction (hdata hF hr)).contDiffWithinAt
  have hreal {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F slitPlane) (r : ℝ) (hr : 0 < r)
      (he : ((k : ℂ) * r) ^ 2 * iteratedDeriv 2 F ((k : ℂ) * r) +
        (k * r : ℂ) * deriv F ((k : ℂ) * r) + (((k : ℂ) * r) ^ 2 - ν ^ 2) * F ((k : ℂ) * r) =
        0) :
      (r : ℂ) ^ 2 * iteratedDeriv 2 (fun t : ℝ => R F t) r + 2 * r *
        deriv (fun t : ℝ => R F t) r + (((k * r : ℝ) ^ 2 : ℝ) - (l : ℂ) * (l + 1)) * R F r = 0 := by
    have hevent : ∀ᶠ t : ℝ in 𝓝 r, AnalyticAt ℂ (R F) t := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hdata hF ht
    rw [iteratedDeriv_two_ofReal_restriction (hdata hF hr) hevent,
      deriv_ofReal_restriction (hdata hF hr)]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
    push_cast
    exact radialBessel_equation hF l k (ofReal_mem_slitPlane.mpr hr) (hslit hr) he
  dsimp only
  refine ⟨hcont hJ, hcont hY, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · simpa only [Complex.ofReal_pow] using hreal hJ r hr (DLMF.Bessel.besselJ_ode (hslit hr))
  · simpa only [Complex.ofReal_pow] using hreal hY r hr (DLMF.Bessel.besselY_ode_all ν (hslit hr))
  · have hz : (r : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hr
    have hW := DLMF.Bessel.wronskian_besselJ_besselY ν (hslit hr)
    have hDj := (radialBessel_derivatives hJ k (-1 / 2) hz (hslit hr)).2.1
    have hDy := (radialBessel_derivatives hY k (-1 / 2) hz (hslit hr)).2.1
    change ODE.wronskian (fun t : ℝ => R J t) (fun t : ℝ => R Y t) r = _
    rw [ODE.wronskian, deriv_ofReal_restriction (hdata hJ hr),
      deriv_ofReal_restriction (hdata hY hr), hDj, hDy]
    have hr0 := slitPlane_ne_zero hz
    have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hp : (r : ℂ) ^ (-1 / 2 : ℂ) * (r : ℂ) ^ (-1 / 2 : ℂ) = (r : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hr0, show (-1 / 2 : ℂ) + -1 / 2 = -(1 : ℂ) by ring,
        Complex.cpow_neg, Complex.cpow_one]
    calc
      _ = ((r : ℂ) ^ (-1 / 2 : ℂ) * (r : ℂ) ^ (-1 / 2 : ℂ)) * k *
          (J ((k : ℂ) * r) * deriv Y ((k : ℂ) * r) -
            deriv J ((k : ℂ) * r) * Y ((k : ℂ) * r)) := by dsimp only [R]; ring
      _ = _ := by
        rw [hp, hW]
        have hp0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp

/-- At zero frequency the spherical radial basis consists of two powers,
Temme §10.2.2. Its Wronskian is nonzero at every positive
radius, including degree zero. -/
theorem spherical_radial_power_pair (l : ℕ) :
    let f : ℝ → ℂ := fun r => (r : ℂ) ^ l
    let g : ℝ → ℂ := fun r => (r : ℂ) ^ (-(l : ℂ) - 1)
    ContDiffOn ℝ 2 f (Ioi 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧ ∀ r : ℝ, 0 < r →
      (r : ℂ) ^ 2 * iteratedDeriv 2 f r + 2 * r * deriv f r -
        (l : ℂ) * (l + 1) * f r = 0 ∧
      (r : ℂ) ^ 2 * iteratedDeriv 2 g r + 2 * r * deriv g r -
        (l : ℂ) * (l + 1) * g r = 0 ∧
      ODE.wronskian f g r = -((2 : ℂ) * l + 1) / (r : ℂ) ^ 2 := by
  let a : ℂ := l
  let b : ℂ := -(l : ℂ) - 1
  let F (c : ℂ) (z : ℂ) := z ^ c
  have hA (c : ℂ) (r : ℝ) (hr : 0 < r) : AnalyticAt ℂ (F c) r :=
    analyticAt_id.cpow analyticAt_const (ofReal_mem_slitPlane.mpr hr)
  have hsmooth (c : ℂ) : ContDiffOn ℝ 2 (fun t : ℝ => F c t) (Ioi 0) :=
    fun r hr => (contDiffAt_ofReal_restriction (hA c r hr)).contDiffWithinAt
  have heuler (c d : ℂ) (r : ℝ) (hr : 0 < r) :
      (r : ℂ) ^ 2 * iteratedDeriv 2 (fun t : ℝ => F c t) r +
        (1 - c - d) * r * deriv (fun t : ℝ => F c t) r + c * d * F c r = 0 := by
    have he : ∀ᶠ t : ℝ in 𝓝 r, AnalyticAt ℂ (F c) t := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hA c t ht
    rw [iteratedDeriv_two_ofReal_restriction (hA c r hr) he,
      deriv_ofReal_restriction (hA c r hr)]
    exact Complex.euler_equation_cpow c d (ofReal_mem_slitPlane.mpr hr)
  have hW (r : ℝ) (hr : 0 < r) :
      ODE.wronskian (fun t : ℝ => F a t) (fun t : ℝ => F b t) r =
        -((2 : ℂ) * l + 1) / (r : ℂ) ^ 2 := by
    have h := Complex.wronskian_cpow a b (ofReal_mem_slitPlane.mpr hr)
    have hcoef : a + b - 1 = (-2 : ℂ) := by dsimp only [a, b]; ring
    have hdiff : b - a = -((2 : ℂ) * l + 1) := by dsimp only [a, b]; ring
    rw [hcoef, hdiff, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg] at h
    unfold ODE.wronskian
    rw [deriv_ofReal_restriction (hA a r hr), deriv_ofReal_restriction (hA b r hr),
      mul_comm (F b r)]
    simpa only [F, div_eq_mul_inv, Complex.cpow_natCast] using h
  have hcoeff : 1 - a - b = 2 := by dsimp only [a, b]; ring
  have hcoeff' : 1 - b - a = 2 := by dsimp only [a, b]; ring
  have hprod : a * b = -((l : ℂ) * (l + 1)) := by dsimp only [a, b]; ring
  have hprod' : b * a = -((l : ℂ) * (l + 1)) := by rw [mul_comm, hprod]
  have hfcast : (fun t : ℝ => (t : ℂ) ^ l) = fun t : ℝ => F a t :=
    funext fun t => (Complex.cpow_natCast (t : ℂ) l).symm
  dsimp only
  rw [hfcast]
  refine ⟨hsmooth a, hsmooth b, fun r hr => ⟨?_, ?_, hW r hr⟩⟩
  · simpa only [hcoeff, hprod, neg_mul, ← sub_eq_add_neg, F, a, Complex.cpow_natCast]
      using heuler a b r hr
  · simpa only [hcoeff', hprod', neg_mul, ← sub_eq_add_neg] using heuler b a r hr

end DLMF.WaveEquation
