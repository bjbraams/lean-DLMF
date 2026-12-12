/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import DLMF.Hypergeometric.Basic.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Legendre.Connections
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import DLMF.Hypergeometric.FurtherTransformations.LinearAndTerminating
import DLMF.Hypergeometric.Solutions.Connections
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Hypergeometric representations of Legendre functions (DLMF §14.3)

The hypergeometric representations of the Ferrers and associated Legendre functions
(DLMF §14.3).

## Main definitions

* `legendreGaussF`: the Gauss function `Γ(c) 𝐅(a, b; c; z)` on its principal cut plane
  (DLMF 14.3.3).

## Main results

* `ferrersP_nat_order_eq_hypergeometric_shifted`, `ferrersP_nat_order_eq_hypergeometric_ratio`,
  `associatedP_nat_order_eq_hypergeometric_shifted`: integer-order forms (DLMF 14.3.4, 14.3.5,
  14.3.8).
* `associatedP_neg_order_eq_hypergeometric`, `associatedP_neg_order_eq_hypergeometric_shifted`,
  `cos_mul_associatedP_neg_order_eq_hypergeometric_inv_sq`,
  `associatedP_neg_order_eq_hypergeometric_one_sub_inv_sq`, `two_sin_mul_olverQ_eq_sub_div_gamma`:
  DLMF 14.3.9, 14.3.15, 14.3.16,
  14.3.18, 14.3.20.
* `olverQ_linear_hypergeometric`: the limit form of DLMF 14.3.19 (the boundary-value form of
  DLMF 14.3.17 is `associatedP_square_hypergeometric` in
  `DLMF.Legendre.Continuation.SquareHypergeometric`).

## Implementation notes

`legendreGaussF` is the analytic continuation on the cut plane, not the totalized power series
outside its disk of convergence. With Lean's principal branches,
`associatedP_neg_order_eq_hypergeometric`
holds for all `z`, extending DLMF 14.3.9 beyond `z ∉ (-∞, 1]`. DLMF 14.3.17 is stated as a
boundary-value limit onto the cut of the hypergeometric function, and DLMF 14.3.19 as a limit
in the degree that covers the removable singularities of the gamma prefactor.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

/-- Classical Gauss function on its principal cut plane at regular c. This is a
continuation, not the totalized power series outside its convergence disk. -/
@[expose,
  dlmf 14.3.E3]
def legendreGaussF (a b c z : ℂ) : ℂ :=
  Gamma c*regularizedGaussHypergeometric a b c z

/-- The defining equation of `legendreGaussF`. -/
theorem legendreGaussF_def (a b c z : ℂ) :
    legendreGaussF a b c z = Gamma c*regularizedGaussHypergeometric a b c z := rfl

/-- DLMF normalization; the unit-disk agreement is already
`DLMF.Hypergeometric.ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric`. -/
@[dlmf 14.3.E3]
theorem legendreGaussF_normalization {a b c z : ℂ} (hc : ∀ n : ℕ, c ≠ -n) :
    regularizedGaussHypergeometric a b c z=legendreGaussF a b c z/Gamma c := by
  have hG := Gamma_ne_zero hc
  simp [legendreGaussF, hG]

/-- Pochhammer products supply the limiting gamma quotient at exceptional degrees. -/
@[dlmf 14.3.E4]
theorem ferrersP_nat_order_eq_hypergeometric_shifted (ν : ℂ) (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    :
    ferrersP ν m x=(-1)^m*pochhammer (ν-m+1)
        (2*m)/2^m*(1-x^2:ℂ)^((m:ℂ)/2)*regularizedGaussHypergeometric (ν+m+1)
        (m-ν) (m+1) ((1-x)/2) := by
  rcases m with _ | k
  · simp [ferrersP, pochhammer_zero]
  have hw := mem_cutPlane_of_one_add
      (show 1+(x:ℂ) ∈ slitPlane from Or.inl (by simp; linarith [hx.1]))
  unfold ferrersP
  rw [show 1-((k+1:ℕ):ℂ) = -(k:ℂ) by push_cast; ring,
                                       regularizedGaussHypergeometric_neg_nat _ _ _ hw,
    show ν+1+k+1 = ν+((k+1:ℕ):ℂ)+1 by push_cast; ring,
    show -ν+k+1 = ((k+1:ℕ):ℂ)-ν by push_cast; ring,
    show (k:ℂ)+2 = ((k+1:ℕ):ℂ)+1 by push_cast; ring, pochhammer_mul_pochhammer_neg]
  linear_combination ((-1)^(k+1) * pochhammer (ν-((k+1:ℕ):ℂ)+1) (2*(k+1)) *
    regularizedGaussHypergeometric (ν+((k+1:ℕ):ℂ)+1) (((k+1:ℕ):ℂ)-ν) (((k+1:ℕ):ℂ)+1) ((1-x)/2)) *
    ferrers_gauge_nat (k+1) hx

/-- Pochhammer products supply the limiting gamma quotient at exceptional degrees. -/
@[dlmf 14.3.E5]
theorem ferrersP_nat_order_eq_hypergeometric_ratio (ν : ℂ) (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ν m x=(-1)^m*pochhammer (ν-m+1)
        (2*m)*((1-x)/(1+x):ℂ)^((m:ℂ)/2)*regularizedGaussHypergeometric (ν+1) (-ν)
        (m+1) ((1-x)/2) := by
  rcases m with _ | k
  · simp [ferrersP, pochhammer_zero]
  have hw := mem_cutPlane_of_one_add
      (show 1+(x:ℂ) ∈ slitPlane from Or.inl (by simp; linarith [hx.1]))
  have hr : 0 ≤ (1+x)/(1-x) := div_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  have e : ((1-x)/(1+x):ℂ) = ((((1+x)/(1-x):ℝ):ℂ))⁻¹ := by push_cast; rw [inv_div]
  unfold ferrersP
  rw [regularizedGaussHypergeometric_legendre_neg_nat ν k hw, e, inv_cpow_ofReal_nonneg hr,
      pochhammer_mul_pochhammer_neg,
    ← cpow_neg, show -(((k+1:ℕ):ℂ)/2) = -((k+1:ℕ):ℂ)/2 by ring, ← ferrers_gauge_neg_nat (k+1) hx]
  ring

/-- Pochhammer products supply the limiting gamma quotient at exceptional degrees. -/
@[dlmf 14.3.E8]
theorem associatedP_nat_order_eq_hypergeometric_shifted (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z-1 ∈
    slitPlane) :
    associatedP ν m z=pochhammer (ν-m+1) (2*m)/2^m*legendreBranchPower m
        z*regularizedGaussHypergeometric (ν+m+1)
        (m-ν) (m+1) ((1-z)/2) := by
  rcases m with _ | k
  · simp [associatedP, legendreBranchPower, pochhammer_zero]
  have hw := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz)
  have hg := associated_gauge_nat (k+1) hz
  unfold associatedP
  rw [show 1-((k+1:ℕ):ℂ) = -(k:ℂ) by push_cast; ring,
                                       regularizedGaussHypergeometric_neg_nat _ _ _ hw,
    show ν+1+k+1 = ν+((k+1:ℕ):ℂ)+1 by push_cast; ring,
    show -ν+k+1 = ((k+1:ℕ):ℂ)-ν by push_cast; ring,
    show (k:ℂ)+2 = ((k+1:ℕ):ℂ)+1 by push_cast; ring, pochhammer_mul_pochhammer_neg]
  linear_combination (pochhammer (ν-((k+1:ℕ):ℂ)+1) (2*(k+1)) *
    regularizedGaussHypergeometric (ν+((k+1:ℕ):ℂ)+1) (((k+1:ℕ):ℂ)-ν) (((k+1:ℕ):ℂ)+1) ((1-z)/2)) * hg

/-- DLMF 14.3.9: `P^{-μ}_ν(z) = ((z-1)/(z+1))^{μ/2} 𝐅(ν+1, -ν; μ+1; (1-z)/2)`, with principal
branches. DLMF assumes `z ∉ (-∞, 1]`; with Lean's principal branches the identity holds for all
`z`, which extends DLMF via Lean's conventions. -/
@[dlmf 14.3.E9]
theorem associatedP_neg_order_eq_hypergeometric (ν μ : ℂ) {z : ℂ} :
    associatedP ν (-μ) z=exp (μ/2*(log (z-1)-log (z+1)))*regularizedGaussHypergeometric
        (ν+1) (-ν) (μ+1)
        ((1-z)/2) := by
  unfold associatedP
  rw [show 1-(-μ) = μ+1 by ring,
    show -μ/2*(log (z+1)-log (z-1)) = μ/2*(log (z-1)-log (z+1)) by ring]

/-- DLMF 14.3.15: for `z ∉ (-∞, 1]`, `P^{-μ}_ν(z) = 2^{-μ} (z²-1)^{μ/2} 𝐅(μ-ν, ν+μ+1; μ+1;
(1-z)/2)`. -/
@[dlmf 14.3.E15]
theorem associatedP_neg_order_eq_hypergeometric_shifted (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    associatedP ν (-μ) z=2^(-μ)*legendreBranchPower μ z*regularizedGaussHypergeometric
        (μ-ν) (ν+μ+1) (μ+1)
        ((1-z)/2) := by
  exact associatedP_neg_euler ν μ hz

/-- DLMF 14.3.16: for `z ∉ (-∞, 1]`, `cos(νπ) P^{-μ}_ν(z) = 2^ν π^{1/2} z^{ν-μ}
(z²-1)^{μ/2}/Γ(ν+μ+1) 𝐅((μ-ν)/2, (μ-ν+1)/2; 1/2-ν; 1/z²) - π^{1/2} (z²-1)^{μ/2}/(2^{ν+1} Γ(μ-ν)
z^{ν+μ+1}) 𝐅((ν+μ+2)/2, (ν+μ+1)/2; ν+3/2; 1/z²)`. -/
@[dlmf 14.3.E16]
theorem cos_mul_associatedP_neg_order_eq_hypergeometric_inv_sq (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈
    slitPlane) :
    cos (ν*π)*associatedP ν (-μ) z=2^ν*Real.sqrt π*z^(ν-μ)*legendreBranchPower μ z/Gamma
        (ν+μ+1)*regularizedGaussHypergeometric ((μ-ν)/2) ((μ-ν+1)/2) (1/2-ν) (1/z^2)-Real.sqrt
        π*legendreBranchPower μ
            z/(2^(ν+1)*Gamma (μ-ν)*z^(ν+μ+1))*regularizedGaussHypergeometric ((ν+μ+2)/2)
        ((ν+μ+1)/2) (ν+3/2) (1/z^2) := by
  set D : Set ℂ := {z : ℂ | z-1 ∈ slitPlane} with hD
  have hDo : IsOpen D := isOpen_slitPlane.preimage (continuous_sub_right 1)
  have hDc : IsPreconnected D := by
    have : D = (fun w => w+1) '' slitPlane := by
      ext w; simp only [hD, mem_image]
      show w - 1 ∈ slitPlane ↔ _
      exact ⟨fun h => ⟨w-1, h, by ring⟩, fun ⟨u, hu, e⟩ => by rw [← e]; simpa using hu⟩
    rw [this]
    exact (StarConvex.isPathConnected starConvex_one_slitPlane
        (Or.inl (by simp))).isConnected.isPreconnected.image _
        (by fun_prop : Continuous fun w : ℂ => w+1).continuousOn
  have hmem : ∀ w ∈ D, w + 1 ∈ slitPlane ∧ w - 1 ∈ slitPlane ∧ w ∈ slitPlane ∧
      (1-w)/2 ∈ cutPlane ∧ 1/w^2 ∈ cutPlane := by
    intro w hw
    have h2 : w - 1 ∈ slitPlane := hw
    have h1 : w + 1 ∈ slitPlane := by
      have := one_add_mem_slitPlane_of_sub_one h2; rwa [add_comm] at this
    have h3 : w ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h2 ⊢
      rcases h2 with h | h
      · left; simp at h; linarith
      · right; simpa using h
    exact ⟨h1, h2, h3, mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one h2),
      one_sub_recip_sq_mem_slitPlane_of_sub_one h2⟩
  have hf : AnalyticOnNhd ℂ (fun z => cos (ν*π)*associatedP ν (-μ) z) D := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hDo
    obtain ⟨h1, h2, -, h4, -⟩ := hmem w hw
    unfold associatedP
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  have hg : AnalyticOnNhd ℂ
      (fun z => 2^ν*Real.sqrt π*z^(ν-μ)*legendreBranchPower μ z/Gamma
          (ν+μ+1)*regularizedGaussHypergeometric
      ((μ-ν)/2) ((μ-ν+1)/2) (1/2-ν) (1/z^2)-Real.sqrt π*legendreBranchPower μ
      z/(2^(ν+1)*Gamma (μ-ν)*z^(ν+μ+1))*regularizedGaussHypergeometric ((ν+μ+2)/2)
          ((ν+μ+1)/2) (ν+3/2)
      (1/z^2)) D := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hDo
    obtain ⟨h1, h2, h3, -, h5⟩ := hmem w hw
    have h0 : w ^ 2 ≠ 0 := pow_ne_zero 2 (slitPlane_ne_zero h3)
    have h6 : w ^ (ν+μ+1) ≠ 0 := by rw [cpow_def_of_ne_zero (slitPlane_ne_zero h3)];
                                    exact exp_ne_zero _
    unfold legendreBranchPower
    simp only [div_eq_mul_inv, mul_inv]
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := first | assumption | simpa [div_eq_mul_inv] using h5)
  have hreal : ∀ t : ℝ, t ∈ Ioo (1:ℝ) 2 → cos (ν*π)*associatedP ν (-μ) t =
      2^ν*Real.sqrt π*(t:ℂ)^(ν-μ)*legendreBranchPower μ t/Gamma
          (ν+μ+1)*regularizedGaussHypergeometric ((μ-ν)/2)
      ((μ-ν+1)/2) (1/2-ν) (1/(t:ℂ)^2)-Real.sqrt π*legendreBranchPower μ
      t/(2^(ν+1)*Gamma (μ-ν)*(t:ℂ)^(ν+μ+1))*regularizedGaussHypergeometric ((ν+μ+2)/2)
          ((ν+μ+1)/2) (ν+3/2)
      (1/(t:ℂ)^2) := by
    intro t ht
    have htp : (0:ℝ) < t := by linarith [ht.1]
    have ht0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr htp.ne'
    have hz1 : (t:ℂ) - 1 ∈ slitPlane := Or.inl (by simp; linarith [ht.1])
    rw [associatedP_neg_eq_quadratic ν μ hz1 (by simpa using htp)]
    have hinv : 1/(t:ℂ)^2 = ((1/t^2:ℝ):ℂ) := by push_cast; ring
    have hlt : 1/t^2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith [ht.1]
    have hpos : 0 < 1/t^2 := by positivity
    have hw : ‖1-1/(t:ℂ)^2‖ < 1 := by
      rw [hinv, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have h1w : ‖1-(1-1/(t:ℂ)^2)‖ < 1 := by
      rw [sub_sub_cancel, hinv, norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hc := regularized_connection_one_sub ((μ-ν)/2) ((μ-ν+1)/2) (μ+1) hw h1w
    rw [← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hw,
      ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ h1w,
      ← regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ h1w,
          sub_sub_cancel,
      show μ+1-(μ-ν)/2-(μ-ν+1)/2 = ν+1/2 by ring, show ν+1/2+1 = ν+3/2 by ring,
      show (μ-ν)/2+(μ-ν+1)/2-(μ+1)+1 = 1/2-ν by ring,
      show μ+1-(μ-ν)/2 = (ν+μ+2)/2 by ring, show μ+1-(μ-ν+1)/2 = (ν+μ+1)/2 by ring,
      show (π:ℂ)*(ν+1/2) = ν*π + π/2 by ring, Complex.sin_add_pi_div_two] at hc
    have hd1 := Complex.Gamma_mul_Gamma_add_half ((ν+μ+1)/2)
    rw [show (ν+μ+1)/2+1/2 = (ν+μ+2)/2 by ring, show 1-2*((ν+μ+1)/2) = -ν-μ by ring,
      show 2*((ν+μ+1)/2) = ν+μ+1 by ring] at hd1
    have hd2 := Complex.Gamma_mul_Gamma_add_half ((μ-ν)/2)
    rw [show (μ-ν)/2+1/2 = (μ-ν+1)/2 by ring, show 1-2*((μ-ν)/2) = 1-μ+ν by ring,
      show 2*((μ-ν)/2) = μ-ν by ring] at hd2
    rw [mul_comm (Gamma ((ν+μ+2)/2)), hd1, hd2] at hc
    have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    set s : ℂ := ((Real.sqrt π:ℝ):ℂ) with hs
    have hs0 : s ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hss : s*s = π := by rw [hs, ← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have f2 : (π:ℂ)*s⁻¹ = s := by rw [← hss]; field_simp
    have h2 : (2:ℂ) ≠ 0 := two_ne_zero
    have f1 : (2:ℂ)^(-μ)*((2:ℂ)^(-ν-μ))⁻¹ = 2^ν := by
      rw [← cpow_neg, ← cpow_add _ _ h2]; ring_nf
    have f3 : (2:ℂ)^(-μ)*((2:ℂ)^(1-μ+ν))⁻¹ = ((2:ℂ)^(ν+1))⁻¹ := by
      rw [← cpow_neg, ← cpow_neg, ← cpow_add _ _ h2]; ring_nf
    have f4 : (t:ℂ)^(ν-μ)*(1/(t:ℂ)^2)^(ν+1/2) = ((t:ℂ)^(ν+μ+1))⁻¹ := by
      have hl : log (1/(t:ℂ)^2) = -2*log (t:ℂ) := by
        rw [hinv, ← ofReal_log hpos.le, ← ofReal_log htp.le,
            Real.log_div one_ne_zero (by positivity),
          Real.log_one, Real.log_pow]; push_cast; ring
      have h10 : 1/(t:ℂ)^2 ≠ 0 := by simp [ht0]
      rw [cpow_def_of_ne_zero ht0, cpow_def_of_ne_zero h10, cpow_def_of_ne_zero ht0, hl, ← exp_add,
        ← exp_neg]
      congr 1; ring
    have hmain : cos (ν*π) *
        regularizedGaussHypergeometric ((μ-ν)/2) ((μ-ν+1)/2) (μ+1) (1-1/(t:ℂ)^2) =
        π * (regularizedGaussHypergeometric ((μ-ν)/2) ((μ-ν+1)/2) (1/2-ν) (1/(t:ℂ)^2) /
            (Gamma (ν+μ+1)*2^(-ν-μ)*s) -
          (1/(t:ℂ)^2)^(ν+1/2) / (Gamma (μ-ν)*2^(1-μ+ν)*s) *
            regularizedGaussHypergeometric ((ν+μ+2)/2) ((ν+μ+1)/2) (ν+3/2) (1/(t:ℂ)^2)) := by
      rw [← hc]; field_simp
    set T := (t:ℂ)^(ν-μ)
    set Y := (1/(t:ℂ)^2)^(ν+1/2)
    set BP := legendreBranchPower μ t
    set F1 := regularizedGaussHypergeometric ((μ-ν)/2) ((μ-ν+1)/2) (1/2-ν) (1/(t:ℂ)^2)
    set F2 := regularizedGaussHypergeometric ((ν+μ+2)/2) ((ν+μ+1)/2) (ν+3/2) (1/(t:ℂ)^2)
    set K1 := T*BP*F1*(Gamma (ν+μ+1))⁻¹
    set K2 := BP*F2*(Gamma (μ-ν))⁻¹
    linear_combination ((2:ℂ)^(-μ)*T*BP) * hmain + K1*(π*s⁻¹)*f1 + K1*2^ν*f2
      - K2*(π*s⁻¹)*(T*Y)*f3 - K2*((2:ℂ)^(ν+1))⁻¹*(T*Y)*f2 - K2*((2:ℂ)^(ν+1))⁻¹*s*f4
  have hfreq : ∃ᶠ w in 𝓝[≠] ((3/2:ℝ):ℂ), cos (ν*π)*associatedP ν (-μ) w =
      2^ν*Real.sqrt π*w^(ν-μ)*legendreBranchPower μ w/Gamma
          (ν+μ+1)*regularizedGaussHypergeometric ((μ-ν)/2)
      ((μ-ν+1)/2) (1/2-ν) (1/w^2)-Real.sqrt π*legendreBranchPower μ
      w/(2^(ν+1)*Gamma (μ-ν)*w^(ν+μ+1))*regularizedGaussHypergeometric ((ν+μ+2)/2) ((ν+μ+1)/2)
      (ν+3/2) (1/w^2) := by
    have hT : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (3/2:ℝ)) (𝓝[≠] ((3/2:ℝ):ℂ)) :=
      (continuous_ofReal.tendsto _).inf (tendsto_principal_principal.mpr fun t ht =>
        fun h => ht (ofReal_injective h))
    apply hT.frequently
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (3/2:ℝ), cos (ν*π)*associatedP ν (-μ) t =
        2^ν*Real.sqrt π*(t:ℂ)^(ν-μ)*legendreBranchPower μ t/Gamma
            (ν+μ+1)*regularizedGaussHypergeometric
        ((μ-ν)/2) ((μ-ν+1)/2) (1/2-ν) (1/(t:ℂ)^2)-Real.sqrt π*legendreBranchPower μ
        t/(2^(ν+1)*Gamma (μ-ν)*(t:ℂ)^(ν+μ+1))*regularizedGaussHypergeometric ((ν+μ+2)/2)
            ((ν+μ+1)/2) (ν+3/2)
        (1/(t:ℂ)^2) := by
      apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [Ioo_mem_nhds (by norm_num : (1:ℝ) < 3/2) (by norm_num : (3/2:ℝ) < 2)]
        with t ht using hreal t ht
    exact hev.frequently
  have h32 : ((3/2:ℝ):ℂ) ∈ D := Or.inl (by simp; norm_num)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hDc h32 hfreq hz

/-- DLMF 14.3.18: for `Re z > 0` off the cut, `P^{-μ}_ν(z) = 2^{-μ} z^{ν-μ} (z²-1)^{μ/2} 𝐅((μ-ν)/2,
(μ-ν+1)/2; μ+1; 1-1/z²)`. -/
@[dlmf 14.3.E18]
theorem associatedP_neg_order_eq_hypergeometric_one_sub_inv_sq (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈
    slitPlane) (hre : 0 < z.re) :
    associatedP ν (-μ) z=2^(-μ)*z^(ν-μ)*legendreBranchPower μ
        z*regularizedGaussHypergeometric ((μ-ν)/2)
        ((μ-ν+1)/2) (μ+1) (1-1/z^2) := by
  exact associatedP_neg_eq_quadratic ν μ hz hre

/-- DLMF 14.3.20: for `z ∉ (-∞, 1]`, `(2 sin(μπ)/π) 𝑸^μ_ν(z) = P^μ_ν(z)/Γ(ν+μ+1) -
P^{-μ}_ν(z)/Γ(ν-μ+1)`. -/
@[dlmf 14.3.E20]
theorem two_sin_mul_olverQ_eq_sub_div_gamma (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    2*sin (μ*π)/π*olverQ ν μ z=associatedP ν μ z/Gamma (ν+μ+1)-associatedP ν (-μ)
        z/Gamma (ν-μ+1) := by
  exact olverQ_connection ν μ hz

/-- DLMF 14.3.19 on the real half-line `t > 3`, where `2/(1-t)` lies in the unit disk. -/
private lemma olverQ_linear_real {v : ℂ} (μ : ℂ) (hv : ∀ k : ℕ, 2*v+2 ≠ -k) {t : ℝ}
    (ht : 3 < t) :
    2^v*Gamma (v+1)*exp (μ/2*log ((t:ℂ)+1)-(μ/2+v+1)*log ((t:ℂ)-1))*
        regularizedGaussHypergeometric (v+1) (v+μ+1) (2*v+2) (2/(1-(t:ℂ))) = olverQ v μ t := by
  have ht0 : (0:ℝ) < t := by linarith
  have ht1 : (0:ℝ) < t-1 := by linarith
  have htp : (0:ℝ) < t+1 := by linarith
  set w : ℂ := 2/(1-(t:ℂ)) with hwdef
  have h1t : (1:ℂ)-t ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith)
  have hwr : w = ((2/(1-t):ℝ):ℂ) := by rw [hwdef]; push_cast; rfl
  have hw : ‖w‖ < 1 := by
    rw [hwr, norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · rw [lt_div_iff_of_neg (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
  have hwc : w ∈ cutPlane := by
    rw [mem_cutPlane, hwr, ← ofReal_one, ← ofReal_sub]
    exact Or.inl (by
      simp only [ofReal_re]
      have : 2/(1-t) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
      linarith)
  have hc2 : ∀ k : ℕ, 2*(v+1) ≠ -k := fun k h => hv k (by linear_combination h)
  have hc3 : ∀ k : ℕ, (v+1)+1/2 ≠ -k := fun k h =>
    hv (2*k+1) (by push_cast; linear_combination 2*h)
  have hq := quadratic_double_denominator (a := v+μ+1) hc2 hc3 hw
  have hw1 : 1 - w/2 = ((t/(t-1):ℝ):ℂ) := by
    rw [hwdef]; push_cast
    have : (t:ℂ)-1 ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr ht1.ne'
    field_simp; ring
  have hw2 : (w/(2-w))^2 = 1/(t:ℂ)^2 := by
    rw [hwdef]
    have : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have h2 : 2 - 2/(1-(t:ℂ)) = -2*t/(1-t) := by field_simp; ring
    rw [h2]; field_simp
  have hz2 : ‖1/(t:ℂ)^2‖ < 1 := by
    rw [show (1:ℂ)/(t:ℂ)^2 = ((1/t^2:ℝ):ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith
  have hzc : 1/(t:ℂ)^2 ∈ cutPlane := by
    rw [mem_cutPlane, show (1:ℂ)/(t:ℂ)^2 = ((1/t^2:ℝ):ℂ) by push_cast; rfl, ← ofReal_one,
      ← ofReal_sub]
    refine Or.inl ?_
    simp only [ofReal_re]
    have : 1/t^2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have e1 := ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric (a := v+μ+1)
      (b := v+1) hc2 hw
  have e2 := ordinaryHypergeometric_eq_Gamma_mul_regularizedGaussHypergeometric (a := (v+μ+1)/2)
    (b := (v+μ+1+1)/2) hc3 hz2
  rw [hq, hw1, hw2, e2] at e1
  rw [regularizedGaussHypergeometric_symm _ _ _ hwc]
  unfold olverQ
  rw [regularizedGaussHypergeometric_symm _ _ _ hzc, show (v+μ+2)/2 = (v+μ+1+1)/2 by ring,
    show v+3/2 = v+1+1/2 by ring, show 2*v+2 = 2*(v+1) by ring]
  -- Gamma duplication
  have hdup := Complex.Gamma_mul_Gamma_add_half (v+1)
  have hG2 : Gamma (2*(v+1)) ≠ 0 := Gamma_ne_zero hc2
  have hG3 : Gamma (v+1+1/2) ≠ 0 := Gamma_ne_zero hc3
  -- powers of two
  have h2 : (2:ℂ) ≠ 0 := two_ne_zero
  have p1 : (2:ℂ)^(v+1) = 2^v*2 := by rw [cpow_add _ _ h2, cpow_one]
  have p2 : (2:ℂ)^(1-2*(v+1)) * (2*((2:ℂ)^v)^2) = 1 := by
    rw [← cpow_nat_mul, show (2:ℂ) * 2^(((2:ℕ):ℂ)*v) = 2^(1+((2:ℕ):ℂ)*v) by
      rw [cpow_add _ _ h2, cpow_one], ← cpow_add _ _ h2]
    push_cast; ring_nf; exact cpow_zero 2
  -- logarithms of the real points
  set a : ℂ := log (t:ℂ) with ha
  set b : ℂ := log ((t:ℂ)-1)
  set c : ℂ := log ((t:ℂ)+1)
  have hlog : log ((t/(t-1):ℝ):ℂ) = a - b := by
    rw [← ofReal_log (by positivity), Real.log_div ht0.ne' ht1.ne', ofReal_sub,
      ofReal_log ht0.le, ofReal_log ht1.le]
    push_cast; rfl
  have hpow1 : ((t/(t-1):ℝ):ℂ)^(-(v+μ+1)) = exp (-(v+μ+1)*(a-b)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)), hlog]; ring_nf
  have hpow2 : (t:ℂ)^(v+μ+1) = exp ((v+μ+1)*a) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht0.ne'), ha]; ring_nf
  have hBP : legendreBranchPower μ t = exp (μ/2*(b+c)) := rfl
  have hE : exp (μ/2*c-(μ/2+v+1)*b) * exp (-(v+μ+1)*(a-b)) * exp ((v+μ+1)*a) =
      exp (μ/2*(b+c)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [hpow2, hBP, p1]
  rw [← hE]
  set X := exp (μ/2*c-(μ/2+v+1)*b)
  set Y := exp (-(v+μ+1)*(a-b))
  set Z := exp ((v+μ+1)*a)
  have hZ : Z ≠ 0 := exp_ne_zero _
  rw [hpow1] at e1
  set F1 := regularizedGaussHypergeometric (v+μ+1) (v+1) (2*(v+1)) w
  set F2 := regularizedGaussHypergeometric ((v+μ+1)/2) ((v+μ+1+1)/2) (v+1+1/2) (1/(t:ℂ)^2)
  set s : ℂ := ((Real.sqrt π:ℝ):ℂ)
  set P := (2:ℂ)^v
  have hP : P ≠ 0 := by simp [P, cpow_def_of_ne_zero h2, exp_ne_zero]
  have hF1 : F1 = Y * Gamma (v+1+1/2) * F2 / Gamma (2*(v+1)) := by
    rw [eq_div_iff hG2]; linear_combination -e1
  rw [hF1]
  have hq2 : (2:ℂ)^(1-2*(v+1)) = 1/(2*P^2) := eq_one_div_of_mul_eq_one_left p2
  calc P*Gamma (v+1)*X*(Y*Gamma (v+1+1/2)*F2/Gamma (2*(v+1)))
      = P*X*Y*F2*((Gamma (v+1)*Gamma (v+1+1/2))/Gamma (2*(v+1))) := by ring
    _ = P*X*Y*F2*(2^(1-2*(v+1))*s) := by rw [hdup]; field_simp
    _ = _ := by rw [hq2]; field_simp

/-- `2/(1-z)` lies in the cut plane when `z ∉ (-∞, 1]`. -/
lemma two_div_one_sub_mem_cutPlane {z : ℂ} (hz : z-1 ∈ slitPlane) :
    2/(1-z) ∈ cutPlane := by
  have h1 : 1 - z ≠ 0 := by
    intro h; rw [show z = 1 by linear_combination -h] at hz; simp at hz
  rw [mem_cutPlane, one_sub_div h1, show 1 - z - 2 = -(z+1) by ring,
    show 1 - z = -(z-1) by ring, neg_div_neg_eq]
  rw [mem_slitPlane_iff] at hz ⊢
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set q := (z+1)/(z-1) with hq
  have hz1 : z - 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have hqz : z + 1 = q*(z-1) := by rw [hq]; field_simp
  have e1 := congrArg re hqz
  have e2 := congrArg im hqz
  simp only [add_re, one_re, mul_re, sub_re, add_im, one_im, mul_im, sub_im, him, zero_mul,
    sub_zero, add_zero] at e1 e2
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hz
  have hzi : z.im = 0 := by nlinarith
  rcases hz with h | h
  · nlinarith
  · exact h hzi

/-- DLMF 14.3.19 for fixed degree `v` with `2v+2` not a pole of the Gamma function. -/
lemma olverQ_linear_eq {v : ℂ} (μ : ℂ) (hv : ∀ k : ℕ, 2*v+2 ≠ -k) {z : ℂ}
    (hz : z-1 ∈ slitPlane) :
    2^v*Gamma (v+1)*exp (μ/2*log (z+1)-(μ/2+v+1)*log (z-1))*
        regularizedGaussHypergeometric (v+1) (v+μ+1) (2*v+2) (2/(1-z)) = olverQ v μ z := by
  set D : Set ℂ := {z : ℂ | z-1 ∈ slitPlane} with hD
  have hDo : IsOpen D := isOpen_slitPlane.preimage (continuous_sub_right 1)
  have hDc : IsPreconnected D := by
    have : D = (fun w => w+1) '' slitPlane := by
      ext w; simp only [hD, mem_image]
      show w - 1 ∈ slitPlane ↔ _
      exact ⟨fun h => ⟨w-1, h, by ring⟩, fun ⟨u, hu, e⟩ => by rw [← e]; simpa using hu⟩
    rw [this]
    exact (StarConvex.isPathConnected starConvex_one_slitPlane
        (Or.inl (by simp))).isConnected.isPreconnected.image _
        (by fun_prop : Continuous fun w : ℂ => w+1).continuousOn
  have hmem : ∀ w ∈ D, w + 1 ∈ slitPlane ∧ w - 1 ∈ slitPlane ∧ w ∈ slitPlane ∧
      2/(1-w) ∈ cutPlane ∧ 1/w^2 ∈ cutPlane ∧ 1 - w ≠ 0 := by
    intro w hw
    have h2 : w - 1 ∈ slitPlane := hw
    have h1 : w + 1 ∈ slitPlane := by
      have := one_add_mem_slitPlane_of_sub_one h2; rwa [add_comm] at this
    have h3 : w ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h2 ⊢
      rcases h2 with h | h
      · left; simp at h; linarith
      · right; simpa using h
    have h6 : 1 - w ≠ 0 := by
      intro h; rw [show w = 1 by linear_combination -h] at h2; simp at h2
    exact ⟨h1, h2, h3, two_div_one_sub_mem_cutPlane h2,
      one_sub_recip_sq_mem_slitPlane_of_sub_one h2, h6⟩
  have hf : AnalyticOnNhd ℂ (fun z => 2^v*Gamma (v+1)*exp (μ/2*log (z+1)-(μ/2+v+1)*log (z-1))*
      regularizedGaussHypergeometric (v+1) (v+μ+1) (2*v+2) (2/(1-z))) D := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hDo
    obtain ⟨h1, h2, -, h4, -, h6⟩ := hmem w hw
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  have hg : AnalyticOnNhd ℂ (fun z => olverQ v μ z) D := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hDo
    obtain ⟨h1, h2, h3, -, h5, -⟩ := hmem w hw
    have h0 : w ^ 2 ≠ 0 := pow_ne_zero 2 (slitPlane_ne_zero h3)
    have h6 : w ^ (v+μ+1) ≠ 0 := by
      rw [cpow_def_of_ne_zero (slitPlane_ne_zero h3)]; exact exp_ne_zero _
    have h7 : (2:ℂ) ^ (v+1) ≠ 0 := by
      rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
    unfold olverQ legendreBranchPower
    simp only [div_eq_mul_inv, mul_inv]
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := first | assumption | simpa [div_eq_mul_inv] using h5)
  have hfreq : ∃ᶠ w in 𝓝[≠] ((7/2:ℝ):ℂ),
      2^v*Gamma (v+1)*exp (μ/2*log (w+1)-(μ/2+v+1)*log (w-1))*
        regularizedGaussHypergeometric (v+1) (v+μ+1) (2*v+2) (2/(1-w)) = olverQ v μ w := by
    have hT : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (7/2:ℝ)) (𝓝[≠] ((7/2:ℝ):ℂ)) :=
      (continuous_ofReal.tendsto _).inf (tendsto_principal_principal.mpr fun t ht =>
        fun h => ht (ofReal_injective h))
    apply hT.frequently
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (7/2:ℝ),
        2^v*Gamma (v+1)*exp (μ/2*log ((t:ℂ)+1)-(μ/2+v+1)*log ((t:ℂ)-1))*
          regularizedGaussHypergeometric (v+1) (v+μ+1) (2*v+2) (2/(1-(t:ℂ))) = olverQ v μ t := by
      apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [Ioi_mem_nhds (by norm_num : (3:ℝ) < 7/2)] with t ht
      exact olverQ_linear_real μ hv ht
    exact hev.frequently
  have h72 : ((7/2:ℝ):ℂ) ∈ D := Or.inl (by simp; norm_num)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hDc h72 hfreq hz

/-- Parameter limit includes the removable singularities of the gamma-prefactored representation. -/
@[dlmf 14.3.E19]
theorem olverQ_linear_hypergeometric (ν μ : ℂ) {z : ℂ} (hz : z-1 ∈ slitPlane) :
    Tendsto (fun v : ℂ =>
        2^v*Gamma (v+1)*exp (μ/2*log (z+1)-(μ/2+v+1)*log
            (z-1))*regularizedGaussHypergeometric (v+1) (v+μ+1)
        (2*v+2) (2/(1-z))) (𝓝[≠] ν) (𝓝 (olverQ ν μ z)) := by
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [mem_slitPlane_iff] at hz; norm_num at hz
  have hzc : 1/z^2 ∈ cutPlane := one_sub_recip_sq_mem_slitPlane_of_sub_one hz
  -- the degrees with `2v+2` a pole are isolated
  have hev : ∀ᶠ v : ℂ in 𝓝[≠] ν, ∀ k : ℕ, 2*v+2 ≠ -(k:ℂ) := by
    set f : ℂ → ℂ := fun v => (Gamma (2*v+2))⁻¹ with hfdef
    have hfa : AnalyticOnNhd ℂ f univ := fun v _ =>
      (Complex.differentiable_one_div_Gamma.comp (by fun_prop :
        Differentiable ℂ fun v : ℂ => 2*v+2)).analyticAt v
    rcases (hfa ν trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h0 := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        trivial h (mem_univ (-1/2 : ℂ))
      simp [hfdef] at h0
      norm_num at h0
    · filter_upwards [h] with v hv k hk
      apply hv
      simp only [hfdef, hk, Complex.Gamma_neg_nat_eq_zero, inv_zero]
  have hcont : ContinuousAt (fun v => olverQ v μ z) ν := by
    have hF : Continuous
        (fun v : ℂ => regularizedGaussHypergeometric ((v+μ+2)/2) ((v+μ+1)/2) (v+3/2)
        (1/z^2)) :=
      (differentiable_regularizedGaussHypergeometric_comp (by fun_prop) (by fun_prop) (by fun_prop)
        hzc).continuous
    have h6 : z ^ (ν+μ+1) ≠ 0 := by
      rw [cpow_def_of_ne_zero hz0]; exact exp_ne_zero _
    have h7 : (2:ℂ) ^ (ν+1) ≠ 0 := by
      rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
    unfold olverQ
    refine ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ (mul_ne_zero h7 h6))
      hF.continuousAt
    refine ContinuousAt.mul ?_ ?_
    · exact (continuousAt_const_cpow two_ne_zero).comp (by fun_prop)
    · exact (continuousAt_const_cpow hz0).comp (by fun_prop)
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with v hv
  exact (olverQ_linear_eq μ hv hz).symm

end DLMF.Legendre
