/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Associated.QuadraticFerrers
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.Recurrences
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.Contiguous
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMF.Legendre.HypergeometricRecurrences
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexValues

/-!
# Degree and order recurrences and integer derivatives

The recurrence relations DLMF 14.10.3–14.10.7 for the associated Legendre functions, the
Casoratian DLMF 14.2.11, and the integer-order derivative formulas of DLMF §§14.6–14.7. The
Ferrers recurrences DLMF 14.10.1–14.10.5 and the Casoratian 14.2.5 live in
`DLMF.Legendre.HypergeometricRecurrences`.

## Main results

* `associatedP_degree_recurrence`, `deriv_associatedP_recurrence_degree_add_one`,
  `deriv_associatedP_recurrence_degree_sub_one`,
  `associatedP_order_recurrence`, `associatedP_order_degree_recurrence`: DLMF 14.10.3–14.10.7 for
  `P^μ_ν`.
* `associatedQ_degree_recurrence`, …, `associatedQ_order_degree_recurrence`: DLMF 14.10.3–14.10.7
  for `Q^μ_ν`.
* `olverQ_degree_recurrence`, …, `olverQ_order_degree_recurrence`, `olverQ_casoratian`: the
  corresponding forms
  for Olver's `𝑸^μ_ν`, valid for all parameters.
* `associatedP_associatedQ_degree_cross_product`: the Casoratian DLMF 14.2.11.
* `ferrersQ_nat_order_derivative`, `associatedP_nat_order_derivative`,
  `olverQ_nat_order_derivative`, `associatedQ_nat_order_derivative`: DLMF 14.6.2–14.6.5 and
  14.7.9, 14.7.11, 14.7.12.

## Implementation notes

The underlying contiguous relations of the regularized Gauss function keep all reciprocal-Gamma
exceptional values. Identities for `𝖰^μ_ν` are first proved for non-real `ν + μ` and extended
by continuity in the degree (`eq_zero_of_im_ne_zero`); those for `𝑸^μ_ν` first for non-integer
order.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

/-- DLMF 14.10.6: for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `P^{μ+2}_ν(z) + 2(μ+1) z
(z²-1)^{-1/2} P^{μ+1}_ν(z) - (ν-μ)(ν+μ+1) P^μ_ν(z) = 0`, with `(z²-1)^{-1/2}` continued from `z >
1`. -/
@[dlmf 14.10.E6]
theorem associatedP_order_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedP ν (μ + 2) z + 2 * (μ + 1) * z * legendreBranchPower (-1) z * associatedP ν (μ + 1)
        z - (ν - μ) * (ν + μ + 1) * associatedP ν μ z = 0 := by
  have hw := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz)
  have hg := associated_gauge_shifts μ hz
  have he := regularizedGaussHypergeometric_legendre_orders ν (1 - μ) hw
  dsimp only at hg
  simp only [associatedP]
  rw [show (1 : ℂ) - (μ + 1) = 1 - μ - 1 by ring, show (1 : ℂ) - (μ + 2) = 1 - μ - 2 by ring]
  have hm := slitPlane_ne_zero hz
  rw [hg.1]
  linear_combination (norm := (field_simp [hm]; ring))
    ((exp (μ / 2 * (log (z + 1) - log (z - 1)))) / (z - 1)) * he +
    2 * (μ + 1) * z * regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg.2.1

/-- DLMF 14.10.7: for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `(z²-1)^{1/2} P^{μ+1}_ν(z) - (ν-μ+1)
P^μ_{ν+1}(z) + (ν+μ+1) z P^μ_ν(z) = 0`, with `(z²-1)^{1/2}` continued from `z > 1`. -/
@[dlmf 14.10.E7]
theorem associatedP_order_degree_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    legendreBranchPower 1 z * associatedP ν (μ + 1) z - (ν - μ + 1) * associatedP (ν + 1) μ
        z + (ν + μ + 1) * z * associatedP ν μ z = 0 := by
  have hw := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz)
  have hg := associated_gauge_shifts μ hz
  have he := regularizedGaussHypergeometric_legendre_order ν (1 - μ) hw
  dsimp only at hg
  simp only [associatedP]
  rw [show (1 : ℂ) - (μ + 1) = 1 - μ - 1 by ring,
    show ν + 1 + 1 = ν + 2 by ring, show -(ν + 1) = -ν - 1 by ring]
  linear_combination (exp (μ / 2 * (log (z + 1) - log (z - 1)))) * he +
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg.2.2

/-- DLMF 14.10.3 for `P` (§14.10(ii)): for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `(ν-μ+2)
P^μ_{ν+2}(z) - (2ν+3) z P^μ_{ν+1}(z) + (ν+μ+1) P^μ_ν(z) = 0`. -/
@[dlmf 14.10.E3]
theorem associatedP_degree_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (ν - μ + 2) * associatedP (ν + 2) μ z - (2 * ν + 3) * z * associatedP (ν + 1) μ z +
        (ν + μ + 1) * associatedP ν μ z = 0 := by
  have hw := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz)
  have he := regularizedGaussHypergeometric_legendre_degree (ν + 1) (1 - μ) hw
  simp only [associatedP]
  rw [regularizedGaussHypergeometric_symm (ν + 2 + 1) (-(ν + 2)) (1 - μ) hw,
    regularizedGaussHypergeometric_symm (ν + 1 + 1) (-(ν + 1)) (1 - μ) hw,
    regularizedGaussHypergeometric_symm (ν + 1) (-ν) (1 - μ) hw]
  rw [show -(ν + 2) = -(ν + 1) - 1 by ring, show ν + 2 + 1 = (ν + 1) + 2 by ring,
    show -ν = -(ν + 1) + 1 by ring, show ν + 1 + 1 = ν + 2 by ring] at *
  linear_combination (exp (μ / 2 * (log (z + 1) - log (z - 1)))) * he

/-- DLMF 14.10.5 for `P` (§14.10(ii)): for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `(1-z²)
dP^μ_ν(z)/dz = (ν+μ) P^μ_{ν-1}(z) - ν z P^μ_ν(z)`. -/
@[dlmf 14.10.E5]
theorem deriv_associatedP_recurrence_degree_sub_one (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2 : ℂ) * deriv (associatedP ν μ) z = (ν + μ) * associatedP (ν - 1) μ z - ν * z *
        associatedP ν μ z := by
  have hw := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz)
  have hd : HasDerivAt (associatedP ν μ) _ z :=
    hasDerivAt_associatedP_form (ν + 1) (-ν) (1 - μ) μ hz
  rw [hd.deriv]
  have he := regularizedGaussHypergeometric_legendre_derivative ν (1 - μ) hw
  have hm := slitPlane_ne_zero hz
  have hp := slitPlane_ne_zero (one_add_mem_slitPlane_of_sub_one hz)
  have hn : 1 - z ^ 2 ≠ 0 := by
    intro h; apply mul_ne_zero hm hp; linear_combination -h
  simp only [associatedP]
  rw [regularizedGaussHypergeometric_symm (ν + 1) (-ν) (1 - μ) hw,
    regularizedGaussHypergeometric_symm (ν - 1 + 1) (-(ν - 1)) (1 - μ) hw,
    regularizedGaussHypergeometric_symm (ν + 1 + 1) (-ν + 1) (1 - μ + 1) hw]
  rw [show -(ν - 1) = -ν + 1 by ring, show ν - 1 + 1 = ν by ring]
  rw [show ν + 1 + 1 = ν + 2 by ring] at *
  generalize exp (μ / 2 * (log (z + 1) - log (z - 1))) = A
  field_simp [hn]
  linear_combination (2 * A) * he
/-- DLMF 14.10.4 for `P` (§14.10(ii)): for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `(1-z²)
dP^μ_ν(z)/dz = (μ-ν-1) P^μ_{ν+1}(z) + (ν+1) z P^μ_ν(z)`. -/
@[dlmf 14.10.E4]
theorem deriv_associatedP_recurrence_degree_add_one (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2 : ℂ) * deriv (associatedP ν μ) z = (μ - ν - 1) * associatedP (ν + 1) μ
        z + (ν + 1) * z * associatedP ν μ z := by
  have hd := deriv_associatedP_recurrence_degree_sub_one ν μ hz
  have hr := associatedP_degree_recurrence (ν - 1) μ hz
  rw [show ν - 1 + 2 = ν + 1 by ring, show ν - 1 + 1 = ν by ring] at hr
  linear_combination hd + hr

/-- For non-integer `μ` and `z - 1` in the slit plane, `𝑸^μ_ν(z) = π/(2 sin(μπ)) (P^μ_ν(z)/Γ(ν+μ+1)
- P^{-μ}_ν(z)/Γ(ν-μ+1))`. -/
theorem olverQ_eq_nonint (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    olverQ ν μ z = π / (2 * sin (μ * π)) * (associatedP ν μ z * (Gamma (ν + μ + 1))⁻¹ -
      associatedP ν (-μ) z * (Gamma (ν - μ + 1))⁻¹) :=
  (olverQ_eventuallyEq_nonint ν μ hμ hz).eq_of_nhds

/-- If `μ` is not an integer, then neither is `μ + 1`. -/
theorem add_one_ne_intCast_of_forall_ne_intCast {μ : ℂ} (hμ : ∀ n : ℤ, μ ≠ n) : ∀ n : ℤ, μ + 1 ≠
    n :=
  fun n hn => hμ (n - 1) (by push_cast; linear_combination hn)

/-- `exp ((μ+1)πi) = -exp (μπi)` for complex `μ`. -/
theorem exp_add_one_mul_pi_mul_I (μ : ℂ) : exp ((μ + 1) * π * I) = -exp (μ * π * I) := by
  rw [show (μ + 1) * (π : ℂ) * I = μ * π * I + π * I by ring, exp_add, exp_pi_mul_I]; ring

/-- `(z²-1)^{1/2} (z²-1)^{-1/2} = 1` for the branch `legendreBranchPower`, for every complex `z`. -/
theorem legendreBranchPower_one_mul_neg_one (z : ℂ) :
    legendreBranchPower 1 z * legendreBranchPower (-1) z = 1 := by
  unfold legendreBranchPower
  rw [← exp_add]
  convert exp_zero using 2
  ring

/-- Degree recurrence for `𝑸^μ_ν`, non-integer order. -/
theorem olverQ_degree_recurrence_of_not_int (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ} (hz : z - 1 ∈
    slitPlane) :
    (ν + μ + 2) * (ν - μ + 2) * olverQ (ν + 2) μ z - (2 * ν + 3) * z * olverQ (ν + 1) μ z +
        olverQ ν μ z = 0 := by
  have R1 := associatedP_degree_recurrence ν μ hz
  have R2 := associatedP_degree_recurrence ν (-μ) hz
  rw [olverQ_eq_nonint (ν + 2) μ hμ hz, olverQ_eq_nonint (ν + 1) μ hμ hz,
      olverQ_eq_nonint ν μ hμ hz]
  rw [show ν + 2 + μ + 1 = ν + μ + 3 by ring, show ν + 1 + μ + 1 = ν + μ + 2 by ring, show ν + 2 -
      μ + 1 = ν - μ + 3 by ring,
    show ν + 1 - μ + 1 = ν - μ + 2 by ring]
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 1),
      show ν + μ + 1 + 1 = ν + μ + 2 by ring,
          Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 2),
    show ν + μ + 2 + 1 = ν + μ + 3 by ring,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ + 1),
        show ν - μ + 1 + 1 = ν - μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ + 2), show ν - μ + 2 + 1 = ν -
        μ + 3 by ring]
  generalize (Gamma (ν + μ + 3))⁻¹ = a0
  generalize (Gamma (ν - μ + 3))⁻¹ = b0
  linear_combination (π / (2 * sin (μ * π)) * a0 * (ν + μ + 2)) * R1 -
      (π / (2 * sin (μ * π)) * b0 * (ν - μ + 2)) * R2

/-- For `z - 1` in the slit plane, `(ν+μ+2)(ν-μ+2) 𝑸^μ_{ν+2}(z) - (2ν+3) z 𝑸^μ_{ν+1}(z) + 𝑸^μ_ν(z) =
0`, the form of the degree recurrence DLMF 14.10.3 for Olver's `𝑸`, valid for all `ν, μ`. -/
theorem olverQ_degree_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (ν + μ + 2) * (ν - μ + 2) * olverQ (ν + 2) μ z - (2 * ν + 3) * z * olverQ (ν + 1) μ z +
        olverQ ν μ z = 0 := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 := (differentiable_olverQ_order (ν + 1) z hz).continuous
  have h2 := (differentiable_olverQ_order (ν + 2) z hz).continuous
  exact apply_eq_of_continuous_of_eq_off_intCast (g := fun _ => 0) (by fun_prop) continuous_const
    (fun μ hμ => olverQ_degree_recurrence_of_not_int ν μ hμ hz) μ

/-- DLMF 14.10.3 for `Q` (§14.10(ii)): when `ν+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉
(-∞, 1]`), `(ν-μ+2) Q^μ_{ν+2}(z) - (2ν+3) z Q^μ_{ν+1}(z) + (ν+μ+1) Q^μ_ν(z) = 0`. -/
@[dlmf 14.10.E3]
theorem associatedQ_degree_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    (ν - μ + 2) * associatedQ (ν + 2) μ z - (2 * ν + 3) * z * associatedQ (ν + 1) μ z +
        (ν + μ + 1) * associatedQ ν μ z = 0 := by
  have R := olverQ_degree_recurrence ν μ hz
  have h1 : ν + μ + 1 ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have h2 : ν + μ + 1 + 1 ≠ 0 := fun he => h 1 (by push_cast; linear_combination he)
  have e1 : Gamma (ν + 1 + μ + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + 1 + μ + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  have e2 : Gamma (ν + 2 + μ + 1) = (ν + μ + 2) * (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + 2 + μ + 1 = (ν + μ + 1 + 1) + 1 by ring, Gamma_add_one _ h2,
        Gamma_add_one _ h1]; ring
  simp only [associatedQ]
  rw [e1, e2]
  linear_combination (exp (μ * π * I) * Gamma (ν + μ + 1) * (ν + μ + 1)) * R

/-- Order recurrence for `𝑸^μ_ν`, non-integer order. -/
theorem olverQ_order_recurrence_of_not_int (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ} (hz : z - 1 ∈
    slitPlane) :
    (ν + μ + 2) * olverQ ν (μ + 2) z - 2 * (μ + 1) * z * legendreBranchPower (-1) z *
        olverQ ν (μ + 1)
        z - (ν - μ) * olverQ ν μ z = 0 := by
  have hμ1 := add_one_ne_intCast_of_forall_ne_intCast hμ
  have hμ2 : ∀ n : ℤ, μ + 2 ≠ n := fun n hn => hμ (n - 2) (by push_cast; linear_combination hn)
  have R1 := associatedP_order_recurrence ν μ hz
  have R2 := associatedP_order_recurrence ν (-μ - 2) hz
  rw [show -μ - 2 + 2 = -μ by ring, show -μ - 2 + 1 = -(μ + 1) by ring, show -μ - 2 =
      -(μ + 2) by ring] at R2
  rw [olverQ_eq_nonint ν (μ + 2) hμ2 hz, olverQ_eq_nonint ν (μ + 1) hμ1 hz,
      olverQ_eq_nonint ν μ hμ hz]
  rw [show (μ + 2) * (π : ℂ) = μ * π + 2 * π by ring, sin_add_two_pi, Complex.sin_add_one_mul_pi]
  rw [show ν + (μ + 2) + 1 = ν + μ + 3 by ring, show ν + (μ + 1) + 1 = ν + μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 1), show ν + μ + 1 + 1 = ν +
        μ + 2 by ring,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 2),
    show ν + μ + 2 + 1 = ν + μ + 3 by ring]
  rw [show ν - (μ + 2) + 1 = ν - μ - 1 by ring,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ - 1), show ν - μ - 1 + 1 = ν -
          μ by ring,
    show ν - (μ + 1) + 1 = ν - μ by ring,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ)]
  generalize (Gamma (ν + μ + 3))⁻¹ = a0
  generalize (Gamma (ν - μ + 1))⁻¹ = b0
  linear_combination (π / (2 * sin (μ * π)) * a0 * (ν + μ + 2)) * R1 +
      (π / (2 * sin (μ * π)) * b0 * (ν - μ)) * R2

/-- For `z - 1` in the slit plane, `(ν+μ+2) 𝑸^{μ+2}_ν(z) - 2(μ+1) z (z²-1)^{-1/2} 𝑸^{μ+1}_ν(z) -
(ν-μ) 𝑸^μ_ν(z) = 0`, the form of the order recurrence DLMF 14.10.6 for Olver's `𝑸`, valid for all
`ν, μ`. -/
theorem olverQ_order_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (ν + μ + 2) * olverQ ν (μ + 2) z - 2 * (μ + 1) * z * legendreBranchPower (-1) z *
        olverQ ν (μ + 1)
        z - (ν - μ) * olverQ ν μ z = 0 := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 : Continuous fun μ => olverQ ν (μ + 1) z :=
      h0.comp (by fun_prop : Continuous fun μ : ℂ => μ + 1)
  have h2 : Continuous fun μ => olverQ ν (μ + 2) z :=
      h0.comp (by fun_prop : Continuous fun μ : ℂ => μ + 2)
  exact apply_eq_of_continuous_of_eq_off_intCast (g := fun _ => 0) (by fun_prop) continuous_const
    (fun μ hμ => olverQ_order_recurrence_of_not_int ν μ hμ hz) μ

/-- DLMF 14.10.6 for `Q`: when `ν+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉ (-∞, 1]`),
`Q^{μ+2}_ν(z) + 2(μ+1) z (z²-1)^{-1/2} Q^{μ+1}_ν(z) - (ν-μ)(ν+μ+1) Q^μ_ν(z) = 0`. -/
@[dlmf 14.10.E6]
theorem associatedQ_order_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedQ ν (μ + 2) z + 2 * (μ + 1) * z * legendreBranchPower (-1) z * associatedQ ν (μ + 1)
        z - (ν - μ) * (ν + μ + 1) * associatedQ ν μ z = 0 := by
  have R := olverQ_order_recurrence ν μ hz
  have h1 : ν + μ + 1 ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have h2 : ν + μ + 1 + 1 ≠ 0 := fun he => h 1 (by push_cast; linear_combination he)
  have e1 : Gamma (ν + (μ + 1) + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + (μ + 1) + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  have e2 : Gamma (ν + (μ + 2) + 1) = (ν + μ + 2) * (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + (μ + 2) + 1 = (ν + μ + 1 + 1) + 1 by ring, Gamma_add_one _ h2,
        Gamma_add_one _ h1]; ring
  have x2 : exp ((μ + 2) * π * I) = exp (μ * π * I) := by
    rw [show (μ + 2) * (π : ℂ) * I = μ * π * I + 2 * π * I by ring, exp_add, exp_two_pi_mul_I,
        mul_one]
  simp only [associatedQ]
  rw [e1, e2, x2, exp_add_one_mul_pi_mul_I]
  linear_combination (exp (μ * π * I) * Gamma (ν + μ + 1) * (ν + μ + 1)) * R

/-- A mixed recurrence for `P^μ_ν`: `P^{μ+1}_{ν+1} - z P^{μ+1}_ν = (ν+μ+1)(z²-1)^{1/2} P^μ_ν`. -/
theorem associatedP_mixed_recurrence (ν l : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedP (ν + 1) (l + 1) z - z * associatedP ν (l + 1) z - (ν + l + 1) *
        legendreBranchPower 1
        z * associatedP ν l z = 0 := by
  have hc0 := (differentiable_associatedP_order ν z hz).continuous
  have hc1 := (differentiable_associatedP_order (ν + 1) z hz).continuous
  have hd0 : Continuous fun l => associatedP ν (l + 1) z :=
      hc0.comp (by fun_prop : Continuous fun μ : ℂ => μ + 1)
  have hd1 : Continuous fun l => associatedP (ν + 1) (l + 1) z :=
      hc1.comp (by fun_prop : Continuous fun μ : ℂ => μ + 1)
  refine apply_eq_of_continuous_of_eq_off_countable
      (f := fun l => associatedP (ν + 1) (l + 1) z - z * associatedP ν (l + 1) z - (ν + l + 1) *
          legendreBranchPower 1
      z * associatedP ν l z) (g := fun _ => 0) (by fun_prop) continuous_const
    (countable_singleton ν) (fun l hl => ?_) l
  have hne : ν - l ≠ 0 := sub_ne_zero.mpr (fun h => hl (by simp [h]))
  have R6 := associatedP_order_recurrence ν l hz
  have R7 := associatedP_order_degree_recurrence ν (l + 1) hz
  rw [show l + 1 + 1 = l + 2 by ring] at R7
  have hBB := legendreBranchPower_one_mul_neg_one z
  have : (ν - l) * (associatedP (ν + 1) (l + 1) z - z * associatedP ν (l + 1) z -
      (ν + l + 1) * legendreBranchPower 1 z * associatedP ν l z) = 0 := by
    linear_combination legendreBranchPower 1 z * R6 - R7 -
        (2 * (l + 1) * z * associatedP ν (l + 1) z) * hBB
  exact (mul_eq_zero.mp this).resolve_left hne

/-- Mixed recurrence for `𝑸^μ_ν`, non-integer order. -/
theorem olverQ_order_degree_recurrence_of_not_int (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ}
    (hz : z - 1
    ∈ slitPlane) :
    -legendreBranchPower 1 z * olverQ ν (μ + 1) z - (ν - μ + 1) * olverQ (ν + 1) μ z + z *
        olverQ ν μ z = 0 := by
  have hμ1 := add_one_ne_intCast_of_forall_ne_intCast hμ
  have R1 := associatedP_order_degree_recurrence ν μ hz
  have R2 := associatedP_mixed_recurrence ν (-μ - 1) hz
  rw [show -μ - 1 + 1 = -μ by ring, show -μ - 1 = -(μ + 1) by ring] at R2
  rw [olverQ_eq_nonint ν (μ + 1) hμ1 hz, olverQ_eq_nonint (ν + 1) μ hμ hz,
      olverQ_eq_nonint ν μ hμ hz]
  rw [Complex.sin_add_one_mul_pi]
  rw [show ν + (μ + 1) + 1 = ν + μ + 2 by ring, show ν + 1 + μ + 1 = ν + μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 1), show ν + μ + 1 + 1 = ν +
        μ + 2 by ring]
  rw [show ν - (μ + 1) + 1 = ν - μ by ring, show ν + 1 - μ + 1 = ν - μ + 2 by ring,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ),
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ + 1), show ν - μ + 1 + 1 = ν -
        μ + 2 by ring]
  generalize (Gamma (ν + μ + 2))⁻¹ = a0
  generalize (Gamma (ν - μ + 2))⁻¹ = b0
  linear_combination (π / (2 * sin (μ * π)) * a0) * R1 +
      (π / (2 * sin (μ * π)) * b0 * (ν - μ + 1)) * R2

/-- For `z - 1` in the slit plane, `-(z²-1)^{1/2} 𝑸^{μ+1}_ν(z) - (ν-μ+1) 𝑸^μ_{ν+1}(z) + z 𝑸^μ_ν(z) =
0`, the form of DLMF 14.10.7 for Olver's `𝑸`, valid for all `ν, μ`. -/
theorem olverQ_order_degree_recurrence (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    -legendreBranchPower 1 z * olverQ ν (μ + 1) z - (ν - μ + 1) * olverQ (ν + 1) μ z + z *
        olverQ ν μ z = 0 := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 : Continuous fun μ => olverQ ν (μ + 1) z :=
      h0.comp (by fun_prop : Continuous fun μ : ℂ => μ + 1)
  have h2 := (differentiable_olverQ_order (ν + 1) z hz).continuous
  exact apply_eq_of_continuous_of_eq_off_intCast (g := fun _ => 0) (by fun_prop) continuous_const
    (fun μ hμ => olverQ_order_degree_recurrence_of_not_int ν μ hμ hz) μ

/-- DLMF 14.10.7 for `Q`: when `ν+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉ (-∞, 1]`),
`(z²-1)^{1/2} Q^{μ+1}_ν(z) - (ν-μ+1) Q^μ_{ν+1}(z) + (ν+μ+1) z Q^μ_ν(z) = 0`. -/
@[dlmf 14.10.E7]
theorem associatedQ_order_degree_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    legendreBranchPower 1 z * associatedQ ν (μ + 1) z - (ν - μ + 1) * associatedQ (ν + 1) μ
        z + (ν + μ + 1) * z * associatedQ ν μ z = 0 := by
  have R := olverQ_order_degree_recurrence ν μ hz
  have h1 : ν + μ + 1 ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have e1 : Gamma (ν + (μ + 1) + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + (μ + 1) + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  have e1' : Gamma (ν + 1 + μ + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + 1 + μ + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  simp only [associatedQ]
  rw [e1, e1', exp_add_one_mul_pi_mul_I]
  linear_combination (exp (μ * π * I) * Gamma (ν + μ + 1) * (ν + μ + 1)) * R

/-- For `z - 1` in the slit plane, `(Q^μ_ν)'(z) = e^{μπi} Γ(ν+μ+1) (𝑸^μ_ν)'(z)`. -/
theorem deriv_associatedQ (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    deriv (associatedQ ν μ) z = exp (μ * π * I) * Gamma (ν + μ + 1) * deriv (olverQ ν μ) z :=
  deriv_const_mul _ (olverQ_analytic ν μ z hz).differentiableAt

/-- For non-integer `μ` and `z - 1` in the slit plane, `(1-z²) (𝑸^μ_ν)'(z) = (μ-ν-1)(ν+μ+1)
𝑸^μ_{ν+1}(z) + (ν+1) z 𝑸^μ_ν(z)`. -/
theorem deriv_olverQ_recurrence_degree_add_one_of_not_int (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv (olverQ ν μ) z = (μ - ν - 1) * (ν + μ + 1) * olverQ (ν + 1) μ z + (ν + 1) *
        z * olverQ ν μ z := by
  have R1 := deriv_associatedP_recurrence_degree_add_one ν μ hz
  have R2 := deriv_associatedP_recurrence_degree_add_one ν (-μ) hz
  rw [deriv_olverQ_nonint ν μ hμ hz, olverQ_eq_nonint (ν + 1) μ hμ hz, olverQ_eq_nonint ν μ hμ hz]
  rw [show ν + 1 + μ + 1 = ν + μ + 2 by ring, show ν + 1 - μ + 1 = ν - μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 1), show ν + μ + 1 + 1 = ν +
        μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ + 1), show ν - μ + 1 + 1 = ν -
        μ + 2 by ring]
  generalize (Gamma (ν + μ + 2))⁻¹ = a0
  generalize (Gamma (ν - μ + 2))⁻¹ = b0
  linear_combination (π / (2 * sin (μ * π)) * (ν + μ + 1) * a0) * R1 -
      (π / (2 * sin (μ * π)) * (ν - μ + 1) * b0) * R2

/-- For `z - 1` in the slit plane, `(1-z²) (𝑸^μ_ν)'(z) = (μ-ν-1)(ν+μ+1) 𝑸^μ_{ν+1}(z) + (ν+1) z
𝑸^μ_ν(z)`, the form of DLMF 14.10.4 for Olver's `𝑸`, valid for all `ν, μ`. -/
theorem deriv_olverQ_recurrence_degree_add_one (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv (olverQ ν μ) z = (μ - ν - 1) * (ν + μ + 1) * olverQ (ν + 1) μ z + (ν + 1) *
        z * olverQ ν μ z := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 := (differentiable_olverQ_order (ν + 1) z hz).continuous
  have hd := continuous_deriv_olverQ_order ν hz
  exact apply_eq_of_continuous_of_eq_off_intCast (by fun_prop) (by fun_prop)
    (fun μ hμ => deriv_olverQ_recurrence_degree_add_one_of_not_int ν μ hμ hz) μ

/-- DLMF 14.10.4 for `Q` (§14.10(ii)): when `ν+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉
(-∞, 1]`), `(1-z²) dQ^μ_ν(z)/dz = (μ-ν-1) Q^μ_{ν+1}(z) + (ν+1) z Q^μ_ν(z)`. -/
@[dlmf 14.10.E4]
theorem deriv_associatedQ_recurrence_degree_add_one (ν μ : ℂ) (h : LegendreQRegular ν μ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2 : ℂ) * deriv (associatedQ ν μ) z = (μ - ν - 1) * associatedQ (ν + 1) μ
        z + (ν + 1) * z * associatedQ ν μ z := by
  have R := deriv_olverQ_recurrence_degree_add_one ν μ hz
  have h1 : ν + μ + 1 ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have e1' : Gamma (ν + 1 + μ + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + 1 + μ + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  rw [deriv_associatedQ ν μ hz]
  simp only [associatedQ]
  rw [e1']
  linear_combination (exp (μ * π * I) * Gamma (ν + μ + 1)) * R

/-- For non-integer `μ` and `z - 1` in the slit plane, `(1-z²) (𝑸^μ_ν)'(z) = 𝑸^μ_{ν-1}(z) - ν z
𝑸^μ_ν(z)`. -/
theorem deriv_olverQ_recurrence_degree_sub_one_of_not_int (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv (olverQ ν μ) z = olverQ (ν - 1) μ z - ν * z * olverQ ν μ z := by
  have R1 := deriv_associatedP_recurrence_degree_sub_one ν μ hz
  have R2 := deriv_associatedP_recurrence_degree_sub_one ν (-μ) hz
  rw [deriv_olverQ_nonint ν μ hμ hz, olverQ_eq_nonint (ν - 1) μ hμ hz, olverQ_eq_nonint ν μ hμ hz]
  rw [show ν - 1 + μ + 1 = ν + μ by ring, show ν - 1 - μ + 1 = ν - μ by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ),
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ)]
  generalize (Gamma (ν + μ + 1))⁻¹ = a0
  generalize (Gamma (ν - μ + 1))⁻¹ = b0
  linear_combination (π / (2 * sin (μ * π)) * a0) * R1 - (π / (2 * sin (μ * π)) * b0) * R2

/-- For `z - 1` in the slit plane, `(1-z²) (𝑸^μ_ν)'(z) = 𝑸^μ_{ν-1}(z) - ν z 𝑸^μ_ν(z)`, the form of
DLMF 14.10.5 for Olver's `𝑸`, valid for all `ν, μ`. -/
theorem deriv_olverQ_recurrence_degree_sub_one (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2) * deriv (olverQ ν μ) z = olverQ (ν - 1) μ z - ν * z * olverQ ν μ z := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 := (differentiable_olverQ_order (ν - 1) z hz).continuous
  have hd := continuous_deriv_olverQ_order ν hz
  exact apply_eq_of_continuous_of_eq_off_intCast (by fun_prop) (by fun_prop)
    (fun μ hμ => deriv_olverQ_recurrence_degree_sub_one_of_not_int ν μ hμ hz) μ

/-- DLMF 14.10.5 for `Q` (§14.10(ii)): when `ν-1+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z
∉ (-∞, 1]`), `(1-z²) dQ^μ_ν(z)/dz = (ν+μ) Q^μ_{ν-1}(z) - ν z Q^μ_ν(z)`. -/
@[dlmf 14.10.E5]
theorem deriv_associatedQ_recurrence_degree_sub_one (ν μ : ℂ) (h : LegendreQRegular (ν - 1) μ)
    {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    (1 - z ^ 2 : ℂ) * deriv (associatedQ ν μ) z = (ν + μ) * associatedQ (ν - 1) μ z - ν * z *
        associatedQ ν μ z := by
  have R := deriv_olverQ_recurrence_degree_sub_one ν μ hz
  have h1 : ν + μ ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have e1 : Gamma (ν + μ + 1) = (ν + μ) * Gamma (ν + μ) := Gamma_add_one _ h1
  rw [deriv_associatedQ ν μ hz]
  simp only [associatedQ]
  rw [e1, show ν - 1 + μ + 1 = ν + μ by ring]
  linear_combination (exp (μ * π * I) * (ν + μ) * Gamma (ν + μ)) * R

/-- Casoratian of `P^μ` and `𝑸^μ` in the degree, non-integer order. -/
theorem olverQ_casoratian_nonint (ν μ : ℂ) (hμ : ∀ n : ℤ, μ ≠ n) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedP (ν + 1) μ z * olverQ ν μ z - (ν + μ + 1) * associatedP ν μ z * olverQ (ν + 1) μ
        z = (Gamma (ν - μ + 2))⁻¹ := by
  have h7 := wronskian_associatedP_neg_order_associatedP ν μ hz
  unfold ODE.wronskian at h7
  have R1 := deriv_associatedP_recurrence_degree_add_one ν μ hz
  have R2 := deriv_associatedP_recurrence_degree_add_one ν (-μ) hz
  rw [olverQ_eq_nonint (ν + 1) μ hμ hz, olverQ_eq_nonint ν μ hμ hz]
  rw [show ν + 1 + μ + 1 = ν + μ + 2 by ring, show ν + 1 - μ + 1 = ν - μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν + μ + 1), show ν + μ + 1 + 1 = ν +
        μ + 2 by ring,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (ν - μ + 1), show ν - μ + 1 + 1 = ν -
        μ + 2 by ring]
  generalize (Gamma (ν + μ + 2))⁻¹ = a0
  generalize (Gamma (ν - μ + 2))⁻¹ = b0
  have hs := Complex.sin_mul_pi_ne_zero hμ
  have hs' : sin (π * μ) ≠ 0 := by rwa [mul_comm]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz2 := sq_sub_one_ne_zero_of_sub_one_mem_slitPlane hz
  have hz2' : 1 - z ^ 2 ≠ 0 := fun h => hz2 (by linear_combination -h)
  linear_combination (norm := skip) (π / (2 * sin (μ * π)) * b0 * (1 - z ^ 2)) * h7 -
    (π / (2 * sin (μ * π)) * b0 * associatedP ν (-μ) z) * R1 +
        (π / (2 * sin (μ * π)) * b0 * associatedP ν μ z) * R2
  field_simp
  ring

/-- For `z - 1` in the slit plane, the Casoratian `P^μ_{ν+1}(z) 𝑸^μ_ν(z) - (ν+μ+1) P^μ_ν(z)
𝑸^μ_{ν+1}(z) = 1/Γ(ν-μ+2)`. -/
theorem olverQ_casoratian (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedP (ν + 1) μ z * olverQ ν μ z - (ν + μ + 1) * associatedP ν μ z * olverQ (ν + 1) μ
        z = (Gamma (ν - μ + 2))⁻¹ := by
  have h0 := (differentiable_olverQ_order ν z hz).continuous
  have h1 := (differentiable_olverQ_order (ν + 1) z hz).continuous
  have p0 := (differentiable_associatedP_order ν z hz).continuous
  have p1 := (differentiable_associatedP_order (ν + 1) z hz).continuous
  have g := continuous_recip_Gamma.comp (by fun_prop : Continuous fun μ : ℂ => ν - μ + 2)
  exact apply_eq_of_continuous_of_eq_off_intCast (by fun_prop) g
    (fun μ hμ => olverQ_casoratian_nonint ν μ hμ hz) μ

/-- DLMF 14.2.11: when `ν+μ ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉ (-∞, 1]`),
`P^μ_{ν+1}(z) Q^μ_ν(z) - P^μ_ν(z) Q^μ_{ν+1}(z) = e^{μπi} Γ(ν+μ+1)/Γ(ν-μ+2)`. -/
@[dlmf 14.2.E11]
theorem associatedP_associatedQ_degree_cross_product (ν μ : ℂ) (h : LegendreQRegular ν μ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedP (ν + 1) μ z * associatedQ ν μ z - associatedP ν μ z * associatedQ (ν + 1) μ z = exp
        (μ * π * I) * Gamma (ν + μ + 1) / Gamma (ν - μ + 2) := by
  have R := olverQ_casoratian ν μ hz
  have h1 : ν + μ + 1 ≠ 0 := fun he => h 0 (by push_cast; linear_combination he)
  have e1' : Gamma (ν + 1 + μ + 1) = (ν + μ + 1) * Gamma (ν + μ + 1) := by
    rw [show ν + 1 + μ + 1 = (ν + μ + 1) + 1 by ring, Gamma_add_one _ h1]
  simp only [associatedQ]
  rw [e1', div_eq_mul_inv]
  linear_combination (exp (μ * π * I) * Gamma (ν + μ + 1)) * R

/-- `𝖰^μ_ν` is differentiable on `(-1,1)`. -/
theorem differentiableAt_ferrersQ (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (ferrersQ ν μ) x :=
  (((hasDerivAt_ferrersEven ν μ hx).const_mul _).add ((hasDerivAt_ferrersOdd ν μ hx).const_mul _)
    ).differentiableAt.congr_of_eventuallyEq
    ((ferrersQ_eqOn_even_odd ν μ).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))

/-- Order raising: `(1-x²)^{1/2} 𝖰^{μ+1} = -(1-x²) d𝖰^μ/dx - μ x 𝖰^μ`. -/
theorem ferrersQ_order_raise (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2 : ℂ) ^ (1 / 2 : ℂ) * ferrersQ ν (μ + 1) x =
        -(1 - x ^ 2 : ℂ) * deriv (ferrersQ ν μ) x - μ * x * ferrersQ ν μ x := by
  have h2 := ferrersQ_order_degree_recurrence ν μ h hx
  have h4 := deriv_ferrersQ_recurrence_degree_add_one ν μ h hx
  linear_combination h2 + h4

/-- Derivative of `(1-x²)^{1/2}` on `(-1,1)`. -/
theorem hasDerivAt_one_sub_sq_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) ^ (1 / 2 : ℂ))
        (-(x : ℂ) / (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ)) x := by
  have hs := ferrers_one_sub_sq_mem_slitPlane hx
  have hne := slitPlane_ne_zero hs
  have h := ((hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hs).hasDerivAt.comp (x : ℂ)
    ((hasDerivAt_pow 2 (x : ℂ)).const_sub 1)).comp_ofReal
  refine h.congr_deriv ?_
  have hu : (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hne)
  have hsq : (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) * (1 - (x : ℂ) ^ 2) ^ (1 / 2 : ℂ) = 1 - (x : ℂ) ^ 2 :=
      by
    rw [← cpow_add _ _ hne]; norm_num
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
  field_simp
  ring

/-- DLMF 14.6.2 / 14.7.9: for `m ∈ ℕ`, `ν ∉ {-1,-2,…}` and for `-1 < x < 1`, `𝖰^m_ν(x) = (-1)^m
(1-x²)^{m/2} d^m 𝖰_ν(x)/dx^m`. -/
@[dlmf 14.6.E2, dlmf 14.7.E9]
theorem ferrersQ_nat_order_derivative (ν : ℂ) (m : ℕ) (h : LegendreQRegular ν 0) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ferrersQ ν m x = (-1) ^ m * (1 - x ^ 2 : ℂ) ^ ((m : ℂ) / 2) *
        iteratedDeriv m (ferrersQ ν 0) x := by
  set u : ℝ → ℂ := fun y => (1 - (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) with hu
  have hu0 : ∀ y ∈ Ioo (-1 : ℝ) 1, u y ≠ 0 := fun y hy =>
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (ferrers_one_sub_sq_mem_slitPlane hy)))
  have husq : ∀ y ∈ Ioo (-1 : ℝ) 1, u y ^ 2 = 1 - (y : ℂ) ^ 2 := fun y hy => by
    simp only [hu]
    rw [sq, ← cpow_add _ _ (slitPlane_ne_zero (ferrers_one_sub_sq_mem_slitPlane hy))]; norm_num
  have hreg : ∀ k : ℕ, LegendreQRegular ν k := fun k n hn =>
      h (n + k) (by push_cast; linear_combination hn)
  have key : ∀ k : ℕ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ferrersQ ν k y = (-1) ^ k * u y ^ k * iteratedDeriv k (ferrersQ ν 0) y := by
    intro k
    induction k with
    | zero => intro y _; simp
    | succ k ih =>
      intro y hy
      have hD : iteratedDeriv k (ferrersQ ν 0) =ᶠ[𝓝 y]
          fun z => (-1) ^ k * ((u z) ^ k)⁻¹ * ferrersQ ν k z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        rw [ih z hz]
        have := hu0 z hz
        have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp
        linear_combination (-(iteratedDeriv k (ferrersQ ν 0) z)) * hsq
      have hQd := (differentiableAt_ferrersQ ν k hy).hasDerivAt
      have hud := hasDerivAt_one_sub_sq_sqrt hy
      have hf : HasDerivAt (fun z => (-1 : ℂ) ^ k * (u z ^ k)⁻¹ * ferrersQ ν k z) _ y :=
        ((hud.pow k).inv (pow_ne_zero _ (hu0 y hy))).const_mul ((-1 : ℂ) ^ k) |>.mul hQd
      rw [iteratedDeriv_succ, hD.deriv_eq, hf.deriv]
      have hr := ferrersQ_order_raise ν k (hreg k) hy
      have h1 := hu0 y hy
      have h2 := husq y hy
      push_cast
      simp only [hu, Pi.pow_apply, Pi.inv_apply] at h1 h2 hr ⊢
      generalize (1 - (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) = U at h1 h2 hr ⊢
      rw [← h2] at hr
      rcases k with _ | j
      · simp at hr ⊢
        apply mul_left_cancel₀ h1
        linear_combination hr
      · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hr ⊢
        generalize ferrersQ ν ((j : ℂ) + 1 + 1) y = A at hr ⊢
        generalize deriv (ferrersQ ν ((j : ℂ) + 1)) y = D at hr ⊢
        generalize ferrersQ ν ((j : ℂ) + 1) y = B at hr ⊢
        rw [show (-1 : ℂ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) by ring]
        have hs : ((-1 : ℂ) ^ (j + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        generalize (-1 : ℂ) ^ (j + 1) = s at hs ⊢
        field_simp
        linear_combination U ^ 2 * U ^ (j * 2) * hr + U ^ 2 * U ^ (j * 2) *
            (((j : ℂ) + 1) * y * B + U ^ 2 * D) * hs
  rw [key m x hx, show (m : ℂ) / 2 = m * (1 / 2) by ring, cpow_nat_mul]

/-- DLMF 14.6.3 / 14.7.11: for `m ∈ ℕ` and for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `P^m_ν(z) =
(z²-1)^{m/2} d^m P_ν(z)/dz^m`. -/
@[dlmf 14.6.E3, dlmf 14.7.E11]
theorem associatedP_nat_order_derivative (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedP ν m z = legendreBranchPower m z * iteratedDeriv m (associatedP ν 0) z := by
  have hz' := one_add_mem_slitPlane_of_sub_one hz
  have hw := mem_cutPlane_of_one_add hz'
  have hev : associatedP ν 0 =ᶠ[𝓝 z] legendreP ν := by
    filter_upwards [(isOpen_slitPlane.preimage
        (by fun_prop : Continuous fun w : ℂ => w - 1)).mem_nhds hz]
      with w hw using associatedP_zero_order ν hw
  rw [hev.iteratedDeriv_eq, iteratedDeriv_legendreP ν m hz']
  rcases m with _ | k
  · simp [associatedP, legendreBranchPower, pochhammer_zero,
        regularizedGaussHypergeometric_symm _ _ _ hw]
  have hg := associated_gauge_nat (k + 1) hz
  have hsq : (-1 : ℂ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  unfold associatedP
  rw [show 1 - ((k + 1 : ℕ) : ℂ) = -(k : ℂ) by push_cast; ring,
                                       regularizedGaussHypergeometric_neg_nat _ _ _ hw,
    regularizedGaussHypergeometric_symm (-ν + ((k + 1 : ℕ) : ℂ)) _ _ hw,
    show ν + 1 + k + 1 = ν + 1 + ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    show -ν + k + 1 = -ν + ((k + 1 : ℕ) : ℂ) by push_cast; ring,
    show (k : ℂ) + 2 = 1 + ((k + 1 : ℕ) : ℂ) by push_cast; ring, div_pow (-1 : ℂ) 2]
  set G := regularizedGaussHypergeometric (ν + 1 + ((k + 1 : ℕ) : ℂ)) (-ν + ((k + 1 : ℕ) : ℂ))
      (1 + ((k + 1 : ℕ) : ℂ)) ((1 - z) / 2)
  set E := exp (((k + 1 : ℕ) : ℂ) / 2 * (log (z + 1) - log (z - 1)))
  linear_combination (pochhammer (ν + 1) (k + 1) * pochhammer (-ν) (k + 1) * G) *
      ((-1) ^ (k + 1) * hg -
    E * ((1 - z) / 2) ^ (k + 1) * hsq)

/-- For `z - 1` in the slit plane, `(z²-1)^{c/2}` (as `legendreBranchPower c`) has derivative `c
z/(z²-1) (z²-1)^{c/2}` at `z`. -/
theorem hasDerivAt_legendreBranchPower (c : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    HasDerivAt (legendreBranchPower c) (c * z / (z ^ 2 - 1) * legendreBranchPower c z) z := by
  have hp' : z + 1 ∈ slitPlane := by simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz
  have hm := slitPlane_ne_zero hz
  have hp := slitPlane_ne_zero hp'
  have hz2 := sq_sub_one_ne_zero_of_sub_one_mem_slitPlane hz
  have h := ((((hasDerivAt_id z).sub_const 1).clog hz).add
    (((hasDerivAt_id z).add_const 1).clog hp')).const_mul (c / 2) |>.cexp
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.add_apply]
  unfold legendreBranchPower
  field_simp
  ring

/-- `legendreBranchPower a z * legendreBranchPower b z = legendreBranchPower (a+b) z`, i.e.
`(z²-1)^{a/2} (z²-1)^{b/2} = (z²-1)^{(a+b)/2}` for this branch. -/
theorem legendreBranchPower_mul (a b z : ℂ) :
    legendreBranchPower a z * legendreBranchPower b z = legendreBranchPower (a + b) z := by
  unfold legendreBranchPower
  rw [← exp_add]; congr 1; ring

/-- For `z - 1` in the slit plane, `legendreBranchPower 2 z = z² - 1`. -/
theorem legendreBranchPower_two {z : ℂ} (hz : z - 1 ∈ slitPlane) : legendreBranchPower 2
    z = z ^ 2 - 1 := by
  have hp' : z + 1 ∈ slitPlane := by simpa [add_comm] using one_add_mem_slitPlane_of_sub_one hz
  unfold legendreBranchPower
  rw [show (2 : ℂ) / 2 * (log (z - 1) + log (z + 1)) = log (z - 1) + log (z + 1) by ring, exp_add,
    exp_log (slitPlane_ne_zero hz), exp_log (slitPlane_ne_zero hp')]
  ring

/-- DLMF 14.6.5: for `m ∈ ℕ` and for `z-1` in the slit plane (`z ∉ (-∞, 1]`), `(ν+1)_m 𝑸^m_ν(z) =
(-1)^m (z²-1)^{m/2} d^m 𝑸_ν(z)/dz^m`. -/
@[dlmf 14.6.E5]
theorem olverQ_nat_order_derivative (ν : ℂ) (m : ℕ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    pochhammer (ν + 1) m * olverQ ν m z = (-1) ^ m * legendreBranchPower m z * iteratedDeriv m
        (olverQ ν 0) z := by
  set R : ℕ → ℂ → ℂ := fun k w => pochhammer (ν + 1) k * olverQ ν k w with hR
  have hRd : ∀ (k : ℕ) w, w - 1 ∈ slitPlane →
      HasDerivAt (R k) (pochhammer (ν + 1) k * deriv (olverQ ν k) w) w :=
    fun k w hw => (olverQ_analytic ν k w hw).differentiableAt.hasDerivAt.const_mul _
  have hraise : ∀ (k : ℕ) w, w - 1 ∈ slitPlane →
      legendreBranchPower 1 w * R (k + 1) w =
          (1 - w ^ 2) * (pochhammer (ν + 1) k * deriv (olverQ ν k) w) + k * w * R k w := by
    intro k w hw
    have h7 := olverQ_order_degree_recurrence ν k hw
    have h4 := deriv_olverQ_recurrence_degree_add_one ν k hw
    simp only [hR]
    rw [show pochhammer (ν + 1) (k + 1) = pochhammer (ν + 1) k * (ν + 1 + k) by
        simp only [pochhammer, ascPochhammer_succ_eval]]
    push_cast
    linear_combination (-(pochhammer (ν + 1) k) * (ν + k + 1)) * h7 - pochhammer (ν + 1) k * h4
  have key : ∀ k : ℕ, ∀ w, w - 1 ∈ slitPlane →
      R k w = (-1) ^ k * legendreBranchPower k w * iteratedDeriv k (olverQ ν 0) w := by
    intro k
    induction k with
    | zero => intro w _; simp [hR, pochhammer, legendreBranchPower]
    | succ k ih =>
      intro w hw
      have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hD : iteratedDeriv k (olverQ ν 0) =ᶠ[𝓝 w]
          fun y => (-1) ^ k * legendreBranchPower (-(k : ℂ)) y * R k y := by
        filter_upwards [Complex.isOpen_setOf_sub_one_mem_slitPlane.mem_nhds hw] with y hy
        rw [ih y hy]
        have hbb := legendreBranchPower_mul (-(k : ℂ)) k y
        rw [neg_add_cancel] at hbb
        have h0 : legendreBranchPower 0 y = 1 := by simp [legendreBranchPower]
        rw [h0] at hbb
        linear_combination (-(legendreBranchPower (-(k : ℂ)) y * legendreBranchPower k y *
          iteratedDeriv k (olverQ ν 0) y)) * hs - iteratedDeriv k (olverQ ν 0) y * hbb
      have hf : HasDerivAt (fun y => (-1 : ℂ) ^ k * legendreBranchPower (-(k : ℂ)) y * R k y) _ w :=
        ((hasDerivAt_legendreBranchPower (-(k : ℂ)) hw).const_mul ((-1 : ℂ) ^ k)).mul (hRd k w hw)
      rw [iteratedDeriv_succ, hD.deriv_eq, hf.deriv]
      have hr := hraise k w hw
      have e1 := legendreBranchPower_mul ((k + 1 : ℕ) : ℂ) (-(k : ℂ)) w
      rw [show ((k + 1 : ℕ) : ℂ) + -(k : ℂ) = 1 by push_cast; ring] at e1
      have e2 := legendreBranchPower_mul 1 1 w
      rw [show (1 : ℂ) + 1 = 2 by norm_num, legendreBranchPower_two hw] at e2
      have hz2 := sq_sub_one_ne_zero_of_sub_one_mem_slitPlane hw
      rw [pow_succ]
      generalize legendreBranchPower ((k + 1 : ℕ) : ℂ) w = Bk1 at e1 ⊢
      generalize legendreBranchPower (-(k : ℂ)) w = Bmk at e1 ⊢
      generalize legendreBranchPower 1 w = B1 at e1 e2 hr ⊢
      generalize (-1 : ℂ) ^ k = s at hs ⊢
      generalize pochhammer (ν + 1) k * deriv (olverQ ν k) w = Dp at hr ⊢
      generalize R (k + 1) w = Rk1 at hr ⊢
      generalize R k w = Rk at hr ⊢
      linear_combination (norm := (field_simp; ring))
          (Bk1 * Bmk * (Dp - k * w * Rk / (w ^ 2 - 1))) * hs +
        (Dp - k * w * Rk / (w ^ 2 - 1)) * e1 + (B1 / (w ^ 2 - 1)) * hr - (Rk1 / (w ^ 2 - 1)) * e2
  exact key m z hz

/-- DLMF 14.6.4 / 14.7.12: for `m ∈ ℕ`, `ν ∉ {-1,-2,…}` and for `z-1` in the slit plane (`z ∉ (-∞,
1]`), `Q^m_ν(z) = (z²-1)^{m/2} d^m Q_ν(z)/dz^m`. -/
@[dlmf 14.6.E4, dlmf 14.7.E12]
theorem associatedQ_nat_order_derivative (ν : ℂ) (m : ℕ) (h : LegendreQRegular ν 0) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedQ ν m z = legendreBranchPower m z * iteratedDeriv m (associatedQ ν 0) z := by
  have hO := olverQ_nat_order_derivative ν m hz
  have h' : ∀ k : ℕ, ν + 1 ≠ -k := fun k hk => h k (by linear_combination hk)
  have hG := Gamma_add_nat_div_Gamma_eq (n := m) (ν + 1) h'
  rw [div_eq_iff (Gamma_ne_zero h')] at hG
  have hQ0 : associatedQ ν 0 = fun w => (exp ((0 : ℂ) * π * I) * Gamma (ν + 0 + 1)) *
      olverQ ν 0 w := rfl
  rw [hQ0, iteratedDeriv_const_mul_field]
  simp only [associatedQ]
  rw [show (m : ℂ) * π * I = m * (π * I) by ring, exp_nat_mul, exp_pi_mul_I, show ν + m + 1 = ν +
      1 + m by ring, hG]
  simp only [zero_mul, Complex.exp_zero, one_mul, add_zero]
  have hs : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1) ^ m * Gamma (ν + 1)) * hO + (Gamma (ν + 1) * legendreBranchPower m z *
    iteratedDeriv m (olverQ ν 0) z) * hs

end DLMF.Legendre
