/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Relations.ThetaIdentities
public import DLMF.Weierstrass.InverseIntegral
public import DLMF.JacobiElliptic.Basic.Definitions
import DLMF.JacobiElliptic.EisensteinSeries
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.Identities.AdditionAndLanden
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Periodicity
import DLMF.JacobiElliptic.Basic.Properties
import DLMF.Elliptic.Basic.ThetaPeriodicity
import DLMF.Weierstrass.Basic.LatticesAndSigma

/-!
# Relations between Weierstrass and Jacobian elliptic functions

Theta representations of `ζ`, `℘` and `σ` (DLMF 23.6.13–23.6.15), their specialization to
Jacobian elliptic functions (DLMF §23.6(ii)), the Weierstrass functions of the lattices
attached to a modulus (DLMF 23.6.27–23.6.29), and the inversion of `℘` by integrals
(DLMF §23.6(iv)).

## Main definitions

* `quarterK`, `modulus`, `comodulus`: the lattice quantities `K = (π/2)θ₃²(0|τ)`,
  `k = θ₂²/θ₃²` and `k' = θ₄²/θ₃²` at `z = 0`.
* `eRe`: the real lattice roots of a rectangular lattice (used in
  `DLMF.Weierstrass.RectangularIntegrals`).

## Main results

* `weierstrassZeta_eq_theta`, `weierstrassP_eq_theta`, `weierstrassSigma_add_halfPeriod_eq_theta`:
  DLMF 23.6.13–23.6.15.
* `modulus_sq_eq`, `quarterK_sq_eq`, `completeEllipticK_sq_eq`: DLMF 23.6.16–23.6.17, in lattice
  form for all generators and in the literal principal form.
* `e_one_eq_jacobi`, `e_two_eq_jacobi`, `e_three_eq_jacobi`: DLMF 23.6.18–23.6.20.
* `weierstrassP_sub_e_one_eq_cs`, `weierstrassP_sub_e_two_eq_ds`,
  `weierstrassP_sub_e_three_eq_ns`: DLMF 23.6.21–23.6.23.
* `weierstrassP_add_ω₁_sub_e_one_eq_sc`, `weierstrassP_add_ω₂_sub_e_two_eq_sd`,
  `weierstrassP_add_ω₃_sub_e_three_eq_sn`: DLMF 23.6.24–23.6.26.
* `weierstrassZeta_ns`, `weierstrassZeta_ds`, `weierstrassZeta_cs`: DLMF 23.6.27–23.6.29, the
  last with corrected sign.
* `weierstrassP_inverse_integral`: DLMF 23.6.36 for a general lattice.

## Implementation notes

Principal-modulus and lattice-quarter-period forms keep their respective domain assumptions;
see the module docstring of `DLMF.Weierstrass.Relations` for the conventions and the
correction of 23.6.29.
-/

public section

open Complex PeriodPair DLMF.Elliptic DLMF.Theta DLMF.JacobiElliptic MeasureTheory

open scoped Real

open Filter Topology

noncomputable section

namespace DLMF.Weierstrass

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

namespace HalfPeriods

variable (H : HalfPeriods)

/-- DLMF 23.6.13: with `z = πu/(2ω₁)`, `ζ(u) = η₁u/ω₁ + (π/(2ω₁)) d/dz ln θ₁(z,q)`,
`u ∉ 𝕃`. -/
@[dlmf 23.6.E13]
theorem weierstrassZeta_eq_theta {u : ℂ} (hu : u ∉ H.lattice) :
    H.weierstrassZeta u = H.eta 1 / H.ω₁ * u + π / (2 * H.ω₁) *
      (deriv (fun z ↦ jacobiThetaOneTau z H.tau) (π * u / (2 * H.ω₁)) /
        jacobiThetaOneTau (π * u / (2 * H.ω₁)) H.tau) := by
  exact H.weierstrassZeta_eq_jacobiThetaOneTau_logDeriv hu

/-- DLMF 23.6.14: with `z = πu/(2ω₁)`,
`℘(u) = (π/(2ω₁))² (θ₁'''(0,q)/(3θ₁'(0,q)) - d²/dz² ln θ₁(z,q))`, `u ∉ 𝕃`. -/
@[dlmf 23.6.E14]
theorem weierstrassP_eq_theta {u : ℂ} (hu : u ∉ H.lattice) :
    H.weierstrassP u = (π / (2 * H.ω₁)) ^ 2 *
      (thetaOneTripleDerivNull H.tau / (3 * jacobiThetaOneDerivNullTau H.tau) -
        deriv (fun z ↦ deriv (fun w ↦ jacobiThetaOneTau w H.tau) z / jacobiThetaOneTau z H.tau)
          (π * u / (2 * H.ω₁))) := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  rw [H.weierstrassP_eq_neg_deriv_jacobiThetaOneTau_logDeriv hu,
      H.eta_one_eq_thetaOneTripleDerivNull]
  field_simp
  ring

/-- DLMF 23.6.15: with `z = πu/(2ω₁)`, for `j = 1, 2, 3`,
`σ(u + ω_j)/σ(ω_j) = exp(η_ju + η₁u²/(2ω₁)) θ_{j+1}(z,q)/θ_{j+1}(0,q)`, `u ∈ ℂ`. -/
@[dlmf 23.6.E15]
theorem weierstrassSigma_add_halfPeriod_eq_theta (u : ℂ) {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    H.weierstrassSigma (u + H.halfPeriod j) / H.weierstrassSigma (H.halfPeriod j) =
      cexp (H.eta j * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) *
        jacobiThetaTau (j + 1) (π * u / (2 * H.ω₁)) H.tau / jacobiThetaTau (j + 1) 0 H.tau := by
  have hω := H.ω₁_ne_zero
  have hD := H.jacobiThetaOneDerivNullTau_tau_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hL := H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.2
  have hsum := H.eta_one_add_eta_two_add_eta_three
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  set w := π * u / (2 * H.ω₁) with hw
  rcases hj with rfl | rfl | rfl
  · rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1,
        H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
        weierstrassSigmaTheta,
      halfPeriod_one,
      show π * (u + H.ω₁) / (2 * H.ω₁) = w + π / 2 by rw [hw]; field_simp,
      show π * H.ω₁ / (2 * H.ω₁) = 0 + π / 2 by rw [zero_add]; field_simp,
      (jacobiThetaOneTau_add_sub_half_pi _ _).1, (jacobiThetaOneTau_add_sub_half_pi _ _).1]
    simp only [jacobiThetaTau]
    have e : cexp (H.eta 1 * (u + H.ω₁) ^ 2 / (2 * H.ω₁)) =
        cexp (H.eta 1 * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) *
          cexp (H.eta 1 * H.ω₁ ^ 2 / (2 * H.ω₁)) := by
      rw [← exp_add]; congr 1; field_simp; ring
    rw [e]
    have := exp_ne_zero (H.eta 1 * H.ω₁ ^ 2 / (2 * H.ω₁))
    field_simp
  · -- `j = 2`
    set c : ℂ := π / 2 + π * H.tau / 2 with hc
    have a1 := (jacobiThetaOneTau_half_periods (w - c) H.tau).2.2
    have a0 := (jacobiThetaOneTau_half_periods (0 - c) H.tau).2.2
    rw [show w - c + π / 2 + π * H.tau / 2 = w by rw [hc]; ring] at a1
    rw [show 0 - c + π / 2 + π * H.tau / 2 = 0 by rw [hc]; ring] at a0
    rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1,
        H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
        weierstrassSigmaTheta,
      halfPeriod_two,
      show π * (u + H.ω₂) / (2 * H.ω₁) = w - c by
        rw [hw, hc, HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring,
      show π * H.ω₂ / (2 * H.ω₁) = 0 - c by
        rw [hc, HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring, a1, a0]
    simp only [jacobiThetaTau]
    have e : cexp (H.eta 1 * (u + H.ω₂) ^ 2 / (2 * H.ω₁)) * thetaMultiplierM (w - c) H.tau =
        cexp (H.eta 2 * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) *
          (cexp (H.eta 1 * H.ω₂ ^ 2 / (2 * H.ω₁)) * thetaMultiplierM (0 - c) H.tau) := by
      simp only [thetaMultiplierM, ← exp_add]
      congr 1
      rw [show H.eta 2 = -H.eta 1 - H.eta 3 by linear_combination hsum, ← hL, hw]
      rw [HalfPeriods.ω₂]
      field_simp
      ring
    have hM0 : thetaMultiplierM (0 - c) H.tau ≠ 0 := exp_ne_zero _
    have hE0 := exp_ne_zero (H.eta 1 * H.ω₂ ^ 2 / (2 * H.ω₁))
    generalize cexp (H.eta 1 * (u + H.ω₂) ^ 2 / (2 * H.ω₁)) = E1 at *
    generalize thetaMultiplierM (w - c) H.tau = M1 at *
    generalize cexp (H.eta 2 * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) = X at *
    generalize cexp (H.eta 1 * H.ω₂ ^ 2 / (2 * H.ω₁)) = E0 at *
    generalize thetaMultiplierM (0 - c) H.tau = M0 at *
    field_simp
    linear_combination jacobiThetaThreeTau w H.tau * e
  · -- `j = 3`
    have b1 := (jacobiThetaFourTau_half_periods w H.tau).2.1
    have b0 := (jacobiThetaFourTau_half_periods 0 H.tau).2.1
    rw [H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1,
        H.weierstrassSigma_eq_weierstrassSigmaTheta_and_eta_three.1, weierstrassSigmaTheta,
        weierstrassSigmaTheta,
      halfPeriod_three,
      show π * (u + H.ω₃) / (2 * H.ω₁) = w + π * H.tau / 2 by
        rw [hw, HalfPeriods.tau]; field_simp,
      show π * H.ω₃ / (2 * H.ω₁) = 0 + π * H.tau / 2 by
        rw [HalfPeriods.tau, zero_add]; field_simp]
    simp only [jacobiThetaTau]
    rw [b1, b0]
    have hT0 : jacobiThetaOneTau (0 + π * H.tau / 2) H.tau ≠ 0 := by
      intro h0; rw [h0, mul_zero] at b0; exact n4 b0
    have e : cexp (H.eta 1 * (u + H.ω₃) ^ 2 / (2 * H.ω₁)) * thetaMultiplierM 0 H.tau =
        cexp (H.eta 3 * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) *
          (thetaMultiplierM w H.tau * cexp (H.eta 1 * H.ω₃ ^ 2 / (2 * H.ω₁))) := by
      simp only [thetaMultiplierM, ← exp_add]
      congr 1
      rw [← hL, hw]
      field_simp
      ring
    have hM0 : thetaMultiplierM 0 H.tau ≠ 0 := exp_ne_zero _
    have hMw : thetaMultiplierM w H.tau ≠ 0 := exp_ne_zero _
    have hE0 := exp_ne_zero (H.eta 1 * H.ω₃ ^ 2 / (2 * H.ω₁))
    generalize cexp (H.eta 1 * (u + H.ω₃) ^ 2 / (2 * H.ω₁)) = E1 at *
    generalize thetaMultiplierM w H.tau = Mw at *
    generalize cexp (H.eta 3 * u + H.eta 1 * u ^ 2 / (2 * H.ω₁)) = X at *
    generalize cexp (H.eta 1 * H.ω₃ ^ 2 / (2 * H.ω₁)) = E0 at *
    generalize thetaMultiplierM 0 H.tau = M0 at *
    generalize jacobiThetaOneTau (w + π * H.tau / 2) H.tau = T1 at *
    generalize jacobiThetaOneTau (0 + π * H.tau / 2) H.tau = T0 at *
    field_simp
    linear_combination T1 * e

/-! ### Jacobian elliptic functions (§23.6(ii)) -/

/-- The lattice quarter period `K = (π/2)θ₃²(0|τ)` of the half-periods. -/
abbrev quarterK : ℂ := completeEllipticKOfTau H.tau
/-- The lattice modulus `k = θ₂²(0|τ)/θ₃²(0|τ)`. -/
abbrev modulus : ℂ := jacobiModulusOfTau H.tau
/-- The lattice complementary modulus `k' = θ₄²(0|τ)/θ₃²(0|τ)`. -/
abbrev comodulus : ℂ := jacobiComodulusOfTau H.tau

/-- DLMF 23.6.16: `k² = (e₂ - e₃)/(e₁ - e₃)` and `k'² = (e₁ - e₂)/(e₁ - e₃)`. -/
@[dlmf 23.6.E16]
theorem modulus_sq_eq :
    H.modulus ^ 2 = (H.e 2 - H.e 3) / (H.e 1 - H.e 3) ∧
      H.comodulus ^ 2 = (H.e 1 - H.e 2) / (H.e 1 - H.e 3) := by
  obtain ⟨d3, d2⟩ := H.e_one_sub_e_three_and_e_one_sub_e_two
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hω := H.ω₁_ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show H.e 2 - H.e 3 = (H.e 1 - H.e 3) - (H.e 1 - H.e 2) by ring, d3, d2,
    modulus, comodulus, jacobiModulusOfTau, jacobiComodulusOfTau]
  constructor
  · field_simp
    linear_combination -hj
  · field_simp

/-- DLMF 23.6.17 (lattice form, all pairs of generators): with `K = (π/2)θ₃²(0|τ)` and
`K' = -iτK`, `K² = ω₁²(e₁ - e₃)` and `K'² = ω₃²(e₃ - e₁)`.
Corrected from the printed DLMF formula: the printed form uses the principal `K(k)`, which
fails for some generator pairs; with the lattice `K = (π/2)θ₃²(0|τ)` it holds for all. -/
@[dlmf 23.6.E17]
theorem quarterK_sq_eq :
    H.quarterK ^ 2 = H.ω₁ ^ 2 * (H.e 1 - H.e 3) ∧
      completeEllipticKPrimeOfTau H.tau ^ 2 = H.ω₃ ^ 2 * (H.e 3 - H.e 1) := by
  obtain ⟨d3, -⟩ := H.e_one_sub_e_three_and_e_one_sub_e_two
  have hω := H.ω₁_ne_zero
  constructor
  · rw [d3, quarterK, completeEllipticKOfTau]; field_simp
  · rw [show H.e 3 - H.e 1 = -(H.e 1 - H.e 3) by ring, d3, completeEllipticKPrimeOfTau,
                                                   completeEllipticKOfTau,
      HalfPeriods.tau]
    field_simp
    rw [I_sq]
    ring

/-- DLMF 23.6.17 (literal form): if the generators are such that `τ = iK'(k)/K(k)` for a
modulus `k` with `ℜk > 0`, `k ∉ [1, ∞)` (principal complete integrals), then
`K(k)² = ω₁²(e₁ - e₃)` and `K(k')² = ω₃²(e₃ - e₁)`.
Corrected from the printed DLMF formula: with the principal `K(k)` the printed identity fails
for some pairs of generators, so the hypothesis `τ = iK'(k)/K(k)` is added; the lattice form
`quarterK_sq_eq` holds for every pair (see the module docstring). -/
@[dlmf 23.6.E17]
theorem completeEllipticK_sq_eq {k : ℂ} (hk : k ∈ jacobiModulusDomain) (hτ : jacobiTau k = H.tau) :
    completeEllipticK k ^ 2 = H.ω₁ ^ 2 * (H.e 1 - H.e 3) ∧
      completeEllipticKPrime k ^ 2 = H.ω₃ ^ 2 * (H.e 3 - H.e 1) := by
  obtain ⟨-, -, hK⟩ := jacobi_inversion_k hk
  rw [hτ] at hK
  obtain ⟨q1, q2⟩ := H.quarterK_sq_eq
  have hK0 : completeEllipticK k ≠ 0 := by
    rw [← hK, completeEllipticKOfTau]
    exact mul_ne_zero (by simp [Real.pi_ne_zero])
        (pow_ne_zero _ (jacobiThetaThreeTau_zero_ne_zero H.tau_im_pos))
  have hKp : completeEllipticKPrime k = completeEllipticKPrimeOfTau H.tau := by
    rw [completeEllipticKPrimeOfTau, hK, ← hτ, jacobiTau]
    field_simp
    rw [I_sq]; ring
  refine ⟨?_, ?_⟩
  · rw [← hK]; exact q1
  · rw [hKp]; exact q2

/-- DLMF 23.6.18: `e₁ = K²(1 + k'²)/(3ω₁²)`. -/
@[dlmf 23.6.E18]
theorem e_one_eq_jacobi :
    H.e 1 = H.quarterK ^ 2 / (3 * H.ω₁ ^ 2) * (1 + H.comodulus ^ 2) := by
  have h := H.e_one_eq_theta
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hω := H.ω₁_ne_zero
  rw [h, quarterK, comodulus, completeEllipticKOfTau, jacobiComodulusOfTau]
  field_simp
  linear_combination (-12 : ℂ) * hj

/-- DLMF 23.6.19: `e₂ = K²(k² - k'²)/(3ω₁²)`. -/
@[dlmf 23.6.E19]
theorem e_two_eq_jacobi :
    H.e 2 = H.quarterK ^ 2 / (3 * H.ω₁ ^ 2) * (H.modulus ^ 2 - H.comodulus ^ 2) := by
  have h := H.e_two_eq_theta
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hω := H.ω₁_ne_zero
  rw [h, quarterK, comodulus, modulus, completeEllipticKOfTau, jacobiComodulusOfTau,
      jacobiModulusOfTau]
  field_simp
  ring

/-- DLMF 23.6.20: `e₃ = -K²(1 + k²)/(3ω₁²)`. -/
@[dlmf 23.6.E20]
theorem e_three_eq_jacobi :
    H.e 3 = -(H.quarterK ^ 2 / (3 * H.ω₁ ^ 2)) * (1 + H.modulus ^ 2) := by
  have h := H.e_three_eq_theta
  have hj := jacobiThetaNull_fourth_power H.tau H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at hj
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hω := H.ω₁_ne_zero
  rw [h, quarterK, modulus, completeEllipticKOfTau, jacobiModulusOfTau]
  field_simp
  linear_combination (12 : ℂ) * hj

/-- The Jacobi theta argument at `Kz/ω₁` is `πz/(2ω₁)`. -/
private lemma jacobiThetaArgumentOfTau_quarterK_mul_div (z : ℂ) :
    jacobiThetaArgumentOfTau (H.quarterK * z / H.ω₁) H.tau = π * z / (2 * H.ω₁) := by
  have hω := H.ω₁_ne_zero
  have n3 := (jacobiThetaNullTau_ne_zero H.tau_im_pos).2.1
  simp only [jacobiThetaThreeNullTau] at n3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [jacobiThetaArgumentOfTau, quarterK, completeEllipticKOfTau]
  field_simp

/-- `θ₁(w) ≠ 0` at `w = πz/(2ω₁)` for `z ∉ 𝕃`. -/
theorem jacobiThetaOneTau_pi_mul_div_ne_zero {z : ℂ} (hz : z ∉ H.lattice) :
    jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
  intro h0; apply hz; apply (H.weierstrassSigmaTheta_eq_zero_iff z).mp
  simp only [weierstrassSigmaTheta, h0, mul_zero, zero_div]

/-- DLMF 23.6.21: `℘(z) - e₁ = (K²/ω₁²) cs²(Kz/ω₁, k)`, `z ∉ 𝕃`. -/
@[dlmf 23.6.E21]
theorem weierstrassP_sub_e_one_eq_cs {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 1 =
      H.quarterK ^ 2 / H.ω₁ ^ 2 * jacobiCsOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  rw [H.weierstrassP_sub_e_one_eq_jacobiTheta_sq hz, jacobiCsOfTau, jacobiPQOfTau,
      H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau]
  field_simp

/-- DLMF 23.6.22: `℘(z) - e₂ = (K²/ω₁²) ds²(Kz/ω₁, k)`, `z ∉ 𝕃`. -/
@[dlmf 23.6.E22]
theorem weierstrassP_sub_e_two_eq_ds {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 2 =
      H.quarterK ^ 2 / H.ω₁ ^ 2 * jacobiDsOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  rw [H.weierstrassP_sub_e_two_eq_jacobiTheta_sq hz, jacobiDsOfTau, jacobiPQOfTau,
      H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau]
  field_simp

/-- DLMF 23.6.23: `℘(z) - e₃ = (K²/ω₁²) ns²(Kz/ω₁, k)`, `z ∉ 𝕃`. -/
@[dlmf 23.6.E23]
theorem weierstrassP_sub_e_three_eq_ns {z : ℂ} (hz : z ∉ H.lattice) :
    H.weierstrassP z - H.e 3 =
      H.quarterK ^ 2 / H.ω₁ ^ 2 * jacobiNsOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  rw [H.weierstrassP_sub_e_three_eq_jacobiTheta_sq hz, jacobiNsOfTau, jacobiPQOfTau,
      H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau]
  field_simp

/-- DLMF 23.6.24: `℘(z + ω₁) - e₁ = (Kk'/ω₁)² sc²(Kz/ω₁, k)`, `z + ω₁ ∉ 𝕃`. -/
@[dlmf 23.6.E24]
theorem weierstrassP_add_ω₁_sub_e_one_eq_sc {z : ℂ} (hz : z + H.ω₁ ∉ H.lattice) :
    H.weierstrassP (z + H.ω₁) - H.e 1 =
      (H.quarterK * H.comodulus / H.ω₁) ^ 2 * jacobiScOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hw : π * (z + H.ω₁) / (2 * H.ω₁) = π * z / (2 * H.ω₁) + π / 2 := by field_simp
  rw [hw] at hθ
  have a : jacobiThetaTwoTau (π * z / (2 * H.ω₁) + π / 2) H.tau =
      -jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau := by
    rw [(jacobiThetaTwoTau_half_periods _ _).1, add_assoc, add_halves, jacobiThetaOneTau_add_pi]
  rw [(jacobiThetaOneTau_add_sub_half_pi _ _).1] at hθ
  rw [H.weierstrassP_sub_e_one_eq_jacobiTheta_sq hz, hw, a,
      (jacobiThetaOneTau_add_sub_half_pi _ _).1, jacobiScOfTau, jacobiPQOfTau,
    H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau,
    comodulus, jacobiComodulusOfTau]
  field_simp

/-- DLMF 23.6.25: `℘(z + ω₂) - e₂ = -(Kkk'/ω₁)² sd²(Kz/ω₁, k)`, `z + ω₂ ∉ 𝕃`. -/
@[dlmf 23.6.E25]
theorem weierstrassP_add_ω₂_sub_e_two_eq_sd {z : ℂ} (hz : z + H.ω₂ ∉ H.lattice) :
    H.weierstrassP (z + H.ω₂) - H.e 2 =
      -(H.quarterK * H.modulus * H.comodulus / H.ω₁) ^ 2 *
        jacobiSdOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  set c : ℂ := π / 2 + π * H.tau / 2 with hc
  have hw : π * (z + H.ω₂) / (2 * H.ω₁) = π * z / (2 * H.ω₁) - c := by
    rw [hc, HalfPeriods.tau, HalfPeriods.ω₂]; field_simp; ring
  rw [hw] at hθ
  have a := (jacobiThetaThreeTau_half_periods ((π * z / (2 * H.ω₁)) - c) H.tau).2.2
  have b := (jacobiThetaOneTau_half_periods ((π * z / (2 * H.ω₁)) - c) H.tau).2.2
  rw [show (π * z / (2 * H.ω₁)) - c + π / 2 + π * H.tau / 2 = (π * z / (2 * H.ω₁)) by
    rw [hc]; ring] at a b
  have hM : thetaMultiplierM ((π * z / (2 * H.ω₁)) - c) H.tau ≠ 0 := exp_ne_zero _
  have hθ3 : jacobiThetaThreeTau (π * z / (2 * H.ω₁)) H.tau ≠ 0 := by
    intro h0; rw [h0, mul_zero] at b; exact hθ b
  rw [H.weierstrassP_sub_e_two_eq_jacobiTheta_sq hz, hw, jacobiSdOfTau, jacobiPQOfTau,
      H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau,
    modulus, jacobiModulusOfTau, comodulus, jacobiComodulusOfTau]
  rw [a, b]
  generalize thetaMultiplierM (π * z / (2 * H.ω₁) - c) H.tau = M at *
  generalize jacobiThetaOneTau (π * z / (2 * H.ω₁)) H.tau = T1 at *
  generalize jacobiThetaThreeTau (π * z / (2 * H.ω₁)) H.tau = T3 at *
  field_simp
  rw [show (I : ℂ) ^ 2 = -1 from I_sq]
  ring

/-- DLMF 23.6.26: `℘(z + ω₃) - e₃ = (Kk/ω₁)² sn²(Kz/ω₁, k)`, `z + ω₃ ∉ 𝕃`. -/
@[dlmf 23.6.E26]
theorem weierstrassP_add_ω₃_sub_e_three_eq_sn {z : ℂ} (hz : z + H.ω₃ ∉ H.lattice) :
    H.weierstrassP (z + H.ω₃) - H.e 3 =
      (H.quarterK * H.modulus / H.ω₁) ^ 2 * jacobiSnOfTau (H.quarterK * z / H.ω₁) H.tau ^ 2 := by
  have hω := H.ω₁_ne_zero
  have hθ := H.jacobiThetaOneTau_pi_mul_div_ne_zero hz
  obtain ⟨n2, n3, n4⟩ := jacobiThetaNullTau_ne_zero H.tau_im_pos
  simp only [jacobiThetaTwoNullTau, jacobiThetaThreeNullTau, jacobiThetaFourNullTau] at n2 n3 n4
  have hw : π * (z + H.ω₃) / (2 * H.ω₁) = π * z / (2 * H.ω₁) + π * H.tau / 2 := by
    rw [HalfPeriods.tau]; field_simp
  rw [hw] at hθ
  set w := π * z / (2 * H.ω₁)
  have a := (jacobiThetaOneTau_half_periods w H.tau).2.1
  have b := (jacobiThetaFourTau_half_periods w H.tau).2.1
  have hM : thetaMultiplierM w H.tau ≠ 0 := exp_ne_zero _
  rw [H.weierstrassP_sub_e_three_eq_jacobiTheta_sq hz, hw, jacobiSnOfTau, jacobiPQOfTau,
      H.jacobiThetaArgumentOfTau_quarterK_mul_div]
  simp only [jacobiGlaisher, jacobiLetterTheta, reduceCtorEq, ite_false, quarterK,
      completeEllipticKOfTau,
    modulus, jacobiModulusOfTau]
  rw [a, b]
  field_simp

end HalfPeriods

/-- Points off a period lattice: every point has a punctured neighbourhood avoiding `𝕃`. -/
private lemma eventually_notMem_lattice (L : PeriodPair) (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, w ∉ L.lattice := by
  have hU : IsOpen ((L.lattice : Set ℂ) \ {a})ᶜ := L.isOpen_compl_lattice_sdiff
  have ha : a ∈ ((L.lattice : Set ℂ) \ {a})ᶜ := by simp
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ha), self_mem_nhdsWithin] with w hw hwa
  intro hwL; exact hw ⟨hwL, hwa⟩

/-- `ζ` is meromorphic. -/
private lemma meromorphicAt_weierstrassZeta (L : PeriodPair) (a : ℂ) :
    MeromorphicAt (L.weierstrassZeta) a := by
  by_cases ha : a ∈ L.lattice
  · have h := (analyticAt_weierstrassZeta_sub L ha).meromorphicAt.add
      ((MeromorphicAt.id a).sub (MeromorphicAt.const a a)).inv
    convert h using 1; funext z; simp
  · exact (analyticOnNhd_weierstrassZeta L a ha).meromorphicAt

/-- The function `F(w) = ζ(w) - ζ(w + s) + ζ(s)` used to identify an antiperiodic elliptic
function with simple poles on `𝕃 ∪ (𝕃 - s)`. -/
private def zetaShiftSum (L : PeriodPair) (s w : ℂ) : ℂ :=
  L.weierstrassZeta w - L.weierstrassZeta (w + s) + L.weierstrassZeta s

/-- Quasi-periodicity of `ζ` under the lattice vector `2s`: `ζ(w + 2s) = ζ(w) + 2ζ(s)` for
`w ∉ 𝕃`, `s ∉ 𝕃` and `2s ∈ 𝕃`. -/
private lemma weierstrassZeta_add_two_mul (L : PeriodPair) {s w : ℂ} (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice) (hw : w ∉ L.lattice) :
    L.weierstrassZeta (w + 2 * s) = L.weierstrassZeta w + 2 * L.weierstrassZeta s := by
  have hns : -s ∉ L.lattice := fun h => hs (by simpa using L.lattice.neg_mem h)
  have := weierstrassZeta_add_sub_eq_of_mem L h2s hw hns
  rw [show -s + 2 * s = s by ring, weierstrassZeta_neg] at this
  linear_combination this

/-- `ζ(w) - ζ(w + s) + ζ(s)` is `𝕃`-periodic off `𝕃 ∪ (𝕃 - s)`. -/
private lemma zetaShiftSum_add_mem (L : PeriodPair) {s w l : ℂ} (hw : w ∉ L.lattice)
    (hws : w + s ∉ L.lattice) (hl : l ∈ L.lattice) :
    zetaShiftSum L s (w + l) = zetaShiftSum L s w := by
  have := weierstrassZeta_add_sub_eq_of_mem L hl hw hws
  simp only [zetaShiftSum, show w + l + s = w + s + l by ring]
  linear_combination this

/-- For `2s ∈ 𝕃`, `ζ(w) - ζ(w + s) + ζ(s)` changes sign under `w ↦ w + s`. -/
private lemma zetaShiftSum_add_self (L : PeriodPair) {s w : ℂ} (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice) (hw : w ∉ L.lattice) :
    zetaShiftSum L s (w + s) = -zetaShiftSum L s w := by
  simp only [zetaShiftSum, show w + s + s = w + 2 * s by ring,
    weierstrassZeta_add_two_mul L hs h2s hw]
  ring

/-- For `2s ∈ 𝕃`, `ζ(w) - ζ(w + s) + ζ(s)` is odd off `𝕃 - s`. -/
private lemma zetaShiftSum_neg (L : PeriodPair) {s w : ℂ} (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice) (hws : w + s ∉ L.lattice) :
    zetaShiftSum L s (-w) = -zetaShiftSum L s w := by
  have hw' : -w - s ∉ L.lattice := fun h => hws (by
    simpa [show -(-w - s) = w + s by ring] using L.lattice.neg_mem h)
  have e1 : L.weierstrassZeta (-w + s) = -L.weierstrassZeta (w + s) +
      2 * L.weierstrassZeta s := by
    rw [show -w + s = (-w - s) + 2 * s by ring, weierstrassZeta_add_two_mul L hs h2s hw',
      show -w - s = -(w + s) by ring, weierstrassZeta_neg]
  simp only [zetaShiftSum, e1, weierstrassZeta_neg]
  ring

/-- Near any point, punctured nearby points `w` satisfy `w ∉ 𝕃` and `w + s ∉ 𝕃`. -/
private lemma eventually_notMem_lattice_and_add (L : PeriodPair) (s a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, w ∉ L.lattice ∧ w + s ∉ L.lattice := by
  have h2 : ∀ᶠ w in 𝓝[≠] a, w + s ∉ L.lattice := by
    have ht : Tendsto (fun w => w + s) (𝓝[≠] a) (𝓝[≠] (a + s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const).tendsto a |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with w hw
            exact fun h => hw (add_right_cancel h))
    exact ht.eventually (eventually_notMem_lattice L (a + s))
  exact (eventually_notMem_lattice L a).and h2

/-- The set of `w` with `w ∉ 𝕃` and `w + s ∉ 𝕃` is open. -/
private lemma isOpen_notMem_lattice_and_add (L : PeriodPair) (s : ℂ) :
    IsOpen {w : ℂ | w ∉ L.lattice ∧ w + s ∉ L.lattice} := by
  have h1 : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  exact h1.inter (h1.preimage (continuous_id.add continuous_const))

/-- `ζ(w) - ζ(w + s) + ζ(s)` is meromorphic. -/
private lemma meromorphicAt_zetaShiftSum (L : PeriodPair) (s a : ℂ) :
    MeromorphicAt (zetaShiftSum L s) a := by
  have e : zetaShiftSum L s =
      (L.weierstrassZeta - L.weierstrassZeta ∘ fun w => w + s) + fun _ => L.weierstrassZeta s := by
    funext w; simp [zetaShiftSum]
  rw [e]
  exact ((meromorphicAt_weierstrassZeta L a).sub
    ((meromorphicAt_weierstrassZeta L (a + s)).comp_analyticAt (g := fun w : ℂ => w + s)
      (by fun_prop))).add (MeromorphicAt.const _ a)

/-- `ζ(w) - ζ(w + s) + ζ(s)` is analytic at `a` when `a ∉ 𝕃` and `a + s ∉ 𝕃`. -/
private lemma analyticAt_zetaShiftSum (L : PeriodPair) {s a : ℂ} (ha : a ∉ L.lattice)
    (has : a + s ∉ L.lattice) : AnalyticAt ℂ (zetaShiftSum L s) a := by
  have h1 := analyticOnNhd_weierstrassZeta L a ha
  have h2 := (analyticOnNhd_weierstrassZeta L (a + s) has).comp_of_eq
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + s) a) rfl
  exact (h1.sub h2).add analyticAt_const

/-- For `s ∉ 𝕃` with `2s ∈ 𝕃`, neither `s/2` nor `s/2 + s` lies in `𝕃`. -/
private lemma half_notMem_lattice_and_add (L : PeriodPair) {s : ℂ} (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice) : s / 2 ∉ L.lattice ∧ s / 2 + s ∉ L.lattice := by
  have hh : s / 2 ∉ L.lattice := by
    intro h
    have := L.lattice.add_mem h h
    rw [show s / 2 + s / 2 = s by ring] at this
    exact hs this
  refine ⟨hh, fun h => hh ?_⟩
  have := L.lattice.sub_mem h2s h
  rwa [show 2 * s - (s / 2 + s) = s / 2 by ring] at this

/-- Adding a lattice vector does not change whether a point lies in `𝕃`. -/
private lemma add_mem_lattice_iff (L : PeriodPair) {w l : ℂ} (hl : l ∈ L.lattice) :
    w + l ∈ L.lattice ↔ w ∈ L.lattice :=
  ⟨fun h => by simpa using L.lattice.sub_mem h hl, fun h => L.lattice.add_mem h hl⟩

/-- The set `𝕃 ∪ (𝕃 - s)` is invariant under translation by lattice vectors. -/
private lemma mem_lattice_or_add_add_mem_iff (L : PeriodPair) {s w l : ℂ}
    (hl : l ∈ L.lattice) :
    (w + l ∈ L.lattice ∨ w + l + s ∈ L.lattice) ↔ (w ∈ L.lattice ∨ w + s ∈ L.lattice) := by
  rw [add_mem_lattice_iff L hl, show w + l + s = w + s + l by ring, add_mem_lattice_iff L hl]

/-- For `2s ∈ 𝕃`, the set `𝕃 ∪ (𝕃 - s)` is invariant under translation by `s`. -/
private lemma mem_lattice_or_add_add_self_iff (L : PeriodPair) {s w : ℂ}
    (h2s : 2 * s ∈ L.lattice) :
    (w + s ∈ L.lattice ∨ w + s + s ∈ L.lattice) ↔ (w ∈ L.lattice ∨ w + s ∈ L.lattice) := by
  rw [show w + s + s = w + 2 * s by ring, add_mem_lattice_iff L h2s]; tauto

/-- For `2s ∈ 𝕃`, the set `𝕃 ∪ (𝕃 - s)` is invariant under `w ↦ -w`. -/
private lemma mem_lattice_or_add_neg_iff (L : PeriodPair) {s w : ℂ}
    (h2s : 2 * s ∈ L.lattice) :
    (-w ∈ L.lattice ∨ -w + s ∈ L.lattice) ↔ (w ∈ L.lattice ∨ w + s ∈ L.lattice) := by
  rw [neg_mem_iff, show -w + s = -(w + s) + 2 * s by ring, add_mem_lattice_iff L h2s,
    neg_mem_iff]

/-- A function `G` that is `𝕃`-periodic, changes sign under `w ↦ w + s` and has nonnegative
order at `0` has nonnegative order at every point of `𝕃 ∪ (𝕃 - s)`. -/
private lemma meromorphicOrderAt_nonneg_of_antiperiodic {L : PeriodPair} {s : ℂ}
    {G : ℂ → ℂ} (hGl : ∀ w, ∀ l ∈ L.lattice, G (w + l) = G w) (hGs : ∀ w, G (w + s) = -G w)
    (hord0 : 0 ≤ meromorphicOrderAt G 0) {x : ℂ} (hx : x ∈ L.lattice ∨ x + s ∈ L.lattice) :
    0 ≤ meromorphicOrderAt G x := by
  have h1 := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ))
    (c := x) (f := G)
  rw [zero_add] at h1
  rcases hx with hx | hx
  · have e : G ∘ (· + x) = G := funext fun w => hGl w x hx
    rw [e] at h1
    rw [← h1]; exact hord0
  · have e : G ∘ (· + x) = (-1 : ℂ) • G := by
      funext w
      have h1 := hGs (w + x)
      rw [show w + x + s = w + (x + s) by ring, hGl w _ hx] at h1
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1
    rw [e, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num)] at h1
    rw [← h1]; exact hord0

/-- Liouville identification: an odd elliptic function `f` for `𝕃` with `f(z + s) = -f(z)`
(`2s ∈ 𝕃`, `s ∉ 𝕃`), poles only on `𝕃 ∪ (𝕃 - s)` and `f(z) - 1/z` regular at `0` equals
`ζ(z) - ζ(z + s) + ζ(s)`. -/
private lemma weierstrassZeta_sub_add_eq_of_antiperiodic (L : PeriodPair) {s : ℂ}
    (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice) {f : ℂ → ℂ} (hfm : ∀ z, MeromorphicAt f z)
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) (hanti : ∀ z, f (z + s) = -f z)
    (hodd : ∀ z, f (-z) = -f z)
    (han : ∀ z, z ∉ L.lattice → z + s ∉ L.lattice → AnalyticAt ℂ f z)
    (h0 : ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (fun z => f z - 1 / z) =ᶠ[𝓝[≠] 0] A)
    {z : ℂ} (hz : z ∉ L.lattice) (hz' : z + s ∉ L.lattice) :
    L.weierstrassZeta z - L.weierstrassZeta (z + s) + L.weierstrassZeta s = f z := by
  classical
  set ζ := L.weierstrassZeta with hζ
  set P : ℂ → Prop := fun w => w ∈ L.lattice ∨ w + s ∈ L.lattice with hP
  set F : ℂ → ℂ := zetaShiftSum L s with hF
  set G : ℂ → ℂ := fun w => if P w then 0 else F w - f w with hG
  have hPl : ∀ w, ∀ l ∈ L.lattice, (P (w + l) ↔ P w) := fun w l hl => by
    simp only [hP]; exact mem_lattice_or_add_add_mem_iff L hl
  have hPs : ∀ w, (P (w + s) ↔ P w) := fun w => by
    simp only [hP]; exact mem_lattice_or_add_add_self_iff L h2s
  have hPneg : ∀ w, (P (-w) ↔ P w) := fun w => by
    simp only [hP]; exact mem_lattice_or_add_neg_iff L h2s
  have hFl : ∀ w, ¬ P w → ∀ l ∈ L.lattice, F (w + l) = F w := fun w hw l hl => by
    simp only [hP, not_or] at hw
    exact zetaShiftSum_add_mem L hw.1 hw.2 hl
  have hFs : ∀ w, ¬ P w → F (w + s) = -F w := fun w hw => by
    simp only [hP, not_or] at hw
    exact zetaShiftSum_add_self L hs h2s hw.1
  have hFneg : ∀ w, ¬ P w → F (-w) = -F w := fun w hw => by
    simp only [hP, not_or] at hw
    exact zetaShiftSum_neg L hs h2s hw.2
  have hGl : ∀ w, ∀ l ∈ L.lattice, G (w + l) = G w := by
    intro w l hl
    by_cases hw : P w
    · simp [hG, hw, (hPl w l hl).mpr hw]
    · simp only [hG, hw, (hPl w l hl).not.mpr hw, ite_false, hFl w hw l hl, hper w l hl]
  have hGs : ∀ w, G (w + s) = -G w := by
    intro w
    by_cases hw : P w
    · simp [hG, hw, (hPs w).mpr hw]
    · simp only [hG, hw, (hPs w).not.mpr hw, ite_false, hFs w hw, hanti]; ring
  have hGneg : ∀ w, G (-w) = -G w := by
    intro w
    by_cases hw : P w
    · simp [hG, hw, (hPneg w).mpr hw]
    · simp only [hG, hw, (hPneg w).not.mpr hw, ite_false, hFneg w hw, hodd]; ring
  -- local structure
  have hPev : ∀ a, ∀ᶠ w in 𝓝[≠] a, ¬ P w := fun a => by
    filter_upwards [eventually_notMem_lattice_and_add L s a] with w hw
    simp only [hP, not_or]; exact hw
  have hGev : ∀ a, G =ᶠ[𝓝[≠] a] fun w => F w - f w := by
    intro a
    filter_upwards [hPev a] with w hw
    simp [hG, hw]
  have hFm : ∀ a, MeromorphicAt F a := fun a => meromorphicAt_zetaShiftSum L s a
  have hGm : Meromorphic G := fun a =>
    ((hFm a).sub (hfm a)).congr (hGev a).symm
  have hGan : ∀ a, ¬ P a → AnalyticAt ℂ G a := by
    intro a ha
    simp only [hP, not_or] at ha
    have hopen : IsOpen {w : ℂ | ¬ P w} := by
      convert isOpen_notMem_lattice_and_add L s using 1
      ext w; simp [hP]
    refine ((analyticAt_zetaShiftSum L ha.1 ha.2).sub (han a ha.1 ha.2)).congr ?_
    filter_upwards [hopen.mem_nhds (show ¬ P a by simp [hP, ha.1, ha.2])] with w hw
    simp [hG, hF, hw]
  -- orders
  have hord0 : 0 ≤ meromorphicOrderAt G 0 := by
    obtain ⟨A, hA, hfA⟩ := h0
    have h1 := analyticAt_weierstrassZeta_sub L L.lattice.zero_mem
    have h2 := (analyticOnNhd_weierstrassZeta L (0 + s) (by simpa using hs)).comp_of_eq
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w + s) 0) rfl
    have hev : G =ᶠ[𝓝[≠] 0] fun w => (ζ w - 1 / (w - 0)) - ζ (w + s) + ζ s - A w := by
      filter_upwards [hGev 0, hfA] with w hw hwA
      rw [hw, ← hwA]; simp only [hF, zetaShiftSum, hζ, sub_zero]; ring
    rw [meromorphicOrderAt_congr hev]
    exact (((h1.sub h2).add analyticAt_const).sub hA).meromorphicOrderAt_nonneg
  have hord : ∀ x, 0 ≤ meromorphicOrderAt G x := by
    intro x
    by_cases hx : P x
    · exact meromorphicOrderAt_nonneg_of_antiperiodic hGl hGs hord0 hx
    · exact (hGan x hx).meromorphicOrderAt_nonneg
  obtain ⟨c, hc⟩ := exists_eq_const_of_periodic_of_order_nonneg L hGm hGl hord
  have hhalf : ¬ P (s / 2) := by
    simp only [hP, not_or]; exact half_notMem_lattice_and_add L hs h2s
  have hhalf' : ¬ P (-(s / 2)) := (hPneg _).not.mpr hhalf
  have hc0 : c = 0 := by
    have e1 := hc _ (hGan _ hhalf)
    have e2 := hc _ (hGan _ hhalf')
    rw [hGneg, e1] at e2
    linear_combination -e2 / 2
  have hzP : ¬ P z := by simp [hP, hz, hz']
  have := hc z (hGan z hzP)
  rw [hc0] at this
  simp only [hG, hzP, ite_false, hF, zetaShiftSum] at this
  exact sub_eq_zero.mp this

/-- Linear independence of the generators of a period lattice, with real coefficients. -/
private lemma eq_zero_of_real_combination (L : PeriodPair) {a b : ℝ}
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ = 0) : a = 0 ∧ b = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep a b (by simpa [Complex.real_smul] using h)
  exact this

/-- A function periodic under both generators is periodic under the lattice. -/
private lemma periodic_lattice_of_generators (L : PeriodPair) {f : ℂ → ℂ}
    (h1 : ∀ z, f (z + L.ω₁) = f z) (h2 : ∀ z, f (z + L.ω₂) = f z) :
    ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z := by
  intro z l hl
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  have p1 : Function.Periodic f L.ω₁ := h1
  have p2 : Function.Periodic f L.ω₂ := h2
  rw [← add_assoc, (p2.int_mul n) (z + m * L.ω₁), (p1.int_mul m) z]

open DLMF.JacobiElliptic in
/-- The Liouville identification specialized to `ps(z, k)`, `p ≠ s`. -/
private lemma weierstrassZeta_sub_add_eq_jacobiPQ_s {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    {p : JacobiLetter} (hp : p ≠ .s) (L : PeriodPair) {s : ℂ} (hs : s ∉ L.lattice)
    (h2s : 2 * s ∈ L.lattice)
    (h1 : ∀ z, jacobiPQ p .s (z + L.ω₁) k = jacobiPQ p .s z k)
    (h2 : ∀ z, jacobiPQ p .s (z + L.ω₂) k = jacobiPQ p .s z k)
    (hanti : ∀ z, jacobiPQ p .s (z + s) k = -jacobiPQ p .s z k)
    (hcong : ∀ z ∈ jacobiCongruentk 0 k, z ∈ L.lattice ∨ z + s ∈ L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice) (hz' : z + s ∉ L.lattice) :
    L.weierstrassZeta z - L.weierstrassZeta (z + s) + L.weierstrassZeta s =
      jacobiPQ p .s z k :=
  weierstrassZeta_sub_add_eq_of_antiperiodic L hs h2s (f := fun w => jacobiPQ p .s w k)
    (fun w => (poleDichotomy_jacobiPQ hk hp).meromorphicAt w)
    (periodic_lattice_of_generators L (f := fun w => jacobiPQ p .s w k) h1 h2) hanti
    (fun w => by rw [jacobiPQ_neg]; simp [hp])
    (fun w hw hw' => analyticAt_jacobiPQ_s hk hp fun h => (hcong w h).elim hw hw')
    (exists_analyticAt_jacobiPQ_s_sub_one_div hk hp) hz hz'

/-- DLMF 23.6.27: for a modulus `k` (`ℜk > 0`, `k ∉ [1, ∞)`), `K = K(k)`, `K' = K(k')` and
`𝕃₁` the lattice with generators `4K, 2iK'`,
`ζ(z|𝕃₁) - ζ(z + 2K|𝕃₁) + ζ(2K|𝕃₁) = ns(z, k)` for `z, z + 2K ∉ 𝕃₁`. -/
@[dlmf 23.6.E27]
theorem weierstrassZeta_ns {k : ℂ} (hk : k ∈ jacobiModulusDomain) (L : PeriodPair)
    (h₁ : L.ω₁ = 4 * completeEllipticK k) (h₂ : L.ω₂ = 2 * I * completeEllipticKPrime k) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z + 2 * completeEllipticK k ∉ L.lattice) :
    L.weierstrassZeta z - L.weierstrassZeta (z + 2 * completeEllipticK k) +
      L.weierstrassZeta (2 * completeEllipticK k) = jacobiNs z k := by
  refine weierstrassZeta_sub_add_eq_jacobiPQ_s hk (p := .n) (by decide) L ?_ ?_ ?_ ?_
    (fun w => (jacobiNs_shift hk w).2.2.2.1) ?_ hz hz'
  · intro h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    have h0 : (((m : ℝ) - 1 / 2 : ℝ) : ℂ) * L.ω₁ + ((n : ℝ) : ℂ) * L.ω₂ = 0 := by
      rw [h₁, h₂] at hmn ⊢; push_cast; linear_combination hmn
    have := (eq_zero_of_real_combination L h0).1
    have h2 : (2 * m : ℝ) = 1 := by linarith
    have : (2 * m : ℤ) = 1 := by exact_mod_cast h2
    omega
  · exact PeriodPair.mem_lattice.mpr ⟨1, 0, by rw [h₁]; push_cast; ring⟩
  · intro w
    change jacobiNs (w + L.ω₁) k = jacobiNs w k
    rw [h₁, show w + 4 * completeEllipticK k = w + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiNs_shift hk _).2.2.2.1, (jacobiNs_shift hk w).2.2.2.1, neg_neg]
  · intro w
    rw [h₂, show 2 * I * completeEllipticKPrime k = 2 * (I * completeEllipticKPrime k) by ring]
    exact (jacobiNs_shift hk w).2.2.2.2.2
  · rintro w ⟨m, n, rfl⟩
    rcases Int.even_or_odd' m with ⟨a, rfl | rfl⟩
    · left; exact PeriodPair.mem_lattice.mpr ⟨a, n, by rw [h₁, h₂]; push_cast; ring⟩
    · right; exact PeriodPair.mem_lattice.mpr ⟨a + 1, n, by rw [h₁, h₂]; push_cast; ring⟩

/-- DLMF 23.6.28: with `𝕃₂` generated by `2K - 2iK'`, `2K + 2iK'`,
`ζ(z|𝕃₂) - ζ(z + 2K|𝕃₂) + ζ(2K|𝕃₂) = ds(z, k)` for `z, z + 2K ∉ 𝕃₂`. -/
@[dlmf 23.6.E28]
theorem weierstrassZeta_ds {k : ℂ} (hk : k ∈ jacobiModulusDomain) (L : PeriodPair)
    (h₁ : L.ω₁ = 2 * completeEllipticK k - 2 * I * completeEllipticKPrime k)
    (h₂ : L.ω₂ = 2 * completeEllipticK k + 2 * I * completeEllipticKPrime k) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z + 2 * completeEllipticK k ∉ L.lattice) :
    L.weierstrassZeta z - L.weierstrassZeta (z + 2 * completeEllipticK k) +
      L.weierstrassZeta (2 * completeEllipticK k) = jacobiDs z k := by
  refine weierstrassZeta_sub_add_eq_jacobiPQ_s hk (p := .d) (by decide) L ?_ ?_ ?_ ?_
    (fun w => (jacobiDs_shift hk w).2.2.2.1) ?_ hz hz'
  · intro h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    have h0 : (((m : ℝ) - 1 / 2 : ℝ) : ℂ) * L.ω₁ + (((n : ℝ) - 1 / 2 : ℝ) : ℂ) * L.ω₂ = 0 := by
      rw [h₁, h₂] at hmn ⊢; push_cast; linear_combination hmn
    have := (eq_zero_of_real_combination L h0).1
    have h2 : (2 * m : ℝ) = 1 := by linarith
    have : (2 * m : ℤ) = 1 := by exact_mod_cast h2
    omega
  · exact PeriodPair.mem_lattice.mpr ⟨1, 1, by rw [h₁, h₂]; push_cast; ring⟩
  · intro w
    change jacobiDs (w + L.ω₁) k = jacobiDs w k
    have e := (jacobiDs_shift hk (w - 2 * (I * completeEllipticKPrime k))).2.2.2.2.2
    rw [sub_add_cancel] at e
    rw [h₁, show w + (2 * completeEllipticK k - 2 * I * completeEllipticKPrime k) =
      (w - 2 * (I * completeEllipticKPrime k)) + 2 * completeEllipticK k by ring,
      (jacobiDs_shift hk _).2.2.2.1, e]
  · intro w
    rw [h₂, show w + (2 * completeEllipticK k + 2 * I * completeEllipticKPrime k) =
      w + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k) by ring]
    exact (jacobiDs_shift hk w).2.2.2.2.1
  · rintro w ⟨m, n, rfl⟩
    rcases Int.even_or_odd' (m + n) with ⟨c, hc | hc⟩
    · left
      exact PeriodPair.mem_lattice.mpr ⟨m - c, c, by
        rw [h₁, h₂]; have : (n : ℂ) = 2 * c - m := by
          rw [show (n : ℂ) = ((n : ℤ) : ℂ) from rfl]; push_cast [show n = 2 * c - m by omega]
          ring
        rw [this]; push_cast; ring⟩
    · right
      exact PeriodPair.mem_lattice.mpr ⟨m - c, c + 1, by
        rw [h₁, h₂]; have : (n : ℂ) = 2 * c + 1 - m := by
          push_cast [show n = 2 * c + 1 - m by omega]; ring
        rw [this]; push_cast; ring⟩

/-- DLMF 23.6.29, **corrected sign**: with `𝕃₃` generated by `2K`, `4iK'`,
`ζ(z|𝕃₃) - ζ(z + 2iK'|𝕃₃) + ζ(2iK'|𝕃₃) = cs(z, k)` for `z, z + 2iK' ∉ 𝕃₃`.
Corrected from the printed DLMF formula: DLMF prints `- ζ(2iK'|𝕃₃)` for the last term, which
is false (difference about `-0.49i` at `k² = 0.3`; see the module docstring). -/
@[dlmf 23.6.E29]
theorem weierstrassZeta_cs {k : ℂ} (hk : k ∈ jacobiModulusDomain) (L : PeriodPair)
    (h₁ : L.ω₁ = 2 * completeEllipticK k) (h₂ : L.ω₂ = 4 * I * completeEllipticKPrime k) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z + 2 * I * completeEllipticKPrime k ∉ L.lattice) :
    L.weierstrassZeta z - L.weierstrassZeta (z + 2 * I * completeEllipticKPrime k) +
      L.weierstrassZeta (2 * I * completeEllipticKPrime k) = jacobiCs z k := by
  have hanti : ∀ w, jacobiCs (w + 2 * I * completeEllipticKPrime k) k = -jacobiCs w k := by
    intro w
    rw [show w + 2 * I * completeEllipticKPrime k = w + 2 * (I * completeEllipticKPrime k) by ring]
    exact (jacobiCs_shift hk w).2.2.2.2.2
  refine weierstrassZeta_sub_add_eq_jacobiPQ_s hk (p := .c) (by decide) L ?_ ?_ ?_ ?_
    hanti ?_ hz hz'
  · intro h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
    have h0 : ((m : ℝ) : ℂ) * L.ω₁ + (((n : ℝ) - 1 / 2 : ℝ) : ℂ) * L.ω₂ = 0 := by
      rw [h₁, h₂] at hmn ⊢; push_cast; linear_combination hmn
    have := (eq_zero_of_real_combination L h0).2
    have h2 : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
    omega
  · exact PeriodPair.mem_lattice.mpr ⟨0, 1, by rw [h₂]; push_cast; ring⟩
  · intro w
    rw [h₁]; exact (jacobiCs_shift hk w).2.2.2.1
  · intro w
    change jacobiCs (w + L.ω₂) k = jacobiCs w k
    rw [h₂, show w + 4 * I * completeEllipticKPrime k =
      w + 2 * I * completeEllipticKPrime k + 2 * I * completeEllipticKPrime k by ring, hanti,
                                                                                   hanti, neg_neg]
  · rintro w ⟨m, n, rfl⟩
    rcases Int.even_or_odd' n with ⟨a, rfl | rfl⟩
    · left; exact PeriodPair.mem_lattice.mpr ⟨m, a, by rw [h₁, h₂]; push_cast; ring⟩
    · right; exact PeriodPair.mem_lattice.mpr ⟨m, a + 1, by rw [h₁, h₂]; push_cast; ring⟩

/-! ### Elliptic integrals (§23.6(iv)) -/

namespace HalfPeriods

variable (H : HalfPeriods)

/-- The real lattice roots `e_j` of a rectangular lattice, as real numbers. -/
abbrev eRe (j : ℕ) : ℝ := (H.e j).re

end HalfPeriods

end DLMF.Weierstrass

end
end
