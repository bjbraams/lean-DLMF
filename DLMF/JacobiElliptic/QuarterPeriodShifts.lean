/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.Basic.ThetaShifts
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.Order
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Periodicity
import DLMF.Elliptic.Basic.ThetaPeriodicity
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Modulus roots and quarter-period shifts of the Jacobian functions

The roots of the modulus and comodulus, letter multipliers and the quarter-period shifts of
Table 22.4.3 (DLMF §22.4(iii)).

## Main definitions

* `JacobiLetter.swapK`, `JacobiLetter.swapKp`: the letter permutations `s ↔ c, d ↔ n` and
  `s ↔ n, c ↔ d` induced by `z ↦ z + K` and `z ↦ z + iK'`.
* `jacobiLetterMultiplierK`, `jacobiLetterMultiplierKp`: the constant multipliers of the
  normalized theta functions under these shifts.

## Main results

* `jacobiPQOfTau_add_K`, `jacobiPQOfTau_add_iKp`: the quarter-period shifts in the lattice form.
* `jacobiSnOfTau_shift`, …, `jacobiCsOfTau_shift`: Table 22.4.3 in the lattice form.
* `jacobiSn_shift`, `jacobiCn_shift`, `jacobiDn_shift`, …, `jacobiCs_shift`: Table 22.4.3
  for `k ∈ jacobiModulusDomain`.

-/

public section

open Complex DLMF.Elliptic
open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- The letter permutation `s ↔ c`, `d ↔ n` induced by `z ↦ z + K`. -/
@[expose]
def JacobiLetter.swapK : JacobiLetter → JacobiLetter
  | .s => .c
  | .c => .s
  | .d => .n
  | .n => .d

/-- The letter permutation `s ↔ n`, `c ↔ d` induced by `z ↦ z + iK'`. -/
@[expose]
def JacobiLetter.swapKp : JacobiLetter → JacobiLetter
  | .s => .n
  | .c => .d
  | .d => .c
  | .n => .s

/-- The letter permutation `swapK` of the shift by `K` (DLMF Table 22.4.3) is injective. -/
theorem JacobiLetter.swapK_injective : Function.Injective JacobiLetter.swapK := by
  intro a b h; cases a <;> cases b <;> simp_all [JacobiLetter.swapK]

/-- The letter permutation `swapKp` of the shift by `iK'` (DLMF Table 22.4.3) is injective. -/
theorem JacobiLetter.swapKp_injective : Function.Injective JacobiLetter.swapKp := by
  intro a b h; cases a <;> cases b <;> simp_all [JacobiLetter.swapKp]

/-- `r' = θ₄(0|τ)/θ₃(0|τ)`, a square root of `k'`. -/
@[expose]
def jacobiComodulusRootTau (τ : ℂ) : ℂ := jacobiThetaFourTau 0 τ / jacobiThetaThreeTau 0 τ

/-- The defining equation of `jacobiComodulusRootTau`. -/
theorem jacobiComodulusRootTau_def (τ : ℂ) :
    jacobiComodulusRootTau τ = jacobiThetaFourTau 0 τ / jacobiThetaThreeTau 0 τ := rfl

/-- `r = θ₂(0|τ)/θ₃(0|τ)`, a square root of `k`. -/
@[expose]
def jacobiModulusRootTau (τ : ℂ) : ℂ := jacobiThetaTwoTau 0 τ / jacobiThetaThreeTau 0 τ

/-- The defining equation of `jacobiModulusRootTau`. -/
theorem jacobiModulusRootTau_def (τ : ℂ) :
    jacobiModulusRootTau τ = jacobiThetaTwoTau 0 τ / jacobiThetaThreeTau 0 τ := rfl

/-- Multipliers of the normalized theta functions under `ζ ↦ ζ + π/2`. -/
@[expose]
def jacobiLetterMultiplierK (τ : ℂ) : JacobiLetter → ℂ
  | .s => (jacobiComodulusRootTau τ)⁻¹
  | .c => -jacobiComodulusRootTau τ
  | .d => jacobiComodulusRootTau τ
  | .n => (jacobiComodulusRootTau τ)⁻¹

/-- Multipliers (up to the common factor `jacobiThetaShiftFactor`) under `ζ ↦ ζ + πτ/2`. -/
@[expose]
def jacobiLetterMultiplierKp (τ : ℂ) : JacobiLetter → ℂ
  | .s => I * (jacobiModulusRootTau τ)⁻¹
  | .c => (jacobiModulusRootTau τ)⁻¹
  | .d => jacobiModulusRootTau τ
  | .n => I * jacobiModulusRootTau τ

/-- The square root `θ₂(0 | τ)/θ₃(0 | τ)` of the modulus does not vanish for `Im τ > 0`. -/
private lemma jacobiModulusRootTau_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiModulusRootTau τ ≠ 0 :=
  div_ne_zero (jacobiThetaTwoTau_zero_ne_zero hτ) (jacobiThetaThreeTau_zero_ne_zero hτ)

/-- The square root `θ₄(0 | τ)/θ₃(0 | τ)` of the complementary modulus does not vanish for
`Im τ > 0`. -/
private lemma jacobiComodulusRootTau_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiComodulusRootTau τ ≠ 0 :=
  div_ne_zero (jacobiThetaFourTau_zero_ne_zero hτ) (jacobiThetaThreeTau_zero_ne_zero hτ)

/-- The multiplier of a letter under the shift by `K` does not vanish for `Im τ > 0`. -/
theorem jacobiLetterMultiplierK_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) :
    jacobiLetterMultiplierK τ p ≠ 0 := by
  have := jacobiComodulusRootTau_ne_zero hτ
  cases p <;> simp [jacobiLetterMultiplierK, this]

/-- The multiplier of a letter under the shift by `iK'` does not vanish for `Im τ > 0`. -/
private lemma jacobiLetterMultiplierKp_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) :
    jacobiLetterMultiplierKp τ p ≠ 0 := by
  have := jacobiModulusRootTau_ne_zero hτ
  cases p <;> simp [jacobiLetterMultiplierKp, this, I_ne_zero]

/-- The modulus `k(τ) = θ₂(0 | τ)²/θ₃(0 | τ)²` is the square of its root `θ₂(0 | τ)/θ₃(0 | τ)`. -/
private lemma jacobiModulusOfTau_eq_sq (τ : ℂ) : jacobiModulusOfTau τ =
    jacobiModulusRootTau τ ^ 2 := by
  rw [jacobiModulusOfTau, jacobiModulusRootTau, div_pow]

/-- The complementary modulus `k'(τ) = θ₄(0 | τ)²/θ₃(0 | τ)²` is the square of its root
`θ₄(0 | τ)/θ₃(0 | τ)`. -/
private lemma jacobiComodulusOfTau_eq_sq (τ : ℂ) : jacobiComodulusOfTau τ =
    jacobiComodulusRootTau τ ^ 2 := by
  rw [jacobiComodulusOfTau, jacobiComodulusRootTau, div_pow]

/-- The normalized theta functions under `ζ ↦ ζ + π/2`. -/
theorem jacobiLetterTheta_add_pi_div_two {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) (ζ : ℂ) :
    jacobiLetterTheta p (ζ + π / 2) τ = jacobiLetterMultiplierK τ p *
        jacobiLetterTheta p.swapK ζ τ := by
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  cases p <;>
    simp only [jacobiLetterTheta, jacobiLetterMultiplierK, JacobiLetter.swapK,
        jacobiComodulusRootTau,
      jacobiThetaOneTau_add_pi_div_two, jacobiThetaTwoTau_add_pi_div_two,
          jacobiThetaThreeTau_add_pi_div_two,
      jacobiThetaFourTau_add_pi_div_two] <;> field_simp

/-- The normalized theta functions under `ζ ↦ ζ + πτ/2`. -/
private lemma jacobiLetterTheta_add_pi_mul_div_two {τ : ℂ} (hτ : 0 < τ.im)
    (p : JacobiLetter) (ζ : ℂ) :
    jacobiLetterTheta p (ζ + π * τ / 2) τ =
      jacobiThetaShiftFactor ζ τ * jacobiLetterMultiplierKp τ p *
          jacobiLetterTheta p.swapKp ζ τ := by
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  cases p <;>
    simp only [jacobiLetterTheta, jacobiLetterMultiplierKp, JacobiLetter.swapKp,
        jacobiModulusRootTau,
      jacobiThetaOneTau_add_pi_mul_div_two, jacobiThetaTwoTau_add_pi_mul_div_two,
          jacobiThetaThreeTau_add_pi_mul_div_two,
      jacobiThetaFourTau_add_pi_mul_div_two] <;> field_simp

/-- Glaisher quotients under `ζ ↦ ζ + π/2`. -/
private lemma jacobiGlaisher_add_pi_div_two {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (ζ : ℂ) :
    jacobiGlaisher p q (ζ + π / 2) τ =
      jacobiLetterMultiplierK τ p / jacobiLetterMultiplierK τ q *
          jacobiGlaisher p.swapK q.swapK ζ τ := by
  unfold jacobiGlaisher
  by_cases hpq : p = q
  · subst hpq; simp [div_self (jacobiLetterMultiplierK_ne_zero hτ p)]
  · have : p.swapK ≠ q.swapK := fun h => hpq (JacobiLetter.swapK_injective h)
    simp only [hpq, this, ↓reduceIte]
    rw [jacobiLetterTheta_add_pi_div_two hτ, jacobiLetterTheta_add_pi_div_two hτ, mul_div_mul_comm]

/-- Glaisher quotients under `ζ ↦ ζ + πτ/2`. -/
private lemma jacobiGlaisher_add_pi_mul_div_two {τ : ℂ} (hτ : 0 < τ.im)
    (p q : JacobiLetter) (ζ : ℂ) :
    jacobiGlaisher p q (ζ + π * τ / 2) τ =
      jacobiLetterMultiplierKp τ p / jacobiLetterMultiplierKp τ q *
          jacobiGlaisher p.swapKp q.swapKp ζ τ := by
  unfold jacobiGlaisher
  by_cases hpq : p = q
  · subst hpq; simp [div_self (jacobiLetterMultiplierKp_ne_zero hτ p)]
  · have : p.swapKp ≠ q.swapKp := fun h => hpq (JacobiLetter.swapKp_injective h)
    simp only [hpq, this, ↓reduceIte]
    rw [jacobiLetterTheta_add_pi_mul_div_two hτ, jacobiLetterTheta_add_pi_mul_div_two hτ, mul_assoc,
      mul_assoc, mul_div_mul_left _ _ (jacobiThetaShiftFactor_ne_zero ζ τ), mul_div_mul_comm]

/-- The quarter period `K(τ) = (π/2) θ₃(0 | τ)²` does not vanish for `Im τ > 0`. -/
private lemma completeEllipticKOfTau_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    completeEllipticKOfTau τ ≠ 0 := by
  rw [completeEllipticKOfTau]
  exact mul_ne_zero (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
    (pow_ne_zero _ (jacobiThetaThreeTau_zero_ne_zero hτ))

/-- Shifting `z` by `K` shifts the theta argument by `π/2`, for `Im τ > 0`. -/
private lemma jacobiThetaArgumentOfTau_add_completeEllipticKOfTau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiThetaArgumentOfTau (z + completeEllipticKOfTau τ) τ =
        jacobiThetaArgumentOfTau z τ + π / 2 := by
  have := completeEllipticKOfTau_ne_zero hτ
  rw [jacobiThetaArgumentOfTau, jacobiThetaArgumentOfTau]; field_simp

/-- Shifting `z` by `iK'` shifts the theta argument by `πτ/2`, for `Im τ > 0`. -/
private lemma jacobiThetaArgumentOfTau_add_I_mul_completeEllipticKPrimeOfTau {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    jacobiThetaArgumentOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
        jacobiThetaArgumentOfTau z τ + π * τ / 2 := by
  have := completeEllipticKOfTau_ne_zero hτ
  rw [jacobiThetaArgumentOfTau, jacobiThetaArgumentOfTau, completeEllipticKPrimeOfTau]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `pq(z + K) = (β_p/β_q) · (σp)(σq)(z)` in the lattice form. -/
theorem jacobiPQOfTau_add_K {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + completeEllipticKOfTau τ) τ =
      jacobiLetterMultiplierK τ p / jacobiLetterMultiplierK τ q *
          jacobiPQOfTau p.swapK q.swapK z τ := by
  rw [jacobiPQOfTau, jacobiThetaArgumentOfTau_add_completeEllipticKOfTau hτ,
      jacobiGlaisher_add_pi_div_two hτ, jacobiPQOfTau]

/-- `pq(z + iK') = (β'_p/β'_q) · (σ'p)(σ'q)(z)` in the lattice form. -/
theorem jacobiPQOfTau_add_iKp {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + I * completeEllipticKPrimeOfTau τ) τ =
      jacobiLetterMultiplierKp τ p / jacobiLetterMultiplierKp τ q *
          jacobiPQOfTau p.swapKp q.swapKp z τ := by
  rw [jacobiPQOfTau, jacobiThetaArgumentOfTau_add_I_mul_completeEllipticKPrimeOfTau hτ,
      jacobiGlaisher_add_pi_mul_div_two hτ, jacobiPQOfTau]

/-- Composing the real and imaginary quarter-period shifts of a Glaisher quotient. -/
theorem jacobiPQOfTau_add_K_add_iKp {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      (jacobiLetterMultiplierK τ p / jacobiLetterMultiplierK τ q) *
        (jacobiLetterMultiplierKp τ p.swapK / jacobiLetterMultiplierKp τ q.swapK *
          jacobiPQOfTau p.swapK.swapKp q.swapK.swapKp z τ) := by
  rw [show z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ =
    z + I * completeEllipticKPrimeOfTau τ + completeEllipticKOfTau τ by ring,
    jacobiPQOfTau_add_K hτ, jacobiPQOfTau_add_iKp hτ]

/-- Composing two real quarter-period shifts of a Glaisher quotient. -/
theorem jacobiPQOfTau_add_two_K {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + 2 * completeEllipticKOfTau τ) τ =
      (jacobiLetterMultiplierK τ p / jacobiLetterMultiplierK τ q) *
        (jacobiLetterMultiplierK τ p.swapK / jacobiLetterMultiplierK τ q.swapK *
          jacobiPQOfTau p.swapK.swapK q.swapK.swapK z τ) := by
  rw [show z + 2 * completeEllipticKOfTau τ =
    z + completeEllipticKOfTau τ + completeEllipticKOfTau τ by ring,
    jacobiPQOfTau_add_K hτ, jacobiPQOfTau_add_K hτ]

/-- Composing two imaginary quarter-period shifts of a Glaisher quotient. -/
theorem jacobiPQOfTau_add_two_iKp {τ : ℂ} (hτ : 0 < τ.im) (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      (jacobiLetterMultiplierKp τ p / jacobiLetterMultiplierKp τ q) *
        (jacobiLetterMultiplierKp τ p.swapKp / jacobiLetterMultiplierKp τ q.swapKp *
          jacobiPQOfTau p.swapKp.swapKp q.swapKp.swapKp z τ) := by
  rw [show z + 2 * (I * completeEllipticKPrimeOfTau τ) =
    z + I * completeEllipticKPrimeOfTau τ + I * completeEllipticKPrimeOfTau τ by ring,
    jacobiPQOfTau_add_iKp hτ, jacobiPQOfTau_add_iKp hτ]

/-- Composing the two full-period translations of a Glaisher quotient. -/
theorem jacobiPQOfTau_add_two_K_add_two_iKp {τ : ℂ} (hτ : 0 < τ.im)
    (p q : JacobiLetter) (z : ℂ) :
    jacobiPQOfTau p q (z + 2 * completeEllipticKOfTau τ + 2 *
        (I * completeEllipticKPrimeOfTau τ)) τ =
      (jacobiLetterMultiplierK τ p / jacobiLetterMultiplierK τ q) *
        (jacobiLetterMultiplierK τ p.swapK / jacobiLetterMultiplierK τ q.swapK *
          ((jacobiLetterMultiplierKp τ p.swapK.swapK / jacobiLetterMultiplierKp τ q.swapK.swapK) *
            (jacobiLetterMultiplierKp τ p.swapK.swapK.swapKp /
              jacobiLetterMultiplierKp τ q.swapK.swapK.swapKp *
              jacobiPQOfTau p.swapK.swapK.swapKp.swapKp q.swapK.swapK.swapKp.swapKp z τ))) := by
  rw [show z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ) =
    z + 2 * (I * completeEllipticKPrimeOfTau τ) + 2 * completeEllipticKOfTau τ by ring,
    jacobiPQOfTau_add_two_K hτ, jacobiPQOfTau_add_two_iKp hτ]

/-- Unfold the twelve lattice-form functions and apply the quarter-period shifts. -/
macro "jacobi_shift_simp " h:term : tactic => `(tactic|
  simp only [jacobiSnOfTau, jacobiCnOfTau, jacobiDnOfTau, jacobiSdOfTau,
      jacobiCdOfTau, jacobiScOfTau,
    jacobiNsOfTau, jacobiNcOfTau, jacobiNdOfTau, jacobiDsOfTau, jacobiDcOfTau, jacobiCsOfTau,
    jacobiPQOfTau_add_K $h, jacobiPQOfTau_add_iKp $h,
    jacobiPQOfTau_add_K_add_iKp $h, jacobiPQOfTau_add_two_K $h,
    jacobiPQOfTau_add_two_iKp $h, jacobiPQOfTau_add_two_K_add_two_iKp $h,
    JacobiLetter.swapK, JacobiLetter.swapKp,
    jacobiLetterMultiplierK, jacobiLetterMultiplierKp, jacobiModulusOfTau_eq_sq,
        jacobiComodulusOfTau_eq_sq])

/-- Close a coefficient identity `a * X = b * X` produced by `jacobi_shift_simp`. -/
macro "jacobi_coef_tac" : tactic => `(tactic|
  ((try field_simp) <;> (try ring_nf) <;> (try simp only [I_sq, I_pow_four]) <;> (try ring_nf)))

/-- Apply the quarter-period shifts and close the resulting coefficient identity. -/
macro "jacobi_shift_close " h:term : tactic => `(tactic|
  (jacobi_shift_simp $h <;> jacobi_coef_tac))

/-- Table 22.4.3, row `sn`, in the lattice form: the shifts of `sn` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiSnOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiSnOfTau (z + completeEllipticKOfTau τ) τ =
      jacobiCdOfTau z τ ∧
    jacobiSnOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      (jacobiModulusOfTau τ)⁻¹ * jacobiDcOfTau z τ ∧
    jacobiSnOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      (jacobiModulusOfTau τ)⁻¹ * jacobiNsOfTau z τ ∧
    jacobiSnOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiSnOfTau z τ ∧
    jacobiSnOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiSnOfTau z τ ∧
    jacobiSnOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiSnOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `cn`, in the lattice form: the shifts of `cn` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiCnOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiCnOfTau (z + completeEllipticKOfTau τ) τ =
      -jacobiComodulusOfTau τ * jacobiSdOfTau z τ ∧
    jacobiCnOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -(I * jacobiComodulusOfTau τ / jacobiModulusOfTau τ) * jacobiNcOfTau z τ ∧
    jacobiCnOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      -(I / jacobiModulusOfTau τ) * jacobiDsOfTau z τ ∧
    jacobiCnOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiCnOfTau z τ ∧
    jacobiCnOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiCnOfTau z τ ∧
    jacobiCnOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiCnOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `dn`, in the lattice form: the shifts of `dn` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiDnOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiDnOfTau (z + completeEllipticKOfTau τ) τ =
      jacobiComodulusOfTau τ * jacobiNdOfTau z τ ∧
    jacobiDnOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      I * jacobiComodulusOfTau τ * jacobiScOfTau z τ ∧
    jacobiDnOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      -I * jacobiCsOfTau z τ ∧
    jacobiDnOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      jacobiDnOfTau z τ ∧
    jacobiDnOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiDnOfTau z τ ∧
    jacobiDnOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiDnOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `cd`, in the lattice form: the shifts of `cd` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiCdOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiCdOfTau (z + completeEllipticKOfTau τ) τ =
      -jacobiSnOfTau z τ ∧
    jacobiCdOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -(jacobiModulusOfTau τ)⁻¹ * jacobiNsOfTau z τ ∧
    jacobiCdOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      (jacobiModulusOfTau τ)⁻¹ * jacobiDcOfTau z τ ∧
    jacobiCdOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiCdOfTau z τ ∧
    jacobiCdOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiCdOfTau z τ ∧
    jacobiCdOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiCdOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `sd`, in the lattice form: the shifts of `sd` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiSdOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiSdOfTau (z + completeEllipticKOfTau τ) τ =
      (jacobiComodulusOfTau τ)⁻¹ * jacobiCnOfTau z τ ∧
    jacobiSdOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -(I / (jacobiModulusOfTau τ * jacobiComodulusOfTau τ)) * jacobiDsOfTau z τ ∧
    jacobiSdOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      (I / jacobiModulusOfTau τ) * jacobiNcOfTau z τ ∧
    jacobiSdOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiSdOfTau z τ ∧
    jacobiSdOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiSdOfTau z τ ∧
    jacobiSdOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiSdOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `nd`, in the lattice form: the shifts of `nd` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiNdOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiNdOfTau (z + completeEllipticKOfTau τ) τ =
      (jacobiComodulusOfTau τ)⁻¹ * jacobiDnOfTau z τ ∧
    jacobiNdOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -(I / jacobiComodulusOfTau τ) * jacobiCsOfTau z τ ∧
    jacobiNdOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      I * jacobiScOfTau z τ ∧
    jacobiNdOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      jacobiNdOfTau z τ ∧
    jacobiNdOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiNdOfTau z τ ∧
    jacobiNdOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiNdOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `dc`, in the lattice form: the shifts of `dc` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiDcOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiDcOfTau (z + completeEllipticKOfTau τ) τ =
      -jacobiNsOfTau z τ ∧
    jacobiDcOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -jacobiModulusOfTau τ * jacobiSnOfTau z τ ∧
    jacobiDcOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      jacobiModulusOfTau τ * jacobiCdOfTau z τ ∧
    jacobiDcOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiDcOfTau z τ ∧
    jacobiDcOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiDcOfTau z τ ∧
    jacobiDcOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiDcOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `nc`, in the lattice form: the shifts of `nc` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiNcOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiNcOfTau (z + completeEllipticKOfTau τ) τ =
      -(jacobiComodulusOfTau τ)⁻¹ * jacobiDsOfTau z τ ∧
    jacobiNcOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      (I * jacobiModulusOfTau τ / jacobiComodulusOfTau τ) * jacobiCnOfTau z τ ∧
    jacobiNcOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      I * jacobiModulusOfTau τ * jacobiSdOfTau z τ ∧
    jacobiNcOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiNcOfTau z τ ∧
    jacobiNcOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiNcOfTau z τ ∧
    jacobiNcOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiNcOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `sc`, in the lattice form: the shifts of `sc` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiScOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiScOfTau (z + completeEllipticKOfTau τ) τ =
      -(jacobiComodulusOfTau τ)⁻¹ * jacobiCsOfTau z τ ∧
    jacobiScOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      (I / jacobiComodulusOfTau τ) * jacobiDnOfTau z τ ∧
    jacobiScOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      I * jacobiNdOfTau z τ ∧
    jacobiScOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      jacobiScOfTau z τ ∧
    jacobiScOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiScOfTau z τ ∧
    jacobiScOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiScOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `ns`, in the lattice form: the shifts of `ns` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiNsOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiNsOfTau (z + completeEllipticKOfTau τ) τ =
      jacobiDcOfTau z τ ∧
    jacobiNsOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      jacobiModulusOfTau τ * jacobiCdOfTau z τ ∧
    jacobiNsOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      jacobiModulusOfTau τ * jacobiSnOfTau z τ ∧
    jacobiNsOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiNsOfTau z τ ∧
    jacobiNsOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiNsOfTau z τ ∧
    jacobiNsOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiNsOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `ds`, in the lattice form: the shifts of `ds` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiDsOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiDsOfTau (z + completeEllipticKOfTau τ) τ =
      jacobiComodulusOfTau τ * jacobiNcOfTau z τ ∧
    jacobiDsOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      I * jacobiModulusOfTau τ * jacobiComodulusOfTau τ * jacobiSdOfTau z τ ∧
    jacobiDsOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      -(I * jacobiModulusOfTau τ) * jacobiCnOfTau z τ ∧
    jacobiDsOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      -jacobiDsOfTau z τ ∧
    jacobiDsOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      jacobiDsOfTau z τ ∧
    jacobiDsOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiDsOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- Table 22.4.3, row `cs`, in the lattice form: the shifts of `cs` by `K`, `K + iK'`,
`iK'`, `2K`, `2K + 2iK'`, `2iK'`, with `k = θ₂²/θ₃²`, `k' = θ₄²/θ₃²`. -/
theorem jacobiCsOfTau_shift {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiCsOfTau (z + completeEllipticKOfTau τ) τ =
      -jacobiComodulusOfTau τ * jacobiScOfTau z τ ∧
    jacobiCsOfTau (z + completeEllipticKOfTau τ + I * completeEllipticKPrimeOfTau τ) τ =
      -(I * jacobiComodulusOfTau τ) * jacobiNdOfTau z τ ∧
    jacobiCsOfTau (z + I * completeEllipticKPrimeOfTau τ) τ =
      -I * jacobiDnOfTau z τ ∧
    jacobiCsOfTau (z + 2 * completeEllipticKOfTau τ) τ =
      jacobiCsOfTau z τ ∧
    jacobiCsOfTau (z + 2 * completeEllipticKOfTau τ + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiCsOfTau z τ ∧
    jacobiCsOfTau (z + 2 * (I * completeEllipticKPrimeOfTau τ)) τ =
      -jacobiCsOfTau z τ := by
  have hr := jacobiModulusRootTau_ne_zero hτ
  have hrp := jacobiComodulusRootTau_ne_zero hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jacobi_shift_close hτ

/-- `K(k) ≠ 0` on `jacobiModulusDomain` (from the admitted inversion). -/
theorem completeEllipticK_ne_zero {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    completeEllipticK k ≠ 0 := by
  rw [← (jacobi_inversion_k hk).2.2]
  exact completeEllipticKOfTau_ne_zero (jacobiTau_im_pos hk)

/-- `K'` of the lattice form at `τ = iK'/K` is `K'(k)`. -/
theorem completeEllipticKPrimeOfTau_jacobiTau {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    completeEllipticKPrimeOfTau (jacobiTau k) = completeEllipticKPrime k := by
  have hK := completeEllipticK_ne_zero hk
  rw [completeEllipticKPrimeOfTau, (jacobi_inversion_k hk).2.2, jacobiTau]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Transfer a lattice-form identity `h` at `τ = jacobiTau k` to the modulus form. -/
macro "jacobi_to_k " hk:term:max h:ident : tactic => `(tactic| (
  obtain ⟨h1, h2, h3⟩ := jacobi_inversion_k $hk
  have hKp := completeEllipticKPrimeOfTau_jacobiTau $hk
  simp only [jacobiSnOfTau, jacobiCnOfTau, jacobiDnOfTau, jacobiSdOfTau,
      jacobiCdOfTau, jacobiScOfTau,
    jacobiNsOfTau, jacobiNcOfTau, jacobiNdOfTau, jacobiDsOfTau, jacobiDcOfTau,
        jacobiCsOfTau] at $h:ident
  simp only [jacobiSn, jacobiCn, jacobiDn, jacobiSd, jacobiCd, jacobiSc,
    jacobiNs, jacobiNc, jacobiNd, jacobiDs, jacobiDc, jacobiCs, jacobiPQ_eq_jacobiPQOfTau $hk]
  simp only [h1, h2, h3, hKp] at $h:ident
  exact $h))

/-- Table 22.4.3, row `sn`: the shifts of `sn(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiSn_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSn (z + completeEllipticK k) k =
      jacobiCd z k ∧
    jacobiSn (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      (k)⁻¹ * jacobiDc z k ∧
    jacobiSn (z + I * completeEllipticKPrime k) k =
      (k)⁻¹ * jacobiNs z k ∧
    jacobiSn (z + 2 * completeEllipticK k) k =
      -jacobiSn z k ∧
    jacobiSn (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiSn z k ∧
    jacobiSn (z + 2 * (I * completeEllipticKPrime k)) k =
      jacobiSn z k := by
  have h := jacobiSnOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `cn`: the shifts of `cn(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiCn_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCn (z + completeEllipticK k) k =
      -jacobiComodulus k * jacobiSd z k ∧
    jacobiCn (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -(I * jacobiComodulus k / k) * jacobiNc z k ∧
    jacobiCn (z + I * completeEllipticKPrime k) k =
      -(I / k) * jacobiDs z k ∧
    jacobiCn (z + 2 * completeEllipticK k) k =
      -jacobiCn z k ∧
    jacobiCn (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      jacobiCn z k ∧
    jacobiCn (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiCn z k := by
  have h := jacobiCnOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `dn`: the shifts of `dn(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiDn_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDn (z + completeEllipticK k) k =
      jacobiComodulus k * jacobiNd z k ∧
    jacobiDn (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      I * jacobiComodulus k * jacobiSc z k ∧
    jacobiDn (z + I * completeEllipticKPrime k) k =
      -I * jacobiCs z k ∧
    jacobiDn (z + 2 * completeEllipticK k) k =
      jacobiDn z k ∧
    jacobiDn (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiDn z k ∧
    jacobiDn (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiDn z k := by
  have h := jacobiDnOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `cd`: the shifts of `cd(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiCd_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCd (z + completeEllipticK k) k =
      -jacobiSn z k ∧
    jacobiCd (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -(k)⁻¹ * jacobiNs z k ∧
    jacobiCd (z + I * completeEllipticKPrime k) k =
      (k)⁻¹ * jacobiDc z k ∧
    jacobiCd (z + 2 * completeEllipticK k) k =
      -jacobiCd z k ∧
    jacobiCd (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiCd z k ∧
    jacobiCd (z + 2 * (I * completeEllipticKPrime k)) k =
      jacobiCd z k := by
  have h := jacobiCdOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `sd`: the shifts of `sd(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiSd_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSd (z + completeEllipticK k) k =
      (jacobiComodulus k)⁻¹ * jacobiCn z k ∧
    jacobiSd (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -(I / (k * jacobiComodulus k)) * jacobiDs z k ∧
    jacobiSd (z + I * completeEllipticKPrime k) k =
      (I / k) * jacobiNc z k ∧
    jacobiSd (z + 2 * completeEllipticK k) k =
      -jacobiSd z k ∧
    jacobiSd (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      jacobiSd z k ∧
    jacobiSd (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiSd z k := by
  have h := jacobiSdOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `nd`: the shifts of `nd(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiNd_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNd (z + completeEllipticK k) k =
      (jacobiComodulus k)⁻¹ * jacobiDn z k ∧
    jacobiNd (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -(I / jacobiComodulus k) * jacobiCs z k ∧
    jacobiNd (z + I * completeEllipticKPrime k) k =
      I * jacobiSc z k ∧
    jacobiNd (z + 2 * completeEllipticK k) k =
      jacobiNd z k ∧
    jacobiNd (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiNd z k ∧
    jacobiNd (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiNd z k := by
  have h := jacobiNdOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `dc`: the shifts of `dc(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiDc_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDc (z + completeEllipticK k) k =
      -jacobiNs z k ∧
    jacobiDc (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -k * jacobiSn z k ∧
    jacobiDc (z + I * completeEllipticKPrime k) k =
      k * jacobiCd z k ∧
    jacobiDc (z + 2 * completeEllipticK k) k =
      -jacobiDc z k ∧
    jacobiDc (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiDc z k ∧
    jacobiDc (z + 2 * (I * completeEllipticKPrime k)) k =
      jacobiDc z k := by
  have h := jacobiDcOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `nc`: the shifts of `nc(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiNc_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNc (z + completeEllipticK k) k =
      -(jacobiComodulus k)⁻¹ * jacobiDs z k ∧
    jacobiNc (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      (I * k / jacobiComodulus k) * jacobiCn z k ∧
    jacobiNc (z + I * completeEllipticKPrime k) k =
      I * k * jacobiSd z k ∧
    jacobiNc (z + 2 * completeEllipticK k) k =
      -jacobiNc z k ∧
    jacobiNc (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      jacobiNc z k ∧
    jacobiNc (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiNc z k := by
  have h := jacobiNcOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `sc`: the shifts of `sc(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiSc_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSc (z + completeEllipticK k) k =
      -(jacobiComodulus k)⁻¹ * jacobiCs z k ∧
    jacobiSc (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      (I / jacobiComodulus k) * jacobiDn z k ∧
    jacobiSc (z + I * completeEllipticKPrime k) k =
      I * jacobiNd z k ∧
    jacobiSc (z + 2 * completeEllipticK k) k =
      jacobiSc z k ∧
    jacobiSc (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiSc z k ∧
    jacobiSc (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiSc z k := by
  have h := jacobiScOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `ns`: the shifts of `ns(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiNs_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNs (z + completeEllipticK k) k =
      jacobiDc z k ∧
    jacobiNs (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      k * jacobiCd z k ∧
    jacobiNs (z + I * completeEllipticKPrime k) k =
      k * jacobiSn z k ∧
    jacobiNs (z + 2 * completeEllipticK k) k =
      -jacobiNs z k ∧
    jacobiNs (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiNs z k ∧
    jacobiNs (z + 2 * (I * completeEllipticKPrime k)) k =
      jacobiNs z k := by
  have h := jacobiNsOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `ds`: the shifts of `ds(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiDs_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDs (z + completeEllipticK k) k =
      jacobiComodulus k * jacobiNc z k ∧
    jacobiDs (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      I * k * jacobiComodulus k * jacobiSd z k ∧
    jacobiDs (z + I * completeEllipticKPrime k) k =
      -(I * k) * jacobiCn z k ∧
    jacobiDs (z + 2 * completeEllipticK k) k =
      -jacobiDs z k ∧
    jacobiDs (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      jacobiDs z k ∧
    jacobiDs (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiDs z k := by
  have h := jacobiDsOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

/-- Table 22.4.3, row `cs`: the shifts of `cs(z, k)` by `K`, `K + iK'`, `iK'`, `2K`,
`2K + 2iK'`, `2iK'`, for `k` in `jacobiModulusDomain` (from the admitted inversion 22.2.2). -/
@[dlmf 22.4.T3]
theorem jacobiCs_shift {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCs (z + completeEllipticK k) k =
      -jacobiComodulus k * jacobiSc z k ∧
    jacobiCs (z + completeEllipticK k + I * completeEllipticKPrime k) k =
      -(I * jacobiComodulus k) * jacobiNd z k ∧
    jacobiCs (z + I * completeEllipticKPrime k) k =
      -I * jacobiDn z k ∧
    jacobiCs (z + 2 * completeEllipticK k) k =
      jacobiCs z k ∧
    jacobiCs (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiCs z k ∧
    jacobiCs (z + 2 * (I * completeEllipticKPrime k)) k =
      -jacobiCs z k := by
  have h := jacobiCsOfTau_shift (jacobiTau_im_pos hk) z
  jacobi_to_k hk h

end DLMF.JacobiElliptic
