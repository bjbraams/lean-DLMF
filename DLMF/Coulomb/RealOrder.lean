/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.RealOrder
import DLMF.Coulomb.Irregular

/-!
# Real-angular-momentum Coulomb waves: equation, natural order and asymptotics

Temme, *Special Functions* (1996), Chapter 7, equation (7.19), pages 178–179, for the Coulomb
waves `DLMF.Coulomb.RealOrder.coulombF`, `coulombG` of real angular momentum `ℓ ≥ 0`. The
oscillatory asymptotics have additive errors, so the zeros of sine and cosine need no excluded
subsequences.

## Main results

* `coulombF_of_normalized_complex_wave`: for `ρ > 0` the regular wave equals the complex
  expression `C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)`, which is therefore real.
* `coulombG_eq_tricomi_combination`: `G_ℓ = i F_ℓ + coulombIncoming ℓ η ρ` for `ρ > 0`.
* `coulombIncoming_natCast`, `coulombG_natCast`: at natural `ℓ` and `ρ > 0` the incoming
  solution is `H^-_ℓ(η, ρ)` and `G_ℓ` is the irregular Coulomb function of DLMF 33.2.11.
* `analyticOnNhd_coulombF_coulombG`, `coulombF_coulombG_ode`: analyticity on `ρ > 0` and the
  Coulomb equation `w'' + (1 - 2η/ρ - ℓ(ℓ+1)/ρ²) w = 0`.
* `isBigO_coulombF_sub_sin`, `isBigO_coulombG_sub_cos`: `F_ℓ = sin θ_ℓ + O(1/ρ)` and
  `G_ℓ = cos θ_ℓ + O(1/ρ)` as `ρ → ∞`.
-/

public noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology ComplexConjugate

namespace DLMF.Coulomb.RealOrder

/-- For `ℓ ≥ 0` and `ρ > 0` the regular wave `F_ℓ(η, ρ)` equals the complex expression
`C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)` of Temme (7.19), p. 179; in particular that
expression is real. -/
theorem coulombF_of_normalized_complex_wave {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (η : ℝ) (hρ : 0 < ρ) :
    (coulombF ℓ η ρ : ℂ) =
      coulombNormalization ℓ η * DLMF.Coulomb.coulombWaveComplex ℓ η ρ := by
  sorry

/-- For `ℓ ≥ 0` and `ρ > 0` the irregular wave is the Tricomi combination
`G_ℓ(η, ρ) = i F_ℓ(η, ρ) + i e^{πη/2 + iℓπ - iσ_ℓ - iρ} (2ρ)^{ℓ+1} U(ℓ+1-iη, 2ℓ+2, 2iρ)`
of Temme (7.19), p. 179. -/
theorem coulombG_eq_tricomi_combination {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (η : ℝ) (hρ : 0 < ρ) :
    (coulombG ℓ η ρ : ℂ) = I * (coulombF ℓ η ρ : ℂ) + coulombIncoming ℓ η ρ := by
  sorry

/-- At natural `ℓ = n` and `ρ > 0` the incoming solution is the incoming Coulomb function
`H^-_n(η, ρ)` of DLMF 33.2.8. -/
theorem coulombIncoming_natCast (n : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombIncoming n η ρ = DLMF.Confluent.coulombHMinus n η ρ := by
  rw [DLMF.Confluent.coulombHMinus_eq n η hρ, coulombIncoming, coulombSigma_natCast,
    DLMF.Confluent.coulombAPlus, ofReal_natCast,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  have he : exp (π * η / 2 + I * n * π - I * DLMF.Confluent.coulombSigma n η - I * ρ) =
      exp (-(DLMF.Confluent.coulombSigma n η * I)) * exp ((π * η / 2 : ℝ) : ℂ) *
        exp (I * π) ^ n * exp (-I * ρ) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, ← exp_conj, conj_ofReal, conj_I,
    ← ofReal_exp]
  rw [show I * π = π * I by ring, exp_pi_mul_I, mul_pow,
    show ((DLMF.Confluent.coulombSigma n η : ℝ) : ℂ) * -I =
      -((DLMF.Confluent.coulombSigma n η : ℝ) * I) from mul_neg _ _]
  ring

/-- At natural `ℓ = n` and `ρ > 0` the real-order irregular wave is the irregular Coulomb
function `G_n(η, ρ)` of DLMF 33.2.11: `Re H^-_n = Re H^+_n` since `H^-_n = conj H^+_n`. -/
theorem coulombG_natCast (n : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombG n η ρ = DLMF.Confluent.coulombG n η ρ := by
  rw [coulombG, coulombIncoming_natCast n η hρ, DLMF.Confluent.coulombHMinus_eq_conj n η hρ,
    DLMF.Confluent.coulombG, conj_re]

/-- For `ℓ ≥ 0` both real-order waves are real analytic in `ρ` on `ρ > 0`
(Temme (7.19), p. 179). -/
theorem analyticOnNhd_coulombF_coulombG {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    AnalyticOnNhd ℝ (coulombF ℓ η) (Ioi 0) ∧
      AnalyticOnNhd ℝ (coulombG ℓ η) (Ioi 0) := by
  sorry

/-- For `ℓ ≥ 0` and `ρ > 0` both real-order waves solve the Coulomb equation
`w'' + (1 - 2η/ρ - ℓ(ℓ+1)/ρ²) w = 0` (Temme (7.19), p. 178). -/
theorem coulombF_coulombG_ode {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) (hρ : 0 < ρ) :
    (iteratedDeriv 2 (coulombF ℓ η) ρ +
      (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) * coulombF ℓ η ρ = 0) ∧
    (iteratedDeriv 2 (coulombG ℓ η) ρ +
      (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) * coulombG ℓ η ρ = 0) := by
  sorry

/-- For `ℓ ≥ 0`, `F_ℓ(η, ρ) = sin θ_ℓ(η, ρ) + O(1/ρ)` as `ρ → ∞` (Temme (7.19), p. 179). -/
theorem isBigO_coulombF_sub_sin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    (fun ρ : ℝ => coulombF ℓ η ρ - _root_.Real.sin (coulombTheta ℓ η ρ)) =O[atTop]
      (fun ρ : ℝ => ρ⁻¹) := by
  sorry

/-- For `ℓ ≥ 0`, `G_ℓ(η, ρ) = cos θ_ℓ(η, ρ) + O(1/ρ)` as `ρ → ∞` (Temme (7.19), p. 179). -/
theorem isBigO_coulombG_sub_cos {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    (fun ρ : ℝ => coulombG ℓ η ρ - _root_.Real.cos (coulombTheta ℓ η ρ)) =O[atTop]
      (fun ρ : ℝ => ρ⁻¹) := by
  sorry

end DLMF.Coulomb.RealOrder
