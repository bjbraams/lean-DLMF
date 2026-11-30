/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
public import DLMF.Bessel.LogarithmicAsymptotics
public import DLMF.Confluent.Basic.ErrorFunctions
public import DLMF.Confluent.Basic.IncompleteGamma

/-!
# The Marcum function for large `xy` at fixed order (Temme §11.4)

Temme, *Special Functions* (1996), Chapter 11, equations (11.66)–(11.80), pages 300–303. With
`ξ = 2√(xy)`, `ρ = √(y/x)` and the damping `σ = (ρ-1)²/(2ρ)`, the Marcum functions are
combinations of the damped Bessel tails `F_ν(ξ,σ) = ∫_ξ^∞ e^{-(1+σ)t} I_ν(t) dt`. Inserting the
large-argument expansion of `e^{-t} I_ν(t)` gives an expansion in the incomplete Gamma moments
`φₙ(ξ,σ) = ∫_ξ^∞ e^{-σt} t^{-n-1/2} dt`, uniform in `σ > 0`. The tails converge only for
`σ > 0`; at `σ = 0` (on the diagonal `x = y`) the combinations are taken as limits.

## Main definitions

* `Real.marcumXi`, `Real.marcumRho`, `Real.marcumSigma`: `ξ`, `ρ` and `σ`.
* `marcumBesselTail`: the damped Bessel tail `F_ν(ξ,σ)`.
* `Real.marcumTransitionMoment`: the moment `φₙ(ξ,σ)`.
* `marcumBesselCoefficient`: the coefficients of the expansion of `e^{-t} I_ν(t)`.

## Main results

* `marcumQ_eq_besselTail`, `marcumP_eq_besselTail`: `Q_μ` for `y > x` and `P_μ` for `y < x` as
  combinations of `F_{μ-1}` and `F_μ` (Temme (11.72)), with their diagonal limits.
* `marcumBesselCoefficient_succ`: the coefficient recursion (11.74).
* `Real.marcumTransitionMoment_eq_upperIncompleteGamma`, `Real.marcumTransitionMoment_succ`,
  `Real.marcumTransitionMoment_zero`: (11.75)–(11.77).
* `norm_marcumBesselTail_sub_sum_le`, `exists_marcumBesselTail_uniform_remainder`: the
  expansion of `F_ν` with a remainder bound uniform in `σ > 0`.
* `marcumQ_besselTail_leading_term`: the leading term `ρ^{μ-1/2} erfc(√y - √x)/2`
  (Temme (11.78)–(11.80)).
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset
open scoped Real Topology

namespace DLMF.Statistical

/-- The large parameter `ξ = 2√(xy)` of the Marcum expansions (Temme (11.66)). -/
@[expose]
def Real.marcumXi (x y : ℝ) : ℝ := 2 * _root_.Real.sqrt (x * y)

/-- The ratio `ρ = √(y/x)`; the transition `x = y` is `ρ = 1` (Temme (11.66)). -/
@[expose]
def Real.marcumRho (x y : ℝ) : ℝ := _root_.Real.sqrt (y / x)

/-- The damping parameter `σ = (ρ-1)²/(2ρ)`, nonnegative for `ρ > 0` and zero exactly at
`ρ = 1` (Temme (11.71)). -/
@[expose]
def Real.marcumSigma (x y : ℝ) : ℝ :=
  (Real.marcumRho x y - 1) ^ 2 / (2 * Real.marcumRho x y)

/-- The defining formula of `ξ`. -/
theorem Real.marcumXi_def (x y : ℝ) :
    Real.marcumXi x y = 2 * _root_.Real.sqrt (x * y) := rfl

/-- The defining formula of `ρ`. -/
theorem Real.marcumRho_def (x y : ℝ) :
    Real.marcumRho x y = _root_.Real.sqrt (y / x) := rfl

/-- The defining formula of `σ`. -/
theorem Real.marcumSigma_def (x y : ℝ) :
    Real.marcumSigma x y =
      (Real.marcumRho x y - 1) ^ 2 / (2 * Real.marcumRho x y) := rfl

/-- The damped Bessel tail `F_ν(ξ,σ) = ∫_ξ^∞ e^{-(1+σ)t} I_ν(t) dt` (Temme (11.70)–(11.71)).
The Bochner integral converges for `ξ > 0` and `σ > 0`
(`integrableOn_marcumBesselTail_kernel`); at `σ = 0` it diverges and the value is `0`. -/
@[expose]
def marcumBesselTail (ν ξ σ : ℝ) : ℂ :=
  ∫ t in Ioi ξ, exp (-((1 + σ) * t : ℝ)) * DLMF.Bessel.besselI ν t

/-- The defining integral of the damped Bessel tail. -/
theorem marcumBesselTail_def (ν ξ σ : ℝ) :
    marcumBesselTail ν ξ σ =
      ∫ t in Ioi ξ, exp (-((1 + σ) * t : ℝ)) * DLMF.Bessel.besselI ν t := rfl

/-- The moment `φₙ(ξ,σ) = ∫_ξ^∞ e^{-σt} t^{-n-1/2} dt`, an incomplete Gamma function
(Temme (11.75)); it converges for `ξ > 0` and `σ > 0`. -/
@[expose]
def Real.marcumTransitionMoment (n : ℕ) (ξ σ : ℝ) : ℝ :=
  ∫ t in Ioi ξ, _root_.Real.exp (-σ * t) * t ^ (-(n : ℝ) - 1 / 2)

/-- The defining integral of the moment `φₙ`. -/
theorem Real.marcumTransitionMoment_def (n : ℕ) (ξ σ : ℝ) :
    Real.marcumTransitionMoment n ξ σ =
      ∫ t in Ioi ξ, _root_.Real.exp (-σ * t) * t ^ (-(n : ℝ) - 1 / 2) := rfl

/-- The coefficients `(-1)ⁿ aₙ(ν)` of the large-argument expansion
`e^{-t} I_ν(t) ∼ (2πt)^{-1/2} ∑ (-1)ⁿ aₙ(ν) t^{-n}` (Temme (11.74)), with the Hankel coefficients
`aₙ(ν) = DLMF.Bessel.largeArgumentCoefficient ν n` (DLMF 10.17.1). -/
@[expose]
def marcumBesselCoefficient (ν : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * DLMF.Bessel.largeArgumentCoefficient ν n

/-- The defining formula of the Marcum Bessel coefficients. -/
theorem marcumBesselCoefficient_def (ν : ℝ) (n : ℕ) :
    marcumBesselCoefficient ν n =
      (-1 : ℂ) ^ n * DLMF.Bessel.largeArgumentCoefficient ν n := rfl

/-- For `ξ > 0` and `σ > 0` the integrand `e^{-(1+σ)t} I_ν(t)` of the damped Bessel tail is
integrable on `(ξ, ∞)` (Temme (11.70)). -/
theorem integrableOn_marcumBesselTail_kernel (ν : ℝ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => exp (-((1 + σ) * t : ℝ)) *
      DLMF.Bessel.besselI ν t) (Ioi ξ) := by
  sorry

/-- At zero damping the integrand `e^{-t} I_ν(t)`, of size `(2πt)^{-1/2}`, is not integrable on
`(ξ, ∞)` (Temme, after (11.72)). -/
theorem not_integrableOn_marcumBesselTail_kernel_zero (ν : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ¬IntegrableOn (fun t : ℝ => exp (-(t : ℂ)) * DLMF.Bessel.besselI ν t) (Ioi ξ) := by
  sorry

/-- For `μ, x > 0` and `y > x`,
`Q_μ(x,y) = ρ^μ/2 · (F_{μ-1}(ξ,σ) - ρ⁻¹ F_μ(ξ,σ))` (Temme (11.72)). -/
theorem marcumQ_eq_besselTail {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hxy : x < y) :
    (marcumQ μ x y : ℂ) = (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y) -
        (Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y)) := by
  sorry

/-- For `μ, y > 0` and `y < x`,
`P_μ(x,y) = ρ^μ/2 · (ρ⁻¹ F_μ(ξ,σ) - F_{μ-1}(ξ,σ))` (Temme (11.72)). -/
theorem marcumP_eq_besselTail {μ x y : ℝ} (hμ : 0 < μ) (hy : 0 < y) (hyx : y < x) :
    (marcumP μ x y : ℂ) = (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      ((Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y) -
        marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y)) := by
  sorry

/-- The combination of `marcumQ_eq_besselTail` tends to `Q_μ(x,x)` as `y → x⁺`, although
each tail diverges at `σ = 0` (Temme, after (11.72)). -/
theorem tendsto_marcumQ_besselTail_diagonal {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y) -
        (Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y)))
      (𝓝[>] x) (𝓝 (marcumQ μ x x : ℂ)) := by
  sorry

/-- The combination of `marcumP_eq_besselTail` tends to `P_μ(x,x)` as `y → x⁻`
(Temme, after (11.72)). -/
theorem tendsto_marcumP_besselTail_diagonal {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    Tendsto (fun y : ℝ => (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      ((Real.marcumRho x y : ℂ)⁻¹ *
          marcumBesselTail μ (Real.marcumXi x y) (Real.marcumSigma x y) -
        marcumBesselTail (μ - 1) (Real.marcumXi x y) (Real.marcumSigma x y)))
      (𝓝[<] x) (𝓝 (marcumP μ x x : ℂ)) := by
  sorry

/-- The zeroth Marcum Bessel coefficient is `1` (Temme (11.74)). -/
@[simp] theorem marcumBesselCoefficient_zero (ν : ℝ) : marcumBesselCoefficient ν 0 = 1 := by
  simp [marcumBesselCoefficient]

/-- The recursion `c_{n+1} = ((2n+1)² - 4ν²)/(8(n+1)) · cₙ` of the Marcum Bessel coefficients
(Temme (11.74)). -/
theorem marcumBesselCoefficient_succ (ν : ℝ) (n : ℕ) :
    marcumBesselCoefficient ν (n + 1) =
      (((2 * (n : ℂ) + 1) ^ 2 - 4 * (ν : ℂ) ^ 2) / (8 * (n + 1))) *
        marcumBesselCoefficient ν n := by
  sorry

/-- For `ξ > 0` and `σ > 0` the integrand of `φₙ(ξ,σ)` is integrable on `(ξ, ∞)`
(Temme (11.75)). -/
theorem Real.integrableOn_marcumTransitionMoment_kernel (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => _root_.Real.exp (-σ * t) *
      t ^ (-(n : ℝ) - 1 / 2)) (Ioi ξ) := by
  sorry

/-- For `ξ, σ > 0`, `φₙ(ξ,σ) = σ^{n-1/2} Γ(1/2 - n, σξ)` (Temme (11.75)). -/
theorem Real.marcumTransitionMoment_eq_upperIncompleteGamma (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    (Real.marcumTransitionMoment n ξ σ : ℂ) =
      (σ ^ ((n : ℝ) - 1 / 2) : ℝ) *
        DLMF.Confluent.upperIncompleteGamma (1 / 2 - (n : ℂ)) (σ * ξ) := by
  sorry

/-- For `ξ, σ > 0`, `(n + 1/2) φ_{n+1} = ξ^{-n-1/2} e^{-σξ} - σ φₙ`, by integration by parts
(Temme (11.76)). -/
theorem Real.marcumTransitionMoment_succ (n : ℕ) {ξ σ : ℝ}
    (hξ : 0 < ξ) (hσ : 0 < σ) :
    ((n : ℝ) + 1 / 2) * Real.marcumTransitionMoment (n + 1) ξ σ =
      ξ ^ (-(n : ℝ) - 1 / 2) * _root_.Real.exp (-σ * ξ) -
        σ * Real.marcumTransitionMoment n ξ σ := by
  sorry

/-- For `ξ, σ > 0`, `φ₀(ξ,σ) = √(π/σ) erfc(√(σξ))` (Temme (11.77)). -/
theorem Real.marcumTransitionMoment_zero {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    (Real.marcumTransitionMoment 0 ξ σ : ℂ) =
      _root_.Real.sqrt (π / σ) *
        DLMF.Confluent.erfc (_root_.Real.sqrt (σ * ξ)) := by
  sorry

/-- If the `N`-term large-argument expansion of `e^{-t} I_ν(t)` has error at most
`M t^{-N-1/2}` for `t ≥ ξ`, then the `N`-term expansion of `F_ν(ξ,σ)` in the moments `φₙ` has
error at most `M φ_N(ξ,σ)`, for every `σ > 0` (Temme (11.73)–(11.76)). -/
theorem norm_marcumBesselTail_sub_sum_le {ν ξ σ M : ℝ} {N : ℕ}
    (hξ : 0 < ξ) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ξ ≤ t →
      ‖exp (-(t : ℂ)) * DLMF.Bessel.besselI ν t -
        (_root_.Real.sqrt (2 * π * t) : ℂ)⁻¹ *
          ∑ n ∈ range N, marcumBesselCoefficient ν n / (t : ℂ) ^ n‖ ≤
        M * t ^ (-(N : ℝ) - 1 / 2)) :
    ‖marcumBesselTail ν ξ σ - (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
      ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ‖ ≤
        M * Real.marcumTransitionMoment N ξ σ := by
  sorry

/-- The expansion of the damped Bessel tail is uniform in the damping: for every `ν` and `N`
there are `M, R > 0` with `‖F_ν(ξ,σ) - (2π)^{-1/2} ∑_{n<N} cₙ φₙ(ξ,σ)‖ ≤ M φ_N(ξ,σ)` for
`ξ ≥ R` and all `σ > 0` (Temme (11.73)–(11.80)). -/
theorem exists_marcumBesselTail_uniform_remainder (ν : ℝ) (N : ℕ) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ ∀ ξ σ : ℝ, R ≤ ξ → 0 < σ →
      ‖marcumBesselTail ν ξ σ - (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
        ∑ n ∈ range N, marcumBesselCoefficient ν n * Real.marcumTransitionMoment n ξ σ‖ ≤
          M * Real.marcumTransitionMoment N ξ σ := by
  sorry

/-- The leading term of `marcumQ_eq_besselTail`: for `μ, x > 0` and `y > x`,
`ρ^μ/2 (1 - ρ⁻¹) (2π)^{-1/2} φ₀(ξ,σ) = ρ^{μ-1/2} erfc(√y - √x)/2` (Temme (11.78)–(11.80)). -/
theorem marcumQ_besselTail_leading_term {μ x y : ℝ}
    (hμ : 0 < μ) (hx : 0 < x) (hxy : x < y) :
    (Real.marcumRho x y : ℂ) ^ (μ : ℂ) / 2 *
      (1 - (Real.marcumRho x y : ℂ)⁻¹) * (_root_.Real.sqrt (2 * π) : ℂ)⁻¹ *
        Real.marcumTransitionMoment 0 (Real.marcumXi x y) (Real.marcumSigma x y) =
      (Real.marcumRho x y : ℂ) ^ ((μ : ℂ) - 1 / 2) *
        DLMF.Confluent.erfc (_root_.Real.sqrt y - _root_.Real.sqrt x) / 2 := by
  sorry

end DLMF.Statistical
