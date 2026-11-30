/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.Basic.VonMises
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import DLMF.Confluent.Basic.IncompleteGamma

/-!
# Fourier and Gaussian expansions of the von Mises distribution (Temme §11.5)

Expansions of the von Mises distribution function
`F(θ,κ) = (2π I₀(κ))⁻¹ ∫_{-π}^θ e^{κ cos t} dt` of `DLMF.Statistical.Basic.VonMises`, following
Temme, *Special Functions* (1996), §11.5, (11.85)–(11.89).

## Main definitions

* `Real.vonMisesGaussianMoment`: the oriented Gaussian moment
  `Φₙ(θ,κ) = ∫_0^{sin(θ/2)} e^{-2κu²} u^{2n} du` of Temme (11.88); it is negative when
  `sin(θ/2) < 0`.

## Main results

* `Real.vonMisesCDF_neg`: the reflection `F(-θ,κ) = 1 - F(θ,κ)`.
* `Real.hasSum_vonMisesCDF_fourier'`, `Real.hasSum_vonMisesCDF_fourier`: the Fourier series
  `F(θ,κ) = (θ+π)/(2π) + ∑ₙ Iₙ(κ) sin(nθ)/(π n I₀(κ))` (Temme (11.87)), for every real `θ`
  and on Temme's interval `[-π,π]`.
* `Real.hasSum_vonMisesGaussianMoment'`, `Real.hasSum_vonMisesGaussianMoment`: the convergent
  expansion `F(θ,κ) - 1/2 = e^κ/(π I₀(κ)) ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)` (Temme (11.88)) for
  `θ ∈ [-π,π]`, for every real `κ` and for `κ > 0`.
* `Real.vonMisesGaussianMoment_eq_lowerIncompleteGamma`: `Φₙ` as a lower incomplete Gamma
  function (Temme (11.89)).
* `Real.vonMisesCDF_gaussian_uniform`, `Real.vonMisesCDF_erfc_uniform`: the truncation error of
  the Gaussian expansion and of its leading error-function term, uniformly in `θ ∈ [-π,π]`
  as `κ → ∞`.
-/

public noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Real Topology Nat
namespace DLMF.Statistical

/-- The oriented Gaussian moment `Φₙ(θ,κ) = ∫_0^{sin(θ/2)} e^{-2κu²} u^{2n} du` of
Temme (11.88). The upper limit `sin(θ/2)` may be negative, and then so is `Φₙ`. -/
@[expose]
def Real.vonMisesGaussianMoment (n : ℕ) (θ κ : ℝ) : ℝ :=
  ∫ u : ℝ in (0 : ℝ)..Real.sin (θ / 2), Real.exp (-2 * κ * u ^ 2) * u ^ (2 * n)

/-- The defining integral of the Gaussian moment `Φₙ(θ,κ)`, Temme (11.88). -/
theorem Real.vonMisesGaussianMoment_def (n : ℕ) (θ κ : ℝ) :
    Real.vonMisesGaussianMoment n θ κ =
      ∫ u : ℝ in (0 : ℝ)..Real.sin (θ / 2), Real.exp (-2 * κ * u ^ 2) * u ^ (2 * n) := rfl

/-- Reflection symmetry of the von Mises distribution: `F(-θ,κ) = 1 - F(θ,κ)` for all real
`θ` and `κ`, since `t ↦ e^{κ cos t}` is even and integrates to `2π I₀(κ)` over a period
(Temme (11.85)–(11.86)). -/
theorem Real.vonMisesCDF_neg (θ κ : ℝ) :
    Real.vonMisesCDF (-θ) κ = 1 - Real.vonMisesCDF θ κ := by
  sorry

/-- The Fourier expansion of the von Mises distribution for every real `θ` and `κ`:
`F(θ,κ) - (θ+π)/(2π) = ∑_{n ≥ 1} Iₙ(κ) sin(nθ)/(π n I₀(κ))`, by integrating
`e^{κ cos t} = I₀(κ) + 2 ∑ Iₙ(κ) cos(nt)` term by term from `-π` to `θ`. Stronger than
Temme (11.87), which assumes `-π ≤ θ ≤ π`. -/
theorem Real.hasSum_vonMisesCDF_fourier' (κ θ : ℝ) :
    HasSum (fun n : ℕ => Real.besselI (n + 1) κ * Real.sin ((n + 1) * θ) /
      (Real.pi * (n + 1) * Real.besselI 0 κ))
      (Real.vonMisesCDF θ κ - (θ + Real.pi) / (2 * Real.pi)) := by
  sorry

-- Keep Temme's hypothesis in the source form; the primed theorem drops it.
-- `_hθ` is a hypothesis of the source statement; the proof does not use it.
/-- The Fourier expansion of the von Mises distribution on `-π ≤ θ ≤ π`:
`F(θ,κ) - (θ+π)/(2π) = ∑_{n ≥ 1} Iₙ(κ) sin(nθ)/(π n I₀(κ))` (Temme (11.87)). The identity
holds for every real `θ`; see `Real.hasSum_vonMisesCDF_fourier'`. -/
theorem Real.hasSum_vonMisesCDF_fourier (κ : ℝ) {θ : ℝ}
    (_hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => Real.besselI (n + 1) κ * Real.sin ((n + 1) * θ) /
      (Real.pi * (n + 1) * Real.besselI 0 κ))
      (Real.vonMisesCDF θ κ - (θ + Real.pi) / (2 * Real.pi)) :=
  Real.hasSum_vonMisesCDF_fourier' κ θ

/-- The convergent Gaussian-moment expansion of the von Mises distribution for every real
`κ` and `-π ≤ θ ≤ π`: `(F(θ,κ) - 1/2) π I₀(κ) e^{-κ} = ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)`, from
`cos t = 1 - 2 sin²(t/2)`, the substitution `u = sin(t/2)` and the binomial series of
`(1-u²)^{-1/2}`. Stronger than Temme (11.88), which assumes `κ > 0`. -/
theorem Real.hasSum_vonMisesGaussianMoment' {κ θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
      Real.vonMisesGaussianMoment n θ κ)
      ((Real.vonMisesCDF θ κ - 1 / 2) *
        (Real.pi * Real.besselI 0 κ) / Real.exp κ) := by
  sorry

-- Keep Temme's hypothesis in the source form; the primed theorem drops it.
-- `_hκ` is a hypothesis of the source statement; the proof does not use it.
/-- The convergent Gaussian-moment expansion of the von Mises distribution for `κ > 0` and
`-π ≤ θ ≤ π`: `(F(θ,κ) - 1/2) π I₀(κ) e^{-κ} = ∑ₙ (1/2)ₙ/n! Φₙ(θ,κ)` (Temme (11.88)). The
sign of `κ` is not needed; see `Real.hasSum_vonMisesGaussianMoment'`. -/
theorem Real.hasSum_vonMisesGaussianMoment {κ θ : ℝ} (_hκ : 0 < κ)
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
      Real.vonMisesGaussianMoment n θ κ)
      ((Real.vonMisesCDF θ κ - 1 / 2) *
        (Real.pi * Real.besselI 0 κ) / Real.exp κ) :=
  Real.hasSum_vonMisesGaussianMoment' hθ

/-- The Gaussian moments as lower incomplete Gamma functions: for `κ > 0`,
`Φₙ(θ,κ) = sign(sin(θ/2)) γ(n + 1/2, 2κ sin²(θ/2)) / (2 (2κ)^{n+1/2})` (Temme (11.89)); the sign
factor accounts for a negative upper limit `sin(θ/2)`. -/
theorem Real.vonMisesGaussianMoment_eq_lowerIncompleteGamma {κ : ℝ} (hκ : 0 < κ)
    (n : ℕ) (θ : ℝ) :
    (Real.vonMisesGaussianMoment n θ κ : ℂ) =
      (if Real.sin (θ / 2) < 0 then (-1 : ℝ) else if Real.sin (θ / 2) = 0 then 0 else 1) *
        DLMF.Confluent.lowerIncompleteGamma (n + 1 / 2)
          (2 * κ * Real.sin (θ / 2) ^ 2) /
        (2 * ((2 * κ : ℝ) ^ ((n : ℝ) + 1 / 2) : ℝ)) := by
  sorry

/-- The Gaussian-moment expansion is asymptotic uniformly in the angle: for every `N` there
are `C, A > 0` such that for `κ ≥ A` and `-π ≤ θ ≤ π` the error of the `N`-term truncation of
Temme (11.88) is at most `C κ^{-N}`. For `N = 0` this is the boundedness of `F - 1/2`. -/
theorem Real.vonMisesCDF_gaussian_uniform (N : ℕ) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ κ ≥ A, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.vonMisesCDF θ κ - 1 / 2 - Real.exp κ / (Real.pi * Real.besselI 0 κ) *
        ∑ n ∈ Finset.range N, (ascPochhammer ℝ n).eval (1 / 2) / n.factorial *
          Real.vonMisesGaussianMoment n θ κ| ≤ C * κ ^ (-(N : ℝ)) := by
  sorry

/-- The leading error-function approximation is uniform in the angle: there are `C, A > 0`
such that `|F(θ,κ) - erfc(-√(2κ) sin(θ/2))/2| ≤ C/κ` for `κ ≥ A` and `-π ≤ θ ≤ π`
(Temme (11.88)–(11.89)). -/
theorem Real.vonMisesCDF_erfc_uniform :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ κ ≥ A, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.vonMisesCDF θ κ -
        TauCeti.Real.erfc (-Real.sqrt (2 * κ) * Real.sin (θ / 2)) / 2| ≤ C / κ := by
  sorry

end DLMF.Statistical
