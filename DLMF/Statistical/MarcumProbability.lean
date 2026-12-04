/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# Probability and lower-integral forms of the Marcum functions (Temme §11.4)

Temme, *Special Functions* (1996), Chapter 11, equations (11.61)–(11.63), pages 298–299. The
noncentral chi-squared law is TauCeti's `noncentralChiSquaredMeasure`; no probability measure is
defined here.

## Main results

* `marcumQ_nonneg`, `marcumQ_le_one`, `marcumQ_zero_left`, `marcumQ_zero_right`:
  `0 ≤ Q_μ ≤ 1`, `Q_μ(0,y) = 1 - P(μ,y)` and `Q_μ(x,0) = 1`.
* `Real.cdf_noncentralChiSquaredMeasure_eq_marcumP`: the distribution function of the
  noncentral chi-squared law with `ν` degrees of freedom and noncentrality `Λ` is
  `P_{ν/2}(Λ/2, z/2)`.
* `integrableOn_marcumBesselDensity`, `marcumP_eq_integral`: `P_μ(x,y)` as the integral of the
  Bessel density over `(0, y)` (Temme (11.63)).
-/

public noncomputable section

open Complex MeasureTheory Set ProbabilityTheory
open scoped Real NNReal

namespace DLMF.Statistical

/-- For `x ≥ 0`, `0 ≤ Q_μ(x,y)` (Temme (11.61)–(11.62)). -/
theorem marcumQ_nonneg (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    0 ≤ marcumQ μ x y := by
  have h := marcumP_add_marcumQ μ hx y
  have hP := marcumP_le_one μ hx y
  linarith

/-- For `x ≥ 0`, `Q_μ(x,y) ≤ 1` (Temme (11.61)–(11.62)). -/
theorem marcumQ_le_one (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    marcumQ μ x y ≤ 1 := by
  have h := marcumP_add_marcumQ μ hx y
  have hP := marcumP_nonneg μ hx y
  linarith

/-- With zero noncentrality, `Q_μ(0,y) = 1 - P(μ,y)`, the central Gamma tail
(Temme (11.61)). -/
theorem marcumQ_zero_left (μ y : ℝ) :
    marcumQ μ 0 y = 1 - TauCeti.regularizedGamma μ y := by
  have h := marcumP_add_marcumQ μ (le_refl 0) y
  rw [marcumP_zero_left] at h
  linarith

/-- The upper Marcum function at zero threshold is the full Poisson mass. -/
theorem marcumQ_zero_right (μ x : ℝ) : marcumQ μ x 0 = 1 := by
  rw [marcumQ_def]
  simp only [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero, mul_one]
  exact (hasSum_poissonWeight x).tsum_eq

/-- For `ν > 0` degrees of freedom and noncentrality `Λ ≥ 0`, the distribution function of
TauCeti's noncentral chi-squared law at `z` is `P_{ν/2}(Λ/2, z/2)` (Temme (11.61)–(11.63)). -/
theorem Real.cdf_noncentralChiSquaredMeasure_eq_marcumP {ν : ℝ} (hν : 0 < ν)
    (Λ : ℝ≥0) (z : ℝ) :
    cdf (TauCeti.Probability.noncentralChiSquaredMeasure ν Λ) z =
      marcumP (ν / 2) (Λ / 2) (z / 2) := by
  rw [TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hν, marcumP]
  apply tsum_congr
  intro n
  rw [show (ν + 2 * (n : ℝ)) / 2 = ν / 2 + n by ring]
  simp only [poissonWeight, neg_div]

/-- For `μ, x > 0` the Bessel density `(t/x)^{(μ-1)/2} e^{-t-x} I_{μ-1}(2√(xt))` of
Temme (11.63) is integrable on `(0, ∞)`. -/
theorem integrableOn_marcumBesselDensity {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (((t / x) ^ ((μ - 1) / 2) *
      _root_.Real.exp (-t - x) : ℝ) : ℂ) *
        DLMF.Bessel.besselI ((μ - 1 : ℝ) : ℂ) (2 * _root_.Real.sqrt (x * t))) (Ioi 0) := by
  by_contra h
  have hmass := marcumQ_eq_integral hμ hx (le_refl (0 : ℝ))
  simp only [marcumQ_zero_right, ofReal_one, ofReal_mul, ofReal_ofNat] at hmass h
  rw [integral_undef h] at hmass
  exact one_ne_zero hmass

/-- For `μ, x > 0` and `y ≥ 0`,
`P_μ(x,y) = ∫_0^y (t/x)^{(μ-1)/2} e^{-t-x} I_{μ-1}(2√(xt)) dt` (Temme (11.63)). -/
theorem marcumP_eq_integral {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 ≤ y) :
    (marcumP μ x y : ℂ) = ∫ t in (0 : ℝ)..y,
      (((t / x) ^ ((μ - 1) / 2) * _root_.Real.exp (-t - x) : ℝ) : ℂ) *
        DLMF.Bessel.besselI ((μ - 1 : ℝ) : ℂ) (2 * _root_.Real.sqrt (x * t)) := by
  have hi := integrableOn_marcumBesselDensity hμ hx
  have hmass := marcumQ_eq_integral hμ hx (le_refl (0 : ℝ))
  have htail := marcumQ_eq_integral hμ hx hy
  have hPQ : (marcumP μ x y : ℂ) + marcumQ μ x y = 1 := by
    exact_mod_cast marcumP_add_marcumQ μ hx.le y
  simp only [ofReal_mul, ofReal_ofNat] at hi hmass htail ⊢
  rw [marcumQ_zero_right, ofReal_one, ← Ioc_union_Ioi_eq_Ioi hy,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hy))] at hmass
  rw [intervalIntegral.integral_of_le hy]
  linear_combination hPQ - htail + hmass

end DLMF.Statistical
