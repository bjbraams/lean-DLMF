/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# Fourier–Bessel convergence

Temme, *Special Functions* (1996), §9.8, (9.64)–(9.67), pp. 246–247. Positive zeros are completely
enumerated, with the first
zero at index zero. Partial sums are ordered; no absolute convergence is asserted.
-/

public noncomputable section
open Complex Filter MeasureTheory
open scoped Real Nat Topology
namespace DLMF.Bessel

/-- A complete increasing enumeration of the positive `J_ν` zeros, Temme
Theorem 9.3 and §9.8: `j` is strictly increasing, tends to `∞`, and its values are
exactly the positive zeros of `J_ν`; index `0` is the first positive zero. -/
@[expose]
def IsPositiveBesselZeroSequence (ν : ℝ) (j : ℕ → ℝ) : Prop :=
  StrictMono j ∧ Tendsto j atTop atTop ∧ (∀ n, 0 < j n ∧ besselJ ν (j n) = 0) ∧
    ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n, j n = x

/-- The defining ordering, completeness and positivity conditions of
`IsPositiveBesselZeroSequence`. -/
theorem isPositiveBesselZeroSequence_iff (ν : ℝ) (j : ℕ → ℝ) :
    IsPositiveBesselZeroSequence ν j ↔
      StrictMono j ∧ Tendsto j atTop atTop ∧ (∀ n, 0 < j n ∧ besselJ ν (j n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n, j n = x := Iff.rfl

/-- A sequence entry is positive, Temme Theorem 9.3. -/
theorem IsPositiveBesselZeroSequence.pos {ν : ℝ} {j : ℕ → ℝ}
    (hj : IsPositiveBesselZeroSequence ν j) (n : ℕ) : 0 < j n := hj.2.2.1 n |>.1

/-- A sequence entry is a zero, Temme Theorem 9.3. -/
theorem IsPositiveBesselZeroSequence.eq_zero {ν : ℝ} {j : ℕ → ℝ}
    (hj : IsPositiveBesselZeroSequence ν j) (n : ℕ) : besselJ ν (j n) = 0 := hj.2.2.1 n |>.2

/-- The Fourier–Bessel coefficient in Temme (9.64)–(9.65).
The integral formula is totalized; convergence theorems specify its integrability. -/
@[expose]
def fourierBesselCoefficient (ν : ℝ) (j : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  2 * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * f t * besselJ ν (j n * t)) /
    besselJ (ν + 1) (j n) ^ 2

/-- The coefficient's defining weighted integral, Temme (9.64)–(9.65). -/
theorem fourierBesselCoefficient_def (ν : ℝ) (j : ℕ → ℝ) (f : ℝ → ℂ) (n : ℕ) :
    fourierBesselCoefficient ν j f n =
      2 * (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) * f t * besselJ ν (j n * t)) /
        besselJ (ν + 1) (j n) ^ 2 := rfl

/-- Dirichlet–Jordan convergence in the interior, Temme §9.8,
(9.64)–(9.67), pp. 246–247. -/
theorem tendsto_sum_fourierBesselCoefficient {ν : ℝ} (hν : -1 / 2 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    (f : ℝ → ℂ) (hf : IntegrableOn (fun t : ℝ => (Real.sqrt t : ℂ) * f t) (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hBV : ∃ δ : ℝ, 0 < δ ∧ BoundedVariationOn f (Set.Icc (x - δ) (x + δ)))
    (fm fp : ℂ) (hleft : Tendsto f (𝓝[<] x) (𝓝 fm))
    (hright : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      fourierBesselCoefficient ν j f n * besselJ ν (j n * x))
      atTop (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- The Fourier–Bessel expansion of a power, stronger than Temme (9.67), which assumes `ν > 0`:
for `ν > -1/2`, `x^ν = ∑_{n ≥ 0} 2 J_ν(j_n x) / (j_n J_{ν+1}(j_n))` for `0 < x < 1`. It is the
Fourier–Bessel series of `x^ν` (`tendsto_sum_fourierBesselCoefficient`), whose coefficients are
`2/(j_n J_{ν+1}(j_n))` since `(t^{ν+1} J_{ν+1}(t))' = t^{ν+1} J_ν(t)`; `ν = 0` is the classical
`1 = ∑ 2 J_0(j_n x)/(j_n J_1(j_n))`. -/
theorem tendsto_sum_besselJ_div_zero_mul_succ' {ν : ℝ} (hν : -1 / 2 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      2 * besselJ ν (j n * x) / (j n * besselJ (ν + 1) (j n)))
      atTop (𝓝 ((x ^ ν : ℝ) : ℂ)) := by
  sorry


/-- The Fourier–Bessel expansion of a power (Temme (9.67), p. 247): for `ν > 0`, the complete
increasing enumeration `j` of the positive zeros of `J_ν` and `0 < x < 1`,
`x^ν = ∑_{n ≥ 0} 2 J_ν(j_n x) / (j_n J_{ν+1}(j_n))`, the partial sums taken in order. The endpoint
`x = 1` is excluded, since every term vanishes there. -/
theorem tendsto_sum_besselJ_div_zero_mul_succ {ν : ℝ} (hν : 0 < ν)
    (j : ℕ → ℝ) (hj : IsPositiveBesselZeroSequence ν j)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      2 * besselJ ν (j n * x) / (j n * besselJ (ν + 1) (j n)))
      atTop (𝓝 ((x ^ ν : ℝ) : ℂ)) :=
  tendsto_sum_besselJ_div_zero_mul_succ' (by linarith) j hj hx

end DLMF.Bessel
