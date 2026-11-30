/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Fractional Jacobi transforms with a rational weight

Andrews, Askey and Roy, *Special Functions*, Theorem 6.7.2(c)–(d), pp. 314–315. The polynomial
continuation is used throughout;
normalization is at the endpoint from which the fractional integral is taken.
Positive real-part conditions are the precise local endpoint conditions.
-/

public section

open Complex MeasureTheory
open scoped Classical

namespace DLMF.OrthogonalPolynomials

/-- The right-endpoint fractional integral of a Jacobi polynomial against the rational
weight `(1 - t)^α (1 + t)^{-(n + α + μ + 1)}`: for `Re α > -1`, `Re μ > 0` and `-1 < x < 1`,
`(1 - x)^{α + μ} (1 + x)^{-(n + α + 1)} P_n^{(α + μ, β)}(x) / P_n^{(α + μ, β)}(1)` equals
`2^μ Γ(α + μ + 1) / (Γ(α + 1) Γ(μ))` times the integral over `(x, 1)` of
`(1 - t)^α P_n^{(α, β)}(t) / P_n^{(α, β)}(1) (1 + t)^{-(n + α + μ + 1)} (t - x)^{μ - 1}`,
and the integrand is integrable. Andrews–Askey–Roy, *Special Functions*, Theorem 6.7.2(c),
p. 314. The book states it for real parameters; here `α`, `β`, `μ` are complex and all powers
are principal powers of positive real bases. The exponents of `1 + x` and `1 + t` do not
contain `β`. -/
theorem jacobiExtended_fractional_integral_weighted {α β μ : ℂ}
    (hα : -1 < α.re) (hμ : 0 < μ.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    let R := fun a b z : ℂ => jacobiExtended a b n z /
      jacobiExtended a b n 1
    IntervalIntegrable (fun t : ℝ =>
      (1 - t : ℂ) ^ α * R α β t /
        (1 + t : ℂ) ^ (n + α + μ + 1) * (t - x : ℂ) ^ (μ - 1)) volume x 1 ∧
    (1 - x : ℂ) ^ (α + μ) / (1 + x : ℂ) ^ (n + α + 1) * R (α + μ) β x =
      (2 : ℂ) ^ μ * Gamma (α + μ + 1) / (Gamma (α + 1) * Gamma μ) *
        ∫ t : ℝ in x..1, (1 - t : ℂ) ^ α * R α β t /
          (1 + t : ℂ) ^ (n + α + μ + 1) * (t - x : ℂ) ^ (μ - 1) := by
  sorry

/-- The left-endpoint fractional integral of a Jacobi polynomial against the rational
weight `(1 + t)^β (1 - t)^{-(n + β + μ + 1)}`: for `Re β > -1`, `Re μ > 0` and `-1 < x < 1`,
`(1 + x)^{β + μ} (1 - x)^{-(n + β + 1)} P_n^{(α, β + μ)}(x) / P_n^{(α, β + μ)}(-1)` equals
`2^μ Γ(β + μ + 1) / (Γ(β + 1) Γ(μ))` times the integral over `(-1, x)` of
`(1 + t)^β P_n^{(α, β)}(t) / P_n^{(α, β)}(-1) (1 - t)^{-(n + β + μ + 1)} (x - t)^{μ - 1}`,
and the integrand is integrable. Andrews–Askey–Roy, *Special Functions*, Theorem 6.7.2(d),
p. 314, which normalizes by `P_n^{(β + μ, α)}(1)`; normalizing at `-1` gives the same quotient,
because `P_n^{(a, b)}(-1) = (-1)^n P_n^{(b, a)}(1)`. Complex parameters, principal powers. -/
theorem jacobiExtended_fractional_integral_weighted_left {α β μ : ℂ}
    (hβ : -1 < β.re) (hμ : 0 < μ.re) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) :
    let R := fun a b z : ℂ => jacobiExtended a b n z /
      jacobiExtended a b n (-1)
    IntervalIntegrable (fun t : ℝ =>
      (1 + t : ℂ) ^ β * R α β t /
        (1 - t : ℂ) ^ (n + β + μ + 1) * (x - t : ℂ) ^ (μ - 1)) volume (-1) x ∧
    (1 + x : ℂ) ^ (β + μ) / (1 - x : ℂ) ^ (n + β + 1) * R α (β + μ) x =
      (2 : ℂ) ^ μ * Gamma (β + μ + 1) / (Gamma (β + 1) * Gamma μ) *
        ∫ t : ℝ in (-1 : ℝ)..x, (1 + t : ℂ) ^ β * R α β t /
          (1 - t : ℂ) ^ (n + β + μ + 1) * (x - t : ℂ) ^ (μ - 1) := by
  sorry


/-- The Gegenbauer angular fractional transform, including the Chebyshev removable case.
Andrews–Askey–Roy, *Special Functions*, Corollary 6.7.3, pp. 315–316. Both parameters may pass
through zero: the normalized
zero-parameter family is the Chebyshev polynomial. The weight has its full
integrability range `ν > λ > -1/2`. -/
theorem ultrasphericalPolynomial_normalized_fractional_angular {lam ν : ℝ}
    (hlam : -1 / 2 < lam) (hν : lam < ν) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    let R := fun (a : ℝ) (z : ℂ) =>
      if a = 0 then (Polynomial.Chebyshev.T ℂ n).eval z
      else ultrasphericalPolynomial a n z / ultrasphericalPolynomial a n 1
    let F := fun φ : ℝ =>
      let D : ℝ := 1 - Real.sin θ ^ 2 * Real.cos φ ^ 2
      (Real.sin φ : ℂ) ^ (2 * lam : ℂ) *
        (Real.cos φ : ℂ) ^ (2 * ν - 2 * lam - 1 : ℂ) *
        (D : ℂ) ^ ((n : ℂ) / 2) * R lam (Real.cos θ / Real.sqrt D)
    IntervalIntegrable F volume 0 (Real.pi / 2) ∧
      R ν (Real.cos θ) =
        2 * Gamma (ν + 1 / 2 : ℂ) / (Gamma (lam + 1 / 2 : ℂ) * Gamma (ν - lam : ℂ)) *
          ∫ φ : ℝ in (0 : ℝ)..Real.pi / 2, F φ := by
  sorry

end DLMF.OrthogonalPolynomials
