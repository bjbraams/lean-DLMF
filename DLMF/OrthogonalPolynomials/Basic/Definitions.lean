/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.KummerM
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Canonical classical orthogonal polynomial families

The canonical definitions of the classical orthogonal polynomial families that are not in
Mathlib, following AAR Chapter 6 and DLMF §18.5.

## Main definitions

* `hermitePolynomialH`: the physicists' Hermite polynomials, by `H_{n+1} = 2x H_n - H_n'` (AAR
  §6.1).
* `laguerrePolynomialL`: the generalized Laguerre polynomials `L_n^{(α)}` as a `₁F₁` (DLMF 18.5.12).
* `jacobiPolynomialP`: the Jacobi polynomials `P_n^{(α,β)}` as a `₂F₁` (DLMF 18.5.7).
* `legendrePolynomialP`: the Legendre polynomials, the Jacobi case `α = β = 0` (DLMF 18.7.9).
* `ultrasphericalPolynomial`: the Gegenbauer polynomials `C_n^{(λ)}` as a `₂F₁` (DLMF 18.5.9).
* `laguerreExtended`: the Laguerre polynomial as a polynomial in its parameter, including
  negative integer parameters (DLMF 18.5.12).
* `chebyshevV`, `chebyshevW`: the Chebyshev polynomials of the third and fourth kinds
  (DLMF 18.7.5–18.7.6).
* `jacobiMeasure`: the Jacobi weight measure on `(-1, 1)`.
* `hermitePolynomialHEval`: the physicists' Hermite polynomial evaluated in `ℂ`.

## Implementation notes

The hypergeometric realizations of `laguerrePolynomialL`, `jacobiPolynomialP` and
`ultrasphericalPolynomial` are intended for `α + 1` (resp. `λ + 1/2`) not a nonpositive integer. The
basic API of these families is in `DLMF.OrthogonalPolynomials.Basic.Classical`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric
open MeasureTheory intervalIntegral DLMF.Confluent

namespace DLMF.OrthogonalPolynomials

/-- Physicists' Hermite polynomials, AAR §6.1: `H_{n+1} = 2x H_n - H_n'`. -/
@[expose]
def hermitePolynomialH : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => 2 * X * hermitePolynomialH n - derivative (hermitePolynomialH n)

/-- Hypergeometric realization of generalized Laguerre polynomials, AAR §6.2,
for `α + 1` not a nonpositive integer:
`L_n^{(α)}(x) = (α+1)_n / n! · ₁F₁(-n; α+1; x)`. -/
@[expose,
  dlmf 18.5.E12]
def laguerrePolynomialL (α : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  pochhammer (α + 1) n / n ! * kummerM (-n : ℂ) (α + 1) x

/-- `laguerrePolynomialL` unfolds to its defining formula. -/
theorem laguerrePolynomialL_def (α : ℂ) (n : ℕ) (x : ℂ) :
    laguerrePolynomialL α n x = pochhammer (α + 1) n / n ! * kummerM (-n : ℂ) (α + 1) x := rfl

/-- Hypergeometric realization of Jacobi polynomials, AAR §6.3,
for `α + 1` not a nonpositive integer:
`P_n^{(α,β)}(x) = (α+1)_n / n! · ₂F₁(-n, n+α+β+1; α+1; (1-x)/2)`. -/
@[expose,
  dlmf 18.5.E7]
def jacobiPolynomialP (α β : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  pochhammer (α + 1) n / n ! * ₂F₁ (-n : ℂ) (n + α + β + 1) (α + 1) ((1 - x) / 2)

/-- `jacobiPolynomialP` unfolds to its defining formula. -/
theorem jacobiPolynomialP_def (α β : ℂ) (n : ℕ) (x : ℂ) :
    jacobiPolynomialP α β n x =
      pochhammer (α + 1) n / n ! * ₂F₁ (-n : ℂ) (n + α + β + 1) (α + 1) ((1 - x) / 2) := rfl

/-- Legendre polynomials as Jacobi polynomials with `α = β = 0`. -/
@[expose,
  dlmf 18.7.E9]
def legendrePolynomialP (n : ℕ) (x : ℂ) : ℂ :=
  jacobiPolynomialP 0 0 n x

/-- `legendrePolynomialP` unfolds to its defining formula. -/
theorem legendrePolynomialP_def (n : ℕ) (x : ℂ) :
    legendrePolynomialP n x = jacobiPolynomialP 0 0 n x := rfl

/-- Hypergeometric realization of Gegenbauer polynomials, AAR §6.11,
for `λ + 1/2` not a nonpositive integer:
`C_n^{(λ)}(x) = (2λ)_n / n! · ₂F₁(-n, n+2λ; λ+1/2; (1-x)/2)`. -/
@[expose,
  dlmf 18.5.E9]
def ultrasphericalPolynomial (lam : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  pochhammer (2 * lam) n / n ! * ₂F₁ (-n : ℂ) (n + 2 * lam) (lam + 1 / 2) ((1 - x) / 2)

/-- `ultrasphericalPolynomial` unfolds to its defining formula. -/
theorem ultrasphericalPolynomial_def (lam : ℂ) (n : ℕ) (x : ℂ) :
    ultrasphericalPolynomial lam n x =
      pochhammer (2 * lam) n / n ! * ₂F₁ (-n : ℂ) (n + 2 * lam) (lam + 1 / 2) ((1 - x) / 2) := rfl

/-- The coefficient `(-4)^k (n + k + 1)! / ((n - k)! (2k + 1)!)` of `((1 - x)/2)^k` in
`C_n^{(1)}(x)` for `k ≤ n`, and `0` for `k > n`. -/
@[expose]
def gegenbauerB (n k : ℕ) : ℂ :=
  if k ≤ n then
    (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (n + k + 1).factorial /
      ((n - k).factorial * (2 * k + 1).factorial : ℂ)
  else 0

/-- `gegenbauerB` unfolds to its defining formula. -/
theorem gegenbauerB_def (n k : ℕ) :
    gegenbauerB n k =
      if k ≤ n then
          (-1 : ℂ) ^ k * (4 : ℂ) ^ k * (n + k + 1).factorial /
            ((n - k).factorial * (2 * k + 1).factorial : ℂ)
        else 0 := rfl

/-- The Jacobi weight measure on `(-1,1)`. -/
@[expose]
def jacobiMeasure (α β : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β))

/-- `jacobiMeasure` unfolds to its defining formula. -/
theorem jacobiMeasure_def (α β : ℝ) :
    jacobiMeasure α β =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
          (fun x => ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β)) := rfl

/-- Polynomial continuation of Laguerre in its parameter, including negative
integers. The existing `laguerrePolynomialL` uses a totalized hypergeometric quotient and
agrees with this definition only at regular denominator parameters. -/
@[expose,
  dlmf 18.5.E12]
def laguerreExtended (α : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), pochhammer (α + k + 1) (n - k) /
    ((k.factorial : ℂ) * (n - k).factorial) * (-x) ^ k

/-- `laguerreExtended` unfolds to its defining formula. -/
theorem laguerreExtended_def (α : ℂ) (n : ℕ) (x : ℂ) :
    laguerreExtended α n x =
      ∑ k ∈ Finset.range (n + 1), pochhammer (α + k + 1) (n - k) /
          ((k.factorial : ℂ) * (n - k).factorial) * (-x) ^ k := rfl

/-- Chebyshev polynomials of the third kind, in the DLMF normalization. -/
@[expose,
  dlmf 18.7.E5]
def chebyshevV (n : ℕ) (x : ℂ) : ℂ :=
  jacobiPolynomialP (-1 / 2) (1 / 2) n x / jacobiPolynomialP (-1 / 2) (1 / 2) n 1

/-- `chebyshevV` unfolds to its defining formula. -/
theorem chebyshevV_def (n : ℕ) (x : ℂ) :
    chebyshevV n x =
      jacobiPolynomialP (-1 / 2) (1 / 2) n x / jacobiPolynomialP (-1 / 2) (1 / 2) n 1 := rfl

/-- Chebyshev polynomials of the fourth kind, in the DLMF normalization. -/
@[expose,
  dlmf 18.7.E6]
def chebyshevW (n : ℕ) (x : ℂ) : ℂ :=
  (2 * n + 1) * jacobiPolynomialP (1 / 2) (-1 / 2) n x / jacobiPolynomialP (1 / 2) (-1 / 2) n 1

/-- `chebyshevW` unfolds to its defining formula. -/
theorem chebyshevW_def (n : ℕ) (x : ℂ) :
    chebyshevW n x =
      (2 * n + 1) * jacobiPolynomialP (1 / 2) (-1 / 2) n x /
          jacobiPolynomialP (1 / 2) (-1 / 2) n 1 :=
  rfl

end DLMF.OrthogonalPolynomials

namespace DLMF.Confluent

open DLMF.OrthogonalPolynomials

/-- Physicists' Hermite polynomial evaluated in `ℂ`. -/
@[expose]
def hermitePolynomialHEval (n : ℕ) (z : ℂ) : ℂ :=
  eval z ((hermitePolynomialH n).map (Int.castRingHom ℂ))

/-- `hermitePolynomialHEval` unfolds to its defining formula. -/
theorem hermitePolynomialHEval_def (n : ℕ) (z : ℂ) :
    hermitePolynomialHEval n z = eval z ((hermitePolynomialH n).map (Int.castRingHom ℂ)) := rfl

end DLMF.Confluent
