/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
public import DLMF.Hypergeometric.Basic.Pochhammer

/-!
# Orthogonal polynomials on the unit circle

The canonical definitions of DLMF §18.33.

## Main definitions

* `IsUnitCircleOP`: monic orthogonal polynomials for a probability measure on the unit circle
  (DLMF 18.33.17).
* `reflectedPolynomial`: the reversed polynomial `φ_n^*` (DLMF 18.33.22).
* `verblunskyCoefficient`: the Verblunsky coefficients `α_n = -conj(φ_{n+1}(0))`
  (DLMF 18.33.25).
* `szegoAskey`: the Szegő–Askey polynomials (DLMF 18.33.13).
* `szegoAskeyQ`: their `q`-analogue (DLMF 18.33.15).

The Szegő recurrence, the Verblunsky theory and the orthogonality relations are in
`DLMF.OrthogonalPolynomials.SzegoAskeyOrthogonality` and `DLMF.OrthogonalPolynomials.UnitCircle`.
-/

public section

open Complex Polynomial MeasureTheory DLMF.QSeries
open DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The Szegő–Askey polynomials `∑_k (λ+1)_k (λ)_{n-k} / (k! (n-k)!) zᵏ` (DLMF 18.33.13). -/
@[expose,
  dlmf 18.33.E13]
def szegoAskey (lam : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), pochhammer (lam + 1) k * pochhammer lam (n - k) /
    ((k.factorial : ℂ) * (n - k).factorial) * z ^ k

/-- `szegoAskey` unfolds to its defining formula. -/
theorem szegoAskey_def (lam : ℂ) (n : ℕ) (z : ℂ) :
    szegoAskey lam n z =
      ∑ k ∈ Finset.range (n + 1), pochhammer (lam + 1) k * pochhammer lam (n - k) /
          ((k.factorial : ℂ) * (n - k).factorial) * z ^ k := rfl

/-- Reverse-conjugation at a specified degree; meaningful even if the constant
coefficient vanishes. -/
@[expose,
  dlmf 18.33.E22]
def reflectedPolynomial (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (star (p.coeff (n - k))) * X ^ k

/-- `reflectedPolynomial` unfolds to its defining formula. -/
theorem reflectedPolynomial_def (n : ℕ) (p : ℂ[X]) :
    reflectedPolynomial n p = ∑ k ∈ Finset.range (n + 1), C (star (p.coeff (n - k))) * X ^ k := rfl

/-- Monic orthogonal polynomials for a probability measure supported on the unit
circle. Positive norms in every degree exclude finite support. -/
@[expose,
  dlmf 18.33.E17]
def IsUnitCircleOP (μ : Measure ℂ) (p : ℕ → ℂ[X]) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ = 1) ∧
    (∀ n, (p n).Monic ∧ (p n).natDegree = n) ∧
    (∀ n, Integrable (fun z => ‖(p n).eval z‖ ^ 2) μ) ∧
    (∀ n, 0 < ∫ z, ‖(p n).eval z‖ ^ 2 ∂μ) ∧
    ∀ m n, m ≠ n → ∫ z, (p m).eval z * star ((p n).eval z) ∂μ = 0

/-- The defining condition of `IsUnitCircleOP`. -/
theorem isUnitCircleOP_iff (μ : Measure ℂ) (p : ℕ → ℂ[X]) :
    IsUnitCircleOP μ p ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ = 1) ∧
          (∀ n, (p n).Monic ∧ (p n).natDegree = n) ∧
          (∀ n, Integrable (fun z => ‖(p n).eval z‖ ^ 2) μ) ∧
          (∀ n, 0 < ∫ z, ‖(p n).eval z‖ ^ 2 ∂μ) ∧
          ∀ m n, m ≠ n → ∫ z, (p m).eval z * star ((p n).eval z) ∂μ = 0 := Iff.rfl

/-- The Verblunsky coefficient `α_n = -conj(φ_{n+1}(0))` of a monic OPUC sequence
(DLMF 18.33.25). -/
@[expose,
  dlmf 18.33.E25]
def verblunskyCoefficient (p : ℕ → ℂ[X]) (n : ℕ) : ℂ := -star ((p (n + 1)).eval 0)

/-- `verblunskyCoefficient` unfolds to its defining formula. -/
theorem verblunskyCoefficient_def (p : ℕ → ℂ[X]) (n : ℕ) :
    verblunskyCoefficient p n = -star ((p (n + 1)).eval 0) := rfl

/-- The `q`-analogue of the Szegő–Askey polynomials (DLMF 18.33.15). -/
@[expose,
  dlmf 18.33.E15]
def szegoAskeyQ (a q : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), qPochhammer (a * q ^ 2) (q ^ 2) k *
    qPochhammer a (q ^ 2) (n - k) / (qPochhammer (q ^ 2) (q ^ 2) k *
      qPochhammer (q ^ 2) (q ^ 2) (n - k)) * (z / q) ^ k

/-- `szegoAskeyQ` unfolds to its defining formula. -/
theorem szegoAskeyQ_def (a q : ℂ) (n : ℕ) (z : ℂ) :
    szegoAskeyQ a q n z =
      ∑ k ∈ Finset.range (n + 1), qPochhammer (a * q ^ 2) (q ^ 2) k *
          qPochhammer a (q ^ 2) (n - k) / (qPochhammer (q ^ 2) (q ^ 2) k *
            qPochhammer (q ^ 2) (q ^ 2) (n - k)) * (z / q) ^ k := rfl

end DLMF.OrthogonalPolynomials
