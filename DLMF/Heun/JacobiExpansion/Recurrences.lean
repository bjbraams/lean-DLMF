/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.JacobiExpansion.RecurrenceCoefficients
import all DLMF.Heun.JacobiExpansion.RecurrenceProof

/-!
# The Jacobi recurrence for Heun's equation

Kristensson, *Second Order Differential Equations*, §8.4, Lemma 8.2.
The tridiagonal coefficients are defined in the accompanying coefficient module.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology BigOperators Real

namespace DLMF.Heun.JacobiExpansion

/-- Kristensson, Lemma 8.2: a locally uniformly convergent Jacobi expansion solves
Heun's equation exactly when its coefficients obey the displayed recurrence and initial
row. The open neighborhood contains the whole focal segment, so coefficient comparison
uses the Jacobi orthogonality interval. -/
theorem isHeunSolutionOn_iff_recurrence {A h a b c d e : ℂ} {k : ℕ → ℂ}
    {u : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hseg : segment ℝ (0 : ℂ) 1 ⊆ U)
    (hc : 0 < c.re) (hd : 0 < d.re) (hA : 1 < ‖A‖)
    (hbalance : a + b + 1 = c + d + e)
    (hden : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℂ) + c + d - 1) *
      (2 * n + c + d - 2) * (2 * n + c + d) ≠ 0)
    (hD : ∀ n, recurrenceDenominator a b c d e n ≠ 0)
    (hconv : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N,
      k n * ordinaryHypergeometric (-(n : ℂ)) (n + c + d - 1) c z) u atTop U) :
    IsHeunSolutionOn A (a * b * h) a b c d e u (U \ {0, 1, A}) ↔
      k 1 = recurrenceFirstCoefficient A h a b c d e 0 * k 0 ∧
        ∀ n, 1 ≤ n → k (n + 1) = recurrenceFirstCoefficient A h a b c d e n * k n +
          recurrenceSecondCoefficient a b c d e n * k (n - 1) :=
  heunJacobi_recurrence hU hseg hc hd hA hbalance hden hD hconv

end DLMF.Heun.JacobiExpansion
