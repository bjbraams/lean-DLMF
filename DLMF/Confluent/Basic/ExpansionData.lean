/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.Pochhammer

/-!
# Coefficients of Kummer's series

This file defines coefficient sequences attached to Kummer's series `M(a,c,z)`, used for the
finite Kummer–Bessel expansion and for zero-free regions of parabolic type.

## Main definitions

* `kummerBesselCoeff`: the entire coefficient of the normalized finite Kummer–Bessel expansion.
* `SaffVarga.seriesCoeff`: the real coefficients `(a)_k / ((c)_k k!)` of Kummer's series.
* `SaffVarga.seriesCoeffRatio`: the ratio of consecutive coefficients `SaffVarga.seriesCoeff`.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric

namespace DLMF.Confluent

/-- The coefficient `(-1)^k C(n,k) (2ν)_k (ν + k) / Γ(2ν + 1 + n + k)` of the finite
Kummer–Bessel expansion; it is entire in `ν` because `1/Γ` is entire. -/
@[expose]
noncomputable def kummerBesselCoeff (ν : ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ k * (n.choose k : ℂ) * pochhammer (2 * ν) k * (ν + k) *
    (1 / Gamma (2 * ν + 1 + n + k))

/-- The defining formula of `kummerBesselCoeff`. -/
theorem kummerBesselCoeff_def (ν : ℂ) (n k : ℕ) :
    kummerBesselCoeff ν n k =
      (-1) ^ k * (n.choose k : ℂ) * pochhammer (2 * ν) k * (ν + k) *
        (1 / Gamma (2 * ν + 1 + n + k)) := rfl

/-- The ratio `b (k+1) = A k / A (k+1) = (k+1)(c+k)/(a+k)` of consecutive coefficients of
Kummer's series. -/
@[expose]
noncomputable def SaffVarga.seriesCoeffRatio (a c : ℝ) (k : ℕ) : ℝ :=
  k * (c + k - 1) / (a + k - 1)

/-- The defining formula of `SaffVarga.seriesCoeffRatio`. -/
theorem SaffVarga.seriesCoeffRatio_def (a c : ℝ) (k : ℕ) :
    SaffVarga.seriesCoeffRatio a c k = k * (c + k - 1) / (a + k - 1) := rfl

/-- The real coefficients `(a)_k / ((c)_k k!)` of Kummer's series. -/
@[expose]
noncomputable def SaffVarga.seriesCoeff (a c : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * k !)

/-- The defining formula of `SaffVarga.seriesCoeff`. -/
theorem SaffVarga.seriesCoeff_def (a c : ℝ) (k : ℕ) :
    SaffVarga.seriesCoeff a c k =
      (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * k !) := rfl

end DLMF.Confluent
