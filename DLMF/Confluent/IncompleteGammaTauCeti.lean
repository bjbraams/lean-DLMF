/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.IncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper

/-!
# The upper incomplete gamma function and TauCeti's

## Main results

* `upperIncompleteGamma_ofReal_eq_complexUpperIncompleteGamma`: on the positive real axis the
  upper incomplete gamma function `e^{-x} U(1-a, 1-a, x)` (DLMF 13.6.6) is TauCeti's
  `Complex.upperIncompleteGamma`.

## Implementation notes

The bridge is kept in its own module so that `Complex.upperIncompleteGamma` does not clash with
`DLMF.Confluent.upperIncompleteGamma` in files that open both namespaces.
-/

public section

open Complex MeasureTheory

namespace DLMF.Confluent

/-- On the positive real axis the upper incomplete Gamma function `e^{-x} U(1-a, 1-a, x)` is
TauCeti's `Complex.upperIncompleteGamma a x = e^{-x} ∫₀^∞ (x + t)^{a-1} e^{-t} dt`, for every
complex `a`. -/
theorem upperIncompleteGamma_ofReal_eq_complexUpperIncompleteGamma (a : ℂ) {x : ℝ}
    (hx : 0 < x) : upperIncompleteGamma a x = Complex.upperIncompleteGamma a x := by
  rw [upperIncompleteGamma_eq_integral a hx, Complex.upperIncompleteGamma_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [ofReal_exp]

end DLMF.Confluent
