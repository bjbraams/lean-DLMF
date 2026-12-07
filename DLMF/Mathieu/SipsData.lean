/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates and leading scale for Sips' Mathieu expansions

The Hermite coordinate is `ξ = 2√h cos z`. The two angular Mathieu modes share a
leading scale and a Gaussian-weighted probabilists' Hermite polynomial.
-/

public noncomputable section

open scoped Real

namespace DLMF.Mathieu.Sips

/-- The angular coordinate in Sips' expansion for positive `h = √q`. -/
@[expose]
def argument (h ξ : ℝ) : ℝ := Real.arccos (ξ / (2 * Real.sqrt h))

/-- The common leading normalization in Sips' expansions for the two eigenfunctions. -/
@[expose]
def scale (m : ℕ) (h : ℝ) : ℝ :=
  (π * h / (2 * (m.factorial : ℝ) ^ 2)) ^ (1 / 4 : ℝ)

/-- The parabolic cylinder function in Sips' expansion, written as a weighted
probabilists' Hermite polynomial. -/
@[expose]
def profile (m : ℕ) (ξ : ℝ) : ℝ :=
  Real.exp (-ξ ^ 2 / 4) * Polynomial.aeval ξ (Polynomial.hermite m)

/-- The common normalizing scale is positive for positive `h`. -/
theorem scale_pos (m : ℕ) {h : ℝ} (hh : 0 < h) : 0 < scale m h := by
  unfold scale
  positivity

end DLMF.Mathieu.Sips
