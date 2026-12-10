/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Complex.SeparatingContour
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Winding.Number.Basic

/-!
# Contours for the generalized hypergeometric Barnes integral

An upward contour has affine vertical tails. A right loop has horizontal tails and
finite-truncation winding certificates. Both contours are absolutely continuous on compact
intervals and separate the two families of poles.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- Topological separation of the upper-parameter poles from the nonnegative integers. -/
@[expose]
def GeneralizedBarnesSeparates (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  Complex.SeparatesPoleSets L {s | ∃ x ∈ a, ∃ n : ℕ, s = -x - n}
    {s | ∃ n : ℕ, s = n}

/-- An upward Barnes contour with finite indentations and two vertical tails. -/
@[expose]
def GeneralizedVerticalBarnesContour (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
  GeneralizedBarnesSeparates a L ∧ Complex.HasVerticalTails L

/-- A right-infinite Barnes loop with horizontal tails. Close its truncations by
vertical segments at `Re s = N + 1/2`. For all sufficiently large `N`, the closed path winds
clockwise once around each of `0,…,N` and has winding number zero at the other Gamma poles. -/
@[expose]
def GeneralizedRightBarnesContour (a : Multiset ℂ) (L : ℝ → ℂ) : Prop :=
  (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval L (-T) T) ∧
  GeneralizedBarnesSeparates a L ∧ Complex.HasHorizontalRightTails L ∧
  ∃ left right : ℕ → ℝ, Tendsto left atTop atBot ∧ Tendsto right atTop atTop ∧
    ∀ᶠ N in atTop,
      let close := fun t : ℝ => (1 - t) • L (right N) + t • L (left N)
      let winding := fun s : ℂ => TauCeti.Contour.windingNumber L (left N) (right N) s +
        TauCeti.Contour.windingNumber close 0 1 s
      (L (left N)).re = (N : ℝ) + 1 / 2 ∧ (L (right N)).re = (N : ℝ) + 1 / 2 ∧
        (∀ n : ℕ, winding n = if n ≤ N then -1 else 0) ∧
        ∀ x ∈ a, ∀ n : ℕ, winding (-x - n) = 0

/-- Approach to zero on a closed sector of the logarithmic cover. -/
@[expose]
def generalizedZeroLogSector (θ : ℝ) : Filter ℂ :=
  comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ θ}

end DLMF.Hypergeometric
