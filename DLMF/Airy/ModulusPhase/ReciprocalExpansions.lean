/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.ModulusPhase.ReciprocalExpansionsCore
import DLMF.Airy.ModulusPhase.PhaseErrorBounds

/-!
# Error bounds for the Airy phase expansions

The first omitted terms bound the remainders for `θ` and `φ` in DLMF §9.8(iv).
-/

public noncomputable section

open scoped Real

namespace DLMF.Airy

/-- For `x < 0`, the error of the `θ` expansion after `N + 1` terms is bounded by, and has
the sign of, the first neglected term, DLMF §9.8(iv). -/
theorem airyPhase_error {x : ℝ} (hx : x < 0) {N : ℕ} :
    |(airyPhase x - (π / 4)) - (2 / 3 * (-x) ^ (3 / 2 : ℝ)) *
        airyPhaseSum false (N + 1) x| ≤ |(2 / 3 * (-x) ^ (3 / 2 : ℝ)) * airyPhaseCoeff (N + 1) *
        x ^ (-(3 * (N + 1) : ℤ))| ∧
      0 ≤ ((airyPhase x - (π / 4)) - (2 / 3 * (-x) ^ (3 / 2 : ℝ)) * airyPhaseSum false (N + 1) x) *
          ((2 / 3 * (-x) ^ (3 / 2 : ℝ)) * airyPhaseCoeff (N + 1) * x ^ (-(3 * (N + 1) : ℤ))) := by
  simpa only [neg_neg] using ModulusPhase.phase_error_at_neg (neg_pos.mpr hx) N

/-- For `x < 0`, the error of the `φ` expansion after `N + 1` terms is bounded by, and has
the sign of, the first neglected term, DLMF §9.8(iv). -/
theorem airyDerivPhase_error {x : ℝ} (hx : x < 0) {N : ℕ} :
    |(airyDerivPhase x - (-π / 4)) - (2 / 3 * (-x) ^ (3 / 2 : ℝ)) *
        airyPhaseSum true (N + 1) x| ≤ |(2 / 3 * (-x) ^ (3 / 2 : ℝ)) * airyDerivPhaseCoeff (N + 1) *
        x ^ (-(3 * (N + 1) : ℤ))| ∧
      0 ≤ ((airyDerivPhase x - (-π / 4)) - (2 / 3 * (-x) ^ (3 / 2 : ℝ)) *
          airyPhaseSum true (N + 1) x) *
          ((2 / 3 * (-x) ^ (3 / 2 : ℝ)) * airyDerivPhaseCoeff (N + 1) *
          x ^ (-(3 * (N + 1) : ℤ))) := by
  simpa only [neg_neg] using ModulusPhase.derivPhase_error_at_neg (neg_pos.mpr hx) N

end DLMF.Airy
