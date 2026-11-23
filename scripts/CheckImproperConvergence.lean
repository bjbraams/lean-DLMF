module

import DLMF.Core.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Asymptotics
open scoped Topology Interval

/-!
# Finite-truncation checks for improper integrals

A nonintegrable pole at the left endpoint invalidates an improper integral and a
principal value at an interior point, even when the totalized truncations are zero.
-/

namespace DLMF.Core

/-- A reciprocal on the left, with a zero right tail. -/
private noncomputable def inverseOnLeft (t : ℝ) : ℂ :=
  if t < 1 then (t⁻¹ : ℝ) else 0

/-- The pole at zero rules out integrable truncations starting there. -/
private theorem inverseOnLeft_not_intervalIntegrable {b : ℝ} (hb : 0 < b) :
    ¬ IntervalIntegrable inverseOnLeft volume 0 b := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 0)
    _ (ne_of_lt hb) (by simp [hb.le])
  apply IsBigO.of_bound 1
  have hlt : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x < 1 :=
    (show ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 from Iio_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hlt] with x hx
  simp [inverseOnLeft, hx]

/-- Convergence of the totalized truncations does not certify the improper integral. -/
theorem not_hasIntegralAtTop_inverseOnLeft (v : ℂ) :
    ¬ HasIntegralAtTop inverseOnLeft 0 v := by
  intro h
  exact inverseOnLeft_not_intervalIntegrable zero_lt_one (h.intervalIntegrable zero_le_one)

/-- A principal value at one still requires integrable truncations from zero on the left. -/
theorem not_hasPrincipalValueIoi_inverseOnLeft (v : ℂ) :
    ¬ HasPrincipalValueIoi inverseOnLeft 0 1 v := by
  intro h
  exact inverseOnLeft_not_intervalIntegrable (by norm_num : 0 < (1 : ℝ) - 1 / 2)
    (h.2.1 (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 (1 - 0)))

#print axioms not_hasIntegralAtTop_inverseOnLeft
#print axioms not_hasPrincipalValueIoi_inverseOnLeft

end DLMF.Core
