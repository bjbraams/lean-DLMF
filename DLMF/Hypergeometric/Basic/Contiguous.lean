/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity

/-!
# Contiguous shifts of the principal Gauss function

The shifts in the lower parameter and in the second upper parameter hold on the complete
principal cut plane. Mathlib's analytic identity principle extends the series identities from
the unit disk. These two identities reduce parameter continuity to Euler's integral region.

## Main results

* `regularizedGaussHypergeometric_contiguous_c`: `regularizedGaussHypergeometricFun_contiguous_c` on
  the cut plane
* `regularizedGaussHypergeometric_contiguous_shift_b`:
  `regularizedGaussHypergeometricFun_contiguous_shift_b` on the cut plane
-/

public noncomputable section

open Complex Filter Set MeasureTheory intervalIntegral
open scoped Real Nat Topology Interval ComplexOrder

namespace DLMF.Hypergeometric

/-- `regularizedGaussHypergeometricFun_contiguous_c` on the cut plane. -/
theorem regularizedGaussHypergeometric_contiguous_c (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a b c z =
      (c - a) * regularizedGaussHypergeometric a b (c + 1) z + a *
          regularizedGaussHypergeometric (a + 1) b (c + 1) z :=
  eqOn_cutPlane_of_eqOn_disk (f := fun z => regularizedGaussHypergeometric a b c z)
    (g := fun z => (c - a) * regularizedGaussHypergeometric a b (c + 1) z + a
        * regularizedGaussHypergeometric (a + 1) b (c + 1) z)
    (by intro z hz; fun_prop (disch := assumption)) (by intro z hz; fun_prop (disch := assumption))
    (fun z hz => by
      simp only [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
      exact regularizedGaussHypergeometricFun_contiguous_c a b c hz) hz

/-- `regularizedGaussHypergeometricFun_contiguous_shift_b` on the cut plane. -/
theorem regularizedGaussHypergeometric_contiguous_shift_b (a b c : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    regularizedGaussHypergeometric a b c z - regularizedGaussHypergeometric a (b + 1) c z = -(a * z)
        * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z :=
  eqOn_cutPlane_of_eqOn_disk
      (f := fun z => regularizedGaussHypergeometric a b c z -
          regularizedGaussHypergeometric a (b + 1) c z)
    (g := fun z => -(a * z) * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z)
    (by intro z hz; fun_prop (disch := assumption)) (by intro z hz; fun_prop (disch := assumption))
    (fun z hz => by
      simp only [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hz]
      exact regularizedGaussHypergeometricFun_contiguous_shift_b a b c hz) hz

end DLMF.Hypergeometric
