/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Weierstrass.Basic.Functions
import DLMF.Weierstrass.Basic.LatticesAndSigma

/-!
# Meromorphy of the Weierstrass zeta function

The Weierstrass zeta function is meromorphic on `ℂ` (`meromorphic_weierstrassZeta`). The bridge
`weierstrassZeta_eq_periodPair_weierstrassZeta` to TauCeti's `PeriodPair.weierstrassZeta` and the
analytic and singular-part APIs are in `DLMF.Weierstrass.Basic.LatticesAndSigma`.

See Lang, *Elliptic Functions*, Chapter 18, §1, and Chandrasekharan,
*Elliptic Functions*, Chapter IV, §1.
-/

public noncomputable section

namespace DLMF.Weierstrass

/-- The lattice zeta series is meromorphic on the whole complex plane. -/
theorem meromorphic_weierstrassZeta (L : PeriodPair) : Meromorphic (weierstrassZeta L) := by
  intro a
  by_cases ha : a ∈ L.lattice
  · have h := (analyticAt_weierstrassZeta_sub L ha).meromorphicAt.add
      ((MeromorphicAt.id a).sub (MeromorphicAt.const a a)).inv
    convert h using 1
    funext z
    simp
  · exact (analyticOnNhd_weierstrassZeta L a ha).meromorphicAt

end DLMF.Weierstrass
