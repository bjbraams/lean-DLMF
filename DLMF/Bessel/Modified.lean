/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Bessel.RegularizedSeries
public import DLMF.Bessel.Basic.Equation
public import DLMF.Bessel.NicholsonIntegral

/-!
# Nicholson's integral (AAR §4.13)

## Main results

* `nicholson_integral`: Nicholson's integral for `J_ν² + Y_ν²` (AAR §4.13).

## Implementation notes

The basic properties of the modified Bessel functions (values at the origin, the connection
with `J_ν` and the modified Bessel equation) are in `DLMF.Bessel.Basic.Equation`.
-/
