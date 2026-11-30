/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Statistical.Basic.VonMises
public import DLMF.Statistical.Basic.IncompleteGamma
public import DLMF.Statistical.Basic.IncompleteBeta

/-!
# Statistical distribution functions: foundational layer

* `DLMF.Statistical.Basic.IncompleteGamma`: Tricomi's incomplete Gamma function `γ*(a,z)`
  (DLMF 8.2.6–8.2.7).
* `DLMF.Statistical.Basic.IncompleteBeta`: the incomplete Beta functions `B_x(a,b)` and
  `I_x(a,b)` with complex parameters and their basic properties (DLMF §8.17).
* `DLMF.Statistical.Basic.VonMises`: the von Mises distribution function (Temme §11.5).

Further analytic and statistical identities are in the theorem files of this area.
-/
