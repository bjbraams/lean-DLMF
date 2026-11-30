/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.IncompleteGamma.Basic.IncompleteBeta
public import DLMF.IncompleteGamma.Basic.TauCetiBridge

/-!
# Foundational layer of the incomplete Gamma chapter (DLMF Chapter 8)

* `DLMF.IncompleteGamma.Basic.Definitions`: the incomplete Gamma functions on the logarithmic
  plane and the continued normalized functions `P` and `Q` (DLMF 8.2.4), with unfolding lemmas.
* `DLMF.IncompleteGamma.Basic.IncompleteBeta`: the continued incomplete Beta functions
  `incompleteBeta` and `regularizedIncompleteBeta` (DLMF §8.17).
* `DLMF.IncompleteGamma.Basic.TauCetiBridge`: agreement of Tricomi's `γ*`, `P` and `Q` with
  TauCeti's `Complex.tricomiIncompleteGamma`, `Complex.regularizedGamma` and
  `Complex.regularizedGammaQ`.

The lower and upper incomplete Gamma functions on the principal branch are
`DLMF.Confluent.lowerIncompleteGamma` and `DLMF.Confluent.upperIncompleteGamma`
(`DLMF.Confluent.Basic.IncompleteGamma`), and Tricomi's `γ*` is
`DLMF.Statistical.tricomiIncompleteGamma` (`DLMF.Statistical.Basic.IncompleteGamma`).
-/
