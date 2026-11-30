/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Selberg.Basic.Integrands
public import DLMF.Selberg.Basic.Parameters

/-!
# The Selberg and Aomoto integrals: definitions (AAR §§8.1–8.4)

This file collects the foundational definitions for Selberg's integral: the integrands, the
unit cube and Aomoto's integrals (`DLMF.Selberg.Basic.Integrands`), and the right-hand side of
Selberg's formula with its domain of convergence (`DLMF.Selberg.Basic.Parameters`). The
evaluation is proved in `DLMF.Selberg.IntegrationByParts`, `DLMF.Selberg.DimensionAndParameters`
and `DLMF.Selberg.ContinuationAndAomoto`.

## Main definitions

* `selbergIntegrand`, `selbergIntegral`: the Selberg integrand
  `∏ᵢ tᵢ^{a-1}(1-tᵢ)^{b-1} ∏_{i<j} |tᵢ - tⱼ|^{2c}` and its integral over `[0,1]ⁿ`.
* `aomotoIntegral`, `aomotoFactor`: Aomoto's integrals and the ratio in Aomoto's formula.
* `selbergRHS`, `selbergConvergenceDomain`: the right-hand side of Selberg's formula and the
  domain of convergence in `c`.
-/
