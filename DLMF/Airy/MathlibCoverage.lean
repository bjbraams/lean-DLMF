/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Core.Upstream
public import TauCeti.Analysis.SpecialFunctions.Airy.ProductIntegral

/-!
# DLMF Chapter 9 results in TauCeti

The `dlmf_upstream` commands below are checked pointers to TauCeti declarations, deliberately
not duplicate local theorems. Mathlib has no Airy functions. TauCeti's `TauCeti.airyAi` and
`TauCeti.airyBi` agree with the project's `DLMF.Airy.airyAi` and `DLMF.Airy.airyBi` on all of
`ℂ` (`DLMF.Airy.airyAi_eq_tauCeti_airyAi`, `DLMF.Airy.airyBi_eq_tauCeti_airyBi`); the project's
definitions carry the `@[dlmf 9.4.E1]` and `@[dlmf 9.4.E3]` tags.
-/

-- DLMF 9.2.3 and 9.2.5: the values at the origin.
dlmf_upstream 9.2.E3 TauCeti.airyAi_zero
  "exact: Ai(0) = 3^{-2/3}/Γ(2/3), principal complex power"
dlmf_upstream 9.2.E5 TauCeti.airyBi_zero
  "exact: Bi(0) = 3^{-1/6}/Γ(2/3), principal complex power"

-- DLMF 9.2.4 and 9.2.6: the derivatives at the origin.
dlmf_upstream 9.2.E4 TauCeti.deriv_airyAi_zero
  "exact: Ai'(0) = -3^{-1/3}/Γ(1/3), stated with `deriv`"
dlmf_upstream 9.2.E6 TauCeti.deriv_airyBi_zero
  "exact: Bi'(0) = 3^{1/6}/Γ(1/3), stated with `deriv`"

-- DLMF 9.11.4: the Nicholson-type integral for `Ai² + Bi²`.
dlmf_upstream 9.11.E4 TauCeti.airyAi_sq_add_airyBi_sq_eq_integral
  "exact: Ai(z)² + Bi(z)² = π^{-3/2} ∫₀^∞ exp(zt - t³/12) t^{-1/2} dt for every complex z"
