/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Core.Basic
public import DLMF.Core.AsymptoticCoefficients
public import DLMF.Core.SectorLimits
public import DLMF.Core.PrincipalValue
public import DLMF.Core.ImproperIntegrals
public import DLMF.Core.MathlibCoverage
public import DLMF.Core.Upstream
public import DLMF.Core.UpstreamElementary
public import DLMF.Core.ZeroCounting

/-!
# Shared conventions and infrastructure for DLMF statements

`Basic` supplies improper and principal-value integrals, segment primitives, sector filters,
continued fractions and the conventions for zero indexing and asymptotic coefficients.
`AsymptoticCoefficients` identifies successive-limit coefficients with a proved inverse-power
expansion. `SectorLimits` treats complex translations and principal logarithms at infinity.
`PrincipalValue` evaluates half-line principal values by pole subtraction.
`ImproperIntegrals` gives arithmetic and congruence on right tails.
`ZeroCounting` gives ordered-zero and one-zero-per-disc criteria. The coverage
modules record checked pointers to corresponding Mathlib and TauCeti declarations.

This umbrella includes theorem-layer infrastructure; foundational modules use `DLMF.Core.Basic`.
-/
