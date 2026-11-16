/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import DLMF.Bessel.Basic.Equation
public import DLMF.Bessel.Basic.RealModified
public import DLMF.Bessel.Basic.RegularizedSeries
public import DLMF.Bessel.Basic.SecondKind

/-!
# Bessel functions: foundational definitions and calculus

The Bessel, modified Bessel, Hankel and spherical families follow DLMF Chapter 10.
`Complex.besselJ` comes from Mathlib; the other functions keep the project's principal
complex powers and integer-order limiting normalizations. The imported modules give the
regularized series, differential equations, derivatives, recurrences, Wronskians and
real modified-Bessel bridge, together with their exceptional-parameter conventions.
-/
