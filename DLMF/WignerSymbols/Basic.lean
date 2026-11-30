/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.WignerSymbols.Basic.Definitions
public import DLMF.WignerSymbols.Basic.SpinMatrices
public import DLMF.WignerSymbols.Basic.TriangleConditions

/-!
# Wigner symbols: foundational definitions and admissibility

The `3j`, `6j` and `9j` symbols follow DLMF Chapter 34, with rational angular momenta and
projections and the stated inadmissible-parameter values. Spin matrices and triangle
conditions provide the basic API. This umbrella retains the canonical factorial,
phase and normalization conventions of the definition module.
-/
