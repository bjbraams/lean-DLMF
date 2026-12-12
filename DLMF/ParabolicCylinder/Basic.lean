/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.ParabolicCylinder.Basic.Functions
public import DLMF.ParabolicCylinder.Basic.EquationAndPhaseData
public import DLMF.ParabolicCylinder.Basic.WeberEquation
public import DLMF.ParabolicCylinder.Basic.Wronskians
public import DLMF.ParabolicCylinder.Basic.Weber

/-!
# Definitions of parabolic cylinder functions and their equations

This file collects the foundational definitions of the parabolic cylinder functions
(`DLMF.ParabolicCylinder.Basic.Functions`) and of the cylinder equations, amplitudes and phases
(`DLMF.ParabolicCylinder.Basic.EquationAndPhaseData`), together with Weber's equation, the
recurrences and the values at the origin (`DLMF.ParabolicCylinder.Basic.WeberEquation`),
the Wronskians (`DLMF.ParabolicCylinder.Basic.Wronskians`) and the Weber function `W(a,x)`
(`DLMF.ParabolicCylinder.Basic.Weber`).
-/
