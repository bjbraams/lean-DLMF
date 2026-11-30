/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.ParabolicCylinder.EquationAndIntegrals
public import DLMF.ParabolicCylinder.LogarithmicRelation
public import DLMF.ParabolicCylinder.WronskiansAndConnections
public import DLMF.ParabolicCylinder.Weber
public import DLMF.ParabolicCylinder.Integrals
public import DLMF.ParabolicCylinder.RealZeros
public import DLMF.ParabolicCylinder.AsymptoticsZeros
public import DLMF.ParabolicCylinder.SectorAsymptotics
public import DLMF.ParabolicCylinder.Uniform
public import DLMF.ParabolicCylinder.UniformLG
public import DLMF.ParabolicCylinder.UniformLGTools
public import DLMF.ParabolicCylinder.UniformLG2
public import DLMF.ParabolicCylinder.IntegralTools
public import DLMF.ParabolicCylinder.TurningPoint
public import DLMF.ParabolicCylinder.WeberUniform
public import DLMF.ParabolicCylinder.Computation
public import DLMF.ParabolicCylinder.SourceChecks
public import DLMF.ParabolicCylinder.Hermite
public import DLMF.ParabolicCylinder.BarnesContinuation
public import DLMF.ParabolicCylinder.BarnesResidues
public import DLMF.ParabolicCylinder.ElementaryProperties
public import DLMF.ParabolicCylinder.Relations
public import DLMF.ParabolicCylinder.MathlibCoverage
public import DLMF.ParabolicCylinder.ContourTools
public import DLMF.ParabolicCylinder.VerticalContours
public import DLMF.ParabolicCylinder.TransitionScale
public import DLMF.ParabolicCylinder.PositiveParameterError

public import DLMF.ParabolicCylinder.ScatteringAndBoundStates

/-!
# Parabolic cylinder functions

This umbrella collects the DLMF Chapter 12 development of the parabolic cylinder functions
`U(a,z)`, `V(a,z)`, `D_ν(z)` and the oscillatory functions `W(a,±x)`: integral
representations, asymptotic and uniform expansions, zeros, relations and computation. Weber's
function `U(a,z)` is defined in `DLMF.ParabolicCylinder.EquationAndIntegrals` (DLMF 12.4.1, from
the even and odd Kummer solutions), with Weber's equation, the recurrences 12.8.1–12.8.4 and the
integral 12.5.1; the Wronskians 12.2.11–12.2.12 and the connection formula 12.2.17 are in
`DLMF.ParabolicCylinder.WronskiansAndConnections`.
-/
