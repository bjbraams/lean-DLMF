/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Legendre.UniformCoordinates.TurningPointMaps
public import DLMF.Legendre.UniformCoordinates.OrderMaps
public import DLMF.Legendre.UniformCoordinates.InverseCoordinates
public import DLMF.Legendre.UniformCoordinates.DegreeAmplitude
public import DLMF.Legendre.UniformCoordinates.CylinderCrossing

/-!
# Coordinate changes and envelopes for Legendre uniform approximations

The auxiliary parameters, implicitly defined coordinates (`η`, `y`, `ζ`) and envelope functions
of the uniform asymptotic approximations of DLMF §14.15: turning-point coordinate maps in
`TurningPointMaps`, and the inverse coordinates, amplitudes and envelopes in
`InverseCoordinates`.
-/
