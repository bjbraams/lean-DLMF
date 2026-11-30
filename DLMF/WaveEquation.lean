/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.WaveEquation.RadialBases

public import DLMF.WaveEquation.SeparatedModes

public import DLMF.WaveEquation.SphereScattering

public import DLMF.WaveEquation.ConductingDisc

public import DLMF.WaveEquation.RadialHeat
public import DLMF.WaveEquation.Helmholtz

public import DLMF.WaveEquation.ProlateSeparation

/-!
# Separating the wave equation (Temme Chapter 10)

Temme, *Special Functions* (1996), Chapter 10, and Kristensson, *Second Order Differential
Equations*, §8.6. Separated solutions of the Helmholtz equation in cylindrical, spherical,
elliptic-cylinder, parabolic-cylinder and spheroidal coordinates, the spherical radial bases,
the heat-conduction modes of a cooled cylinder, scattering by a sphere and the potential of a
conducting disc.

This area has no DLMF chapter and no foundational `Basic` layer: its definitions
(`heatMode`, `cylinderWave`, `radialVolume`, `conductingDiscPotential`,
`sphereScatteringTerm`, …) are auxiliary to the theorems and live in the theorem files, so
`DLMF.Basic` contains nothing from it.
-/
