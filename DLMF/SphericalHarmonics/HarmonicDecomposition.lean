/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.SphericalHarmonics.HarmonicDecomposition.Unisolvence
public import DLMF.SphericalHarmonics.HarmonicDecomposition.FunkHecke
public import DLMF.SphericalHarmonics.HarmonicDecomposition.Addition
public import DLMF.SphericalHarmonics.HarmonicDecomposition.ZonalGenerator

/-!
# Zonal harmonics and addition in arbitrary dimension

The algebraic Fischer decomposition and dimension formulas are supplied by TauCeti.
This module states the zonal, unisolvence, addition and Funk–Hecke results of Andrews,
Askey and Roy, *Special Functions*, §§9.3–9.7 on the sphere of `ℝⁿ`, `n ≥ 3`; the
three-dimensional Legendre forms in `DLMF.SphericalHarmonics.ZonalTools` are derived from them
at `n = 3`. Shared analytic helpers are in `DLMF.SphericalHarmonics.ZonalBasics`.
Surface integrals use the existing unnormalized `Measure.toSphere` convention.
-/
