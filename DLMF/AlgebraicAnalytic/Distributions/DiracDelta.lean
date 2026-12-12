/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.Gaussian
public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.Integrals
public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.FourierSeries
public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.Legendre
public import DLMF.AlgebraicAnalytic.Distributions.DiracDelta.Laguerre

/-!
# Integral and series representations of the Dirac delta (DLMF §1.17)

Representations of the Dirac delta by delta sequences, Fourier integrals, Bessel, Coulomb and
Airy kernels, Fourier series and orthogonal-polynomial expansions.

## Main results

* `delta_apply_eq_zero_of_notMem_tsupport`: `δ(x) = 0` for `x ≠ 0` (DLMF 1.17.1); see also
  Mathlib's `Distribution.delta`.
* `tendsto_gaussian_integral`, `isDeltaSequence_gaussian`, `tendsto_gaussian_integral_of_growth`,
  `tendsto_gaussian_integral_jump`: the Gaussian delta sequence (DLMF 1.17.3–1.17.7).
* `fourierTransform_inversion_integral`, `gaussian_fourier_eq`, `isDeltaSequence_gaussian_fourier`,
  `tendsto_fourier_kernel`: Fourier inversion and `δ(x-a) = (2π)⁻¹ ∫ e^{i(x-a)t} dt`
  (DLMF 1.17.8–1.17.12).
* `tendsto_cos_kernel`, `tendsto_sin_kernel`, `tendsto_bessel_kernel`,
  `tendsto_sphericalBessel_kernel`, `tendsto_coulomb_kernel`, `tendsto_airy_kernel`:
  DLMF 1.17.12_1–1.17.16.
* `tendsto_fourier_series`, `dirichletKernel_eq`, `tendsto_dirichletKernel_integral`: Fourier
  series and the Dirichlet kernel (DLMF 1.17.17–1.17.21).
* `tendsto_legendre_kernel`, `tendsto_laguerre_kernel`, `tendsto_hermite_kernel`,
  `tendsto_sphericalHarmonic_kernel`: DLMF 1.17.22–1.17.25.

## Implementation notes

DLMF writes the Dirac delta as a symbolic function `δ(x)` (1.17.1–1.17.2). Following the
rigorous reading of DLMF §1.17(i) and §1.17(iv), every representation here is stated as a
weak limit against test functions: a family `δ_R(x, a)` represents `δ(x - a)` when
`lim ∫ δ_R(x, a) φ(x) dx = φ(a)` for every smooth compactly supported `φ` (on the stated
interval), or for the class of functions DLMF names. Nothing is stated pointwise.
-/
