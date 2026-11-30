/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments
public import DLMF.Legendre.IntegralTools.FractionalAndLaplace.FiniteMoments

/-!
# Fractional and Laplace Legendre integral tools

This file collects helper results (namespace `LaplaceIntegrals`) for the integral representations of
DLMF §14.12 and §14.6(ii):

* analyticity of `z ↦ ∫_0^1 w(s) F(zs) ds` on the cut plane and the resulting cut-plane form of
  the fractional integral DLMF 15.6.8 with `d = 1`, used for DLMF 14.12.5;
* the primitives `g_k = (z²-1)^{k/2} Q^{-k}_ν` with `g_{k+1}' = g_k` and `g_{k+1} → 0` at
  infinity, giving the iterated tail integrals of DLMF 14.6.8 on `(1, ∞)` and on the principal
  sheet;
* integration-by-parts recurrences in the order for the Laplace-type moments `∫_0^π w^ν cos(mθ)`
  and `∫_0^π w^p sin^{2q}θ`, `w = x + √(x²-1) cos θ` (DLMF 14.12.7, 14.12.8);
* Heine's integral `∫_0^∞ dt/(x + √(x²-1) cosh t)^{n+1}` (DLMF 14.12.14) via an explicit
  primitive and a degree recurrence;
* recurrences in degree and order for `∫_0^u (x - √(x²-1) cosh t)^n cosh(mt)`, `u = arcoth x`
  (DLMF 14.12.9), and for `∫_{-1}^1 (1-t²)^n (x-t)^{-p}` (DLMF 14.12.11).

## Main definitions

* `LaplaceIntegrals.primitive`: the primitives `g_k(z) = (z²-1)^{k/2} Q^{-k}_ν(z)`.
* `LaplaceIntegrals.fourierMoment`, `LaplaceIntegrals.sineMoment`: Fourier and sine moments of
  powers of the Laplace kernel.
* `LaplaceIntegrals.heineKernel`: the Heine kernel `x + √(x²-1) cosh t`.
* `LaplaceIntegrals.arcothEndpoint`, `LaplaceIntegrals.finiteKernel`,
  `LaplaceIntegrals.finiteMoment`: the endpoint `arcoth x`, the kernel `x - √(x²-1) cosh t` and the
  integrals `M(n, m)` of DLMF 14.12.9.
* `LaplaceIntegrals.intervalMoment`: the integrals `A(n, p) = ∫_{-1}^1 (1-t²)^n/(x-t)^p`.
* `LaplaceIntegrals.sineMomentConst`: the constant of DLMF 14.12.8.

## Main results

* `LaplaceIntegrals.analyticOnNhd_integral`, `LaplaceIntegrals.fractional_cutPlane`: analyticity of
  the parameter integral and DLMF 15.6.8 with `d = 1` on the cut plane.
* `LaplaceIntegrals.olverQ_order_deriv`: an order-derivative relation for `𝑸^μ_ν`.
* `LaplaceIntegrals.hasIntegralAtTop_primitive`,
  `LaplaceIntegrals.iterate_improperAtTop_associatedQ`,
  `LaplaceIntegrals.iterate_Q_segment`: iterated tail and segment-plus-tail integrals of `Q_ν`.
* `LaplaceIntegrals.fourierMoment_recurrence`: the order recurrence of the Fourier moments.
* `LaplaceIntegrals.heine`: Heine's integral for `Q_n` on `(1, ∞)`, unnormalized.
* `LaplaceIntegrals.finiteMoment_degree`, `LaplaceIntegrals.finiteMoment_order`,
  `LaplaceIntegrals.legendreQ_finiteMoment`: `Q_n(x) = M(n, 0)` for `x > 1`.
* `LaplaceIntegrals.intervalMoment_order`, `LaplaceIntegrals.intervalMoment_degree`,
  `LaplaceIntegrals.legendreQ_intervalMoment`: `Q_n(x) = A(n, n+1)/2^{n+1}` for `x > 1`.
* `LaplaceIntegrals.associatedP_sineMoment`: DLMF 14.12.8 in the form
  `P^m_{m+p}(x) = c s^m K(p, m)`.

## Submodules

* `DLMF.Legendre.IntegralTools.FractionalAndLaplace.FractionalAndInfiniteMoments`.
* `DLMF.Legendre.IntegralTools.FractionalAndLaplace.FiniteMoments`.
-/
