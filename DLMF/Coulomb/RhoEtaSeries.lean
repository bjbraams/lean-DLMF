/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Coulomb.RhoEtaSeries.PowerSeries
public import DLMF.Coulomb.RhoEtaSeries.BesselExpansions

/-!
# Coulomb functions: series expansions

This file proves the power series of `F_ℓ` and `F_ℓ'` in `ρ` and the logarithmic series of
`H^±_ℓ` (DLMF §33.6), and the expansions of `F_ℓ` in spherical Bessel functions and in Bessel
functions `I_k`, `J_k`, with the asymptotic form of `G_ℓ` in functions `K_k` (DLMF §33.9).

## Main results

* `powerSeriesCoeff_initial`, `powerSeriesCoeff_recurrence`: the coefficients `A_k^ℓ(η)`
  (DLMF 33.6.3).
* `hasSum_coulombF`, `hasSum_deriv_coulombF`: the power series of `F_ℓ` and `F_ℓ'`
  (DLMF 33.6.1–33.6.2).
* `powerSeriesCoeff_eq_matrixHypergeometric2F1`: `A_k^ℓ` as a terminating `₂F₁` (DLMF 33.6.4).
* `hasSum_coulombHPlus_log`, `hasSum_coulombHMinus_log`: the logarithmic series of `H^±_ℓ`
  (DLMF 33.6.5), for `η ≠ 0`.
* `hasSum_coulombHPlus_log_recipGamma`, `hasSum_coulombHMinus_log_recipGamma`: the pole-free
  form of DLMF 33.6.5, valid for all `η` (stronger than DLMF).
* `besselSeriesCoeffA_initial`, `besselSeriesCoeffA_recurrence`: the coefficients `a_k`
  (DLMF 33.9.2).
* `hasSum_coulombF_sphericalJ`: `F_ℓ(η,ρ) = ρ ∑_{k ≥ 0} a_k j_{ℓ+k}(ρ)` (DLMF 33.9.1).
* `besselSeriesCoeffB_initial`, `besselSeriesCoeffB_recurrence`: the coefficients `b_k`
  (DLMF 33.9.5).
* `coulombF_eq_besselI_series`: the `I`-Bessel expansion for `η > 0` (DLMF 33.9.3).
* `coulombF_eq_besselJ_series`: the `J`-Bessel expansion for `η < 0` (DLMF 33.9.4, corrected).
* `coulombG_isEquivalent_besselK`: the `K`-Bessel asymptotic form of `G_ℓ` as `η → +∞`
  (DLMF 33.9.6–33.9.7).

## Implementation notes

Series are stated with `HasSum` over all `k ∈ ℕ`; the coefficient functions vanish below the
first index of DLMF's sums. The statements were also checked numerically with mpmath.

DLMF 33.9.4 (`η < 0`) as printed, with the same coefficients `b_k` as 33.9.3, fails numerically
(for example `ℓ = 0`, `η = -0.7`, `ρ = 1.2`: the printed right side minus `F_0` is `-0.11`). The
correct expansion has the factor `(-1)^{k+1}`:
`F_ℓ = C_ℓ (2ℓ+1)!/(2|η|)^{2ℓ+1} ρ^{-ℓ} ∑_k (-1)^{k+1} b_k t^{k/2} J_k(2√t)` (residual `1e-31`
for `ℓ = 0, 1, 3`); it follows from 33.9.3 by `t ↦ -t`. Equivalently, `b_k` for `η < 0` obeys
33.9.5 with `+b_{k-2}` replaced by `-b_{k-2}`.
-/
