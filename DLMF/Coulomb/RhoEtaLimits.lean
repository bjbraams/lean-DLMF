/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Coulomb.RhoEtaLimits.SmallParameterAndLargeOrder
public import DLMF.Coulomb.RhoEtaLimits.PhaseAndNormalization
public import DLMF.Coulomb.RhoEtaLimits.PositiveParameter
public import DLMF.Coulomb.RhoEtaLimits.NegativeParameter
import DLMF.Coulomb.Irregular

/-!
# Coulomb functions: limiting forms

This file proves the limiting forms of `F_ℓ(η,ρ)`, `G_ℓ(η,ρ)`, `H^±_ℓ(η,ρ)` and of `C_ℓ(η)`,
`σ_ℓ(η)` for small `|η|`, for large `ℓ` (DLMF §33.5), as `ρ → ∞` and as `η → ±∞` with `ηρ`
fixed (DLMF §33.10). The forms for small `ρ` and at `η = 0` live in
`DLMF.Coulomb.RhoEtaSmallRho`.

## Main results

* `phaseShift_zero_isEquivalent`: `σ_0(η) ∼ -γη` as `η → 0` (DLMF 33.5.7).
* `coulomb_isEquivalent_large_ell`, `coulombC_isEquivalent_large_ell`: large `ℓ`
  (DLMF 33.5.8–33.5.9).
* `tendsto_coulombHMinus_sub_exp`: `H^-_ℓ(η,ρ) - e^{-iθ_ℓ(η,ρ)} → 0` as `ρ → ∞` (DLMF 33.10.2).
* `coulomb_isEquivalent_eta_atTop`, `coulomb_zero_isEquivalent_eta_atTop`,
  `coulomb_zero_deriv_isEquivalent_eta_atTop`, `phaseShift_coulombC_eta_atTop`: `η → +∞`
  (DLMF 33.10.3–33.10.6).
* `coulomb_eta_atBot`, `coulomb_zero_eta_atBot`, `coulomb_zero_deriv_eta_atBot`,
  `phaseShift_coulombC_eta_atBot`: `η → -∞` (DLMF 33.10.7–33.10.10).
* `coulomb_eta_atBot'`, `coulomb_zero_eta_atBot'`: 33.10.7 with error `o(1)` and 33.10.8 with
  error `o(|η|^{-1/2})`, stronger than the printed `o(|η|^{1/4})` and `o(|η|^{-1/4})`.

## Implementation notes

The large-`ρ` limits 33.10.1–33.10.2 for `F_ℓ`, `G_ℓ` and `H^+_ℓ` are
`tendsto_coulombF_sub_sin_and_coulombG_sub_cos` and `tendsto_coulombHPlus_sub_exp` in
`DLMF.Coulomb.Irregular`.

`∼` is `Asymptotics.IsEquivalent`. In §33.10 the limit `η → ±∞` with `ηρ = c` fixed is the limit
of the function `η ↦ X(η, c/η)` along `atTop` (`atBot`); derivatives are in `ρ`, evaluated at
`ρ = c/η`. The phase shift in 33.5.7, 33.10.6 and 33.10.10 is DLMF's continuous branch
`phaseShift`; the principal-branch `coulombSigma` does not satisfy 33.10.6 or 33.10.10.
Bessel functions are Mathlib's `Complex.besselJ` and the project's `DLMF.Bessel.besselY`,
`besselI`, `besselK`; the spherical `j_ℓ` is `DLMF.Bessel.sphericalJ`, and the spherical `y_ℓ` is
written out by DLMF 10.47.3, `y_ℓ(ρ) = (π/(2ρ))^{1/2} Y_{ℓ+1/2}(ρ)`.
-/

public section

open Complex Filter DLMF.Confluent
open scoped Real Topology Nat

noncomputable section

namespace DLMF.Coulomb

/-! ### §33.10(i) Large `ρ` -/

/-- **DLMF 33.10.2**, lower sign: `H^-_ℓ(η,ρ) ∼ e^{-iθ_ℓ(η,ρ)}` as `ρ → ∞`, in the form
`H^-_ℓ - e^{-iθ_ℓ} → 0` (`|e^{-iθ_ℓ}| = 1`). -/
@[dlmf 33.10.E2]
theorem tendsto_coulombHMinus_sub_exp (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => coulombHMinus ℓ η ρ - exp (-(I * coulombTheta ℓ η ρ))) atTop (𝓝 0) := by
  have h := (continuous_conj.tendsto 0).comp (tendsto_coulombHPlus_sub_exp ℓ η)
  rw [map_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  simp only [Function.comp_apply, map_sub, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [coulombHMinus_eq_conj ℓ η hρ, neg_mul]

end DLMF.Coulomb
