/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.AlgebraicAnalytic.Spectral.EigenfunctionExpansions
public import DLMF.AlgebraicAnalytic.Spectral.SelfAdjointExtensions

/-!
# Linear second-order differential operators and eigenfunction expansions (DLMF §1.18)

DLMF §1.18 surveys the spectral theory of `𝓛 = -d²/dx² + q(x)` (1.18.28). The Hilbert-space
facts of §1.18(i)–(ii) are Mathlib's (`HilbertBasis`, `lp`, `MeasureTheory.L2`; pointers in
`DLMF.AlgebraicAnalytic.Spectral.MathlibCoverage`). The `L²` expansions, the regular problems
and the trigonometric examples live in `DLMF.AlgebraicAnalytic.Spectral.RegularProblems`.

## Main results

* `hermiteFunction_eigen`, `hermiteFunction_hilbertBasis`: the Hermite example
  (DLMF 1.18.41–1.18.43).
* `IsEigenfunctionTransform.integral_norm_sq`, `IsEigenfunctionTransform.ae_eq_integral`,
  `IsDiagonalizedBy.inner_apply`, `IsDiagonalizedBy.inner_resolvent`: expansions over
  continuous and mixed spectra (DLMF 1.18.46–1.18.52, 1.18.64–1.18.66).
* `tendsto_stieltjes_inversion`, `tendsto_sokhotski_plemelj`: DLMF 1.18.53, 1.18.54.
* `besselOperator_sqrt_mul_besselJ`, `tendsto_hankel_kernel`, `tendsto_fourier_cos_sin`: the Hankel
  and Fourier integral theorems (DLMF 1.18.55–1.18.59).
* `exists_bound_state_of_integral_nonpos`: Simon's bound-state theorem (§1.18(viii)).
* `operatorSpectrum_eq_union`, `IsSelfAdjoint.operatorSpectrum_real`,
  `IsSymmetricOperator.exists_selfAdjoint_extension_iff`, `IsSymmetricOperator.adjoint_domain_eq`:
  spectra, deficiency indices and von Neumann's theory (§1.18(ix)).
* `allSolutionsL2Left_of_exists`, `rank_l2SolutionSpace_left`, `rank_l2SolutionSpace_add_two`,
  `limitPoint_iff_wronskian_tendsto_zero`: Weyl's alternative (§1.18(ix), 1.18.71).

## Implementation notes

The Hermite results use the TauCeti Hermite-function API; `ofReal_hermiteFunction`
identifies the DLMF normalization.

DLMF's `⟨u, v⟩` is linear in `u`, Mathlib's `⟪u, v⟫` in `v`: DLMF's `⟨f, φₙ⟩` is `⟪φₙ, f⟫`.

The symmetric integral in the Sokhotski–Plemelj argument vanishes by TauCeti's
`MeasureTheory.integral_eq_zero_of_odd`.
-/
