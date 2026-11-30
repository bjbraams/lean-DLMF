/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Spheroidal.Angular.FirstKind
public import DLMF.Spheroidal.Angular.SecondKindAndComplex

/-!
# Angular spheroidal wave functions (DLMF §§30.1, 30.4–30.6)

This file proves the properties of the angular spheroidal wave functions: Flammer's
normalization (§30.1), the functions of the first kind `𝖯s^m_n(x, γ²)` (§30.4), the functions of
the second kind `𝖰s^m_n(x, γ²)` (§30.5), and the functions of complex argument `𝑃s`, `𝑄s`
(§30.6).

## Main results

* `integral_spheroidalPs_sq`: the normalization DLMF 30.4.1 (the sign conventions of §30.4(i),
  the parity 30.4.3 and the equation for `𝖯s` are in `DLMF.Spheroidal.FerrersProperties`).
* `spheroidalPs_gamma_zero`, `spheroidalEigenvalue_gamma_zero`: the Legendre limit 30.4.2 and
  `λ^m_n(0) = n(n+1)` (DLMF 30.3.3).
* `ncard_zeros_spheroidalPs`: `𝖯s^m_n` has exactly `n - m` zeros in `(-1, 1)` (§30.4(ii)).
* `hasSum_spheroidalPs`, `spheroidalPs_coeff_recurrence`: the power series 30.4.4 and its
  recurrence 30.4.5.
* `integral_spheroidalPs_mul`, `integral_spheroidalPs_mul_eq`: orthogonality (DLMF 30.4.6).
* `tendsto_spheroidalExpansion_L2`: the mean-square expansion DLMF 30.4.7–30.4.9.
* `tendstoUniformlyOn_spheroidalExpansion_sub_ferrers`: equiconvergence with Ferrers
  expansions (§30.4(iv)).
* `spheroidalQs_neg`, `spheroidalQs_gamma_zero`, `wronskian_spheroidalPs_spheroidalQs`: parity,
  Legendre limit and Wronskian of `𝖰s` (DLMF 30.5.2–30.5.4).
* `spheroidalA_mul_spheroidalANeg_ne_zero`: `A^m_n(γ²) A^{-m}_n(γ²) ≠ 0`.
* `differentiableOn_spheroidalPsC`, `spheroidalPsC_im_eq_zero`, `spheroidalQsC_im_eq_zero`:
  analyticity and reality of `𝑃s`, `𝑄s` (DLMF 30.6.1).
* `spheroidalPsC_gamma_zero`, `wronskian_spheroidalPsC_spheroidalQsC`: the Legendre limits
  30.6.2 and the Wronskian 30.6.3.
* `tendsto_spheroidalPsC_boundary`, `tendsto_spheroidalQsC_boundary_upper`,
  `tendsto_spheroidalQsC_boundary_lower`: the boundary values DLMF 30.6.4–30.6.5.
* `flammerS1_zero`, `flammerS1_deriv_zero`: Flammer's normalization DLMF 30.1.2.

## Implementation notes

`spheroidalPs` and `spheroidalQs` follow DLMF 30.4.1 and 30.5.4; they agree numerically with
the Ferrers series 30.8.1, 30.8.9 (the Wronskian 30.5.4 with the extended coefficients of
§30.8(ii)) and with SciPy's `pro_ang1`.

## Submodules

* `DLMF.Spheroidal.Angular.FirstKind`.
* `DLMF.Spheroidal.Angular.SecondKindAndComplex`.
-/
