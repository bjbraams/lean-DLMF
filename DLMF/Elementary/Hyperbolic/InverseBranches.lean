/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Elementary.Hyperbolic.InverseBranches.PrincipalValues
public import DLMF.Elementary.Hyperbolic.InverseBranches.InverseFamiliesAndSeries

/-!
# Branches and cut values of inverse hyperbolic functions

This file proves the logarithmic forms and cut-side limits of the principal inverse hyperbolic
functions, the full inverse families, and the power series of the inverse sine and cosine
(DLMF §§4.37–4.38).

## Main definitions

* `centralBinomDivFourPow`: the central binomial coefficient divided by `4^n`.

## Main results

* `arccosh_neg`, `arcsech_neg`: the sign relations DLMF 4.37.11 and 4.37.14, corrected.
* `arcsinh_log`, `arccosh_log`, `arccosh_log_half`, `arctanh_log`: logarithmic forms
  (DLMF 4.37.16, 4.37.19, 4.37.21, 4.37.24).
* `arcsinh_upper_cut`, `arcsinh_lower_cut`, `arccosh_inner_cut`, `arccosh_outer_cut`,
  `arctanh_cut`: cut-side values (DLMF 4.37.17–4.37.25).
* `arccosh_imaginary`: `arccosh` on the imaginary axis (DLMF 4.37.20).
* `sinh_inverse_family`, `cosh_inverse_family`, `tanh_inverse_family`: all solutions of
  `sinh w = z`, `cosh w = z`, `tanh w = z` (DLMF 4.37.26–4.37.31).
* `arcsech_arccoth_interrelation`: the interrelation example of DLMF §4.37(vi).
* `hasSum_arcsinh`, `hasSum_arcsinh_large`: series for `arcsinh` (DLMF 4.38.1–4.38.2).
* `hasSum_arccosh_large`, `hasSum_arccosh_near_one`: series for `arccosh`
  (DLMF 4.38.3–4.38.4).

## Implementation notes

DLMF 4.37.11 with the printed sign pairing contradicts 4.37.20 at `z = ±i`; the principal-branch
sign relation is stated in corrected form.

## Submodules

* `DLMF.Elementary.Hyperbolic.InverseBranches.PrincipalValues`.
* `DLMF.Elementary.Hyperbolic.InverseBranches.InverseFamiliesAndSeries`.
-/
