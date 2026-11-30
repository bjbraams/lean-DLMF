/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import DLMF.Core.Upstream
public import Mathlib.RingTheory.Polynomial.Vieta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.RG

/-!
# DLMF §§19.15–19.22 results already in Mathlib or TauCeti

Upstream pointers for the symmetric-integral sections. Mathlib has no Carlson integrals. TauCeti
defines `Complex.carlsonRF`, `carlsonRC`, `carlsonRJ`, `carlsonRD` and `carlsonRG` by the
integrals 19.16.1, 19.16.2, 19.16.5 and 19.16.2_5, without DLMF's Cauchy principal value at a
negative real pole parameter; the bridges are in `DLMF.EllipticIntegrals.Basic.CarlsonBridges`.
Neither library has the multivariate `R`-function (19.16.9). The Vieta expansion behind the
elementary symmetric functions (19.19.4) is in Mathlib. The `lean-codes` Carlson library is not
upstream: its results are used through the bridge theorems of
`DLMF.EllipticIntegrals.Symmetric` and tagged at the local declarations.
-/

dlmf_upstream 19.19.E4 Multiset.prod_X_add_C_eq_sum_esymm
  "polynomial (Vieta) form ∏ (X + r) = ∑ⱼ esymm j · X^(n-j); DLMF's ∏(1 + t zⱼ) = ∑ tˢ Eₛ after \
      reversal"

dlmf_upstream 19.19.E4 MvPolynomial.prod_C_add_X_eq_sum_esymm
  "multivariate-polynomial form of the same generating function"

dlmf_upstream 19.16.E1 Complex.carlsonRF
  "exact: R_F(x, y, z) = (1/2) ∫₀^∞ ((t+x)(t+y)(t+z))^{-1/2} dt with principal powers; equals \
      DLMF.EllipticIntegrals.symmetricEllipticRF for all arguments"

dlmf_upstream 19.16.E2 Complex.carlsonRJ
  "partial: the integral 19.16.2 without the Cauchy principal value; equals \
      DLMF.EllipticIntegrals.symmetricEllipticRJ unless p is a negative real number"

dlmf_upstream 19.16.E5 Complex.carlsonRD
  "partial: R_D = R_J(x, y, z, z) without the principal value; equals \
      DLMF.EllipticIntegrals.symmetricEllipticRD unless z is a negative real number"

dlmf_upstream 19.16.E2_5 Complex.carlsonRG
  "exact: the integral 19.16.2_5; equals DLMF.EllipticIntegrals.symmetricEllipticRG"
