/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.EllipticIntegrals.Basic.SymmetricProperties
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.RG
public import DLMF.EllipticIntegrals.Basic.Symmetric

/-!
# Bridges from the symmetric elliptic integrals to TauCeti's Carlson integrals

TauCeti defines Carlson's integrals `Complex.carlsonRF`, `carlsonRJ`, `carlsonRD`, `carlsonRG` and
`carlsonRC` by the same improper integrals over `(0, ∞)` with principal powers as DLMF 19.16.1,
19.16.2, 19.16.5 and 19.16.2_5, but without DLMF's Cauchy principal value at a negative real
pole parameter. Hence `R_F` and `R_G` agree for all arguments, and `R_J`, `R_D` agree whenever the
pole parameter is not a negative real number.

## Main results

* `symmetricEllipticRF_eq_complex_carlsonRF`: `R_F = Complex.carlsonRF`.
* `symmetricEllipticRG_eq_complex_carlsonRG`: `R_G = Complex.carlsonRG`.
* `symmetricEllipticRJ_eq_complex_carlsonRJ`: `R_J(x, y, z, p) = Complex.carlsonRJ x y z p`
  unless `p < 0`.
* `symmetricEllipticRD_eq_complex_carlsonRD`: `R_D(x, y, z) = Complex.carlsonRD x y z` unless
  `z < 0`.
-/

public section

open Complex Set MeasureTheory

namespace DLMF.EllipticIntegrals

/-- `s(t)⁻¹` is the product of the three principal powers `(t + ·)^{-1/2}`. -/
theorem inv_carlsonRootProduct (x y z : ℂ) (t : ℝ) :
    (carlsonRootProduct x y z t)⁻¹ = ((t : ℂ) + x) ^ (-(1 / 2) : ℂ) *
      ((t : ℂ) + y) ^ (-(1 / 2) : ℂ) * ((t : ℂ) + z) ^ (-(1 / 2) : ℂ) := by
  simp only [carlsonRootProduct, mul_inv, inv_cpow_half_eq_cpow_neg_half, neg_div]

/-- DLMF's `R_F` (19.16.1) is TauCeti's `Complex.carlsonRF`, for all arguments. -/
theorem symmetricEllipticRF_eq_complex_carlsonRF (x y z : ℂ) :
    symmetricEllipticRF x y z = Complex.carlsonRF x y z := by
  simp only [symmetricEllipticRF, Complex.carlsonRF_def, inv_carlsonRootProduct]

/-- DLMF's `R_G` (19.16.2_5) is TauCeti's `Complex.carlsonRG`, for all arguments. -/
theorem symmetricEllipticRG_eq_complex_carlsonRG (x y z : ℂ) :
    symmetricEllipticRG x y z = Complex.carlsonRG x y z := by
  simp only [symmetricEllipticRG, Complex.carlsonRG_def, Complex.carlsonRGIntegrand_def,
    inv_carlsonRootProduct]

/-- DLMF's `R_J` (19.16.2) is TauCeti's `Complex.carlsonRJ` when `p` is not a negative real
number; for `p < 0` DLMF takes a Cauchy principal value, which TauCeti does not. -/
theorem symmetricEllipticRJ_eq_complex_carlsonRJ (x y z : ℂ) {p : ℂ} (hp : ¬ IsNegReal p) :
    symmetricEllipticRJ x y z p = Complex.carlsonRJ x y z p := by
  simp only [symmetricEllipticRJ, hp, ite_false, Complex.carlsonRJ_def, mul_inv,
    inv_carlsonRootProduct]

/-- DLMF's `R_D` (19.16.5) is TauCeti's `Complex.carlsonRD` when `z` is not a negative real
number. -/
theorem symmetricEllipticRD_eq_complex_carlsonRD (x y : ℂ) {z : ℂ} (hz : ¬ IsNegReal z) :
    symmetricEllipticRD x y z = Complex.carlsonRD x y z := by
  rw [symmetricEllipticRD, symmetricEllipticRJ_eq_complex_carlsonRJ x y z hz,
    Complex.carlsonRD_def]

end DLMF.EllipticIntegrals
