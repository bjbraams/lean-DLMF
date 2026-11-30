/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import DLMF.Hypergeometric.Elementary.CubicValues
import DLMF.Bessel.RegularizedSeries
import DLMF.Hypergeometric.Transformations

/-!
# Special cases from Duverney, Chapters 3–4

## Main results

* `ordinaryHypergeometric_one_one_half`: `F(1,1;a+1;1/2) = a(ψ((a+1)/2) - ψ(a/2))` (Ex. 4.10),
  from Euler's transformation and `half_argument_digamma`.

The sine integral as a `₁F₂` (Duverney (3.19)) is
`DLMF.Confluent.Real.sinIntegral_eq_regularizedHGFun` in `DLMF.ExpIntegrals.SineIntegralSeries`.

## References

* D. Duverney, *An Introduction to Hypergeometric Functions*, Chapters 3–4.
-/

public section

open Complex Filter
open scoped Topology Nat Real
open DLMF.Bessel

noncomputable section

namespace DLMF.Hypergeometric

/-- Duverney Ex. 4.10: `F(1,1;a+1;1/2) = a (ψ((a+1)/2) - ψ(a/2))` for `Re a > 0`. -/
theorem ordinaryHypergeometric_one_one_half {a : ℂ} (ha : 0 < a.re) :
    ₂F₁ 1 1 (a + 1) (1 / 2) = a * (digamma ((a + 1) / 2) - digamma (a / 2)) := by
  have hE := euler_transformation (a := 1) (b := 1) (c := a + 1) (z := 1 / 2) (by norm_num)
    (by simpa using ha) (by norm_num)
  rw [show a + 1 - 1 - 1 = a - 1 by ring, show a + 1 - 1 = a by ring] at hE
  have hD := half_argument_digamma ha
  have hpow : (1 - (1 / 2 : ℂ)) ^ (a - 1) = 2 * (2 : ℂ) ^ (-a) := by
    rw [show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by norm_num,
      inv_cpow _ _ (by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg
        (by norm_num)]; exact Real.pi_pos.ne),
      ← cpow_neg, show -(a - 1) = -a + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one]
    ring
  rw [hE, hpow]
  linear_combination 2 * hD

end DLMF.Hypergeometric

end
