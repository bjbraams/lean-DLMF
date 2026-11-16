/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# Integer shifted factorials and basic `q`-series

## Main definitions

* `qPochhammerInt`: the integer-index `q`-Pochhammer symbol (AAR (10.5.2)).
* `basicHypergeometric`: the basic hypergeometric series `ᵣφₛ` with `r = s + 1` (AAR §10.9).
* `qGegenbauer`: the Laurent form of the `q`-ultraspherical polynomials (DLMF 18.28.13,
  AAR (10.11.1)).
* `TripleProduct.tri`, `TripleProduct.term`: the exponent `n(n-1)/2` as an integer and the
  summand `(-1)ⁿ q^{n(n-1)/2} zⁿ` of the triple product.
* `TripleProduct.dprod`: the bound `∏_{j<k} (1 - r^{j+1})⁻¹` for `‖[n k]_q‖`, `r = ‖q‖`.
-/

public noncomputable section

open Complex Finset Filter
open scoped Real Topology

namespace DLMF.QSeries

/-- The integer-index q-Pochhammer symbol, AAR (10.5.2). -/
@[expose]
def qPochhammerInt (a q : ℂ) : ℤ → ℂ
  | .ofNat n => qPochhammer a q n
  | .negSucc n => (qPochhammer (a * q ^ (-(n + 1 : ℤ))) q (n + 1))⁻¹

/-- Basic hypergeometric series `ᵣφₛ` with `r = s + 1` (AAR §10.9). -/
@[expose]
def basicHypergeometric (a b : List ℂ) (q z : ℂ) : ℂ :=
  ∑' n : ℕ,
    (a.map fun ai => qPochhammer ai q n).prod /
        ((b.map fun bi => qPochhammer bi q n).prod * qPochhammer q q n) * z ^ n

/-- The Laurent form of the `q`-ultraspherical polynomials (AAR (10.11.1)),
with `x = exp(iθ)` corresponding to the polynomial argument `cos θ`. -/
@[expose,
  dlmf 18.28.E13]
def qGegenbauer (beta q : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    qPochhammer beta q k * qPochhammer beta q (n - k) /
        (qPochhammer q q k * qPochhammer q q (n - k)) * x ^ ((n : ℤ) - 2 * k)

/-- The degree-zero Rogers polynomial. Andrews, Askey and Roy, *Special Functions*,
§10.11, synopsis AAR-10.11.1. -/
@[simp] theorem qGegenbauer_zero (β q z : ℂ) : qGegenbauer β q 0 z = 1 := by
  simp [qGegenbauer]

/-- The degree-one Rogers polynomial, retaining the totalized exceptional base.
Andrews–Askey–Roy, §10.11, synopsis AAR-10.11.1. -/
theorem qGegenbauer_one (β q z : ℂ) :
    qGegenbauer β q 1 z = (1 - β) / (1 - q) * (z + z⁻¹) := by
  norm_num [qGegenbauer, Finset.sum_range_succ, qPochhammer_zero, qPochhammer_one]
  ring

namespace TripleProduct

/-- The exponent `n(n-1)/2` as an integer. -/
@[expose]
def tri (n : ℤ) : ℤ := n * (n - 1) / 2

/-- The summand `(-1)^n q^{n(n-1)/2} z^n` of the triple product. -/
@[expose]
def term (q z : ℂ) (n : ℤ) : ℂ := (-1 : ℂ) ^ n * q ^ tri n * z ^ n

/-- `∏_{j<k} (1 - r^{j+1})⁻¹`, a bound for `‖[n k]_q‖` with `r = ‖q‖`. -/
@[expose]
def dprod (r : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, (1 - r ^ (j + 1))⁻¹

end TripleProduct

end DLMF.QSeries
