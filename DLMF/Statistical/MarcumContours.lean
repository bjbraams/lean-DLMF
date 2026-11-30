/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Vertical inversion contours for the Marcum functions (Temme §11.4)

Temme, *Special Functions* (1996), Chapter 11, equations (11.67)–(11.69), pages 300–301. The
integrals use the upward vertical parametrization `s = c + it`; its tangent `i` cancels the `i`
in `2πi`. Powers are principal, positive on the positive real axis.

## Main definitions

* `marcumVerticalKernel`: the integrand `e^{x/s + ys} s^{-μ}/(1 - s)` on the line `Re s = c`.

## Main results

* `integrable_marcumVerticalKernel'`, `integrable_marcumVerticalKernel`: absolute
  integrability on every line `Re s = c` with `c > 0`, `c ≠ 1`.
* `marcumQ_eq_vertical_integral`: `Q_μ(x,y)` from a line with `0 < c < 1`.
* `marcumP_eq_vertical_integral`: `P_μ(x,y)` from a line with `c > 1`.
-/

public noncomputable section

open Complex MeasureTheory
open scoped Real

namespace DLMF.Statistical

/-- The Marcum inversion kernel `e^{x/s + ys} s^{-μ}/(1 - s)` on the vertical line
`s = c + it`, as a function of `t` (Temme (11.67)–(11.69)); the factor `ds = i dt` is absorbed
into the prefactors of the inversion formulas. `s^{-μ}` is the principal power. -/
@[expose]
def marcumVerticalKernel (μ x y c t : ℝ) : ℂ :=
  let s : ℂ := c + t * I
  exp (x / s + y * s) * s ^ (-(μ : ℂ)) / (1 - s)

/-- The defining formula of the vertical inversion kernel. -/
theorem marcumVerticalKernel_def (μ x y c t : ℝ) :
    marcumVerticalKernel μ x y c t =
      exp (x / (c + t * I) + y * (c + t * I)) *
        (c + t * I) ^ (-(μ : ℂ)) / (1 - (c + t * I)) := rfl

/-- The vertical inversion kernel is absolutely integrable on every vertical line
`Re s = c` with `c > 0`, `c ≠ 1`, for positive order `μ` and all real `x, y`: on the line
`|exp(x/s + ys)| ≤ exp(|x|/c + yc)`, and `|s^{-μ}/(1-s)|` decays like `|t|^{-μ-1}`.
Stronger than Temme (11.67)–(11.69), which assume `x > 0` and `y > 0`. -/
theorem integrable_marcumVerticalKernel' {μ x y c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hc1 : c ≠ 1) : Integrable (marcumVerticalKernel μ x y c) := by
  sorry

-- Keep Temme's hypotheses in the source form; the primed theorem drops them.
-- `_hx`, `_hy` are hypotheses of the source statement; the proof does not use them.
/-- The vertical inversion kernel is absolutely integrable on every vertical line
`Re s = c` with `c > 0`, `c ≠ 1`, for `μ, x, y > 0` (Temme (11.67)–(11.69)). The signs of `x`
and `y` are not needed; see `integrable_marcumVerticalKernel'`. -/
theorem integrable_marcumVerticalKernel {μ x y c : ℝ} (hμ : 0 < μ)
    (_hx : 0 < x) (_hy : 0 < y) (hc : 0 < c) (hc1 : c ≠ 1) :
    Integrable (marcumVerticalKernel μ x y c) :=
  integrable_marcumVerticalKernel' hμ hc hc1

/-- Contour integral for the Marcum function: for `μ, x, y > 0` and `0 < c < 1` (the line
passes to the left of the pole `s = 1`),
`Q_μ(x,y) = e^{-x-y}/(2π) ∫_{-∞}^{∞} e^{x/s + ys} s^{-μ}/(1 - s) dt` with `s = c + it`
(Temme (11.67)–(11.69)). -/
theorem marcumQ_eq_vertical_integral {μ x y c : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hc1 : c < 1) :
    (marcumQ μ x y : ℂ) = exp (-(x : ℂ) - y) / (2 * π) *
      ∫ t : ℝ, marcumVerticalKernel μ x y c t := by
  sorry

/-- Contour integral for the noncentral chi-squared distribution: for `μ, x, y > 0` and
`c > 1` (the line passes to the right of the pole `s = 1`),
`P_μ(x,y) = -e^{-x-y}/(2π) ∫_{-∞}^{∞} e^{x/s + ys} s^{-μ}/(1 - s) dt` with `s = c + it`
(Temme (11.67)–(11.69)). -/
theorem marcumP_eq_vertical_integral {μ x y c : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hy : 0 < y) (hc : 1 < c) :
    (marcumP μ x y : ℂ) = -exp (-(x : ℂ) - y) / (2 * π) *
      ∫ t : ℝ, marcumVerticalKernel μ x y c t := by
  sorry

end DLMF.Statistical
