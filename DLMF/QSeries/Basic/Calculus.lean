/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Basic.Complex.Basic

/-!
# Gaussian coefficients, `q`-numbers and `q`-derivatives

## Main definitions

* `qBinom`: the Gaussian `q`-binomial coefficients `[n k]_q`, by the `q`-Pascal rule.
* `qDeriv`: the `q`-derivative `δ_q f(x) = (f(x) - f(qx))/((1-q)x)` (Duverney (10.10)).
* `qNum`: the `q`-number `[n]_q = (1 - qⁿ)/(1 - q)`.
-/

public noncomputable section

open Complex
open scoped Real

namespace DLMF.QSeries

/-- Gaussian `q`-binomial coefficients `[n k]_q`, by the `q`-Pascal rule. -/
@[expose]
def qBinom (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom q n k + q ^ (k + 1) * qBinom q n (k + 1)

/-- The `q`-derivative `δ_q f(x) = (f(x) - f(qx)) / ((1-q)x)` (Duverney (10.10)). -/
@[expose]
def qDeriv (q : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := (f x - f (q * x)) / ((1 - q) * x)

/-- The defining formula of `qDeriv`. -/
theorem qDeriv_def (q : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    qDeriv q f x = (f x - f (q * x)) / ((1 - q) * x) := rfl

/-- The `q`-number `[n]_q = (1 - qⁿ)/(1 - q)`. -/
@[expose]
def qNum (q : ℂ) (n : ℕ) : ℂ := (1 - q ^ n) / (1 - q)

/-- The defining formula of `qNum`. -/
theorem qNum_def (q : ℂ) (n : ℕ) :
    qNum q n = (1 - q ^ n) / (1 - q) := rfl

end DLMF.QSeries
