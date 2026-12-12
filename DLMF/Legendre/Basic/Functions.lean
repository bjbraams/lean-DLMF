/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch

/-!
# Legendre and Ferrers functions in the hypergeometric normalization

## Main definitions

* `legendreP`: the Legendre function of the first kind `P_ν(z) = F(-ν, ν+1; 1; (1-z)/2)`,
  analytic off `(-∞, -1]` (DLMF 14.3.6 with `μ = 0`).
* `ferrersP`: the Ferrers function of the first kind on `(-1, 1)`,
  `𝖯^μ_ν(x) = ((1+x)/(1-x))^{μ/2} 𝐅(ν+1, -ν; 1-μ; (1-x)/2)` (DLMF 14.3.1).
* `legendreQ`: the Legendre function of the second kind
  `Q_ν(z) = √π Γ(ν+1) (2z)^{-ν-1} 𝐅((ν+2)/2, (ν+1)/2; ν+3/2; 1/z²)` (DLMF 14.3.7 with `μ = 0`).
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open DLMF.Hypergeometric

namespace DLMF.Legendre

/-- Legendre function of the first kind `P_ν(z) = F(-ν, ν+1; 1; (1-z)/2)`, analytic off
`(-∞, -1]` (DLMF 14.3.6 with `μ = 0`, Temme (8.5)). The formula is total: for `z ∈ (-∞, -1]`
the argument `(1 - z)/2 ∈ [1, ∞)` lies on the cut of `𝐅`, where the value is that of the
defining formula of `regularizedGaussHypergeometric` and is not the DLMF function. -/
@[expose,
  dlmf 14.3.E6]
def legendreP (ν z : ℂ) : ℂ := regularizedGaussHypergeometric (-ν) (ν + 1) 1 ((1 - z) / 2)

/-- The defining equation of `legendreP`. -/
theorem legendreP_def (ν z : ℂ) :
    legendreP ν z = regularizedGaussHypergeometric (-ν) (ν + 1) 1 ((1 - z) / 2) := rfl

/-- The Ferrers function of the first kind on `(-1, 1)`,
`𝖯^μ_ν(x) = ((1+x)/(1-x))^{μ/2} 𝐅(ν+1, -ν; 1-μ; (1-x)/2)` (DLMF 14.3.1).

The formula is evaluated at every real `x`; outside `(-1, 1)` it is a junk extension. At
`x = 1` the base is `2/0 = 0` by Lean's division convention and at `x = -1` it is `0`, so the
power `0 ^ (μ/2)` is `0` unless `μ = 0`. For `x > 1` the base is a negative real and the
principal power is taken; for `x < -1` the base is again negative and the argument
`(1 - x)/2 > 1` lies on the cut of `𝐅`. -/
@[expose,
  dlmf 14.3.E1]
def ferrersP (ν μ : ℂ) (x : ℝ) : ℂ :=
  (((1 + x) / (1 - x) : ℝ) : ℂ) ^ (μ / 2) *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - x) / 2)

/-- The defining equation of `ferrersP`. -/
theorem ferrersP_def (ν μ : ℂ) (x : ℝ) :
    ferrersP ν μ x =
      (((1 + x) / (1 - x) : ℝ) : ℂ) ^ (μ / 2) *
          regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - x) / 2) := rfl

/-- Legendre function of the second kind
`Q_ν(z) = √π Γ(ν+1) (2z)^{-ν-1} 𝐅((ν+2)/2, (ν+1)/2; ν+3/2; 1/z²)`, analytic off `(-∞, 1]`
(DLMF 14.3.7 with `μ = 0`, Temme (8.8)). -/
@[expose,
  dlmf 14.3.E7]
def legendreQ (ν z : ℂ) : ℂ :=
  (Real.sqrt π * Gamma (ν + 1) * 2 ^ (-(ν + 1))) *
    (z ^ (-(ν + 1)) * regularizedGaussHypergeometric ((ν + 2) / 2) ((ν + 1) / 2)
        (ν + 3 / 2) (1 / z ^ 2))

/-- The defining equation of `legendreQ`. -/
theorem legendreQ_def (ν z : ℂ) :
    legendreQ ν z =
      (Real.sqrt π * Gamma (ν + 1) * 2 ^ (-(ν + 1))) *
        (z ^ (-(ν + 1)) * regularizedGaussHypergeometric ((ν + 2) / 2) ((ν + 1) / 2)
            (ν + 3 / 2) (1 / z ^ 2)) := rfl

end DLMF.Legendre
