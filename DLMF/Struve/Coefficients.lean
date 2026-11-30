/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Debye
public import DLMF.Struve.Asymptotics.AngerSaddle

/-!
# The Anger–Weber coefficient formula through Debye polynomials (DLMF §11.11(iii))

## Main results

* `angerScaledB_debye`: the unnumbered general coefficient formula of DLMF §11.11(iii), with
  the Debye normalization of DLMF §10.41(ii).
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Struve

open Polynomial

/-- The general coefficient formula of DLMF §11.11(iii) (unnumbered): for `0 < λ < 1`,
`(1/2)_k B_k(λ) = (-1)^k (1 - λ²)^{-1/4} U_k((1 - λ²)^{-1/2})`, with the Debye polynomials `U_k`
of DLMF 10.41.9 (`DLMF.Bessel.Debye.polynomialU`, mapped from `ℚ` to `ℂ`). -/
theorem angerScaledB_debye {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) :
    pochhammer (1 / 2) k * angerScaledB lam k = (-1) ^ k / (1 - lam ^ 2 : ℂ) ^ (1 / 4 : ℂ) *
      ((DLMF.Bessel.Debye.polynomialU k).map (algebraMap ℚ ℂ)).eval
        (1 / (1 - lam ^ 2 : ℂ) ^ (1 / 2 : ℂ)) := by
  sorry

end DLMF.Struve
