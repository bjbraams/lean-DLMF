/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch

/-!
# The continued incomplete Beta function (DLMF §8.17)

This file defines the incomplete Beta function `B_z(a, b)` and its normalized form
`I_z(a, b)` for complex arguments, through the principal-branch regularized Gauss function
(DLMF 8.17.8). The real functions are `Real.incompleteBeta` and `Real.regularizedIncompleteBeta` in
`DLMF.Statistical.Basic.IncompleteBeta`.

## Main definitions

* `DLMF.Statistical.incompleteBeta`, `DLMF.Statistical.regularizedIncompleteBeta`: the continued
  incomplete Beta function and its normalized form.

## Implementation notes

At parameter poles `incompleteBeta` keeps its totalized values; `regularizedIncompleteBeta`
preserves the removable specialization `a = 0`. The agreement with the real definitions (DLMF
8.17.1–8.17.2) is in `DLMF.IncompleteGamma.Beta`.
-/

public noncomputable section
open Complex
namespace DLMF.Statistical

/-- The continued incomplete Beta function `B_z(a, b) = Γ(a) z^a 𝐅(a, 1-b; a+1; z)` (DLMF 8.17.8),
with the principal-branch regularized Gauss function `𝐅` and the principal power `z^a`, and the
complete value `B(a, b) = Γ(a)Γ(b)/Γ(a+b)` at `z = 1`. At the poles of `Γ(a)`, `Γ(b)` or
`Γ(a+b)` the formula keeps Mathlib's totalized value `Γ(-n) = 0`. -/
@[expose]
def incompleteBeta (a b z : ℂ) : ℂ :=
  if z=1 then Gamma a*Gamma b/Gamma (a+b) else
    Gamma a*z^a*DLMF.Hypergeometric.regularizedGaussHypergeometric a (1-b) (a+1) z

/-- The continued normalized incomplete Beta function
`I_z(a, b) = Γ(a+b)/Γ(b) · z^a 𝐅(a, 1-b; a+1; z)` (DLMF 8.17.2, 8.17.8), equal to
`B_z(a, b)/B(a, b)` away from the poles, with `I_1(a, b) = 1`. Written without the factor
`1/Γ(a)`, it keeps the removable value at `a = 0`. -/
@[expose]
def regularizedIncompleteBeta (a b z : ℂ) : ℂ :=
  if z=1 then 1 else
    Gamma (a+b)/Gamma b*z^a*DLMF.Hypergeometric.regularizedGaussHypergeometric a (1-b) (a+1) z

/-- Unfolding lemma for `incompleteBeta`. -/
theorem incompleteBeta_def (a b z : ℂ) :
    incompleteBeta a b z = if z = 1 then Gamma a * Gamma b / Gamma (a + b) else
      Gamma a * z ^ a * DLMF.Hypergeometric.regularizedGaussHypergeometric a (1 - b) (a + 1) z :=
  rfl

/-- Unfolding lemma for `regularizedIncompleteBeta`. -/
theorem regularizedIncompleteBeta_def (a b z : ℂ) :
    regularizedIncompleteBeta a b z = if z = 1 then 1 else
      Gamma (a + b) / Gamma b * z ^ a *
        DLMF.Hypergeometric.regularizedGaussHypergeometric a (1 - b) (a + 1) z :=
  rfl

/-- `B_1(a, b) = Γ(a)Γ(b)/Γ(a+b)` (DLMF 8.17.3 at `x = 1`). -/
@[simp]
theorem incompleteBeta_one (a b : ℂ) : incompleteBeta a b 1 = Gamma a * Gamma b / Gamma (a + b) :=
  ite_eq_left rfl

/-- `I_1(a, b) = 1`. -/
@[simp]
theorem regularizedIncompleteBeta_one (a b : ℂ) : regularizedIncompleteBeta a b 1 = 1 :=
  ite_eq_left rfl

end DLMF.Statistical
