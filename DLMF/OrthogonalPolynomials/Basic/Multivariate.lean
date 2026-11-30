/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions

/-!
# Disk and triangle polynomials

The canonical definitions of the orthogonal polynomials in two variables of DLMF §18.37.

## Main definitions

* `diskPolynomial`: the disk polynomials `R_{m,n}^{(α)}(z)` in `z` and `z̄` (DLMF 18.37.6).
* `trianglePolynomial`: the triangle polynomials (DLMF 18.37.7), meaningful for `n ≤ m`.

The polar form, normalization and orthogonality are in `DLMF.OrthogonalPolynomials.Multivariate`.
-/

public section

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- The disk polynomials `R_{m,n}^{(α)}(z)` in `z` and `z̄` (DLMF 18.37.6). -/
@[expose,
  dlmf 18.37.E6]
def diskPolynomial (α : ℂ) (m n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (min m n + 1), (-1 : ℂ) ^ j * pochhammer (α + 1) (m + n - j) *
    pochhammer (-(m : ℂ)) j * pochhammer (-(n : ℂ)) j /
    (pochhammer (α + 1) m * pochhammer (α + 1) n * j.factorial) * z ^ (m - j) * star z ^ (n - j)

/-- `diskPolynomial` unfolds to its defining formula. -/
theorem diskPolynomial_def (α : ℂ) (m n : ℕ) (z : ℂ) :
    diskPolynomial α m n z =
      ∑ j ∈ Finset.range (min m n + 1), (-1 : ℂ) ^ j * pochhammer (α + 1) (m + n - j) *
          pochhammer (-(m : ℂ)) j * pochhammer (-(n : ℂ)) j /
          (pochhammer (α + 1) m * pochhammer (α + 1) n * j.factorial) * z ^ (m - j) *
              star z ^ (n - j) :=
  rfl

/-- Triangle polynomials: the meaningful degree range is `n ≤ m`. The product
at `x = 0` is used only off the boundary in the integral statements below. -/
@[expose,
  dlmf 18.37.E7]
def trianglePolynomial (α β γ : ℂ) (m n : ℕ) (x y : ℂ) : ℂ :=
  jacobiPolynomialP α (β + γ + 2 * n + 1) (m - n) (2 * x - 1) * x ^ n *
    jacobiPolynomialP β γ n (2 * y / x - 1)

/-- `trianglePolynomial` unfolds to its defining formula. -/
theorem trianglePolynomial_def (α β γ : ℂ) (m n : ℕ) (x y : ℂ) :
    trianglePolynomial α β γ m n x y =
      jacobiPolynomialP α (β + γ + 2 * n + 1) (m - n) (2 * x - 1) * x ^ n *
          jacobiPolynomialP β γ n (2 * y / x - 1) := rfl

end DLMF.OrthogonalPolynomials
