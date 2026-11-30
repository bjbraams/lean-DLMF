/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The right-hand side of Selberg's formula and its convergence domain

## Main definitions

* `selbergRHS`: the right-hand side of Selberg's formula.
* `selbergConvergenceDomain`: the domain of convergence in `c` for fixed `a`, `b`.
-/

public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace DLMF.Selberg

/-- The right-hand side of Selberg's formula (AAR Theorem 8.1.1, DLMF 5.14.4)
`∏_{j=0}^{n-1} Γ(a + jc) Γ(b + jc) Γ(1 + (j+1)c) / (Γ(a + b + (n+j-1)c) Γ(1 + c))`. -/
@[expose]
def selbergRHS (n : ℕ) (a b c : ℂ) : ℂ :=
  ∏ j : Fin n,
    Gamma (a + (j : ℕ) * c) * Gamma (b + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
      (Gamma (a + b + (n + j - 1 : ℕ) * c) * Gamma (1 + c))

/-- The defining formula of `selbergRHS`. -/
theorem selbergRHS_def (n : ℕ) (a b c : ℂ) :
    selbergRHS n a b c =
      ∏ j : Fin n,
        Gamma (a + (j : ℕ) * c) * Gamma (b + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
          (Gamma (a + b + (n + j - 1 : ℕ) * c) * Gamma (1 + c)) := rfl

/-- The domain of convergence of Selberg's integral in `c` for fixed `a`, `b`:
`ℜc > -1/N`, `ℜa > -(N-1)ℜc` and `ℜb > -(N-1)ℜc` (AAR Theorem 8.1.1). -/
@[expose]
def selbergConvergenceDomain (N : ℕ) (a b : ℂ) : Set ℂ :=
  {c | 0 < 1 + N * c.re ∧ 0 < a.re + ((N - 1 : ℕ) : ℝ) * c.re ∧
    0 < b.re + ((N - 1 : ℕ) : ℝ) * c.re}

/-- `c` lies in the convergence domain exactly when `1 + N ℜc`, `ℜa + (N-1)ℜc` and `ℜb + (N-1)ℜc`
are positive. -/
theorem mem_selbergConvergenceDomain_iff {N : ℕ} {a b c : ℂ} :
    c ∈ selbergConvergenceDomain N a b ↔
      0 < 1 + N * c.re ∧ 0 < a.re + ((N - 1 : ℕ) : ℝ) * c.re ∧
        0 < b.re + ((N - 1 : ℕ) : ℝ) * c.re := Iff.rfl

end DLMF.Selberg
