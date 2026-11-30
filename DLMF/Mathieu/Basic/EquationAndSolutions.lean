/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Mathieu's equation, basic solutions and Floquet data

Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` with complex `z`, `a`, `q` (DLMF 28.2.1), its
basic solutions `w_I`, `w_II` (DLMF 28.2.5) and the Floquet notions of DLMF §28.2(iii)–(iv).

## Main definitions

* `IsMathieuSolution a q w`: `w` is an entire solution of Mathieu's equation (DLMF 28.2.1).
* `mathieuWI`, `mathieuWII`: the basic solutions `w_I(z; a, q)`, `w_II(z; a, q)` with initial
  data `(1, 0)` and `(0, 1)` at `z = 0` (DLMF 28.2.5).
* `mathieuMonodromy`: the monodromy matrix (DLMF 28.2.15).
* `IsMathieuCharExp a q ν`: `ν` solves the characteristic equation `cos πν = w_I(π; a, q)`
  (DLMF 28.2.16).
* `IsFloquetSolution a q ν w`: `w` is a nontrivial solution with `w(z + π) = e^{πiν} w(z)`
  (DLMF 28.2.14).

## Implementation notes

`IsMathieuSolution` asks for genuine complex differentiability. The basic solutions are defined
by choice; the existence theorem `exists_isMathieuSolution` (entire solutions of linear ODEs with
entire coefficients, by majorant series) and the uniqueness theorem
`IsMathieuSolution.eq_of_initial` are in `DLMF.Mathieu.Basic.FundamentalSolutions`.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real Classical

namespace DLMF.Mathieu

/-- **Mathieu's equation** (DLMF 28.2.1) `w'' + (a - 2q cos 2z) w = 0` in standard form, with
complex parameters `(a, q)` and complex variable `z`: `w` is entire and its derivative has
derivative `(2q cos 2z - a) w(z)` at every point. -/
@[dlmf 28.2.E1]
structure IsMathieuSolution (a q : ℂ) (w : ℂ → ℂ) : Prop where
  /-- Solutions are entire (DLMF §28.2(ii)). -/
  differentiable : Differentiable ℂ w
  /-- The equation `w'' = (2q cos 2z - a) w`. -/
  hasDerivAt_deriv : ∀ z, HasDerivAt (deriv w) ((2 * q * Complex.cos (2 * z) - a) * w z) z

/-- The **basic solution** `w_I(z; a, q)` of Mathieu's equation (DLMF 28.2.5): the solution with
`w_I(0) = 1`, `w_I'(0) = 0`; defined by choice (junk `0` if no such solution existed, which
`exists_isMathieuSolution` excludes). -/
@[expose,
  dlmf 28.2.E5]
def mathieuWI (a q : ℂ) : ℂ → ℂ :=
  if h : ∃ w, IsMathieuSolution a q w ∧ w 0 = 1 ∧ deriv w 0 = 0 then h.choose else 0

/-- The defining formula of `mathieuWI`. -/
theorem mathieuWI_def (a q : ℂ) :
    mathieuWI a q =
      if h : ∃ w, IsMathieuSolution a q w ∧ w 0 = 1 ∧ deriv w 0 = 0 then h.choose else 0 := rfl

/-- The **basic solution** `w_II(z; a, q)` of Mathieu's equation (DLMF 28.2.5): the solution with
`w_II(0) = 0`, `w_II'(0) = 1`; defined by choice. -/
@[expose,
  dlmf 28.2.E5]
def mathieuWII (a q : ℂ) : ℂ → ℂ :=
  if h : ∃ w, IsMathieuSolution a q w ∧ w 0 = 0 ∧ deriv w 0 = 1 then h.choose else 0

/-- The defining formula of `mathieuWII`. -/
theorem mathieuWII_def (a q : ℂ) :
    mathieuWII a q =
      if h : ∃ w, IsMathieuSolution a q w ∧ w 0 = 0 ∧ deriv w 0 = 1 then h.choose else 0 := rfl

/-! ### Floquet theory (§28.2(iii)–(iv)) -/

/-- The **monodromy matrix** of Mathieu's equation (DLMF 28.2.15):
`[[w_I(π), w_II(π)], [w_I'(π), w_II'(π)]]`. -/
@[expose,
  dlmf 28.2.E15]
def mathieuMonodromy (a q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π]

/-- The defining formula of `mathieuMonodromy`. -/
theorem mathieuMonodromy_def (a q : ℂ) :
    mathieuMonodromy a q =
      !![mathieuWI a q π, mathieuWII a q π; deriv (mathieuWI a q) π, deriv (mathieuWII a q) π] :=
  rfl

/-- `ν` is a **characteristic exponent** of Mathieu's equation with parameters `(a, q)`: it
solves the characteristic equation `cos(πν) = w_I(π; a, q)` (DLMF 28.2.16). The principal
exponent `ν̂ = π⁻¹ arccos w_I(π; a, q)` with `0 ≤ ℜν̂ ≤ 1` is one solution; all solutions are
`±ν̂ + 2n`, `n ∈ ℤ`. -/
@[expose,
  dlmf 28.2.E16]
def IsMathieuCharExp (a q ν : ℂ) : Prop :=
  Complex.cos (π * ν) = mathieuWI a q π

/-- A **Floquet solution** with respect to `ν` (DLMF 28.2.14, §28.2(iv)): a nontrivial solution of
Mathieu's equation with `w(z + π) = e^{πiν} w(z)`. -/
@[expose,
  dlmf 28.2.E14]
def IsFloquetSolution (a q ν : ℂ) (w : ℂ → ℂ) : Prop :=
  IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = Complex.exp (π * I * ν) * w z

/-- `IsFloquetSolution` holds exactly when its defining condition holds. -/
theorem isFloquetSolution_iff (a q ν : ℂ) (w : ℂ → ℂ) :
    IsFloquetSolution a q ν w ↔
      IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = Complex.exp (π * I * ν) * w z := Iff.rfl

end DLMF.Mathieu
