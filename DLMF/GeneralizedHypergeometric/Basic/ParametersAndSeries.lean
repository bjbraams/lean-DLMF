/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DLMF.Hypergeometric.Basic.Pochhammer

/-!
# Parameter multisets, coefficients and finite hypergeometric series

## Main definitions

* `parametersOfFin`: vector parameters represented as a multiset.
* `pochhammerProduct`, `gammaProduct`: products of rising factorials and of Gamma values over a
  multiset.
* `generalizedHypergeometricCoeff`: the coefficient of the generalized hypergeometric series, DLMF
  16.2.1.
* `parameterExcess`: the unit-circle excess parameter, DLMF 16.2.2.
* `LowerParametersRegular`, `IsTerminating`: regular lower parameters and terminating series.
* `generalizedHypergeometricSeries`, `generalizedHypergeometricTruncated`: the formal series and
  finite retained sums.
* `HypergeometricSeriesConvergesTo`, `HypergeometricSeriesAbsolutelyConverges`: natural-order and
  absolute convergence of the series.
* `IsWellPoised`, `IsVeryWellPoised`: well-poised parameter vectors, DLMF 16.4.1.
* `IsKBalanced`: `k`-balanced terminating series, DLMF 16.4.2.
-/

public noncomputable section

open Complex Filter Set Polynomial
open scoped Real Nat Topology ENNReal Interval
open Finset

namespace DLMF.Hypergeometric

/-- Vector parameters represented as a multiset; no order-dependent normalization. -/
@[expose]
def parametersOfFin {p : ℕ} (a : Fin p → ℂ) : Multiset ℂ := (List.ofFn a : Multiset ℂ)

/-- Product of rising factorials in a parameter multiset (DLMF §16.1). -/
@[expose]
def pochhammerProduct (a : Multiset ℂ) (n : ℕ) : ℂ := (a.map fun x => pochhammer x n).prod

/-- The defining equation of `pochhammerProduct`. -/
theorem pochhammerProduct_def (a : Multiset ℂ) (n : ℕ) :
    pochhammerProduct a n = ((a.map fun x => pochhammer x n).prod : ℂ) := rfl

/-- Product of parameter Gamma factors. -/
@[expose]
def gammaProduct (a : Multiset ℂ) : ℂ := (a.map Complex.Gamma).prod

/-- The defining equation of `gammaProduct`. -/
theorem gammaProduct_def (a : Multiset ℂ) :
    gammaProduct a = ((a.map Complex.Gamma).prod : ℂ) := rfl

/-- The ordinary generalized hypergeometric coefficient (16.2.1). -/
@[expose,
  dlmf 16.2.E1]
def generalizedHypergeometricCoeff (a b : Multiset ℂ) (n : ℕ) : ℂ :=
  pochhammerProduct a n / (pochhammerProduct b n * n.factorial)

/-- Lower parameters avoid the nonpositive integers, unless a formula explicitly overrides this. -/
@[expose]
def LowerParametersRegular (b : Multiset ℂ) : Prop := ∀ x ∈ b, ∀ n : ℕ, x ≠ -n

/-- The defining property of `LowerParametersRegular`. -/
theorem lowerParametersRegular_iff (b : Multiset ℂ) :
    LowerParametersRegular b ↔ ∀ x ∈ b, ∀ n : ℕ, x ≠ -n := Iff.rfl

/-- At least one upper parameter terminates the series. -/
@[expose]
def IsTerminating (a : Multiset ℂ) : Prop := ∃ x ∈ a, ∃ n : ℕ, x = -n

/-- The defining property of `IsTerminating`. -/
theorem isTerminating_iff (a : Multiset ℂ) :
    IsTerminating a ↔ ∃ x ∈ a, ∃ n : ℕ, x = -n := Iff.rfl

/-- The formal scalar series, meaningful even where the analytic series diverges. -/
@[expose]
def generalizedHypergeometricSeries (a b : Multiset ℂ) : PowerSeries ℂ :=
    PowerSeries.mk (generalizedHypergeometricCoeff a b)

/-- A finite retained sum; denominator exceptions beyond its degree are permitted. -/
@[expose]
def generalizedHypergeometricTruncated (m : ℕ) (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (m + 1), generalizedHypergeometricCoeff a b n * z ^ n

/-- Natural-order hypergeometric series convergence; unlike `HasSum`, permits conditional
convergence. -/
@[expose]
def HypergeometricSeriesConvergesTo (a b : Multiset ℂ) (z v : ℂ) : Prop :=
  Tendsto (fun N : ℕ => ∑ n ∈ range N, generalizedHypergeometricCoeff a b n * z ^ n) atTop (𝓝 v)

/-- Absolute convergence of the ordinary coefficient series. -/
@[expose]
def HypergeometricSeriesAbsolutelyConverges (a b : Multiset ℂ) (z : ℂ) : Prop :=
  Summable (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n * z ^ n‖)

/-- The unit-circle excess parameter (16.2.2). -/
@[expose,
  dlmf 16.2.E2]
def parameterExcess (a b : Multiset ℂ) : ℂ := b.sum - a.sum

/-- The defining equation of `parameterExcess`. -/
theorem parameterExcess_def (a b : Multiset ℂ) :
    parameterExcess a b = (b.sum - a.sum : ℂ) := rfl

/-- Shifting every parameter by the same complex number. -/
@[expose]
def shiftParameters (a : Multiset ℂ) (t : ℂ) : Multiset ℂ := a.map (· + t)

/-- The defining equation of `shiftParameters`. -/
theorem shiftParameters_def (a : Multiset ℂ) (t : ℂ) :
    shiftParameters a t = (a.map (· + t) : Multiset ℂ) := rfl

/-- Well-poised parameter vectors, in exactly the indexing order of16.4.1. -/
@[expose,
  dlmf 16.4.E1]
def IsWellPoised {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) : Prop :=
  ∀ j, a j.castSucc + b j = a (Fin.last q) + 1

/-- Very well-poised vectors also differ by one in their first corresponding entries. -/
@[expose]
def IsVeryWellPoised {q : ℕ} (a : Fin (q + 2) → ℂ) (b : Fin (q + 1) → ℂ) : Prop :=
  IsWellPoised a b ∧ a 0 = b 0 + 1

/-- A k-balanced terminating unity series (16.4.2); balanced means k=1. -/
@[expose,
  dlmf 16.4.E2]
def IsKBalanced {q : ℕ} (k : ℤ) (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) : Prop :=
  (∃ n : ℕ, a (Fin.last q) = -n) ∧ (∑ j, a j) + k = ∑ j, b j

/-- The Pochhammer product of a vector of parameters is the product over its indices. -/
theorem pochhammerProduct_parametersOfFin {p : ℕ} (a : Fin p → ℂ) (n : ℕ) :
    pochhammerProduct (parametersOfFin a) n = ∏ j, pochhammer (a j) n := by
  simp [pochhammerProduct, parametersOfFin, List.map_ofFn, List.prod_ofFn, Function.comp_def]

end DLMF.Hypergeometric
