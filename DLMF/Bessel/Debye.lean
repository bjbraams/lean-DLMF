/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Debye.Polynomials
import all DLMF.Bessel.Debye.FirstKindUniform
import all DLMF.Bessel.Debye.SecondKindUniform

/-!
# Uniform scaled-order Debye expansions for modified Bessel functions

The positive real order tends to infinity. The argument ranges over an unbounded proper closed
right subsector. See Olver, *Asymptotics and Special Functions*, Chapter 10, §7, pp. 374–378,
and DLMF §10.41(ii).
-/

public noncomputable section

open Complex

namespace DLMF.Bessel

/-- The all-orders Debye expansion for the modified first kind is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E3 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_besselI_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * besselI (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  exact Debye.ComplexExpansion.exists_uniform_besselI_remainder hδ hδπ N

/-- The all-orders Debye expansion for the modified second kind is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E4 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_besselK_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * ν / Real.pi) : ℂ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * besselK (ν : ℂ) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientU n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  exact Debye.ComplexExpansion.exists_uniform_besselK_remainder hδ hδπ N

/-- The all-orders Debye expansion for the modified first-kind derivative is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E5 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_deriv_besselI_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖(Real.sqrt (2 * Real.pi * ν) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp (-(ν : ℂ) * Debye.phase z) * deriv (besselI (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  exact Debye.ComplexExpansion.exists_uniform_deriv_besselI_remainder hδ hδπ N

/-- The all-orders Debye expansion for the modified second-kind derivative is uniform
on the entire unbounded closed right subsector. The derivative, when present,
is with respect to the full Bessel argument. Olver, Chapter 10, §7, pp. 375–378. -/
@[dlmf 10.41.E6 "special case: remainder bound C/ν^N, uniform in |ph z| ≤ π/2 - δ"]
theorem exists_uniform_deriv_besselK_debye_remainder {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (N : ℕ) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν → ∀ z : ℂ,
      z ≠ 0 → |arg z| ≤ Real.pi / 2 - δ →
      ‖-(Real.sqrt (2 * ν / Real.pi) : ℂ) * z * (1 + z ^ 2) ^ (-1 / 4 : ℂ) *
          exp ((ν : ℂ) * Debye.phase z) * deriv (besselK (ν : ℂ)) ((ν : ℂ) * z) -
        ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * Debye.coefficientV n ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) /
          (ν : ℂ) ^ n‖ ≤ C / ν ^ N := by
  exact Debye.ComplexExpansion.exists_uniform_deriv_besselK_remainder hδ hδπ N

end DLMF.Bessel
