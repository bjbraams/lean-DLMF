/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import DLMFMathlib.Analysis.EulerMaclaurin
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Gamma.StieltjesRemainder

import DLMFMathlib.Analysis.PeriodicBernoulliCalculus

/-!
# Periodic-Bernoulli-only form of Stirling's exact remainder

Andrews, Askey and Roy, *Special Functions*, Theorem D.3.2,
p. 622, compared with Theorem 1.4.2,
p. 20. The last Bernoulli term is separated explicitly
from the exact Stieltjes residual using its shifted-power endpoint integral.
-/

public noncomputable section

open Complex MeasureTheory Set Finset

namespace DLMF.Gamma

/-- Stirling's exact periodic-Bernoulli integral after the first `m` Bernoulli terms.
Andrews–Askey–Roy, Theorem D.3.2, p. 622. The logarithm is the
analytic `logGamma` real on the positive axis, rather than the logarithm of a Gamma value. -/
theorem logGamma_eq_sum_sub_periodicBernoulli_integral {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (periodicBernoulli (2 * m) t : ℂ) /
      ((t : ℂ) + z) ^ (2 * m)) (Set.Ioi 0) ∧
    TauCeti.logGamma z = (z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) +
      (∑ k ∈ Finset.Icc 1 m, (bernoulli (2 * k) : ℂ) /
        ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1))) -
      (2 * m : ℂ)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (periodicBernoulli (2 * m) t : ℂ) / ((t : ℂ) + z) ^ (2 * m) := by
  have hp : 1 < ((2 * m : ℕ) : ℂ).re := by
    simp only [natCast_re]
    exact_mod_cast (by omega : 1 < 2 * m)
  constructor
  · simpa only [cpow_neg, cpow_natCast, div_eq_mul_inv] using
      integrableOn_periodicBernoulli_mul_cpow (2 * m) hz hp
  · have he := logGammaStieltjesRemainder_eq_integral hm hz
    have hsplit := integral_bernoulli_sub_periodicBernoulli_div_pow
      (by omega : 2 ≤ 2 * m) hz
    push_cast at hsplit
    rw [logGammaStieltjesRemainder, hsplit] at he
    have hs : (∑ k ∈ Finset.Icc 1 m, (bernoulli (2 * k) : ℂ) /
        ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1))) =
        (∑ k ∈ Finset.Icc 1 (m - 1), (bernoulli (2 * k) : ℂ) /
          ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1))) +
        (bernoulli (2 * m) : ℂ) / ((2 * m : ℂ) * (2 * m - 1) * z ^ (2 * m - 1)) := by
      simpa only [Nat.sub_add_cancel hm] using
        (Finset.sum_Icc_succ_top (f := fun k : ℕ => (bernoulli (2 * k) : ℂ) /
          ((2 * k : ℂ) * (2 * k - 1) * z ^ (2 * k - 1)))
          (by omega : 1 ≤ m - 1 + 1))
    rw [hs]
    push_cast at he ⊢
    linear_combination he

end DLMF.Gamma
