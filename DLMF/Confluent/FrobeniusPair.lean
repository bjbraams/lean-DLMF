/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic

import DLMFMathlib.Analysis.ODE.EulerEquation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The second nonresonant Kummer Frobenius solution

Andrews, Askey and Roy, *Special Functions*, §4.1, pp. 188–190,
synopsis AAR-4.1–4.4. The principal slit fixes the power z^(1-c), while
noninteger c makes both ordinary Kummer denominators regular. The common
power substitution also applies to the confluent limit equation. Mathlib's
Leibniz rule and the principal power derivatives give the transformed operator.
-/

public noncomputable section

open Complex

namespace DLMF.Confluent

/-- The principal power substitution (u(z)=z^{1-c} f(z)) shifts the confluent
operator to lower parameter (2-c). The slope (d=0) gives the limit equation. -/
theorem confluent_operator_cpow_mul (a c d : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ slitPlane) (hf : AnalyticAt ℂ f z) :
    let u := fun w : ℂ => w ^ (1 - c) * f w
    z * deriv (deriv u) z + (c - d * z) * deriv u z - a * u z =
      z ^ (1 - c) * (z * deriv (deriv f) z + (2 - c - d * z) * deriv f z -
        (a + d * (1 - c)) * f z) := by
  have hz0 := slitPlane_ne_zero hz
  have hp : AnalyticAt ℂ (fun w : ℂ => w ^ (1 - c)) z :=
    analyticAt_id.cpow analyticAt_const hz
  have hsecond := iteratedDeriv_fun_mul (n := 2) hp.contDiffAt hf.contDiffAt
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_zero] at hsecond
  dsimp only
  rw [hsecond, deriv_fun_mul hp.differentiableAt hf.differentiableAt, deriv_cpow_const hz,
    (hasDerivAt_deriv_cpow_const (1 - c) hz).deriv,
    cpow_sub (1 - c - 1) 1 hz0, cpow_one]
  have hpower : z ^ (1 - c - 1) = z ^ (1 - c) / z := by
    rw [cpow_sub _ _ hz0, cpow_one]
  rw [hpower]
  field_simp [hz0]
  ring

/-- The shifted-power Kummer function solves the original confluent equation.
Andrews–Askey–Roy, §4.1, synopsis AAR-4.1–4.4. Together with the existing nonzero
`wronskian_kummerM_pair` this is the second Frobenius solution. -/
theorem kummerM_shifted_frobenius_ode (a c : ℂ) (hc : ∀ n : ℤ, c ≠ n)
    {z : ℂ} (hz : z ∈ slitPlane) :
    let f : ℂ → ℂ := fun w => w ^ (1 - c) * kummerM (1 + a - c) (2 - c) w
    z * deriv (deriv f) z + (c - z) * deriv f z - a * f z = 0 := by
  have hc' (n : ℕ) : 2 - c ≠ -(n : ℂ) := fun h =>
    hc (2 + n) (by push_cast; linear_combination -h)
  have hM := (analyticOnNhd_kummerM (a := 1 + a - c) hc') z (Set.mem_univ z)
  have hode := kummerM_ode (a := 1 + a - c) (z := z) hc'
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
  dsimp only
  have h := confluent_operator_cpow_mul a c 1 hz hM
  simp only [one_mul] at h
  rw [h]
  convert mul_zero (z ^ (1 - c)) using 1
  rw [show a + (1 - c) = 1 + a - c by ring, hode]

end DLMF.Confluent
