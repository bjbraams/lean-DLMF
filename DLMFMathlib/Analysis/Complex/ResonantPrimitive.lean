/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMFMathlib.Analysis.Calculus.WeightedRayPrimitive
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The logarithmic coefficient of a resonant reduction-of-order primitive

Olver, *Asymptotics and Special Functions*, Chapter 5, §5, pp. 151–153,
synopsis O-5.09. If an analytic numerator is divided by `z^(N+1)`, its
primitive has one logarithm, whose coefficient is both the `N`th Taylor
coefficient of the numerator and the contour residue. Multiplying this
primitive by the first Frobenius solution gives the resonant second solution.
The Taylor remainder uses Mathlib's `AnalyticAt.exists_eq_sum_add_pow_mul`.
The residue formula uses `TauCeti.Contour.residue_div_sub_pow_of_analyticAt`;
the regular analytic primitive is supplied by the weighted-ray primitive API.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped BigOperators Topology

namespace Complex

/-- The analytic regular part of a meromorphic primitive and its exact logarithmic
coefficient. The finite principal part is displayed explicitly; `N=0` gives no such
part and leaves precisely the repeated-root logarithm.
Olver, Chapter 5, §5, pp. 151–153, synopsis O-5.09. -/
theorem exists_resonant_primitive {k : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hk : AnalyticOnNhd ℂ k (Metric.ball 0 R)) (N : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 R) ∧ H 0 = 0 ∧
      TauCeti.Contour.residue (fun z => k z / z ^ (N + 1)) 0 =
        iteratedDeriv N k 0 / (N.factorial : ℂ) ∧
      ∀ z ∈ Metric.ball 0 R, z ∈ slitPlane →
        HasDerivAt (fun t : ℂ =>
          (∑ j ∈ Finset.range N, iteratedDeriv j k 0 / (j.factorial : ℂ) /
            ((j : ℂ) - N) * t ^ ((j : ℤ) - (N : ℤ))) +
          iteratedDeriv N k 0 / (N.factorial : ℂ) * log t + H t)
          (k z / z ^ (N + 1)) z := by
  have hk₀ := hk 0 (Metric.mem_ball_self hR)
  obtain ⟨F, hF₀, hTaylor₀⟩ := hk₀.exists_eq_sum_add_pow_mul (N + 1)
  let a := fun j => iteratedDeriv j k 0 / (j.factorial : ℂ)
  let P := fun z => ∑ j ∈ Finset.range (N + 1), a j * z ^ j
  have hTaylor (z : ℂ) : k z = P z + z ^ (N + 1) * F z := by
    rw [hTaylor₀ z]
    simp only [smul_eq_mul]
    congr 1
    dsimp only [P]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [a]
    ring
  have hP (z : ℂ) : AnalyticAt ℂ P z :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analyticAt_id.pow j))
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 R) := by
    intro z hz
    by_cases hz₀ : z = 0
    · subst z
      exact hF₀
    have he : (fun w => (k w - P w) / w ^ (N + 1)) =ᶠ[𝓝 z] F := by
      filter_upwards [eventually_ne_nhds hz₀] with w hw
      apply (div_eq_iff (pow_ne_zero (N + 1) hw)).2
      linear_combination hTaylor w
    exact (((hk z hz).sub (hP z)).div (analyticAt_id.pow (N + 1))
      (pow_ne_zero (N + 1) hz₀)).congr he
  have hstar : StarConvex ℝ (0 : ℂ) (Metric.ball 0 R) :=
    (convex_ball (0 : ℂ) R).starConvex (Metric.mem_ball_self hR)
  let I := MeasureTheory.weightedRayPrimitive 0 F
  let H := fun z => z * I z
  have hI : AnalyticOnNhd ℂ I (Metric.ball 0 R) :=
    MeasureTheory.analyticOnNhd_weightedRayPrimitive (by norm_num : -1 < (0 : ℝ))
      Metric.isOpen_ball hstar hF
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 R) := fun z hz => analyticAt_id.mul (hI z hz)
  have hH₀ : H 0 = 0 := by simp only [H, zero_mul]
  have hHD (z : ℂ) (hz : z ∈ Metric.ball 0 R) : HasDerivAt H (F z) z := by
    have hd := (hasDerivAt_id z).mul (hI z hz).differentiableAt.hasDerivAt
    have he := MeasureTheory.weightedRayPrimitive_complex_differential_equation
      (by norm_num : -1 < (0 : ℝ)) Metric.isOpen_ball hstar hF hz
    norm_num only at he
    simp only [ofReal_one, one_mul] at he
    exact hd.congr_deriv (by simp only [id_eq, one_mul]; linear_combination he)
  -- TauCeti identifies the Cauchy-kernel residue with its Taylor coefficient.
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hk₀ N
  simp only [sub_zero] at hres
  refine ⟨H, hH, hH₀, hres, fun z hz hslit => ?_⟩
  have hz₀ : z ≠ 0 := slitPlane_ne_zero hslit
  have hsum : HasDerivAt
      (fun t : ℂ => ∑ j ∈ Finset.range N,
        a j / ((j : ℂ) - N) * t ^ ((j : ℤ) - (N : ℤ)))
      (∑ j ∈ Finset.range N, a j * z ^ ((j : ℤ) - (N : ℤ) - 1)) z := by
    apply HasDerivAt.fun_sum
    intro j hj
    have hdiff : (j : ℂ) - N ≠ 0 := by
      intro he
      have hjN : j < N := Finset.mem_range.mp hj
      have hn : j = N := by exact_mod_cast (sub_eq_zero.mp he)
      omega
    exact ((hasDerivAt_zpow ((j : ℤ) - (N : ℤ)) z (Or.inl hz₀)).const_mul
      (a j / ((j : ℂ) - N))).congr_deriv (by push_cast; field_simp [hdiff])
  have hd := (hsum.add ((hasDerivAt_log hslit).const_mul (a N))).add (hHD z hz)
  apply hd.congr_deriv
  have hpow (j : ℕ) : z ^ ((j : ℤ) - (N : ℤ) - 1) * z ^ (N + 1) = z ^ j := by
    rw [← zpow_natCast z (N + 1), ← zpow_add₀ hz₀, ← zpow_natCast z j]
    congr 1
    push_cast
    ring
  have hsumcancel : (∑ j ∈ Finset.range N, a j * z ^ ((j : ℤ) - (N : ℤ) - 1)) *
      z ^ (N + 1) = ∑ j ∈ Finset.range N, a j * z ^ j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_assoc, hpow]
  apply (eq_div_iff (pow_ne_zero (N + 1) hz₀)).2
  calc
    ((∑ j ∈ Finset.range N, a j * z ^ ((j : ℤ) - (N : ℤ) - 1)) +
        a N * z⁻¹ + F z) * z ^ (N + 1) =
        (∑ j ∈ Finset.range N, a j * z ^ j) + a N * z ^ N + z ^ (N + 1) * F z := by
      rw [add_mul, add_mul, hsumcancel, pow_succ]
      field_simp [hz₀]
    _ = k z := by
      rw [← Finset.sum_range_succ]
      exact (hTaylor z).symm

end Complex
