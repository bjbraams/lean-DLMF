/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.AnalyticProperties
public import DLMF.GeneralizedHypergeometric.Derivatives
public import DLMF.Gamma.Polygamma

import DLMFMathlib.Analysis.SpecialFunctions.Complex.Arctan
import DLMFMathlib.Analysis.Complex.NonInteger

/-!
# Recognition and parameter differentiation of hypergeometric series

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 3, Theorem 3.3
and Exercise 3.5. Lower parameters avoid the nonpositive integers. Parameter
derivative formulas are stated on the actual open convergence region, retaining
the unrestricted complex argument when the upper count is at most the lower count.
The empty-parameter identity uses Mathlib's `Complex.regularizedHGFun_zero_zero`.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace DLMF.Hypergeometric

/-- The empty hypergeometric function is the exponential.
Duverney (3.5), synopsis DU-3.04. -/
theorem generalizedHypergeometric_empty_empty (z : ℂ) :
    generalizedHypergeometric 0 0 z = exp z := by
  simp [generalizedHypergeometric, regularizedGeneralizedHypergeometric, gammaProduct,
    Complex.regularizedHGFun_zero_zero]

/-- The principal binomial hypergeometric function on the full cut plane.
Duverney (3.7), synopsis DU-3.04. -/
theorem generalizedHypergeometric_singleton_empty (a : ℂ) {z : ℂ} (hz : z ∈ cutPlane) :
    generalizedHypergeometric {a} 0 z = (1 - z) ^ (-a) := by
  have hf := analyticOnNhd_regularizedGeneralizedHypergeometric
    (a := {a}) (b := 0) (by simp)
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (1 - z) ^ (-a)) cutPlane := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_cutPlane
    intro z hz
    exact (((differentiableAt_const _).sub differentiableAt_id).cpow_const
      (mem_cutPlane.mp hz)).differentiableWithinAt
  have he := eqOn_cutPlane_of_eqOn_disk hf hg fun w hw => by
    rw [regularizedGeneralizedHypergeometric_eq_series hw,
      regularizedHGFun_singleton_zero a hw]
  simpa only [generalizedHypergeometric, gammaProduct, Multiset.map_zero,
    Multiset.prod_zero, one_mul] using he hz

/-- The continued Gauss logarithm identity on the full cut plane.
Duverney (3.19), synopsis DU-3.04. -/
theorem mul_regularizedGaussHypergeometric_one_one_two {z : ℂ} (hz : z ∈ cutPlane) :
    z * regularizedGaussHypergeometric 1 1 2 z = -log (1 - z) := by
  have hf : AnalyticOnNhd ℂ
      (fun z => z * regularizedGaussHypergeometric 1 1 2 z) cutPlane :=
    analyticOnNhd_id.mul (analyticOnNhd_regularizedGaussHypergeometric 1 1 2)
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => -log (1 - z)) cutPlane := by
    intro z hz
    exact (((analyticAt_const.sub analyticAt_id).clog (mem_cutPlane.mp hz)).neg)
  refine eqOn_cutPlane_of_eqOn_disk hf hg (fun w hw => ?_) hz
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun 1 1 2 hw,
    regularizedGaussHypergeometricFun_eq_div_Gamma (by
      intro n hn
      have hn' : (2 : ℝ) = -(n : ℝ) := by
        simpa using congrArg Complex.re hn
      have := Nat.cast_nonneg (α := ℝ) n
      linarith)]
  have hΓ : Gamma (2 : ℂ) = 1 := by
    simpa only [Nat.cast_one, Nat.factorial_one, one_add_one_eq_two] using Gamma_nat_eq_factorial 1
  rw [hΓ, div_one]
  have h := log_one_add_eq_ordinaryHypergeometric (x := -w) (by simpa using hw)
  simpa only [neg_neg, ← sub_eq_add_neg, neg_mul, neg_inj] using congrArg Neg.neg h.symm

/-- The arctangent hypergeometric identity on the entire real axis, using the principal
continuation rather than the totalized Gauss series outside its disk.
Duverney (4.12), synopsis DU-4.03. -/
theorem arctan_eq_regularizedGaussHypergeometric (x : ℝ) :
    (Real.arctan x : ℂ) = x * Gamma (3 / 2) *
      regularizedGaussHypergeometric 1 (1 / 2) (3 / 2) (-(x : ℂ) ^ 2) := by
  have hf : AnalyticOnNhd ℝ (fun t : ℝ => Complex.arctan (t : ℂ)) univ := by
    intro t _
    exact (Complex.analyticAt_arctan_ofReal t).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt t)
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => (t : ℂ) * Gamma (3 / 2) *
      regularizedGaussHypergeometric 1 (1 / 2) (3 / 2) (-(t : ℂ) ^ 2)) univ := by
    intro t _
    have ht : -(t : ℂ) ^ 2 ∈ cutPlane := by
      apply mem_cutPlane.mpr
      left
      simp only [sub_re, one_re, neg_re, pow_two, mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero]
      nlinarith [sq_nonneg t]
    have hF := analyticAt_regularizedGaussHypergeometric 1 (1 / 2) (3 / 2) ht
    have harg : AnalyticAt ℝ (fun s : ℝ => -(s : ℂ) ^ 2) t :=
      ((Complex.ofRealCLM.analyticAt t).pow 2).neg
    exact ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const).mul
      ((hF.restrictScalars (𝕜 := ℝ)).comp (f := fun s : ℝ => -(s : ℂ) ^ 2) harg)
  rw [Complex.ofReal_arctan]
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ 0) ?_
    (mem_univ x)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have ht1 : ‖(t : ℂ)‖ < 1 := by simpa using ht
  have ht2 : ‖-(t : ℂ) ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht1 (by norm_num)
  rw [arctan_eq_ordinaryHypergeometric ht1,
    regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun 1 (1 / 2) (3 / 2) ht2,
    regularizedGaussHypergeometricFun_eq_div_Gamma Complex.three_div_two_ne_neg_natCast,
    ordinaryHypergeometric_symm]
  field_simp [Gamma_ne_zero_of_re_pos (show 0 < (3 / 2 : ℂ).re by norm_num)]

/-- Recognition by a rational consecutive-coefficient ratio, with the original radius
retained. Duverney Theorem 3.3, equations (3.10)–(3.11), synopsis DU-3.03. -/
theorem eq_generalizedHypergeometric_of_coefficient_recurrence
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {A : ℂ} (hA : A ≠ 0)
    {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ n : ℕ, c (n + 1) = A * c n * (a.map (fun α : ℂ => α + n)).prod /
      (((n : ℂ) + 1) * (b.map (fun β : ℂ => β + n)).prod))
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => c n * z ^ n) (f z))
    {z : ℂ} (hz : ‖z‖ < R) :
    f z = c 0 * generalizedHypergeometric a b (A * z) := by
  sorry

/-- The explicit upper-parameter derivative series, locally valid on the open convergence
region. Duverney Chapter 3, Exercise 3.5, synopsis DU-3.16. -/
theorem hasDerivAt_generalizedHypergeometric_upper_parameter
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {α z : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (hcount : a.card ≤ b.card)
    (hz : a.card + 1 ≤ b.card ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric (w ::ₘ a) b z)
      (∑' n : ℕ, generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
        (digamma (α + n) - digamma α)) α := by
  sorry

/-- Absolute convergence of the upper-parameter derivative series.
Duverney Chapter 3, Exercise 3.5, synopsis DU-3.16. -/
theorem summable_generalizedHypergeometric_upper_parameter_derivative
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {α z : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (hcount : a.card ≤ b.card)
    (hz : a.card + 1 ≤ b.card ∨ ‖z‖ < 1) :
    Summable (fun n : ℕ => generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
      (digamma (α + n) - digamma α)) := by
  sorry

/-- The explicit lower-parameter derivative series, with the opposite digamma difference.
Duverney Chapter 3, Exercise 3.5, synopsis DU-3.16. -/
theorem hasDerivAt_generalizedHypergeometric_lower_parameter
    (a b : Multiset ℂ) {β z : ℂ} (hb : LowerParametersRegular (β ::ₘ b))
    (hcount : a.card ≤ b.card + 2) (hz : a.card ≤ b.card + 1 ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric a (w ::ₘ b) z)
      (∑' n : ℕ, generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
        (digamma β - digamma (β + n))) β := by
  sorry

/-- Absolute convergence of the lower-parameter derivative series.
Duverney Chapter 3, Exercise 3.5, synopsis DU-3.16. -/
theorem summable_generalizedHypergeometric_lower_parameter_derivative
    (a b : Multiset ℂ) {β z : ℂ} (hb : LowerParametersRegular (β ::ₘ b))
    (hcount : a.card ≤ b.card + 2) (hz : a.card ≤ b.card + 1 ∨ ‖z‖ < 1) :
    Summable (fun n : ℕ => generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
      (digamma β - digamma (β + n))) := by
  sorry

end DLMF.Hypergeometric
