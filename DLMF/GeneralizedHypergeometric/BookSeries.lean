/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.Hypergeometric.Basic.PochhammerDerivatives
import DLMFMathlib.Analysis.SpecialFunctions.Complex.Arctan
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.Hypergeometric.Basic.SpecialValues
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Recognition and parameter differentiation of hypergeometric series

Duverney, *An Introduction to Hypergeometric Functions*, Chapter 3, Theorem 3.3
and Exercise 3.5. Lower parameters avoid the nonpositive integers. Parameter
derivative formulas are stated on the actual open convergence region, retaining
the unrestricted complex argument when the upper count is at most the lower count.
The empty-parameter identity uses Mathlib's `Complex.regularizedHGFun_zero_zero`.
Termwise differentiation uses a fixed positive-real upper majorant and reciprocal-Gamma
tail bounds for lower parameters.

## Main results

* `generalizedHypergeometric_empty_empty`: The empty hypergeometric function is the exponential
* `generalizedHypergeometric_singleton_empty`: The principal binomial hypergeometric function on the
  full cut plane
* `mul_regularizedGaussHypergeometric_one_one_two`: The continued Gauss logarithm identity on the
  full cut plane
* `arctan_eq_regularizedGaussHypergeometric`: The arctangent hypergeometric identity on the entire
  real axis, using the principal continuation rather than the totalized Gauss series outside its
  disk
* `eq_generalizedHypergeometric_of_coefficient_recurrence`: Recognition by a rational
  consecutive-coefficient ratio, with the original radius retained
* `hasDerivAt_generalizedHypergeometric_upper_parameter`: The explicit upper-parameter derivative
  series, locally valid on the open convergence region
* `summable_generalizedHypergeometric_upper_parameter_derivative`: Absolute convergence of the
  upper-parameter derivative series
* `hasDerivAt_generalizedHypergeometric_lower_parameter`: The explicit lower-parameter derivative
  series, with the opposite digamma difference
* `summable_generalizedHypergeometric_lower_parameter_derivative`: Absolute convergence of the
  lower-parameter derivative series
-/

public noncomputable section

open Complex Filter Set FormalMultilinearSeries
open scoped Topology

namespace DLMF.Hypergeometric

/-- The empty hypergeometric function is the exponential.
Duverney (3.5). -/
theorem generalizedHypergeometric_empty_empty (z : ℂ) :
    generalizedHypergeometric 0 0 z = exp z := by
  simp [generalizedHypergeometric, regularizedGeneralizedHypergeometric, gammaProduct,
    Complex.regularizedHGFun_zero_zero]

/-- The principal binomial hypergeometric function on the full cut plane.
Duverney (3.7). -/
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
Duverney (3.19). -/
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
Duverney (4.12). -/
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
retained. Duverney Theorem 3.3, equations (3.10)–(3.11). -/
theorem eq_generalizedHypergeometric_of_coefficient_recurrence
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {A : ℂ} (hA : A ≠ 0)
    {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ n : ℕ, c (n + 1) = A * c n * (a.map (fun α : ℂ => α + n)).prod /
      (((n : ℂ) + 1) * (b.map (fun β : ℂ => β + n)).prod))
    (hf : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n => c n * z ^ n) (f z))
    {z : ℂ} (hz : ‖z‖ < R) :
    f z = c 0 * generalizedHypergeometric a b (A * z) := by
  have hden (n : ℕ) : ((n : ℂ) + 1) * (b.map fun β : ℂ => β + n).prod ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast n.succ_ne_zero) ?_
    apply Multiset.prod_ne_zero
    intro h0
    obtain ⟨β, hβ, heq⟩ := Multiset.mem_map.mp h0
    exact hb β hβ n (eq_neg_of_add_eq_zero_left heq)
  have hrec (n : ℕ) : generalizedHypergeometricCoeff a b (n + 1) =
      generalizedHypergeometricCoeff a b n * (a.map fun α : ℂ => α + n).prod /
        (((n : ℂ) + 1) * (b.map fun β : ℂ => β + n).prod) := by
    apply (eq_div_iff (hden n)).mpr
    simp_rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hb]
    have h := regularizedHGFunCoeff_succ_mul a b n
    have he : (a.map fun α : ℂ => (n : ℂ) + α).prod =
        (a.map fun α : ℂ => α + n).prod := by simp only [add_comm]
    rw [he] at h
    linear_combination gammaProduct b * h
  have hcoeff (n : ℕ) : c n = c 0 * A ^ n * generalizedHypergeometricCoeff a b n := by
    induction n with
    | zero => simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
    | succ n ih => rw [hc, hrec, ih, pow_succ]; ring
  by_cases hc0 : c 0 = 0
  · have hz0 : f z = 0 := by
      have hs := hf z hz
      have he : (fun n => c n * z ^ n) = fun _ : ℕ => (0 : ℂ) := by
        funext n
        rw [hcoeff n, hc0, zero_mul, zero_mul, zero_mul]
      rw [he] at hs
      exact hs.unique hasSum_zero
    simp [hc0, hz0]
  have hsum (w : ℂ) (hw : ‖w‖ < R) :
      HasSum (fun n => generalizedHypergeometricCoeff a b n * (A * w) ^ n)
        ((c 0)⁻¹ * f w) := by
    have hs := (hf w hw).mul_left (c 0)⁻¹
    refine hs.congr_fun fun n => ?_
    rw [hcoeff n, mul_pow]
    field_simp
  have hnative : generalizedHypergeometric a b (A * z) =
      gammaProduct b * regularizedHGFun a b (A * z) := by
    by_cases hT : IsTerminating a
    · simp only [generalizedHypergeometric,
        regularizedGeneralizedHypergeometric_eq_series_of_terminates hT]
    by_cases hcount : a.card = b.card + 1
    · have hr := generalizedHypergeometric_radius_one hcount hb hT
      let ρ : ℝ := (‖z‖ + R) / 2
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hρR : ρ < R := by dsimp [ρ]; linarith
      have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
      have hs := (hsum (ρ : ℂ)
        (by simpa [Complex.norm_real, abs_of_pos hρ] using hρR)).summable.norm
      have hbnd := (ofScalars ℂ (generalizedHypergeometricCoeff a b)).le_radius_of_summable
        (r := ‖A * (ρ : ℂ)‖₊)
        (by simpa only [ofScalars_norm, coe_nnNorm, norm_mul, norm_pow] using hs)
      rw [hr] at hbnd
      have hbnd' : ‖A * (ρ : ℂ)‖ ≤ 1 := by exact_mod_cast hbnd
      have hle : ‖A‖ * ρ ≤ 1 := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] using hbnd'
      have hlt : ‖A * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_lt_mul_of_pos_left hzρ (norm_pos_iff.mpr hA)).trans_le hle
      simp only [generalizedHypergeometric, regularizedGeneralizedHypergeometric_eq_series hlt]
    · simp only [generalizedHypergeometric, regularizedGeneralizedHypergeometric,
        ite_eq_right hcount]
  have htsum : generalizedHypergeometric a b (A * z) =
      ∑' n, generalizedHypergeometricCoeff a b n * (A * z) ^ n := by
    rw [hnative, regularizedHGFun_eq_tsum', ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hb]
    ring
  rw [htsum, (hsum z hz).tsum_eq]
  field_simp


/-- Adding an upper parameter contributes its rising factorial to each coefficient. -/
private lemma generalizedHypergeometricCoeff_cons_upper (w : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff (w ::ₘ a) b n =
      pochhammer w n * generalizedHypergeometricCoeff a b n := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  ring

/-- The derivative of one upper parameter in an ordinary coefficient is a digamma difference. -/
private lemma hasDerivAt_generalizedHypergeometricCoeff_upper_parameter (a b : Multiset ℂ) {α : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (n : ℕ) :
    HasDerivAt (fun w => generalizedHypergeometricCoeff (w ::ₘ a) b n)
      (generalizedHypergeometricCoeff (α ::ₘ a) b n *
        (digamma (α + n) - digamma α)) α := by
  simp_rw [generalizedHypergeometricCoeff_cons_upper]
  convert (hasDerivAt_pochhammer hα n).mul_const (generalizedHypergeometricCoeff a b n) using 1
  ring

/-- A fixed real upper parameter dominates the upper-parameter series near the given point. -/
private lemma hasDerivAt_and_summable_generalizedHypergeometric_upper_parameter
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {α z : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (hcount : a.card ≤ b.card)
    (hz : a.card + 1 ≤ b.card ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric (w ::ₘ a) b z)
      (∑' n : ℕ, generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
        (digamma (α + n) - digamma α)) α ∧
    Summable (fun n : ℕ => generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
      (digamma (α + n) - digamma α)) := by
  let T : ℕ → ℂ → ℂ := fun n w => generalizedHypergeometricCoeff (w ::ₘ a) b n * z ^ n
  let R : ℝ := ‖α‖ + 1
  have hαR : α ∈ Metric.ball 0 R := by simpa only [Metric.mem_ball, dist_zero_right, R] using
    (lt_add_one ‖α‖)
  have hs (w : ℂ) : HasSum (T · w) (generalizedHypergeometric (w ::ₘ a) b z) := by
    rcases hz with hz | hz
    · exact hasSum_generalizedHypergeometric (by simpa using hz) hb z
    · exact hasSum_generalizedHypergeometric_of_norm_lt_one (by simp; omega) hb hz
  have hmajor : Summable (fun n => ‖T n (R : ℂ)‖) := (hs (R : ℂ)).summable.norm
  have hTd (n : ℕ) : Differentiable ℂ (T n) := by
    simp only [T, generalizedHypergeometricCoeff_cons_upper]
    exact ((Polynomial.differentiable (ascPochhammer ℂ n)).mul_const _).mul_const _
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      ‖T n w‖ ≤ ‖T n (R : ℂ)‖ := by
    have hw' : ‖w‖ ≤ R := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    simp only [T, generalizedHypergeometricCoeff_cons_upper, norm_mul]
    gcongr
    exact norm_ascPochhammer_eval_le hw' n
  have hD := Complex.hasSum_deriv_of_summable_norm hmajor (fun n => (hTd n).differentiableOn)
    Metric.isOpen_ball hbound hαR
  have hterm (n : ℕ) : deriv (T n) α =
      generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
        (digamma (α + n) - digamma α) := by
    convert ((hasDerivAt_generalizedHypergeometricCoeff_upper_parameter
      a b hα n).mul_const (z ^ n)).deriv using 1
    ring
  simp_rw [hterm] at hD
  have hdifferentiable := Complex.differentiableOn_tsum_of_summable_norm hmajor
    (fun n => (hTd n).differentiableOn) Metric.isOpen_ball hbound
  have heq : (fun w => ∑' n, T n w) = fun w =>
      generalizedHypergeometric (w ::ₘ a) b z := funext fun w => (hs w).tsum_eq
  rw [heq] at hD hdifferentiable
  exact ⟨hD.tsum_eq.symm ▸ (hdifferentiable.differentiableAt
    (Metric.isOpen_ball.mem_nhds hαR)).hasDerivAt, hD.summable⟩

/-- The explicit upper-parameter derivative series, locally valid on the open convergence
region. Duverney Chapter 3, Exercise 3.5. -/
theorem hasDerivAt_generalizedHypergeometric_upper_parameter
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {α z : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (hcount : a.card ≤ b.card)
    (hz : a.card + 1 ≤ b.card ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric (w ::ₘ a) b z)
      (∑' n : ℕ, generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
        (digamma (α + n) - digamma α)) α := by
  exact (hasDerivAt_and_summable_generalizedHypergeometric_upper_parameter
    a b hb hα hcount hz).1

/-- Absolute convergence of the upper-parameter derivative series.
Duverney Chapter 3, Exercise 3.5. -/
theorem summable_generalizedHypergeometric_upper_parameter_derivative
    (a b : Multiset ℂ) (hb : LowerParametersRegular b) {α z : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) (hcount : a.card ≤ b.card)
    (hz : a.card + 1 ≤ b.card ∨ ‖z‖ < 1) :
    Summable (fun n : ℕ => generalizedHypergeometricCoeff (α ::ₘ a) b n * z ^ n *
      (digamma (α + n) - digamma α)) := by
  exact (hasDerivAt_and_summable_generalizedHypergeometric_upper_parameter
    a b hb hα hcount hz).2


/-- Adding a lower parameter divides each ordinary coefficient by its rising factorial. -/
private lemma generalizedHypergeometricCoeff_cons_lower (w : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff a (w ::ₘ b) n =
      generalizedHypergeometricCoeff a b n / pochhammer w n := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  ring

/-- Reciprocal-Gamma tail bounds give local domination for the lower-parameter series. -/
private lemma hasDerivAt_and_summable_generalizedHypergeometric_lower_parameter
    (a b : Multiset ℂ) {β z : ℂ} (hb : LowerParametersRegular (β ::ₘ b))
    (hcount : a.card ≤ b.card + 2) (hz : a.card ≤ b.card + 1 ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric a (w ::ₘ b) z)
      (∑' n : ℕ, generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
        (digamma β - digamma (β + n))) β ∧
    Summable (fun n : ℕ => generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
      (digamma β - digamma (β + n))) := by
  have hβ : ∀ n : ℕ, β ≠ -(n : ℂ) := hb β (Multiset.mem_cons_self _ _)
  have hb' : LowerParametersRegular b := fun w hw => hb w (Multiset.mem_cons_of_mem hw)
  let T : ℕ → ℂ → ℂ := fun n w => generalizedHypergeometricCoeff a (w ::ₘ b) n * z ^ n
  let W : Set ℂ := {w : ℂ | ∀ n : ℕ, w ≠ -(n : ℂ)}
  have hWo : IsOpen W := isOpen_not_neg_nat
  have hβW : β ∈ W := hβ
  have hTd (n : ℕ) : DifferentiableOn ℂ (T n) W := by
    intro w hw
    simp only [T, generalizedHypergeometricCoeff_cons_lower]
    exact (((differentiableAt_const _).div
      (Polynomial.differentiable (ascPochhammer ℂ n) w)
      (pochhammer_ne_zero_of_not_neg_nat hw n)).mul_const _).differentiableWithinAt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 3 - β.re ≤ N := exists_nat_ge _
  have hre0 : 2 ≤ (β + N).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  obtain ⟨V, hVo, hβV, hV⟩ := exists_open_norm_Gamma_add_nat_gt hre0
  have hΓβ : ContinuousAt Gamma β := (differentiableAt_Gamma β hβ).continuousAt
  have hevΓ : ∀ᶠ w in 𝓝 β, ‖Gamma w‖ < ‖Gamma β‖ + 1 :=
    hΓβ.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hevRe : ∀ᶠ w in 𝓝 β, β.re - 1 < w.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by linarith))
  have hevF : ∀ᶠ w in 𝓝 β, ∀ n ∈ Finset.range N, ‖T n w‖ < ‖T n β‖ + 1 := by
    rw [Finset.eventually_all]
    intro n _
    exact ((hTd n).differentiableAt (hWo.mem_nhds hβW)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  have hevV : ∀ᶠ w in 𝓝 β, w ∈ V := hVo.mem_nhds hβV
  have hevW : ∀ᶠ w in 𝓝 β, w ∈ W := hWo.mem_nhds hβW
  obtain ⟨U, hU, hUo, hβU⟩ := eventually_nhds_iff.mp
    (hevΓ.and (hevRe.and (hevV.and (hevW.and hevF))))
  let p := regularizedHGFunSeries a ((1 - (N : ℂ)) ::ₘ b)
  have hzradius : (‖z‖₊ : ENNReal) < p.radius := by
    rcases hz with hz | hz
    · rw [show p.radius = ⊤ from radius_regularizedHGFunSeries_eq_top (by simpa using hz)]
      exact ENNReal.coe_lt_top
    · by_cases hcnt : a.card ≤ b.card + 1
      · rw [show p.radius = ⊤ from radius_regularizedHGFunSeries_eq_top (by simpa using hcnt)]
        exact ENNReal.coe_lt_top
      · have hcnt' : a.card = (((1 - (N : ℂ)) ::ₘ b).card) + 1 := by simp; omega
        exact lt_of_lt_of_le (by exact_mod_cast hz)
          (radius_regularizedHGFunSeries_ge_one hcnt')
  have hm : 0 < ‖Gamma (β + N)‖ / 2 := by
    have hpole (k : ℕ) : β + N ≠ -(k : ℂ) := by
      intro hk
      have heq := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at heq
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact half_pos (norm_pos_iff.mpr (Gamma_ne_zero hpole))
  let C : ℝ := (‖Gamma β‖ + 1) * ‖gammaProduct b‖ * (‖Gamma (β + N)‖ / 2)⁻¹
  let u : ℕ → ℝ := fun n => if n < N then ‖T n β‖ + 1 else C * (‖p n‖ * ‖z‖ ^ n)
  have hus : Summable u := by
    apply (summable_nat_add_iff N).mp
    have hs := ((p.summable_norm_mul_pow hzradius).mul_left C)
    apply ((summable_nat_add_iff N).mpr hs).congr
    intro n
    simp only [u, show ¬n + N < N by omega, ↓reduceIte, coe_nnNorm]
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖T n w‖ ≤ u n := by
    obtain ⟨hΓw, hRew, hVw, hWw, hFw⟩ := hU w hw
    by_cases hn : n < N
    · simp only [u, hn, ↓reduceIte]
      exact (hFw n (Finset.mem_range.mpr hn)).le
    have hnN : N ≤ n := le_of_not_gt hn
    have hregw : LowerParametersRegular (w ::ₘ b) := by
      intro v hv
      rcases Multiset.mem_cons.mp hv with rfl | hv
      · exact hWw
      · exact hb' v hv
    have hΓN : Gamma ((1 : ℂ) - N + n) = ((n - N).factorial : ℂ) := by
      rw [show (1 : ℂ) - N + n = ((n - N : ℕ) : ℂ) + 1 by
        push_cast [Nat.cast_sub hnN]; ring]
      exact Gamma_nat_eq_factorial _
    have hG := norm_inv_Gamma_add_nat_le_inv_factorial_mul_inv
      (c := w) (N := N) (by simp only [Complex.add_re, Complex.natCast_re] at hre0 ⊢; linarith)
      hm (hV w hVw).le hnN
    have hform : T n w = Gamma w * gammaProduct b *
        regularizedHGFunCoeff a b n * (Gamma (w + n))⁻¹ * z ^ n := by
      dsimp only [T]
      rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hregw]
      simp only [gammaProduct, regularizedHGFunCoeff, Multiset.map_cons,
        Multiset.prod_cons, div_eq_mul_inv, mul_inv]
      ring
    have hpform : ‖p n‖ = ‖regularizedHGFunCoeff a b n‖ *
        (((n - N).factorial : ℝ)⁻¹) := by
      simp only [p, regularizedHGFunSeries, ofScalars_norm,
        regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons,
        div_eq_mul_inv, mul_inv, hΓN, norm_mul, norm_inv, Complex.norm_natCast]
      ring
    simp only [u, hn, ↓reduceIte, hpform, hform, norm_mul]
    calc ‖Gamma w‖ * ‖gammaProduct b‖ * ‖regularizedHGFunCoeff a b n‖ *
          ‖(Gamma (w + n))⁻¹‖ * ‖z ^ n‖ ≤
        (‖Gamma β‖ + 1) * ‖gammaProduct b‖ * ‖regularizedHGFunCoeff a b n‖ *
          (((n - N).factorial : ℝ)⁻¹ * (‖Gamma (β + N)‖ / 2)⁻¹) * ‖z ^ n‖ := by
            gcongr
      _ = _ := by simp only [C, norm_pow]; ring
  have hdu (n : ℕ) : DifferentiableOn ℂ (T n) U :=
    (hTd n).mono (fun w hw => (hU w hw).2.2.2.1)
  have hD := Complex.hasSum_deriv_of_summable_norm hus hdu hUo hbound hβU
  have hterm (n : ℕ) : deriv (T n) β =
      generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
        (digamma β - digamma (β + n)) := by
    have hP := pochhammer_ne_zero_of_not_neg_nat hβ n
    have hd := ((hasDerivAt_const β (generalizedHypergeometricCoeff a b n)).div
      (hasDerivAt_pochhammer hβ n) hP).mul_const (z ^ n)
    simp only [T, generalizedHypergeometricCoeff_cons_lower]
    convert hd.deriv using 1
    field_simp
    ring
  simp_rw [hterm] at hD
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hus hdu hUo hbound
  have heq : (fun w => ∑' n, T n w) =ᶠ[𝓝 β]
      fun w => generalizedHypergeometric a (w ::ₘ b) z := by
    filter_upwards [hUo.mem_nhds hβU] with w hw
    have hwW := (hU w hw).2.2.2.1
    have hregw : LowerParametersRegular (w ::ₘ b) := by
      intro v hv
      rcases Multiset.mem_cons.mp hv with rfl | hv
      · exact hwW
      · exact hb' v hv
    rcases hz with hz | hz
    · exact (hasSum_generalizedHypergeometric (by simpa using hz) hregw z).tsum_eq
    · exact (hasSum_generalizedHypergeometric_of_norm_lt_one (by simp; omega) hregw hz).tsum_eq
  refine ⟨?_, hD.summable⟩
  have hd := hD.tsum_eq.symm ▸ (hdiff.differentiableAt (hUo.mem_nhds hβU)).hasDerivAt
  exact hd.congr_of_eventuallyEq heq.symm

/-- The explicit lower-parameter derivative series, with the opposite digamma difference.
Duverney Chapter 3, Exercise 3.5. -/
theorem hasDerivAt_generalizedHypergeometric_lower_parameter
    (a b : Multiset ℂ) {β z : ℂ} (hb : LowerParametersRegular (β ::ₘ b))
    (hcount : a.card ≤ b.card + 2) (hz : a.card ≤ b.card + 1 ∨ ‖z‖ < 1) :
    HasDerivAt (fun w => generalizedHypergeometric a (w ::ₘ b) z)
      (∑' n : ℕ, generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
        (digamma β - digamma (β + n))) β := by
  exact (hasDerivAt_and_summable_generalizedHypergeometric_lower_parameter
    a b hb hcount hz).1

/-- Absolute convergence of the lower-parameter derivative series.
Duverney Chapter 3, Exercise 3.5. -/
theorem summable_generalizedHypergeometric_lower_parameter_derivative
    (a b : Multiset ℂ) {β z : ℂ} (hb : LowerParametersRegular (β ::ₘ b))
    (hcount : a.card ≤ b.card + 2) (hz : a.card ≤ b.card + 1 ∨ ‖z‖ < 1) :
    Summable (fun n : ℕ => generalizedHypergeometricCoeff a (β ::ₘ b) n * z ^ n *
      (digamma β - digamma (β + n))) := by
  exact (hasDerivAt_and_summable_generalizedHypergeometric_lower_parameter
    a b hb hcount hz).2

end DLMF.Hypergeometric
