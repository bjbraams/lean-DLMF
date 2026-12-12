/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.Elementary.LambertW.Asymptotics
import DLMF.Elementary.LambertW.GammaCoefficients
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Puiseux series of the Lambert W branches

The change of variable `z = exp(-1)(p² - 1)` joins the principal and decreasing
real branches into one analytic function on `‖p‖ < 1`. The incomplete-gamma
saddle inverse supplies the function across the imaginary axis. The Lambert
equation then identifies its Taylor coefficients with `lambertD`.

The principal branch and the two continuations of the decreasing real branch
give the three versions of DLMF 4.13.9_1. The coefficient recurrence is
DLMF 4.13.9_2.
-/

public noncomputable section

open Complex Filter Metric Set MeasureTheory Finset
open scoped Real Topology ComplexConjugate

namespace DLMF.Elementary

/-- Unfolding the defining recurrence of `lambertD` at `m + 2`. -/
private lemma lambertD_add_two (m : ℕ) : lambertD (m + 2) =
    (-2 * lambertD (m + 1) + (m + 1 : ℝ) / 2 *
      (∑ k ∈ range m, lambertD (k + 1) * lambertD (m - k)) -
      (m + 3 : ℝ) / 2 *
      (∑ k ∈ range m, lambertD (k + 2) * lambertD (m + 1 - k))) /
      ((m + 3 : ℝ) * Real.sqrt 2) := by
  have ha : ¬ (m + 2 = 0) := by omega
  have hb : ¬ (m + 2 = 1) := by omega
  rw [lambertD]
  simp only [ha, hb, ↓reduceDIte]
  rw [Fin.sum_univ_eq_sum_range (fun k => lambertD (k + 1) * lambertD (m + 2 - 2 - k))
      (m + 2 - 2),
    Fin.sum_univ_eq_sum_range (fun k => lambertD (k + 2) * lambertD (m + 2 - 1 - k)) (m + 2 - 2)]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  push_cast; ring_nf

/-- Exact initial Puiseux coefficients. -/
@[dlmf 4.13.E9_2]
theorem lambertD_initial  :
    lambertD 0 = -1 ∧ lambertD 1 = Real.sqrt 2 ∧ lambertD 2 = -2 / 3 ∧
    lambertD 3 = 11 / 36 * Real.sqrt 2 ∧ lambertD 4 = -43 / 135 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have h0 : lambertD 0 = -1 := by rw [lambertD]; simp
  have h1 : lambertD 1 = Real.sqrt 2 := by rw [lambertD]; simp
  have h2 : lambertD 2 = -2/3 := by
    rw [lambertD_add_two]; simp [h1]; field_simp
  have h3 : lambertD 3 = 11 / 36 * Real.sqrt 2 := by
    rw [lambertD_add_two]; simp [h1, h2]; field_simp; linear_combination (-396 : ℝ) * hs
  have h4 : lambertD 4 = -43/135 := by
    rw [lambertD_add_two]; simp [h1, h2, h3, Finset.sum_range_succ]; field_simp
    linear_combination (0:ℝ) * hs
  exact ⟨h0, h1, h2, h3, h4⟩

/-- The full Puiseux-coefficient recurrence. -/
@[dlmf 4.13.E9_2]
theorem lambertD_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (n + 2 : ℝ) * lambertD 1 * lambertD (n + 1) = -2 * lambertD n +
      (n : ℝ) / 2 * (∑ k ∈ Finset.Icc 1 (n - 1), lambertD k * lambertD (n - k)) -
      (n + 2 : ℝ) / 2 * (∑ k ∈ Finset.Icc 1 (n - 1), lambertD (k + 1) * lambertD (n - k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : lambertD 1 = Real.sqrt 2 := by rw [lambertD]; simp
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [h1, lambertD_add_two]
  have e1 : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), lambertD k * lambertD (m + 1 - k) =
      ∑ k ∈ range m, lambertD (k + 1) * lambertD (m - k) := by
    rw [show Finset.Icc 1 (m + 1 - 1) = Finset.Ico 1 (1 + m) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [add_comm 1 x]; congr 2; omega
  have e2 : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), lambertD (k + 1) * lambertD (m + 1 - k + 1) =
      ∑ k ∈ range m, lambertD (k + 2) * lambertD (m + 1 - k) := by
    rw [show Finset.Icc 1 (m + 1 - 1) = Finset.Ico 1 (1 + m) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp at hx
    congr 2 <;> omega
  rw [e1, e2]; push_cast; field_simp; ring

-- The logarithmic change of variable on the square-root disk.

/-- The divided difference of `-log(1-v)` at zero with its removable value filled in. -/
private def logarithmicSlope : ℂ → ℂ := dslope (fun v => -log (1 - v)) 0

/-- The removable value of the logarithmic slope at zero is one. -/
private theorem logarithmicSlope_zero : logarithmicSlope 0 = 1 := by
  have hLine : HasDerivAt (fun v : ℂ => 1 - v) (-1) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_sub 1).congr_deriv (by simp)
  have hc : (1 - (0 : ℂ)) ∈ slitPlane := by simp
  have h := (Complex.hasDerivAt_log hc).comp (0 : ℂ) hLine
  have hn := h.neg
  change HasDerivAt (fun v : ℂ => -log (1 - v)) (-((1 - (0 : ℂ))⁻¹ * (-1))) 0 at hn
  have he : HasDerivAt (fun v : ℂ => -log (1 - v)) 1 0 := by simpa using hn
  rw [logarithmicSlope, dslope_same, he.deriv]

/-- Away from zero the divided difference equals the usual logarithmic quotient. -/
private theorem logarithmicSlope_eq_div {v : ℂ} (hv : v ≠ 0) :
    logarithmicSlope v = -log (1 - v) / v := by
  rw [logarithmicSlope, dslope_of_ne _ hv, slope_def_field, sub_zero, sub_zero, log_one, neg_zero,
    sub_zero]

/-- The segment denominator has positive real part inside the unit disk. -/
private theorem one_sub_mul_real_re_pos {v : ℂ} (hv : ‖v‖ < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - v * (t : ℂ)).re := by
  have h := (mul_le_mul_of_nonneg_right (re_le_norm v) ht.1).trans
    (mul_le_of_le_one_right (norm_nonneg v) ht.2)
  simpa only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    using sub_pos.mpr (h.trans_lt hv)

/-- The logarithmic slope is analytic across its removable singularity. -/
private theorem analyticAt_logarithmicSlope {v : ℂ} (hv : ‖v‖ < 1) :
    AnalyticAt ℂ logarithmicSlope v := by
  have h : 0 < (1 - v).re := by
    simpa only [ofReal_one, mul_one] using one_sub_mul_real_re_pos hv (t := 1) (by simp)
  have hf : AnalyticAt ℂ (fun z : ℂ => -log (1 - z)) v := by
    have hc : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - z) v := by fun_prop
    have hl := AnalyticAt.comp (f := fun z : ℂ => 1 - z) (x := v)
      (analyticAt_clog (Or.inl h)) hc
    exact hl.neg
  exact hf.dslope 0

/-- Represent the logarithmic slope as an integral of reciprocal affine functions. -/
private theorem logarithmicSlope_eq_integral {v : ℂ} (hv : ‖v‖ < 1) :
    logarithmicSlope v = ∫ t in (0 : ℝ)..1, (1 - v * (t : ℂ))⁻¹ := by
  by_cases hv0 : v = 0
  · subst v
    simp [logarithmicSlope_zero]
  let F (t : ℝ) := -log (1 - v * (t : ℂ)) / v
  let G (t : ℝ) := (1 - v * (t : ℂ))⁻¹
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (G t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hs : (1 - v * (t : ℂ)) ∈ slitPlane := Or.inl (one_sub_mul_real_re_pos hv ht)
    have hLine : HasDerivAt (fun y : ℂ => 1 - v * y) (-v) (t : ℂ) :=
      (((hasDerivAt_id' (t : ℂ)).const_mul v).const_sub 1).congr_deriv (by simp)
    have hLog := (Complex.hasDerivAt_log hs).comp (t : ℂ) hLine
    have h := (hLog.neg.div_const v).comp_ofReal
    change HasDerivAt F (-((1 - v * (t : ℂ))⁻¹ * (-v)) / v) t at h
    simpa only [G, mul_neg, neg_neg, mul_div_cancel_right₀ _ hv0] using h
  have hi : IntervalIntegrable G volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold G
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact slitPlane_ne_zero (Or.inl (one_sub_mul_real_re_pos hv ht))
  change _ = ∫ t in (0 : ℝ)..1, G t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, logarithmicSlope_eq_div hv0]
  simp [F]

/-- The slope has positive real part by the integral representation. -/
private theorem logarithmicSlope_re_pos {v : ℂ} (hv : ‖v‖ < 1) :
    0 < (logarithmicSlope v).re := by
  let G (t : ℝ) := (1 - v * (t : ℂ))⁻¹
  have hGc : ContinuousOn G (uIcc (0 : ℝ) 1) := by
    unfold G
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact slitPlane_ne_zero (Or.inl (one_sub_mul_real_re_pos hv ht))
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (G t).re := by
    unfold G
    rw [inv_re]
    have h := one_sub_mul_real_re_pos hv ht
    exact div_pos h (normSq_pos.mpr fun he => by simp [he] at h)
  rw [logarithmicSlope_eq_integral hv]
  change 0 < reCLM (∫ t in (0 : ℝ)..1, G t)
  rw [← reCLM.intervalIntegral_comp_comm hGc.intervalIntegrable]
  apply intervalIntegral.integral_pos zero_lt_one
  · rw [← Set.uIcc_of_le zero_le_one]
    exact continuous_re.comp_continuousOn hGc
  · exact fun t ht => (hr t (Ioc_subset_Icc_self ht)).le
  · exact ⟨0, by simp, hr 0 (by simp)⟩

/-- The quadratic coordinate `(p²-1)/e` at the Lambert branch point. -/
private def branchPointArgument (p : ℂ) : ℂ := (Real.exp (-1) : ℂ) * (p ^ 2 - 1)

/-- The signed saddle parameter built from the principal square root of the logarithmic slope. -/
private def saddleParameter (p : ℂ) : ℂ := p * (2 * logarithmicSlope (p ^ 2)) ^ (1 / 2 : ℂ)

/-- The square of the signed saddle parameter is `-2 log(1-p²)`. -/
private theorem saddleParameter_sq (p : ℂ) :
    saddleParameter p ^ 2 = -2 * log (1 - p ^ 2) := by
  unfold saddleParameter
  rw [mul_pow, one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)]
  by_cases hp : p = 0
  · subst p
    simp
  rw [logarithmicSlope_eq_div (pow_ne_zero 2 hp)]
  field_simp

/-- The square-root factor in the saddle parameter is analytic on the chosen disk. -/
private theorem analyticAt_saddleParameterFactor {p : ℂ} (hp : ‖p‖ < 1) :
    AnalyticAt ℂ (fun q : ℂ => (2 * logarithmicSlope (q ^ 2)) ^ (1 / 2 : ℂ)) p := by
  have hN : ‖p ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by decide)
  have hl := AnalyticAt.comp (f := fun z : ℂ => z ^ 2) (x := p)
    (analyticAt_logarithmicSlope hN) (by fun_prop)
  have h₂ : AnalyticAt ℂ (fun q : ℂ => 2 * logarithmicSlope (q ^ 2)) p :=
    analyticAt_const.mul hl
  have hR : (2 * logarithmicSlope (p ^ 2)).re > 0 := by
    have h := logarithmicSlope_re_pos hN
    norm_num [mul_re]
    linarith
  have he : AnalyticAt ℂ (fun q : ℂ =>
      cexp (log (2 * logarithmicSlope (q ^ 2)) * (1 / 2))) p :=
    ((h₂.clog (Or.inl hR)).mul analyticAt_const).cexp
  have hc : AnalyticAt ℂ (fun q : ℂ => (2 * logarithmicSlope (q ^ 2)) ^ (1 / 2 : ℂ)) p := by
    refine he.congr ?_
    have hN := h₂.continuousAt.eventually_ne (slitPlane_ne_zero (Or.inl hR))
    filter_upwards [hN] with q hq
    rw [cpow_def_of_ne_zero hq]
  exact hc

/-- The signed saddle parameter is analytic on the chosen disk. -/
private theorem analyticAt_saddleParameter {p : ℂ} (hp : ‖p‖ < 1) :
    AnalyticAt ℂ saddleParameter p :=
  analyticAt_id.mul (analyticAt_saddleParameterFactor hp)

/-- The saddle parameter stays inside the disk of radius `2√π`. -/
private theorem saddleParameter_norm_lt {p : ℂ} (hp : ‖p‖ < 1) (hre : |p.re| < 1 / 2) :
    ‖saddleParameter p‖ < 2 * Real.sqrt π := by
  let q := 1 - p ^ 2
  have hq : (1 / 2 : ℝ) < ‖q‖ := by
    have hp' := abs_lt.mp hre
    have hprod := mul_pos (show 0 < 1 / 2 + p.re by linarith [hp'.1])
      (show 0 < 1 / 2 - p.re by linarith [hp'.2])
    have hh : (1 / 2 : ℝ) < q.re := by
      simp only [q, sub_re, one_re, pow_two, mul_re]
      nlinarith [sq_nonneg p.im]
    exact hh.trans_le (re_le_norm _)
  have hqu : ‖q‖ < 2 := by
    have hn : ‖p ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hp (by decide)
    exact (norm_sub_le _ _).trans_lt (by simp only [norm_one]; linarith)
  have hq0 : 0 < ‖q‖ := by linarith
  have hu : Real.log ‖q‖ < 1 := by linarith [Real.log_le_sub_one_of_pos hq0]
  have hqinv : ‖q‖⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀ hq0]
    linarith
  have hLo : -1 < Real.log ‖q‖ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0)
    rw [Real.log_inv] at h
    linarith
  have hlog : ‖log q‖ < 2 * π := by
    have hArg : |q.arg| ≤ π := abs_le.mpr ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have hRe : |(log q).re| < 1 := by rw [log_re]; exact abs_lt.mpr ⟨hLo, hu⟩
    have h := norm_le_abs_re_add_abs_im (log q)
    rw [log_im] at h
    linarith [Real.pi_gt_three]
  have hSq := congrArg norm (saddleParameter_sq p)
  change ‖saddleParameter p ^ 2‖ = ‖-2 * log q‖ at hSq
  simp only [norm_pow, norm_mul, norm_neg, Complex.norm_ofNat] at hSq
  by_contra h
  have hn := mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg (saddleParameter p))
  have h' := mul_le_mul_of_nonneg_left (le_of_not_gt h)
    (show 0 ≤ 2 * Real.sqrt π by positivity)
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Exponentiation recovers the quadratic branch-point argument. -/
private theorem saddleParameter_exponential (p : ℂ) (hp : ‖p‖ < 1) :
    -cexp (-1 - saddleParameter p ^ 2 / 2) = branchPointArgument p := by
  rw [saddleParameter_sq, show (-1 : ℂ) - -2 * log (1 - p ^ 2) / 2 =
    -1 + log (1 - p ^ 2) by ring, exp_add, exp_log]
  · unfold branchPointArgument
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← ofReal_exp]
    ring
  · have hn : ‖p ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hp (by decide)
    exact fun h => by rw [← sub_eq_zero.mp h, norm_one] at hn; exact lt_irrefl _ hn


-- The two half-plane values of the branch below -1 on the real interval.

/-- Glue the two lower boundary determinations according to the sign of the imaginary part. -/
private def lowerLambertValue (z : ℂ) : ℂ :=
  if 0 ≤ z.im then lambertW (-1) z else lambertWLower 1 z

/-- Analyticity of the lower determination with index one on its branch domain. -/
private theorem analyticAt_lambertWLower_one {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lambertWLower 1) z := by
  have hs : conj z ∈ slitPlane := by
    rcases mem_slitPlane_iff.mp hz with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have h := lambertW_other_analytic (-1) (by decide) (conj z) hs
  change AnalyticAt ℂ (fun w => conj (lambertW (-1) (conj w))) z
  simpa only [Complex.star_def, Function.comp_def, conj_conj] using h.star_star

/-- The lower determination solves the Lambert equation off the real axis. -/
private theorem lowerLambertValue_mul_exp_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    lowerLambertValue z * cexp (lowerLambertValue z) = z := by
  unfold lowerLambertValue
  by_cases h : 0 ≤ z.im
  · rw [ite_eq_left h]
    exact lambertW_mul_exp_lambertW (by
      simp only [lambertBranchDomain, Int.reduceNeg, Int.reduceEq, ↓reduceIte]
      exact Or.inr hz)
  · rw [ite_eq_right h]
    change conj (lambertW (-1) (conj z)) * cexp (conj (lambertW (-1) (conj z))) = z
    rw [exp_conj, ← map_mul]
    have hs : conj z ∈ lambertBranchDomain (-1) := by
      simp only [lambertBranchDomain, Int.reduceNeg, Int.reduceEq, ↓reduceIte]
      exact Or.inr (by simpa using hz)
    rw [lambertW_mul_exp_lambertW hs, conj_conj]

/-- The lower boundary values glue analytically at interior real points. -/
private theorem analyticAt_lowerLambertValue_real {x : ℝ} (hx₁ : -Real.exp (-1) < x)
    (hx₂ : x < 0) : AnalyticAt ℂ lowerLambertValue (x : ℂ) := by
  obtain ⟨hw, hwe⟩ := lambertRealLower_spec hx₁.le hx₂
  let w := lambertRealLower x
  have hwlt : w < -1 := by
    refine lt_of_le_of_ne hw fun he => ?_
    rw [show lambertRealLower x = -1 from he] at hwe
    linarith
  let E (u : ℂ) := u * cexp u
  have hE (u : ℂ) : E (conj u) = conj (E u) := by simp only [E, exp_conj, map_mul]
  have hwz : E (w : ℂ) = (x : ℂ) := by
    rw [show E (w : ℂ) = ((w * Real.exp w : ℝ) : ℂ) by simp only [E, ofReal_mul, ofReal_exp]]
    norm_cast
  have hwf : lambertW (-1) (x : ℂ) = (w : ℂ) := by
    have h := (lambertW_lower_exp_inverse hwlt).1
    rw [← ofReal_mul, show w * Real.exp w = x from hwe] at h
    exact h
  have hEa : AnalyticAt ℂ E (w : ℂ) := by unfold E; fun_prop
  have hd : deriv E (w : ℂ) ≠ 0 := by
    have hu : HasDerivAt E (1 * cexp (w : ℂ) + (w : ℂ) * cexp (w : ℂ)) (w : ℂ) :=
      (hasDerivAt_id' (w : ℂ)).mul (Complex.hasDerivAt_exp (w : ℂ))
    rw [hu.deriv]
    simp only [one_mul]
    rw [add_comm (cexp (w : ℂ)), ← add_one_mul]
    exact mul_ne_zero (by exact_mod_cast (show w + 1 ≠ 0 from (by linarith : w + 1 < 0).ne))
      (exp_ne_zero _)
  let V := hEa.hasStrictDerivAt.localInverse E _ _ hd
  have hVa : AnalyticAt ℂ V (x : ℂ) := by simpa only [← hwz] using hEa.analyticAt_localInverse hd
  have hLeft : ∀ᶠ u in 𝓝 (w : ℂ), V (E u) = u :=
    hEa.hasStrictDerivAt.eventually_left_inverse hd
  have hRight : ∀ᶠ z in 𝓝 (x : ℂ), E (V z) = z := by
    rw [← hwz]
    exact hEa.hasStrictDerivAt.eventually_right_inverse hd
  have hV₀ : V (x : ℂ) = (w : ℂ) := by rw [← hwz]; exact hLeft.self_of_nhds
  have hVt : Tendsto V (𝓝 (x : ℂ)) (𝓝 (w : ℂ)) := by
    simpa only [hV₀] using hVa.continuousAt.tendsto
  let U : Set ℂ := {z | 0 < z.im}
  let L : Set ℂ := {z | z.im < 0}
  let R : Set ℂ := {z | z.im = 0}
  have hwT : Tendsto (lambertW (-1)) (𝓝[U] (x : ℂ)) (𝓝 (w : ℂ)) := by
    rw [← hwf, lambertW_eq_lambertBranchValue]
    exact tendsto_lambertBranchValue_neg_one_ofReal hx₁.le hx₂
  have hU : V =ᶠ[𝓝[U] (x : ℂ)] lowerLambertValue := by
    filter_upwards [self_mem_nhdsWithin, hwT.eventually hLeft] with z hz hzV
    have hz' : 0 < z.im := hz
    have he : lowerLambertValue z = lambertW (-1) z := by
      unfold lowerLambertValue
      rw [ite_eq_left hz'.le]
    have hEq := lowerLambertValue_mul_exp_of_im_ne_zero hz'.ne'
    rw [he] at hEq
    change V z = lowerLambertValue z
    dsimp only [E] at hzV
    rwa [hEq, ← he] at hzV
  have hLconj : Tendsto conj (𝓝[L] (x : ℂ)) (𝓝[U] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [conj_ofReal] using
        (continuous_conj.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z.im < 0 := hz
      exact show 0 < (conj z).im by simpa using neg_pos.mpr hz'
  have hLt : Tendsto (fun z => conj (lambertW (-1) (conj z)))
      (𝓝[L] (x : ℂ)) (𝓝 (w : ℂ)) := by
    simpa only [Function.comp_def, conj_ofReal] using
      (continuous_conj.tendsto (w : ℂ)).comp (hwT.comp hLconj)
  have hL : V =ᶠ[𝓝[L] (x : ℂ)] lowerLambertValue := by
    filter_upwards [self_mem_nhdsWithin, hLt.eventually hLeft] with z hz hzV
    have hz' : z.im < 0 := hz
    have he : lowerLambertValue z = conj (lambertW (-1) (conj z)) := by
      unfold lowerLambertValue
      rw [ite_eq_right hz'.not_ge]
      rfl
    have hEq := lowerLambertValue_mul_exp_of_im_ne_zero hz'.ne
    change V z = lowerLambertValue z
    rw [← he] at hzV
    dsimp only [E] at hzV
    rwa [hEq] at hzV
  have hRc : Tendsto (fun z => conj (V z)) (𝓝 (x : ℂ)) (𝓝 (w : ℂ)) := by
    simpa only [Function.comp_def, conj_ofReal] using
      (continuous_conj.tendsto (w : ℂ)).comp hVt
  have hR : V =ᶠ[𝓝[R] (x : ℂ)] lowerLambertValue := by
    have hLess : ∀ᶠ z in 𝓝 (x : ℂ), (V z).re < -1 :=
      ((continuous_re.tendsto (w : ℂ)).comp hVt).eventually (Iio_mem_nhds (by simpa using hwlt))
    filter_upwards [self_mem_nhdsWithin,
      (hVt.eventually hLeft).filter_mono nhdsWithin_le_nhds,
      (hRc.eventually hLeft).filter_mono nhdsWithin_le_nhds,
      hRight.filter_mono nhdsWithin_le_nhds,
      hLess.filter_mono nhdsWithin_le_nhds] with z hz hV hVc hzV hLo
    have hz' : z.im = 0 := hz
    have hconjz : conj z = z := Complex.ext (by simp) (by simp [hz'])
    have hconjV : conj (V z) = V z := by
      rw [hE, hzV, hconjz] at hVc
      exact hVc.symm
    have hVreal : V z = ((V z).re : ℂ) := by
      have h := congrArg Complex.im hconjV
      simp only [conj_im] at h
      exact Complex.ext (by simp) (by simp only [ofReal_im]; linarith)
    have harg : z = ((((V z).re * Real.exp (V z).re : ℝ) : ℂ)) := by
      calc
        z = E (V z) := hzV.symm
        _ = E ((V z).re : ℂ) := congrArg E hVreal
        _ = _ := by simp only [E, ofReal_mul, ofReal_exp]
    unfold lowerLambertValue
    rw [ite_eq_left (le_of_eq hz'.symm)]
    have h := (lambertW_lower_exp_inverse hLo).1
    rw [← ofReal_mul] at h
    conv_rhs => rw [harg, h]
    exact hVreal
  have hc : U ∪ (L ∪ R) = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true, U, L, R, Set.mem_ofPred_eq]
    rcases lt_trichotomy 0 z.im with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h)
  refine hVa.congr ?_
  rw [← nhdsWithin_univ, ← hc, nhdsWithin_union, nhdsWithin_union]
  change ∀ᶠ z in 𝓝[U] (x : ℂ) ⊔ (𝓝[L] (x : ℂ) ⊔ 𝓝[R] (x : ℂ)), V z = lowerLambertValue z
  rw [eventually_sup, eventually_sup]
  exact ⟨hU, hL, hR⟩

/-- Analyticity of the glued lower determination. -/
private theorem analyticAt_lowerLambertValue {z : ℂ} (hz : z.re < 0)
    (hcut : -Real.exp (-1) < z.re ∨ z.im ≠ 0) : AnalyticAt ℂ lowerLambertValue z := by
  rcases lt_trichotomy 0 z.im with h | h | h
  · refine (lambertW_other_analytic (-1) (by decide) z (Or.inr h.ne')).congr ?_
    have he : ∀ᶠ z' : ℂ in 𝓝 z, 0 < z'.im :=
      continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds h)
    filter_upwards [he] with z' hz'
    unfold lowerLambertValue
    rw [ite_eq_left hz'.le]
  · have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
    rw [he]
    exact analyticAt_lowerLambertValue_real (hcut.resolve_right fun he => he h.symm) hz
  · refine (analyticAt_lambertWLower_one (Or.inr h.ne)).congr ?_
    have he : ∀ᶠ z' : ℂ in 𝓝 z, z'.im < 0 :=
      continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds h)
    filter_upwards [he] with z' hz'
    unfold lowerLambertValue
    rw [ite_eq_right hz'.not_ge]

/-- For real input the saddle parameter is real and preserves the sign. -/
private theorem saddleParameter_ofReal {x : ℝ} (hx : ‖(x : ℂ)‖ < 1) :
    ∃ t : ℝ, saddleParameter (x : ℂ) = t ∧ (0 ≤ t ↔ 0 ≤ x) := by
  let L := logarithmicSlope ((x : ℂ) ^ 2)
  have hn : ‖(x : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have hL : 0 < L.re := logarithmicSlope_re_pos hn
  have he : L = (L.re : ℂ) := by
    have him : L.im = 0 := by
      by_cases hx0 : x = 0
      · simp [L, hx0, logarithmicSlope_zero]
      have hp : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hx0)
      have hr : 0 ≤ 1 - x ^ 2 := by
        have h := re_le_norm ((x : ℂ) ^ 2)
        rw [← ofReal_pow, ofReal_re] at h
        rw [← ofReal_pow] at hn
        linarith
      unfold L
      rw [logarithmicSlope_eq_div hp, ← ofReal_pow, ← ofReal_one, ← ofReal_sub,
        ← ofReal_log hr, ← ofReal_neg, ← ofReal_div]
      exact ofReal_im _
    exact Complex.ext (by simp) (by simp [him])
  let t := x * Real.sqrt (2 * L.re)
  have hS : 0 < Real.sqrt (2 * L.re) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨t, ?_, ?_⟩
  · change (x : ℂ) * (2 * L) ^ (1 / 2 : ℂ) = (t : ℂ)
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      he, ← ofReal_ofNat, ← ofReal_mul,
      ← ofReal_cpow (by positivity : 0 ≤ 2 * L.re), ← Real.sqrt_eq_rpow]
    simp only [t, ofReal_mul]
  · change 0 ≤ x * Real.sqrt (2 * L.re) ↔ 0 ≤ x
    exact mul_nonneg_iff_of_pos_right hS

/-- The local inverse near the branch point obtained from the inverse Gamma coordinate. -/
private def branchPointSeed (p : ℂ) : ℂ :=
  -cexp (DLMF.Confluent.gammaUniformInverseLog (-saddleParameter p))

/-- The inverse Gamma coordinate provides an analytic branch-point seed. -/
private theorem analyticAt_branchPointSeed {p : ℂ} (hp : ‖p‖ < 1)
    (hre : |p.re| < 1 / 2) : AnalyticAt ℂ branchPointSeed p := by
  have ht := saddleParameter_norm_lt hp hre
  have ha := DLMF.Confluent.IncompleteGammaUniform.analyticOnNhd_gammaUniformInverseLog
    (-saddleParameter p) (by simpa [Metric.mem_ball, dist_zero_right, norm_neg] using ht)
  have hc := AnalyticAt.comp (f := fun q => -saddleParameter q) (x := p) ha
    (analyticAt_saddleParameter hp).neg
  exact hc.cexp.neg

/-- The seed solves the Lambert equation in the quadratic coordinate. -/
private theorem branchPointSeed_mul_exp {p : ℂ} (hp : ‖p‖ < 1) (hre : |p.re| < 1 / 2) :
    branchPointSeed p * cexp (branchPointSeed p) = branchPointArgument p := by
  unfold branchPointSeed
  rw [lambertC_inverse_equation (saddleParameter_norm_lt hp hre), saddleParameter_exponential p hp]

/-- On real inputs the sign selects the principal or lower Lambert branch. -/
private theorem branchPointSeed_ofReal {x : ℝ} (hx : ‖(x : ℂ)‖ < 1) (hx' : |x| < 1 / 2) :
    branchPointSeed (x : ℂ) =
      if 0 ≤ x then lambertW 0 (branchPointArgument x)
      else lambertW (-1) (branchPointArgument x) := by
  have hr : |(x : ℂ).re| < 1 / 2 := by simpa using hx'
  obtain ⟨t, hT, hs⟩ := saddleParameter_ofReal hx
  have ht := saddleParameter_norm_lt hx hr
  rw [hT, norm_real, Real.norm_eq_abs] at ht
  have hZ := saddleParameter_exponential (x : ℂ) hx
  rw [hT, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ← ofReal_one, ← ofReal_neg,
    ← ofReal_sub, ← ofReal_exp, ← ofReal_neg] at hZ
  change -cexp (DLMF.Confluent.gammaUniformInverseLog (-saddleParameter (x : ℂ))) = _
  rw [hT, lambertC_inverse_ofReal ht]
  rw [ofReal_neg] at hZ
  simp only [hs, hZ]

/-- The quadratic image of the open unit disk lies in the left half-plane. -/
private theorem branchPointArgument_re_neg {p : ℂ} (h : ‖p‖ < 1) :
    (branchPointArgument p).re < 0 := by
  have hh : (p ^ 2).re < 1 := (re_le_norm _).trans_lt (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide))
  unfold branchPointArgument
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hh)

/-- Away from the imaginary diameter the quadratic image avoids the branch cut. -/
private theorem branchPointArgument_off_cut {p : ℂ} (hp : p.re ≠ 0) :
    -Real.exp (-1) < (branchPointArgument p).re ∨ (branchPointArgument p).im ≠ 0 := by
  by_cases h : p.im = 0
  · left
    unfold branchPointArgument
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re,
      pow_two, h, mul_zero]
    have h' := mul_pos (Real.exp_pos (-1)) (mul_self_pos.mpr hp)
    linarith
  · right
    unfold branchPointArgument
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, one_im, sub_zero, pow_two,
      mul_comm p.im p.re, ← two_mul]
    exact mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero two_ne_zero (mul_ne_zero hp h))

/-- The principal determination composed with the quadratic argument is analytic off the cut. -/
private theorem analyticAt_branchPointPrincipal {p : ℂ} (hp : p.re ≠ 0) :
    AnalyticAt ℂ (fun q => lambertW 0 (branchPointArgument q)) p := by
  have hz : branchPointArgument p ∈ lambertPrincipalDomain := branchPointArgument_off_cut hp
  have ha : AnalyticAt ℂ branchPointArgument p := by unfold branchPointArgument; fun_prop
  exact AnalyticAt.comp (f := branchPointArgument) (x := p)
    (lambertW_principal_analytic _ hz) ha

/-- The lower determination composed with the quadratic argument is analytic off the cut. -/
private theorem analyticAt_branchPointLower {p : ℂ} (hp : ‖p‖ < 1) (hRe : p.re ≠ 0) :
    AnalyticAt ℂ (fun q => lowerLambertValue (branchPointArgument q)) p := by
  have ha : AnalyticAt ℂ branchPointArgument p := by unfold branchPointArgument; fun_prop
  exact AnalyticAt.comp (f := branchPointArgument) (x := p)
    (analyticAt_lowerLambertValue (branchPointArgument_re_neg hp)
      (branchPointArgument_off_cut hRe)) ha

/-- Equality along a real segment propagates to the connected analytic domain. -/
private theorem eqOn_of_eqOn_real_part {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {r : ℝ} (hr : (r : ℂ) ∈ U) (he : ∀ x : ℝ, (x : ℂ) ∈ U → f x = g x) :
    EqOn f g U := by
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] r) (𝓝[≠] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact show (x : ℂ) ≠ (r : ℂ) from fun he => (show x ≠ r from hx) (ofReal_injective he)
  have hEv : ∀ᶠ x : ℝ in 𝓝[≠] r, f x = g x :=
    (hT.mono_right nhdsWithin_le_nhds).eventually (hU.mem_nhds hr) |>.mono he
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconn hr (hT.frequently hEv.frequently)

/-- In the right half of the local disk the seed equals the principal determination. -/
private theorem branchPointSeed_eq_principal {p : ℂ} (hp : ‖p‖ < 1)
    (hpos : 0 < p.re) (hupper : p.re < 1 / 2) :
    branchPointSeed p = lambertW 0 (branchPointArgument p) := by
  let U := Metric.ball (0 : ℂ) 1 ∩ ({q : ℂ | 0 < q.re} ∩ {q : ℂ | q.re < 1 / 2})
  have hU : IsOpen U := Metric.isOpen_ball.inter ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const))
  have hC : IsPreconnected U :=
    ((convex_ball (0 : ℂ) 1).inter ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_re_lt (1 / 2)))).isPreconnected
  have hm : p ∈ U := ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hp, hpos, hupper⟩
  refine eqOn_of_eqOn_real_part (f := branchPointSeed)
    (g := fun q => lambertW 0 (branchPointArgument q)) hU hC ?_ ?_ (r := 1 / 4) ?_ ?_ hm
  · intro q hq
    exact analyticAt_branchPointSeed (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1)
      (by rw [abs_of_pos hq.2.1]; exact hq.2.2)
  · intro q hq
    exact analyticAt_branchPointPrincipal hq.2.1.ne'
  · norm_num [U, Metric.mem_ball, dist_zero_right, ← ofReal_div]
  · intro x hx
    have hxp : 0 < x := hx.2.1
    rw [branchPointSeed_ofReal (by simpa only [Metric.mem_ball, dist_zero_right] using hx.1)
      (by rw [abs_of_pos hxp]; exact hx.2.2), ite_eq_left hxp.le]

/-- In the left half of the local disk the seed equals the lower determination. -/
private theorem branchPointSeed_eq_lower {p : ℂ} (hp : ‖p‖ < 1)
    (hlower : -(1 / 2) < p.re) (hneg : p.re < 0) :
    branchPointSeed p = lowerLambertValue (branchPointArgument p) := by
  let U := Metric.ball (0 : ℂ) 1 ∩ ({q : ℂ | -(1 / 2) < q.re} ∩ {q : ℂ | q.re < 0})
  have hU : IsOpen U := Metric.isOpen_ball.inter ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const))
  have hC : IsPreconnected U :=
    ((convex_ball (0 : ℂ) 1).inter ((convex_halfSpace_re_gt (-(1 / 2))).inter
      (convex_halfSpace_re_lt 0))).isPreconnected
  have hm : p ∈ U := ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hp, hlower, hneg⟩
  refine eqOn_of_eqOn_real_part (f := branchPointSeed)
    (g := fun q => lowerLambertValue (branchPointArgument q)) hU hC ?_ ?_ (r := -(1 / 4)) ?_ ?_ hm
  · intro q hq
    exact analyticAt_branchPointSeed (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1)
      (by rw [abs_of_neg hq.2.2]; linarith only [show -(1 / 2 : ℝ) < q.re from hq.2.1])
  · intro q hq
    exact analyticAt_branchPointLower (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1)
      hq.2.2.ne
  · norm_num [U, Metric.mem_ball, dist_zero_right, ← ofReal_div]
  · intro x hx
    have hxn : x < 0 := hx.2.2
    rw [branchPointSeed_ofReal (by simpa only [Metric.mem_ball, dist_zero_right] using hx.1)
      (by rw [abs_of_neg hxn]; linarith only [show -(1 / 2 : ℝ) < x from hx.2.1]),
    ite_eq_right hxn.not_ge]
    have hz : (branchPointArgument (x : ℂ)).im = 0 := by
      simp only [branchPointArgument, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_mul,
        ofReal_im]
    unfold lowerLambertValue
    rw [ite_eq_left (le_of_eq hz.symm)]


-- Glue the two branches using the saddle inverse on their overlaps.

/-- The lift in the quadratic coordinate, with the seed on the imaginary axis. -/
private def branchPointLift (p : ℂ) : ℂ :=
  if 0 < p.re then lambertW 0 (branchPointArgument p)
  else if p.re < 0 then lowerLambertValue (branchPointArgument p)
  else branchPointSeed p

/-- The piecewise lift agrees locally with the analytic seed. -/
private theorem branchPointLift_eq_seed {p : ℂ} (hp : ‖p‖ < 1) (hr : |p.re| < 1 / 2) :
    branchPointLift p = branchPointSeed p := by
  unfold branchPointLift
  rcases lt_trichotomy 0 p.re with h | h | h
  · rw [ite_eq_left h]
    exact (branchPointSeed_eq_principal hp h (by rwa [abs_of_pos h] at hr)).symm
  · simp [← h]
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    exact (branchPointSeed_eq_lower hp (abs_lt.mp hr).1 h).symm

/-- The lift is analytic across the seams between its determinations. -/
private theorem analyticAt_branchPointLift {p : ℂ} (hp : ‖p‖ < 1) :
    AnalyticAt ℂ branchPointLift p := by
  rcases lt_trichotomy 0 p.re with hr | hr | hr
  · refine (analyticAt_branchPointPrincipal hr.ne').congr ?_
    have h : ∀ᶠ q : ℂ in 𝓝 p, 0 < q.re :=
      continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds hr)
    filter_upwards [h] with q hq
    unfold branchPointLift
    rw [ite_eq_left hq]
  · have hAbs : |p.re| < 1 / 2 := by rw [← hr, abs_zero]; norm_num
    refine (analyticAt_branchPointSeed hp hAbs).congr ?_
    have hN : ∀ᶠ q : ℂ in 𝓝 p, ‖q‖ < 1 := continuous_norm.continuousAt.tendsto.eventually
      (Iio_mem_nhds hp)
    have hR : ∀ᶠ q : ℂ in 𝓝 p, |q.re| < 1 / 2 :=
      (continuous_abs.comp continuous_re).continuousAt.tendsto.eventually (Iio_mem_nhds hAbs)
    filter_upwards [hN, hR] with q hq hq'
    exact (branchPointLift_eq_seed hq hq').symm
  · refine (analyticAt_branchPointLower hp hr.ne).congr ?_
    have h : ∀ᶠ q : ℂ in 𝓝 p, q.re < 0 :=
      continuous_re.continuousAt.tendsto.eventually (Iio_mem_nhds hr)
    filter_upwards [h] with q hq
    unfold branchPointLift
    rw [ite_eq_right hq.not_gt, ite_eq_left hq]

/-- The lift solves the Lambert equation throughout its disk. -/
private theorem branchPointLift_mul_exp {p : ℂ} (hp : ‖p‖ < 1) :
    branchPointLift p * cexp (branchPointLift p) = branchPointArgument p := by
  have hn := branchPointArgument_re_neg hp
  rcases lt_trichotomy 0 p.re with h | h | h
  · simp only [branchPointLift, h, ↓reduceIte, lambertW_eq_lambertBranchValue]
    exact lambertBranchValue_mul_exp 0 _ (Or.inr rfl)
  · have hAbs : |p.re| < 1 / 2 := by rw [← h, abs_zero]; norm_num
    rw [branchPointLift_eq_seed hp hAbs]
    exact branchPointSeed_mul_exp hp hAbs
  · simp only [branchPointLift, h.not_gt, h, ↓reduceIte]
    by_cases hz : (branchPointArgument p).im = 0
    · simp only [lowerLambertValue, hz, le_refl, ↓reduceIte, lambertW_eq_lambertBranchValue]
      apply lambertBranchValue_mul_exp _ _
      exact Or.inl fun he => by simp [he] at hn
    · exact lowerLambertValue_mul_exp_of_im_ne_zero hz

/-- The signed saddle parameter vanishes at zero. -/
private theorem saddleParameter_zero : saddleParameter 0 = 0 := by
  simp [saddleParameter]

/-- Compute the derivative of the signed saddle parameter at zero. -/
private theorem saddleParameter_hasDerivAt_zero :
    HasDerivAt saddleParameter (Real.sqrt 2 : ℂ) 0 := by
  have hf := (analyticAt_saddleParameterFactor (p := 0) (by simp)).differentiableAt.hasDerivAt
  have h := (hasDerivAt_id' (0 : ℂ)).mul hf
  have he : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← ofReal_ofNat, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  change HasDerivAt saddleParameter _ 0 at h
  simpa only [zero_pow two_ne_zero, logarithmicSlope_zero, mul_one, one_mul, zero_mul,
    add_zero, he] using h

/-- The lift sends zero to the critical Lambert value `-1`. -/
private theorem branchPointLift_zero : branchPointLift 0 = -1 := by
  rw [branchPointLift_eq_seed (by simp) (by simp), branchPointSeed, saddleParameter_zero,
    neg_zero, DLMF.Confluent.gammaUniformInverseLog_spec.1, exp_zero]

/-- Compute the initial derivative of the analytic lift. -/
private theorem branchPointLift_hasDerivAt_zero :
    HasDerivAt branchPointLift (Real.sqrt 2 : ℂ) 0 := by
  let G := DLMF.Confluent.gammaUniformInverseLog
  have hG := DLMF.Confluent.gammaUniformInverseLog_spec
  have hg : HasDerivAt G 1 0 :=
    (hG.2.2 0 (by simp; positivity)).1.hasDerivAt.congr_deriv hG.2.1
  have hs := saddleParameter_hasDerivAt_zero.neg
  have hg' : HasDerivAt G 1 (-saddleParameter (0 : ℂ)) := by
    simpa only [saddleParameter_zero, neg_zero] using hg
  have hT : HasDerivAt (fun p => G (-saddleParameter p)) (-(Real.sqrt 2 : ℂ)) 0 := by
    have hc := hg'.comp (0 : ℂ) hs
    change HasDerivAt (fun p => G (-saddleParameter p)) (1 * -(Real.sqrt 2 : ℂ)) 0 at hc
    simpa only [one_mul] using hc
  have hB := hT.cexp.neg
  have hB' : HasDerivAt branchPointSeed (Real.sqrt 2 : ℂ) 0 := by
    change HasDerivAt branchPointSeed
      (-(cexp (G (-saddleParameter 0)) * -(Real.sqrt 2 : ℂ))) 0 at hB
    simpa only [G, saddleParameter_zero, neg_zero, hG.1, exp_zero, one_mul, neg_neg] using hB
  refine hB'.congr_of_eventuallyEq ?_
  have hN : ∀ᶠ p : ℂ in 𝓝 0, ‖p‖ < 1 :=
    continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds (by simp))
  have hR : ∀ᶠ p : ℂ in 𝓝 0, |p.re| < 1 / 2 :=
    (continuous_abs.comp continuous_re).continuousAt.tendsto.eventually (Iio_mem_nhds (by simp))
  filter_upwards [hN, hR] with p hp hr
  exact branchPointLift_eq_seed hp hr

/-- Differentiating the implicit Lambert equation gives a local identity for the lift. -/
private theorem branchPointLift_derivative_equation :
    ∀ᶠ p : ℂ in 𝓝 0,
      (1 - p ^ 2) * deriv branchPointLift p * (branchPointLift p + 1) =
        -(2 * p * branchPointLift p) := by
  have hN : ∀ᶠ p : ℂ in 𝓝 0, ‖p‖ < 1 :=
    continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds (by simp))
  filter_upwards [hN] with p hp
  have hW := (analyticAt_branchPointLift hp).differentiableAt.hasDerivAt
  have hh := hW.mul hW.cexp
  have hloc : (fun q => branchPointLift q * cexp (branchPointLift q)) =ᶠ[𝓝 p] branchPointArgument :=
    (continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds hp)).mono
      (fun q hq => branchPointLift_mul_exp hq)
  have he := hh.congr_of_eventuallyEq hloc.symm
  have hArg : HasDerivAt branchPointArgument ((Real.exp (-1) : ℂ) * (2 * p)) p := by
    unfold branchPointArgument
    simpa using (((hasDerivAt_id' p).pow 2).sub_const 1).const_mul (Real.exp (-1) : ℂ)
  have hEq := he.unique hArg
  have hWz := branchPointLift_mul_exp hp
  have hExp := exp_ne_zero (branchPointLift p)
  unfold branchPointArgument at hWz
  apply mul_right_cancel₀ hExp
  calc
    _ = (1 - p ^ 2) *
        (deriv branchPointLift p * cexp (branchPointLift p) +
          branchPointLift p * (cexp (branchPointLift p) * deriv branchPointLift p)) := by ring
    _ = _ := by rw [hEq]; linear_combination (2 * p) * hWz

-- Compare the Taylor convolution from the Lambert equation with the given recurrence.

/-- The Taylor coefficient of order `n` at zero. -/
private def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Differentiation shifts Taylor coefficients by one and multiplies by the new index. -/
private theorem taylorCoeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (deriv f) n = (n + 1 : ℂ) * taylorCoeff f (n + 1) := by
  unfold taylorCoeff
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- Multiplication by the variable shifts the coefficient index up by one. -/
private theorem taylorCoeff_id_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff (fun z => z * f z) (n + 1) = taylorCoeff f n := by
  have h := iteratedDeriv_mul_div_factorial (f := fun z : ℂ => z) (g := f) (x := 0)
    (n + 1) contDiffAt_id hf.contDiffAt
  change taylorCoeff ((fun z : ℂ => z) * f) (n + 1) = _
  unfold taylorCoeff
  rw [h, sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro j _ hj
    simp [iteratedDeriv_fun_id_zero, hj]
  · simp

/-- The constant Taylor coefficient of the lift is minus one. -/
private theorem taylorCoeff_branchPointLift_zero : taylorCoeff branchPointLift 0 = -1 := by
  simp [taylorCoeff, branchPointLift_zero]

/-- Compute the linear Taylor coefficient of the lift. -/
private theorem taylorCoeff_branchPointLift_one :
    taylorCoeff branchPointLift 1 = (Real.sqrt 2 : ℂ) := by
  simp [taylorCoeff, branchPointLift_hasDerivAt_zero.deriv]

/-- The differential identity determines successive Taylor coefficients of the lift. -/
private theorem taylorCoeff_branchPointLift_recurrence (m : ℕ) :
    let a := taylorCoeff branchPointLift
    (m + 3 : ℂ) * a 1 * a (m + 2) = -2 * a (m + 1) +
      (m + 1 : ℂ) / 2 * (∑ k ∈ range m, a (k + 1) * a (m - k)) -
      (m + 3 : ℂ) / 2 * (∑ k ∈ range m, a (k + 2) * a (m + 1 - k)) := by
  let a := taylorCoeff branchPointLift
  let H (z : ℂ) := branchPointLift z + 1
  let Q (z : ℂ) := H z * H z
  have hA := analyticAt_branchPointLift (p := 0) (by simp)
  have hHa : AnalyticAt ℂ H 0 := hA.add analyticAt_const
  have hQa : AnalyticAt ℂ Q 0 := hHa.mul hHa
  have hH (n : ℕ) : taylorCoeff H n = if n = 0 then 0 else a n := by
    unfold taylorCoeff H
    rw [iteratedDeriv_fun_add hA.contDiffAt contDiffAt_const, add_div]
    by_cases hn : n = 0
    · subst n
      simp [branchPointLift_zero]
    · simp [iteratedDeriv_const, hn, a, taylorCoeff]
  have hQ (n : ℕ) : taylorCoeff Q n =
      ∑ k ∈ range (n + 1), (if k = 0 then 0 else a k) * (if n - k = 0 then 0 else a (n - k)) := by
    change taylorCoeff (H * H) n = _
    unfold taylorCoeff
    rw [iteratedDeriv_mul_div_factorial n hHa.contDiffAt hHa.contDiffAt]
    change (∑ k ∈ range (n + 1), taylorCoeff H k * taylorCoeff H (n - k)) = _
    simp_rw [hH]
  have hInside (n : ℕ) :
      taylorCoeff Q (n + 1) = ∑ k ∈ range n, a (k + 1) * a (n - k) := by
    rw [hQ, sum_range_succ, sum_range_succ']
    simp only [Nat.sub_self, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_sub_add_right]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simp [show n - k ≠ 0 by omega]
  have hInside' : taylorCoeff Q (m + 3) =
      2 * a 1 * a (m + 2) + ∑ k ∈ range m, a (k + 2) * a (m + 1 - k) := by
    change taylorCoeff Q ((m + 2) + 1) = _
    rw [hInside (m + 2), sum_range_succ, sum_range_succ']
    simp only [Nat.sub_zero, show m + 2 - (m + 1) = 1 by omega]
    have hMid : (∑ k ∈ range m, a (k + 1 + 1) * a (m + 2 - (k + 1))) =
        ∑ k ∈ range m, a (k + 2) * a (m + 1 - k) := by
      apply sum_congr rfl
      intro k _
      rw [show m + 2 - (k + 1) = m + 1 - k by omega]
    rw [hMid]
    ring
  have hEq : (fun z => deriv Q z - z * (z * deriv Q z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => -4 * (z * branchPointLift z) := by
    filter_upwards [hA.eventually_analyticAt, branchPointLift_derivative_equation] with z hz h
    have hHz : DifferentiableAt ℂ H z := hz.differentiableAt.add_const _
    change deriv (fun v => H v * H v) z - z * (z * deriv (fun v => H v * H v) z) = _
    rw [deriv_fun_mul hHz hHz]
    simp only [H, deriv_add_const]
    linear_combination 2 * h
  have h := congrArg (fun w : ℂ => w / ((m + 2).factorial : ℂ)) (hEq.iteratedDeriv_eq (m + 2))
  have hDerQ : AnalyticAt ℂ (deriv Q) 0 := hQa.deriv
  have hZQ : AnalyticAt ℂ (fun z => z * deriv Q z) 0 := analyticAt_id.mul hDerQ
  have hZZQ : AnalyticAt ℂ (fun z => z * (z * deriv Q z)) 0 := analyticAt_id.mul hZQ
  rw [iteratedDeriv_fun_sub hDerQ.contDiffAt hZZQ.contDiffAt, sub_div,
    iteratedDeriv_const_mul_field, mul_div_assoc] at h
  change taylorCoeff (deriv Q) (m + 2) -
    taylorCoeff (fun z => z * (z * deriv Q z)) (m + 2) =
      -4 * taylorCoeff (fun z => z * branchPointLift z) (m + 2) at h
  rw [taylorCoeff_id_mul hZQ, taylorCoeff_id_mul hDerQ, taylorCoeff_id_mul hA,
    taylorCoeff_deriv, taylorCoeff_deriv, hInside', hInside m] at h
  change (m + 3 : ℂ) * a 1 * a (m + 2) = _
  change ((↑(m + 2) : ℂ) + 1) * (2 * a 1 * a (m + 2) +
      ∑ k ∈ range m, a (k + 2) * a (m + 1 - k)) -
      (m + 1 : ℂ) * (∑ k ∈ range m, a (k + 1) * a (m - k)) = -4 * a (m + 1) at h
  push_cast at h
  linear_combination h / 2

/-- The Lambert coefficients satisfy the recurrence over its valid index range. -/
private theorem lambertD_recurrence_in_range (m : ℕ) :
    let b (k : ℕ) := (lambertD k : ℂ)
    (m + 3 : ℂ) * b 1 * b (m + 2) = -2 * b (m + 1) +
      (m + 1 : ℂ) / 2 * (∑ k ∈ range m, b (k + 1) * b (m - k)) -
      (m + 3 : ℂ) / 2 * (∑ k ∈ range m, b (k + 2) * b (m + 1 - k)) := by
  dsimp only
  have e1 : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), lambertD k * lambertD (m + 1 - k) =
      ∑ k ∈ range m, lambertD (k + 1) * lambertD (m - k) := by
    rw [show Finset.Icc 1 (m + 1 - 1) = Finset.Ico 1 (1 + m) by ext k; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro k _
    rw [add_comm 1 k, show m + 1 - (k + 1) = m - k by omega]
  have e2 : ∑ k ∈ Finset.Icc 1 (m + 1 - 1), lambertD (k + 1) * lambertD (m + 1 - k + 1) =
      ∑ k ∈ range m, lambertD (k + 2) * lambertD (m + 1 - k) := by
    rw [show Finset.Icc 1 (m + 1 - 1) = Finset.Ico 1 (1 + m) by ext k; simp; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro k hk
    have hm := mem_range.mp hk
    rw [show 1 + k + 1 = k + 2 by omega, show m + 1 - (1 + k) + 1 = m + 1 - k by omega]
  have h := lambertD_recurrence (n := m + 1) (by omega)
  rw [e1, e2] at h
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  linear_combination h'

/-- Identify the Taylor coefficients of the lift with the Lambert coefficients. -/
private theorem taylorCoeff_branchPointLift_eq_lambertD (n : ℕ) :
    taylorCoeff branchPointLift n = (lambertD n : ℂ) := by
  let a := taylorCoeff branchPointLift
  let b (k : ℕ) := (lambertD k : ℂ)
  have h0 : a 0 = b 0 := by
    dsimp only [a, b]
    rw [taylorCoeff_branchPointLift_zero, lambertD_initial.1, ofReal_neg, ofReal_one]
  have h1 : a 1 = b 1 := by
    dsimp only [a, b]
    rw [taylorCoeff_branchPointLift_one, lambertD_initial.2.1]
  change a n = b n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    have h := taylorCoeff_branchPointLift_recurrence m
    have hD := lambertD_recurrence_in_range m
    dsimp only at h hD
    change (m + 3 : ℂ) * a 1 * a (m + 2) = _ at h
    change (m + 3 : ℂ) * b 1 * b (m + 2) = _ at hD
    have hS₁ : ∑ k ∈ range m, a (k + 1) * a (m - k) =
        ∑ k ∈ range m, b (k + 1) * b (m - k) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [ih _ (by omega), ih _ (by omega)]
    have hS₂ : ∑ k ∈ range m, a (k + 2) * a (m + 1 - k) =
        ∑ k ∈ range m, b (k + 2) * b (m + 1 - k) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [ih _ (by omega), ih _ (by omega)]
    change (m + 3 : ℂ) * a 1 * a (m + 2) = -2 * a (m + 1) +
      (m + 1 : ℂ) / 2 * (∑ k ∈ range m, a (k + 1) * a (m - k)) -
      (m + 3 : ℂ) / 2 * (∑ k ∈ range m, a (k + 2) * a (m + 1 - k)) at h
    rw [hS₁, hS₂, ih (m + 1) (by omega), h1, ← hD] at h
    apply mul_left_cancel₀ _ h
    have hb1 : b 1 ≠ 0 := by
      dsimp only [b]
      rw [lambertD_initial.2.1]
      exact ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (by exact_mod_cast (show m + 3 ≠ 0 by omega)) hb1

/-- Sum the Taylor series of the lift inside the convergence disk. -/
private theorem branchPointLift_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => (lambertD n : ℂ) * p ^ n) (branchPointLift p) := by
  have ha : DifferentiableOn ℂ branchPointLift (Metric.ball 0 1) := by
    intro q hq
    have hq' : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
    exact (analyticAt_branchPointLift hq').differentiableAt.differentiableWithinAt
  have h := Complex.hasSum_taylorSeries_on_ball ha
    (show p ∈ Metric.ball (0 : ℂ) 1 by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  refine h.congr_fun fun n => ?_
  rw [← taylorCoeff_branchPointLift_eq_lambertD, taylorCoeff]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

-- Recover the three series by the two choices of square root.

/-- The principal square root of `1+ez`. -/
private def branchPointRoot (z : ℂ) : ℂ :=
  ((Real.exp 1 : ℂ) * z + 1) ^ (1 / 2 : ℂ)

/-- Powers of the chosen square root agree with the corresponding principal half powers. -/
private theorem branchPointRoot_pow (z : ℂ) (n : ℕ) :
    branchPointRoot z ^ n = ((Real.exp 1 : ℂ) * z + 1) ^ ((n : ℂ) / 2) := by
  unfold branchPointRoot
  rw [← cpow_mul_nat]
  congr 1
  ring

/-- The root lies in the lift disk and inverts the quadratic argument. -/
private theorem branchPointRoot_spec {z : ℂ} (hz : ‖(Real.exp 1 : ℂ) * z + 1‖ < 1)
    (harg : |(z + (Real.exp (-1) : ℂ)).arg| < π) :
    ‖branchPointRoot z‖ < 1 ∧ branchPointArgument (branchPointRoot z) = z ∧
      (branchPointRoot z = 0 ∨ 0 < (branchPointRoot z).re) := by
  let q := (Real.exp 1 : ℂ) * z + 1
  let p := branchPointRoot z
  have hp : p ^ 2 = q := by
    exact (branchPointRoot_pow z 2).trans (by
      rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, cpow_one])
  have he : (Real.exp (-1) : ℂ) * (Real.exp 1 : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  have hpn : ‖p‖ < 1 := by
    have hh := congrArg norm hp
    rw [norm_pow] at hh
    by_contra h
    have h' := mul_le_mul (le_of_not_gt h) (le_of_not_gt h) (by norm_num) (norm_nonneg p)
    change ‖q‖ < 1 at hz
    nlinarith
  have hz' : branchPointArgument p = z := by
    rw [branchPointArgument, hp]
    dsimp only [q]
    rw [add_sub_cancel_right, ← mul_assoc, he, one_mul]
  refine ⟨hpn, hz', ?_⟩
  rcases eq_or_ne q 0 with hq | hq
  · left
    by_contra hp0
    exact pow_ne_zero 2 hp0 (hp.trans hq)
  · right
    have heq : q = (Real.exp 1 : ℂ) * (z + (Real.exp (-1) : ℂ)) := by
      unfold q
      rw [mul_add, mul_comm _ (Real.exp (-1) : ℂ), he]
    have hArg : |q.arg| < π := by rwa [heq, arg_real_mul _ (Real.exp_pos 1)]
    have hi : (log q * (1 / 2 : ℂ)).im = q.arg / 2 := by
      norm_num [mul_im, log_im]
      ring
    change 0 < (q ^ (1 / 2 : ℂ)).re
    rw [cpow_def_of_ne_zero hq, exp_re, hi]
    have h := abs_lt.mp hArg
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- The principal and lower determinations coincide at the branch point. -/
private theorem lambertValues_at_branchPoint :
    lambertW 0 (branchPointArgument 0) = -1 ∧
      lambertW (-1) (branchPointArgument 0) = -1 ∧
      lambertWLower 1 (branchPointArgument 0) = -1 := by
  have hZ : branchPointArgument 0 = ((-1 : ℝ) : ℂ) * (Real.exp (-1) : ℂ) := by
    simp [branchPointArgument]
  have hzero : lambertW 0 (branchPointArgument 0) = -1 := by
    rw [hZ]
    simpa only [ofReal_neg, ofReal_one] using lambertW_exp_inverse (x := -1) le_rfl
  have hneg : lambertW (-1) (branchPointArgument 0) = -1 := by
    rw [hZ, lambertW_eq_lambertBranchValue, ← ofReal_mul]
    simpa only [ofReal_neg, ofReal_one] using
      lambertBranchValue_neg_one_mul_exp (x := -1) le_rfl
  refine ⟨hzero, hneg, ?_⟩
  have hC : conj (branchPointArgument 0) = branchPointArgument 0 := by
    rw [hZ]
    simp only [map_mul, conj_ofReal]
  change conj (lambertW (-1) (conj (branchPointArgument 0))) = -1
  rw [hC, hneg]
  simp

/-- Principal Puiseux series with the exact disk and branch exclusion. -/
@[dlmf 4.13.E9_1]
theorem lambertW_puiseux_hasSum {z : ℂ} (hz : ‖(Real.exp 1 : ℂ) * z + 1‖ < 1)
    (harg : |(z + (Real.exp (-1) : ℂ)).arg| < Real.pi) :
    HasSum (fun n : ℕ => (lambertD n : ℂ) * ((Real.exp 1 : ℂ) * z + 1) ^ ((n : ℂ) / 2))
      (lambertW 0 z) := by
  obtain ⟨hN, hZ, hP⟩ := branchPointRoot_spec hz harg
  have hV : branchPointLift (branchPointRoot z) = lambertW 0 z := by
    rcases hP with hP | hP
    · rw [hP] at hZ ⊢
      rw [← hZ, branchPointLift_zero, lambertValues_at_branchPoint.1]
    · rw [branchPointLift, ite_eq_left hP, hZ]
  simpa only [branchPointRoot_pow, hV] using branchPointLift_hasSum hN

/-- The negative root selects the lower Lambert branch. -/
private theorem branchPointLift_neg_root_eq_lower {z : ℂ}
    (hz : ‖(Real.exp 1 : ℂ) * z + 1‖ < 1) (harg : |(z + (Real.exp (-1) : ℂ)).arg| < π)
    (him : 0 ≤ z.im) :
    branchPointLift (-branchPointRoot z) = lambertW (-1) z := by
  obtain ⟨_, hZ, hP⟩ := branchPointRoot_spec hz harg
  rcases hP with hP | hP
  · rw [hP, neg_zero] at ⊢
    rw [hP] at hZ
    rw [← hZ, branchPointLift_zero, lambertValues_at_branchPoint.2.1]
  · have hre : (-branchPointRoot z).re < 0 := by simpa only [neg_re] using neg_lt_zero.mpr hP
    have hZn : branchPointArgument (-branchPointRoot z) = z := by
      simpa only [branchPointArgument, neg_sq] using hZ
    rw [branchPointLift, ite_eq_right hre.not_gt, ite_eq_left hre, hZn]
    exact ite_eq_left him

/-- Puiseux expansion of the decreasing real branch continued into the upper half-plane.
Together with its nonzero first coefficient this records its square-root branch point. -/
@[dlmf 4.13.E9_1]
theorem lambertW_minus_one_puiseux_hasSum {z : ℂ}
    (hz : ‖(Real.exp 1 : ℂ) * z + 1‖ < 1)
    (harg : |(z + (Real.exp (-1) : ℂ)).arg| < Real.pi) (him : 0 ≤ z.im) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * lambertD n *
      ((Real.exp 1 : ℂ) * z + 1) ^ ((n : ℂ) / 2)) (lambertW (-1) z) := by
  have hN := (branchPointRoot_spec hz harg).1
  have h := branchPointLift_hasSum (p := -branchPointRoot z) (by simpa only [norm_neg] using hN)
  rw [branchPointLift_neg_root_eq_lower hz harg him] at h
  refine h.congr_fun fun n => ?_
  rw [neg_pow (branchPointRoot z), branchPointRoot_pow]
  ring

/-- Lower-side counterpart of the real-branch Puiseux expansion. -/
@[dlmf 4.13.E9_1]
theorem lambertW_one_lower_puiseux_hasSum {z : ℂ}
    (hz : ‖(Real.exp 1 : ℂ) * z + 1‖ < 1)
    (harg : |(z + (Real.exp (-1) : ℂ)).arg| < Real.pi) (him : z.im ≤ 0) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * lambertD n *
      ((Real.exp 1 : ℂ) * z + 1) ^ ((n : ℂ) / 2)) (lambertWLower 1 z) := by
  obtain ⟨hN, hZ, hP⟩ := branchPointRoot_spec hz harg
  have hV : branchPointLift (-branchPointRoot z) = lambertWLower 1 z := by
    rcases hP with hP | hP
    · rw [hP, neg_zero] at ⊢
      rw [hP] at hZ
      rw [← hZ, branchPointLift_zero, lambertValues_at_branchPoint.2.2]
    · have hre : (-branchPointRoot z).re < 0 := by simpa only [neg_re] using neg_lt_zero.mpr hP
      have hZn : branchPointArgument (-branchPointRoot z) = z := by
        simpa only [branchPointArgument, neg_sq] using hZ
      rw [branchPointLift, ite_eq_right hre.not_gt, ite_eq_left hre, hZn]
      unfold lowerLambertValue
      rcases him.lt_or_eq with him | him
      · rw [ite_eq_right him.not_ge]
      · rw [ite_eq_left him.symm.le]
        have hc := branchPointArgument_off_cut hP.ne'
        rw [hZ] at hc
        have hr : -Real.exp (-1) < z.re := hc.resolve_right (by simp [him])
        have hn : z.re < 0 := by
          have h := branchPointArgument_re_neg (p := branchPointRoot z) hN
          rwa [hZ] at h
        have hreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
        simpa only [← hreal] using
          (lambertW_real_two_solutions.2.2 z.re ⟨hr, hn⟩).2.2.2.2.1.symm
  have h := branchPointLift_hasSum (p := -branchPointRoot z) (by simpa only [norm_neg] using hN)
  rw [hV] at h
  refine h.congr_fun fun n => ?_
  rw [neg_pow (branchPointRoot z), branchPointRoot_pow]
  ring

end DLMF.Elementary
