/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
import DLMF.GeneralizedHypergeometric.GHATools
import DLMFMathlib.Analysis.Complex.BivariateDerivatives
import DLMFMathlib.Analysis.Complex.BivariateSeries
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import TauCeti.Topology.LocallyConstant.Preconnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Appell series and their differential equations (DLMF §§16.13–16.14)

Convergence and analyticity of the Appell double series, coefficient recurrences, and the
partial differential equations of the Appell functions.

## Main results

* `hasSum_appellF1`, `analytic_appellF1`, `appellF1_zero`: convergence, analyticity and value at the
  origin of `F₁`, DLMF 16.13.1; likewise for `F₂`, `F₃`, `F₄` (16.13.2–16.13.4).
* `appell_generic_nonseparable`: generic Appell functions are not products of one-variable
  functions (DLMF §16.13).
* `appellF1_pde`, `appellF2_pde`, `appellF3_pde`, `appellF4_pde`: the systems DLMF 16.14.1–16.14.4.

## Implementation notes

The non-product witnesses use the mixed-coefficient obstruction
`Complex.not_exists_mul_analyticAt_of_coeff_ne`. The Appell PDEs use the Cauchy-estimate and
coefficient-recurrence framework of `DLMFMathlib.Analysis.Complex.BivariateDerivatives`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat Interval

namespace DLMF.Hypergeometric

/-- A bivariate power series at zero has only its constant term. -/
theorem appell_tsum_zero (c : ℕ × ℕ→ℂ) :
    (∑' p : ℕ × ℕ,c p*0^p.1*0^p.2)=c (0,0) := by
  rw [tsum_eq_single (0,0)]
  · simp
  · rintro ⟨m,n⟩ hp
    by_cases hm : m=0
    · subst m
      have hn : n≠0 := fun hn => hp (by simp [hn])
      simp [hn]
    · simp [hm]

/-- Subexponential bound for the F1 coefficients. -/
private lemma exists_norm_appellF1Coeff_le (a b b' c : ℂ) (hc : AppellRegular c)
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖appellF1Coeff a b b' c q.1 q.2‖ ≤ C * σ ^ (q.1 + q.2) := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 2
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_norm_pochhammer a c hc hτ
  obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_factorial b hτ
  obtain ⟨C3, hC3, h3⟩ := norm_pochhammer_le_mul_factorial b' hτ
  refine ⟨C1 * C2 * C3, fun ⟨m, n⟩ => ?_⟩
  have hcN : 0 < ‖pochhammer c (m + n)‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc _)
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hτ0 : 0 ≤ τ := by linarith
  simp only [appellF1Coeff, norm_div, norm_mul, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc ‖pochhammer a (m + n)‖ * ‖pochhammer b m‖ * ‖pochhammer b' n‖
      ≤ (C1 * τ ^ (m + n) * ‖pochhammer c (m + n)‖) * (C2 * τ ^ m * m !) * (C3 * τ ^ n * n !) := by
        gcongr
        exacts [h1 _, h2 _, h3 _]
    _ = C1 * C2 * C3 * (τ ^ 2) ^ (m + n) * (‖pochhammer c (m + n)‖ * (m ! * n !)) := by ring
    _ ≤ C1 * C2 * C3 * σ ^ (m + n) * (‖pochhammer c (m + n)‖ * (m ! * n !)) := by
        gcongr

/-- Binomially weighted subexponential bound for the F2 coefficients. -/
private lemma exists_norm_appellF2Coeff_le (a b b' c c' : ℂ) (hc : AppellRegular c)
    (hc' : AppellRegular c')
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖appellF2Coeff a b b' c c' q.1 q.2‖ ≤
      C * σ ^ (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℝ) := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 2
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_factorial a hτ
  obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_norm_pochhammer b c hc hτ
  obtain ⟨C3, hC3, h3⟩ := norm_pochhammer_le_mul_norm_pochhammer b' c' hc' hτ
  refine ⟨C1 * C2 * C3, fun ⟨m, n⟩ => ?_⟩
  have hcm : 0 < ‖pochhammer c m‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc _)
  have hcn : 0 < ‖pochhammer c' n‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc' _)
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hτ0 : 0 ≤ τ := by linarith
  have hfac : ((m + n) ! : ℝ) = ((m + n).choose m : ℝ) * m ! * n ! := by
    have := Nat.add_choose_mul_factorial_mul_factorial m n
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this.symm
  simp only [appellF2Coeff, norm_div, norm_mul, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc ‖pochhammer a (m + n)‖ * ‖pochhammer b m‖ * ‖pochhammer b' n‖
      ≤ (C1 * τ ^ (m + n) * (m + n) !) * (C2 * τ ^ m * ‖pochhammer c m‖) *
          (C3 * τ ^ n * ‖pochhammer c' n‖) := by
        gcongr
        exacts [h1 _, h2 _, h3 _]
    _ = C1 * C2 * C3 * (τ ^ 2) ^ (m + n) * ((m + n).choose m : ℝ) *
          (‖pochhammer c m‖ * ‖pochhammer c' n‖ * (m ! * n !)) := by rw [hfac]; ring
    _ ≤ C1 * C2 * C3 * σ ^ (m + n) * ((m + n).choose m : ℝ) *
          (‖pochhammer c m‖ * ‖pochhammer c' n‖ * (m ! * n !)) := by
        gcongr

/-- Subexponential bound for the F3 coefficients. -/
private lemma exists_norm_appellF3Coeff_le (a a' b b' c : ℂ) (hc : AppellRegular c)
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖appellF3Coeff a a' b b' c q.1 q.2‖ ≤ C * σ ^ (q.1 + q.2) := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 3
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_factorial a hτ
  obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_factorial a' hτ
  obtain ⟨C3, hC3, h3⟩ := norm_pochhammer_le_mul_factorial b hτ
  obtain ⟨C4, hC4, h4⟩ := norm_pochhammer_le_mul_factorial b' hτ
  obtain ⟨C5, hC5, h5⟩ := factorial_le_mul_norm_pochhammer c hc hτ
  refine ⟨C1 * C2 * C3 * C4 * C5, fun ⟨m, n⟩ => ?_⟩
  have hcN : 0 < ‖pochhammer c (m + n)‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc _)
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hτ0 : 0 ≤ τ := by linarith
  have hfac : (m ! : ℝ) * n ! ≤ (m + n) ! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  have h6 : (m ! : ℝ) * n ! ≤ C5 * τ ^ (m + n) * ‖pochhammer c (m + n)‖ := hfac.trans (h5 _)
  simp only [appellF3Coeff, norm_div, norm_mul, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc ‖pochhammer a m‖ * ‖pochhammer a' n‖ * ‖pochhammer b m‖ * ‖pochhammer b' n‖
      ≤ (C1 * τ ^ m * m !) * (C2 * τ ^ n * n !) * (C3 * τ ^ m * m !) * (C4 * τ ^ n * n !) := by
        gcongr
        exacts [h1 _, h2 _, h3 _, h4 _]
    _ = C1 * C2 * C3 * C4 * (τ ^ 2) ^ (m + n) * (m ! * n !) * (m ! * n !) := by ring
    _ ≤ C1 * C2 * C3 * C4 * (τ ^ 2) ^ (m + n) * (C5 * τ ^ (m + n) * ‖pochhammer c (m + n)‖) *
          (m ! * n !) := by gcongr
    _ = C1 * C2 * C3 * C4 * C5 * (τ ^ 3) ^ (m + n) *
        (‖pochhammer c (m + n)‖ * (m ! * n !)) := by ring
    _ ≤ C1 * C2 * C3 * C4 * C5 * σ ^ (m + n) * (‖pochhammer c (m + n)‖ * (m ! * n !)) := by
        gcongr

/-- Squared-binomial subexponential bound for the F4 coefficients. -/
lemma exists_norm_appellF4Coeff_le (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c')
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ q : ℕ × ℕ, ‖appellF4Coeff a b c c' q.1 q.2‖ ≤
      C * σ ^ (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℝ) ^ 2 := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_one_lt_pow_le hσ 3
  obtain ⟨C1, hC1, h1⟩ := norm_pochhammer_le_mul_factorial a hτ
  obtain ⟨C2, hC2, h2⟩ := norm_pochhammer_le_mul_factorial b hτ
  obtain ⟨C3, hC3, h3⟩ := factorial_le_mul_norm_pochhammer c hc hτ
  obtain ⟨C4, hC4, h4⟩ := factorial_le_mul_norm_pochhammer c' hc' hτ
  refine ⟨C1 * C2 * C3 * C4, fun ⟨m, n⟩ => ?_⟩
  have hcm : 0 < ‖pochhammer c m‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc _)
  have hcn : 0 < ‖pochhammer c' n‖ := norm_pos_iff.mpr (pochhammer_ne_zero_of_not_neg_nat hc' _)
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hτ0 : 0 ≤ τ := by linarith
  have hfac : ((m + n) ! : ℝ) = ((m + n).choose m : ℝ) * m ! * n ! := by
    have := Nat.add_choose_mul_factorial_mul_factorial m n
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this.symm
  simp only [appellF4Coeff, norm_div, norm_mul, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc ‖pochhammer a (m + n)‖ * ‖pochhammer b (m + n)‖
      ≤ (C1 * τ ^ (m + n) * (m + n) !) * (C2 * τ ^ (m + n) * (m + n) !) := by
        gcongr
        exacts [h1 _, h2 _]
    _ = C1 * C2 * (τ ^ 2) ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 * (m ! * n !) *
          (m ! * n !) := by rw [hfac]; ring
    _ ≤ C1 * C2 * (τ ^ 2) ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 * (m ! * n !) *
          ((C3 * τ ^ m * ‖pochhammer c m‖) * (C4 * τ ^ n * ‖pochhammer c' n‖)) := by
        gcongr
        exacts [h3 _, h4 _]
    _ = C1 * C2 * C3 * C4 * (τ ^ 3) ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 *
          (‖pochhammer c m‖ * ‖pochhammer c' n‖ * (m ! * n !)) := by ring
    _ ≤ C1 * C2 * C3 * C4 * σ ^ (m + n) * ((m + n).choose m : ℝ) ^ 2 *
          (‖pochhammer c m‖ * ‖pochhammer c' n‖ * (m ! * n !)) := by
        gcongr

/-- The double series of `F1`, DLMF 16.13.1, converges to `appellF1` on the bidisk
`‖x‖ < 1, ‖y‖ < 1`, for `c` not a non-positive integer. -/
@[dlmf 16.13.E1]
theorem hasSum_appellF1 (a b b' c : ℂ) (hc : AppellRegular c) {x y : ℂ} (hxy : (x,y)∈appellBidisc) :
    HasSum (fun p : ℕ × ℕ => appellF1Coeff a b b' c p.1 p.2*x^p.1*y^p.2)
        (appellF1 a b b' c x y) := by
  exact (hasSum_and_analyticOnNhd_doubleSeries
      (fun q => appellF1Coeff a b b' c q.1 q.2) appellBidisc
    (fun _ hp => exists_summable_doubleSeries_of_bidisc _
        (fun _ hσ => exists_norm_appellF1Coeff_le a b b' c hc hσ)
      hp.1 hp.2)).1 (x, y) hxy

/-- `F1` is jointly analytic on the bidisk `‖x‖ < 1, ‖y‖ < 1` for `c` not a non-positive integer
(DLMF §16.13). -/
@[dlmf 16.13]
theorem analytic_appellF1 (a b b' c : ℂ) (hc : AppellRegular c) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF1 a b b' c p.1 p.2) appellBidisc := by
  exact (hasSum_and_analyticOnNhd_doubleSeries
      (fun q => appellF1Coeff a b b' c q.1 q.2) appellBidisc
    (fun _ hp => exists_summable_doubleSeries_of_bidisc _
        (fun _ hσ => exists_norm_appellF1Coeff_le a b b' c hc hσ)
      hp.1 hp.2)).2

/-- The double series of `F2`, DLMF 16.13.2, converges to `appellF2` on `‖x‖ + ‖y‖ < 1`, for `c` and
`c'` not non-positive integers. -/
@[dlmf 16.13.E2]
theorem hasSum_appellF2 (a b b' c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') {x y : ℂ}
    (hxy : (x, y)∈appellDiamond) :
    HasSum (fun p : ℕ × ℕ => appellF2Coeff a b b' c c' p.1 p.2*x^p.1*y^p.2)
        (appellF2 a b b' c c' x y) := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF2Coeff a b b' c c' q.1 q.2)
    appellDiamond (fun _ hp => exists_summable_doubleSeries_of_diamond _
      (fun _ hσ => exists_norm_appellF2Coeff_le a b b' c c' hc hc' hσ) hp)).1 (x, y) hxy

/-- `F2` is jointly analytic on `‖x‖ + ‖y‖ < 1` for `c` and `c'` not non-positive integers
(DLMF §16.13). -/
@[dlmf 16.13]
theorem analytic_appellF2 (a b b' c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF2 a b b' c c' p.1 p.2) appellDiamond := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF2Coeff a b b' c c' q.1 q.2)
    appellDiamond (fun _ hp => exists_summable_doubleSeries_of_diamond _
      (fun _ hσ => exists_norm_appellF2Coeff_le a b b' c c' hc hc' hσ) hp)).2

/-- The double series of `F3`, DLMF 16.13.3, converges to `appellF3` on the bidisk
`‖x‖ < 1, ‖y‖ < 1`, for `c` not a non-positive integer. -/
@[dlmf 16.13.E3]
theorem hasSum_appellF3 (a a' b b' c : ℂ) (hc : AppellRegular c) {x y : ℂ}
    (hxy : (x, y)∈appellBidisc) :
    HasSum (fun p : ℕ × ℕ => appellF3Coeff a a' b b' c p.1 p.2*x^p.1*y^p.2)
        (appellF3 a a' b b' c x y) := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF3Coeff a a' b b' c q.1 q.2)
    appellBidisc (fun _ hp => exists_summable_doubleSeries_of_bidisc _
      (fun _ hσ => exists_norm_appellF3Coeff_le a a' b b' c hc hσ) hp.1 hp.2)).1 (x, y) hxy

/-- `F3` is jointly analytic on the bidisk `‖x‖ < 1, ‖y‖ < 1` for `c` not a non-positive integer
(DLMF §16.13). -/
@[dlmf 16.13]
theorem analytic_appellF3 (a a' b b' c : ℂ) (hc : AppellRegular c) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF3 a a' b b' c p.1 p.2) appellBidisc := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF3Coeff a a' b b' c q.1 q.2)
    appellBidisc (fun _ hp => exists_summable_doubleSeries_of_bidisc _
      (fun _ hσ => exists_norm_appellF3Coeff_le a a' b b' c hc hσ) hp.1 hp.2)).2

/-- The double series of `F4`, DLMF 16.13.4, converges to `appellF4` on `√‖x‖ + √‖y‖ < 1`, for `c`
and
`c'` not non-positive integers. -/
@[dlmf 16.13.E4]
theorem hasSum_appellF4 (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') {x y : ℂ}
    (hxy : (x, y)∈appellF4Domain) :
    HasSum (fun p : ℕ × ℕ => appellF4Coeff a b c c' p.1 p.2*x^p.1*y^p.2)
        (appellF4 a b c c' x y) := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF4Coeff a b c c' q.1 q.2)
    appellF4Domain (fun _ hp => exists_summable_doubleSeries_of_sqrt_add_sqrt _
      (fun _ hσ => exists_norm_appellF4Coeff_le a b c c' hc hc' hσ) hp)).1 (x, y) hxy

/-- `F4` is jointly analytic on `√‖x‖ + √‖y‖ < 1` for `c` and `c'` not non-positive integers
(DLMF §16.13). -/
@[dlmf 16.13]
theorem analytic_appellF4 (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF4 a b c c' p.1 p.2) appellF4Domain := by
  exact (hasSum_and_analyticOnNhd_doubleSeries (fun q => appellF4Coeff a b c c' q.1 q.2)
    appellF4Domain (fun _ hp => exists_summable_doubleSeries_of_sqrt_add_sqrt _
      (fun _ hσ => exists_norm_appellF4Coeff_le a b c c' hc hc' hσ) hp)).2

/-- `F1(a; b, b'; c; 0, 0) = 1` (DLMF 16.13.1). -/
@[dlmf 16.13.E1]
theorem appellF1_zero (a b b' c : ℂ) : appellF1 a b b' c 0 0=1 := by
  rw [appellF1,appell_tsum_zero]; simp [appellF1Coeff,pochhammer_zero]

/-- `F2(a; b, b'; c, c'; 0, 0) = 1` (DLMF 16.13.2). -/
@[dlmf 16.13.E2]
theorem appellF2_zero (a b b' c c' : ℂ) : appellF2 a b b' c c' 0 0=1 := by
  rw [appellF2,appell_tsum_zero]; simp [appellF2Coeff,pochhammer_zero]

/-- `F3(a, a'; b, b'; c; 0, 0) = 1` (DLMF 16.13.3). -/
@[dlmf 16.13.E3]
theorem appellF3_zero (a a' b b' c : ℂ) : appellF3 a a' b b' c 0 0=1 := by
  rw [appellF3,appell_tsum_zero]; simp [appellF3Coeff,pochhammer_zero]

/-- Positive natural denominator parameters avoid every nonpositive integer. -/
private lemma appellRegular_natCast {n : ℕ} (hn : 0 < n) : AppellRegular (n : ℂ) := by
  intro m hm
  have he := congrArg Complex.re hm
  simp only [natCast_re, neg_re] at he
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Concrete parameter witnesses make the prose non-product claim mathematically precise. -/
@[dlmf 16.13]
theorem appell_generic_nonseparable :
    (¬∃ f g : ℂ→ℂ,AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
      (fun p : ℂ × ℂ => appellF1 1 1 1 2 p.1 p.2)=ᶠ[𝓝 (0,0)] (fun p => f p.1*g p.2)) ∧
    (¬∃ f g : ℂ→ℂ,AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
      (fun p : ℂ × ℂ => appellF2 1 1 1 1 1 p.1 p.2)=ᶠ[𝓝 (0,0)] (fun p => f p.1*g p.2)) ∧
    (¬∃ f g : ℂ→ℂ,AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
      (fun p : ℂ × ℂ => appellF3 1 1 1 1 2 p.1 p.2)=ᶠ[𝓝 (0,0)] (fun p => f p.1*g p.2)) ∧
    (¬∃ f g : ℂ→ℂ,AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
      (fun p : ℂ × ℂ => appellF4 1 1 1 1 p.1 p.2)=ᶠ[𝓝 (0,0)] (fun p => f p.1*g p.2)) := by
  have h1 : AppellRegular 1 := by
    simpa using appellRegular_natCast (n := 1) (by norm_num)
  have h2 : AppellRegular 2 := by
    simpa using appellRegular_natCast (n := 2) (by norm_num)
  unfold appellF1 appellF2 appellF3 appellF4
  refine ⟨Complex.not_exists_mul_analyticAt_of_coeff_ne ?_ ?_,
    Complex.not_exists_mul_analyticAt_of_coeff_ne ?_ ?_,
    Complex.not_exists_mul_analyticAt_of_coeff_ne ?_ ?_,
    Complex.not_exists_mul_analyticAt_of_coeff_ne ?_ ?_⟩
  · simpa only [norm_zero] using exists_summable_doubleSeries_of_bidisc _
      (fun _ hσ => exists_norm_appellF1Coeff_le 1 1 1 2 h2 hσ)
      (x := 0) (y := 0) (by norm_num) (by norm_num)
  · norm_num [appellF1Coeff, pochhammer_succ, pochhammer_zero, Nat.factorial]
  · simpa only [norm_zero] using exists_summable_doubleSeries_of_diamond _
      (fun _ hσ => exists_norm_appellF2Coeff_le 1 1 1 1 1 h1
        h1 hσ) (x := 0) (y := 0) (by norm_num)
  · norm_num [appellF2Coeff, pochhammer_succ, pochhammer_zero, Nat.factorial]
  · simpa only [norm_zero] using exists_summable_doubleSeries_of_bidisc _
      (fun _ hσ => exists_norm_appellF3Coeff_le 1 1 1 1 2 h2 hσ)
      (x := 0) (y := 0) (by norm_num) (by norm_num)
  · norm_num [appellF3Coeff, pochhammer_succ, pochhammer_zero, Nat.factorial]
  · simpa only [norm_zero] using exists_summable_doubleSeries_of_sqrt_add_sqrt _
      (fun _ hσ => exists_norm_appellF4Coeff_le 1 1 1 1 h1
        h1 hσ) (x := 0) (y := 0) (by norm_num)
  · norm_num [appellF4Coeff, pochhammer_succ, pochhammer_zero, Nat.factorial]

/-- The first-index Appell F1 coefficient recurrence, with its denominator cleared. -/
lemma appellF1Coeff_recurrence_left (a b b' c : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (m + 1 : ℂ) * (m + n + c) * appellF1Coeff a b b' c (m + 1) n =
      (m + n + a) * (m + b) * appellF1Coeff a b b' c m n := by
  have hp := pochhammer_ne_zero_of_not_neg_nat hc (m + n)
  have hc0 : c + ((m + n:ℕ):ℂ) ≠ 0 := by
    intro he
    exact hc (m + n) (by linear_combination he)
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  simp only [Nat.cast_add] at hc0
  unfold appellF1Coeff
  rw [show m + 1 + n=m + n + 1 by omega]
  simp only [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Exchanging the separate upper parameters exchanges the F1 coefficient indices. -/
lemma appellF1Coeff_swap (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n = appellF1Coeff a b' b c n m := by
  simp only [appellF1Coeff, Nat.add_comm m n, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The second-index Appell F1 coefficient recurrence follows by exchanging the two variables. -/
lemma appellF1Coeff_recurrence_right (a b b' c : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (n + 1 : ℂ) * (n + m + c) * appellF1Coeff a b b' c m (n + 1) =
      (n + m + a) * (n + b') * appellF1Coeff a b b' c m n := by
  have h := appellF1Coeff_recurrence_left a b' b c hc n m
  rw [appellF1Coeff_swap a b' b c (n + 1) m, appellF1Coeff_swap a b' b c n m] at h
  exact h

/-- The first-index Appell F2 coefficient recurrence, with its denominator cleared. -/
lemma appellF2Coeff_recurrence_left (a b b' c c' : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (m + 1 : ℂ) * (m + c) * appellF2Coeff a b b' c c' (m + 1) n =
      (m + n + a) * (m + b) * appellF2Coeff a b b' c c' m n := by
  have hp := pochhammer_ne_zero_of_not_neg_nat hc m
  have hc0 : c + (m : ℂ) ≠ 0 := by intro he; exact hc m (by linear_combination he)
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  unfold appellF2Coeff
  rw [show m + 1 + n=m + n + 1 by omega]
  simp only [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Exchanging the separate upper and lower parameter pairs exchanges the F2 indices. -/
lemma appellF2Coeff_swap (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n = appellF2Coeff a b' b c' c n m := by
  simp only [appellF2Coeff, Nat.add_comm m n, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The second-index Appell F2 coefficient recurrence follows by exchanging the two variables. -/
lemma appellF2Coeff_recurrence_right (a b b' c c' : ℂ) (hc' : AppellRegular c') (m n : ℕ) :
    (n + 1 : ℂ) * (n + c') * appellF2Coeff a b b' c c' m (n + 1) =
      (n + m + a) * (n + b') * appellF2Coeff a b b' c c' m n := by
  have h := appellF2Coeff_recurrence_left a b' b c' c hc' n m
  rw [appellF2Coeff_swap a b' b c' c (n + 1) m, appellF2Coeff_swap a b' b c' c n m] at h
  exact h

/-- The first-index Appell F3 coefficient recurrence, with its denominator cleared. -/
lemma appellF3Coeff_recurrence_left (a a' b b' c : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (m + 1 : ℂ) * (m + n + c) * appellF3Coeff a a' b b' c (m + 1) n =
      (m + a) * (m + b) * appellF3Coeff a a' b b' c m n := by
  have hp := pochhammer_ne_zero_of_not_neg_nat hc (m + n)
  have hc0 : c + ((m + n:ℕ):ℂ) ≠ 0 := by
    intro he
    exact hc (m + n) (by linear_combination he)
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  simp only [Nat.cast_add] at hc0
  unfold appellF3Coeff
  rw [show m + 1 + n=m + n + 1 by omega]
  simp only [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The two pairs of F3 upper parameters follow their corresponding coefficient indices. -/
lemma appellF3Coeff_swap (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff a' a b' b c n m := by
  simp only [appellF3Coeff, Nat.add_comm m n, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The second-index Appell F3 coefficient recurrence follows by exchanging the two variables. -/
lemma appellF3Coeff_recurrence_right (a a' b b' c : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (n + 1 : ℂ) * (n + m + c) * appellF3Coeff a a' b b' c m (n + 1) =
      (n + a') * (n + b') * appellF3Coeff a a' b b' c m n := by
  have h := appellF3Coeff_recurrence_left a' a b' b c hc n m
  rw [appellF3Coeff_swap a' a b' b c (n + 1) m, appellF3Coeff_swap a' a b' b c n m] at h
  exact h

/-- The first-index Appell F4 coefficient recurrence, with its denominator cleared. -/
lemma appellF4Coeff_recurrence_left (a b c c' : ℂ) (hc : AppellRegular c) (m n : ℕ) :
    (m + 1 : ℂ) * (m + c) * appellF4Coeff a b c c' (m + 1) n =
      (m + n + a) * (m + n + b) * appellF4Coeff a b c c' m n := by
  have hp := pochhammer_ne_zero_of_not_neg_nat hc m
  have hc0 : c + (m : ℂ) ≠ 0 := by intro he; exact hc m (by linear_combination he)
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  unfold appellF4Coeff
  rw [show m + 1 + n=m + n + 1 by omega]
  simp only [pochhammer_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Exchanging the F4 lower parameters exchanges its two coefficient indices. -/
lemma appellF4Coeff_swap (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = appellF4Coeff a b c' c n m := by
  simp only [appellF4Coeff, Nat.add_comm m n, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The second-index Appell F4 coefficient recurrence follows by exchanging the two variables. -/
lemma appellF4Coeff_recurrence_right (a b c c' : ℂ) (hc' : AppellRegular c') (m n : ℕ) :
    (n + 1 : ℂ) * (n + c') * appellF4Coeff a b c c' m (n + 1) =
      (n + m + a) * (n + m + b) * appellF4Coeff a b c c' m n := by
  have h := appellF4Coeff_recurrence_left a b c' c hc' n m
  rw [appellF4Coeff_swap a b c' c (n + 1) m, appellF4Coeff_swap a b c' c n m] at h
  exact h
/-- With a regular lower parameter, Appell F1 satisfies its paired second order PDEs
on the open unit bidisc (DLMF 16.14.1). -/
@[dlmf 16.14.E1]
theorem appellF1_pde (a b b' c : ℂ) (hc : AppellRegular c) {x y : ℂ} (hxy : (x,y)∈appellBidisc) :
    let f := appellF1 a b b' c
    x*(1-x)*appellDx (appellDx f) x y+y*(1-x)*appellDx (appellDy f) x y+(c-(a+b+1)*x)*appellDx f x
        y-b*y*appellDy f x y-a*b*f x y=0 ∧
    y*(1-y)*appellDy (appellDy f) x y+x*(1-y)*appellDx (appellDy f) x y+(c-(a+b'+1)*y)*appellDy f x
        y-b'*x*appellDx f x y-a*b'*f x y=0 := by
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_bidisc _
    (fun _ hσ => exists_norm_appellF1Coeff_le a b b' c hc hσ) hxy.1 hxy.2
  have hP := Complex.bivariateSeries_pde_x_of_coeff_recurrence hS hA hB 1 1 0 1 a b c
    (fun m n => by simpa using appellF1Coeff_recurrence_left a b b' c hc m n)
  have hQ := Complex.bivariateSeries_pde_y_of_coeff_recurrence hS hA hB 1 1 0 1 a b' c
    (fun m n => by simpa using appellF1Coeff_recurrence_right a b b' c hc m n)
  dsimp only at hP hQ
  constructor
  · unfold appellDx appellDy appellF1
    linear_combination hP
  · unfold appellDx appellDy appellF1
    linear_combination hQ

/-- With both lower parameters regular, Appell F2 satisfies its paired second order PDEs
on the convergence diamond `‖x‖ + ‖y‖ < 1` (DLMF 16.14.2). -/
@[dlmf 16.14.E2]
theorem appellF2_pde (a b b' c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') {x y : ℂ}
    (hxy : (x, y)∈appellDiamond) :
    let f := appellF2 a b b' c c'
    x*(1-x)*appellDx (appellDx f) x y-x*y*appellDx (appellDy f) x y+(c-(a+b+1)*x)*appellDx f x
        y-b*y*appellDy f x y-a*b*f x y=0 ∧
    y*(1-y)*appellDy (appellDy f) x y-x*y*appellDx (appellDy f) x y+(c'-(a+b'+1)*y)*appellDy f x
        y-b'*x*appellDx f x y-a*b'*f x y=0 := by
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_diamond _
    (fun _ hσ => exists_norm_appellF2Coeff_le a b b' c c' hc hc' hσ) hxy
  have hP := Complex.bivariateSeries_pde_x_of_coeff_recurrence hS hA hB 0 1 0 1 a b c
    (fun m n => by simpa using appellF2Coeff_recurrence_left a b b' c c' hc m n)
  have hQ := Complex.bivariateSeries_pde_y_of_coeff_recurrence hS hA hB 0 1 0 1 a b' c'
    (fun m n => by simpa using appellF2Coeff_recurrence_right a b b' c c' hc' m n)
  dsimp only at hP hQ
  constructor
  · unfold appellDx appellDy appellF2
    linear_combination hP
  · unfold appellDx appellDy appellF2
    linear_combination hQ

/-- With a regular lower parameter, Appell F3 satisfies its paired second order PDEs
on the open unit bidisc (DLMF 16.14.3). -/
@[dlmf 16.14.E3]
theorem appellF3_pde (a a' b b' c : ℂ) (hc : AppellRegular c) {x y : ℂ} (hxy : (x,y)∈appellBidisc) :
    let f := appellF3 a a' b b' c
    x*(1-x)*appellDx (appellDx f) x y+y*appellDx (appellDy f) x y+(c-(a+b+1)*x)*appellDx f x
        y-a*b*f x y=0 ∧
    y*(1-y)*appellDy (appellDy f) x y+x*appellDx (appellDy f) x y+(c-(a'+b'+1)*y)*appellDy f x
        y-a'*b'*f x y=0 := by
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_bidisc _
    (fun _ hσ => exists_norm_appellF3Coeff_le a a' b b' c hc hσ) hxy.1 hxy.2
  have hP := Complex.bivariateSeries_pde_x_of_coeff_recurrence hS hA hB 1 0 0 1 a b c
    (fun m n => by simpa using appellF3Coeff_recurrence_left a a' b b' c hc m n)
  have hQ := Complex.bivariateSeries_pde_y_of_coeff_recurrence hS hA hB 1 0 0 1 a' b' c
    (fun m n => by simpa using appellF3Coeff_recurrence_right a a' b b' c hc m n)
  dsimp only at hP hQ
  constructor
  · unfold appellDx appellDy appellF3
    linear_combination hP
  · unfold appellDx appellDy appellF3
    linear_combination hQ

/-- With both lower parameters regular, Appell F4 satisfies its paired second order PDEs
on the domain `√‖x‖ + √‖y‖ < 1` of absolute convergence (DLMF 16.14.4). -/
@[dlmf 16.14.E4]
theorem appellF4_pde (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') {x y : ℂ}
    (hxy : (x, y)∈appellF4Domain) :
    let f := appellF4 a b c c'
    x*(1-x)*appellDx (appellDx f) x y-2*x*y*appellDx (appellDy f) x y-y^2*appellDy (appellDy f) x
        y+(c-(a+b+1)*x)*appellDx f x y-(a+b+1)*y*appellDy f x y-a*b*f x y=0 ∧
    y*(1-y)*appellDy (appellDy f) x y-2*x*y*appellDx (appellDy f) x y-x^2*appellDx (appellDx f) x
        y+(c'-(a+b+1)*y)*appellDy f x y-(a+b+1)*x*appellDx f x y-a*b*f x y=0 := by
  obtain ⟨A, B, hA, hB, hS⟩ := exists_summable_doubleSeries_of_sqrt_add_sqrt _
    (fun _ hσ => exists_norm_appellF4Coeff_le a b c c' hc hc' hσ) hxy
  have hP := Complex.bivariateSeries_pde_x_of_coeff_recurrence hS hA hB 0 1 1 1 a b c
    (fun m n => by simpa using appellF4Coeff_recurrence_left a b c c' hc m n)
  have hQ := Complex.bivariateSeries_pde_y_of_coeff_recurrence hS hA hB 0 1 1 1 a b c'
    (fun m n => by simpa using appellF4Coeff_recurrence_right a b c c' hc' m n)
  dsimp only at hP hQ
  constructor
  · unfold appellDx appellDy appellF4
    linear_combination hP
  · unfold appellDx appellDy appellF4
    linear_combination hQ

/-- A non-integral parameter is regular. -/
lemma ne_neg_nat_of_ne_int {b : ℂ} (hb : ∀ k : ℤ, b ≠ k) : ∀ k : ℕ, b ≠ -k :=
  fun k h => hb (-(k : ℤ)) (by rw [h]; push_cast; ring)

end DLMF.Hypergeometric
end
