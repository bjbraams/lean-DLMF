/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
import DLMF.Legendre.ToroidalDefinitions
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.Integer
import DLMF.Legendre.Connections
import DLMF.Legendre.GaussRepresentations
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Legendre.AssociatedRecurrences
import DLMFMathlib.Analysis.SpecificLimits.RecurrenceRatios
import DLMF.Hypergeometric.SpecialValueTools
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Minimal solutions in Legendre degree and order recurrences

For real `z > 1` this file states the limits of the ratios of consecutive associated Legendre
functions in the order and in the degree, which identify `P^m_ν` as the minimal solution of the
order recurrence (non-integer `ν`) and `Q^μ_ν` as the minimal solution of the degree recurrence.
Source: Temme, *Special Functions* (1996), §13.3, Examples 2–3, pp. 338–339.
Positive integral order is distinguished from a terminating integral degree.
-/

public noncomputable section
open Filter Complex
open scoped Real Topology
namespace DLMF.Legendre

namespace DegreeRatio

open DLMF.Hypergeometric Finset

/-- Natural shifts eventually lie in the right half-plane. -/
private lemma eventually_re_pos (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, 0 < ((n : ℂ) + c).re := by
  filter_upwards [(tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually (eventually_gt_atTop (-c.re))]
      with n hn
  change -c.re < (n : ℝ) at hn
  simp only [add_re, natCast_re]
  linarith

/-- The right half-plane contains no nonpositive integer. -/
private lemma ne_neg_nat_of_re_pos {c : ℂ} (hc : 0 < c.re) (k : ℕ) :
    c ≠ -(k : ℂ) := by
  intro h
  have hh := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Limit of the quotient of two shifted indices. -/
private lemma tendsto_shift_div (b c : ℂ) :
    Tendsto (fun n : ℕ => ((n : ℂ) + b) / ((n : ℂ) + c)) atTop (𝓝 1) := by
  have hb : Tendsto (fun n : ℕ => 1 + b / (n : ℂ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)
  have hc : Tendsto (fun n : ℕ => 1 + c / (n : ℂ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
  have h := hb.div hc one_ne_zero
  rw [div_self one_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_re_pos c] with n hn hnc
  have h₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (n : ℂ) + c ≠ 0 := by
    intro he
    rw [he, zero_re] at hnc
    exact lt_irrefl _ hnc
  have h' : (1 + c / (n : ℂ)) ≠ 0 := by
    rw [← div_self h₀, ← add_div]
    exact div_ne_zero (by simpa only [add_comm] using hden) h₀
  change (1 + b / (n : ℂ)) / (1 + c / (n : ℂ)) = _
  field_simp [h₀, hden, h']

/-- Eventual norm estimate for a quotient of shifted indices. -/
private lemma eventually_norm_shift_div_le (b c : ℂ) {q : ℝ} (hq : 1 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖((n : ℂ) + b + k) / ((n : ℂ) + c + k)‖ ≤ q := by
  let M := (‖b - c‖ + 1) / (q - 1)
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [(tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually (eventually_ge_atTop (M - c.re))]
      with n hn k
  change M - c.re ≤ (n : ℝ) at hn
  let d := (n : ℂ) + c + k
  have hd : M ≤ d.re := by
    simp only [d, add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdn := hd.trans (Complex.re_le_norm d)
  have hne : d ≠ 0 := by
    intro h
    rw [h, zero_re] at hd
    exact hM.not_ge hd
  have he : ((n : ℂ) + b + k) / d = 1 + (b - c) / d := by
    rw [← div_self hne, ← add_div]
    congr 1
    dsimp [d]
    ring
  change ‖((n : ℂ) + b + k) / d‖ ≤ q
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div]
  have hd' : ‖b - c‖ / ‖d‖ ≤ q - 1 :=
    (div_le_iff₀ (lt_of_lt_of_le hM hdn)).mpr (by
      change (‖b - c‖ + 1) / (q - 1) ≤ ‖d‖ at hdn
      have hh := (div_le_iff₀ (sub_pos.mpr hq)).mp hdn
      linarith)
  linarith

/-- Limit of a quotient of shifted rising factorials. -/
private lemma tendsto_pochhammer_ratio (b c : ℂ) (k : ℕ) :
    Tendsto (fun n : ℕ => pochhammer ((n : ℂ) + b) k / pochhammer ((n : ℂ) + c) k)
      atTop (𝓝 1) := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    have h := ih.mul (tendsto_shift_div (b + k) (c + k))
    simpa only [pochhammer_succ, mul_div_mul_comm, add_assoc, one_mul] using h

/-- Norm bound for the rising factorial quotient. -/
private lemma norm_pochhammer_ratio_le (b c : ℂ) {q : ℝ} (hq : 1 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖pochhammer ((n : ℂ) + b) k / pochhammer ((n : ℂ) + c) k‖ ≤ q ^ k := by
  filter_upwards [eventually_norm_shift_div_le b c hq] with n hn k
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, mul_div_mul_comm, norm_mul, pow_succ]
    exact mul_le_mul ih (hn k) (norm_nonneg _) (pow_nonneg (by linarith) _)

/-- Express a term of the Gauss series using the rising factorial quotient. -/
private lemma gauss_term_eq_pochhammer_ratio (a b c z : ℂ) (k : ℕ) :
    gaussHypergeometricCoeff a b c k * z ^ k =
      (pochhammer a k / k.factorial * z ^ k) * (pochhammer b k / pochhammer c k) := by
  simp only [gaussHypergeometricCoeff, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Limit of the Gauss function under parameter shifts. -/
private lemma tendsto_gauss_of_shift (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => ₂F₁ a ((n : ℂ) + b) ((n : ℂ) + c) z)
      atTop (𝓝 ((1 - z) ^ (-a))) := by
  obtain ⟨q, hq, hqz⟩ : ∃ q : ℝ, 1 < q ∧ q * ‖z‖ < 1 := by
    by_cases h : ‖z‖ = 0
    · exact ⟨2, by norm_num, by simp [h]⟩
    · have hne : ‖z‖ ≠ 0 := h
      have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) hne.symm
      obtain ⟨q, hq, hqup⟩ := exists_between ((one_lt_inv₀ hp).mpr hz)
      rw [← one_div] at hqup
      exact ⟨q, hq, (lt_div_iff₀ hp).mp hqup⟩
  let w := (q : ℂ) * z
  have hw : ‖w‖ < 1 := by
    simpa only [w, norm_mul, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q)] using hqz
  let g (v : ℂ) (k : ℕ) := pochhammer a k / k.factorial * v ^ k
  have hsum : Summable (fun k : ℕ => ‖g w k‖) :=
    (hasSum_pochhammer_div_factorial (β := a) hw).summable.norm
  have hval : (∑' k, g z k) = (1 - z) ^ (-a) :=
    (hasSum_pochhammer_div_factorial (β := a) hz).tsum_eq
  simp_rw [SpecialValues.ordinaryHypergeometric_eq_tsum, gauss_term_eq_pochhammer_ratio, ← hval]
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
  · simpa only [mul_one] using (tendsto_pochhammer_ratio b c k).const_mul (g z k)
  · filter_upwards [norm_pochhammer_ratio_le b c hq] with n hn k
    change ‖g z k * (pochhammer ((n : ℂ) + b) k / pochhammer ((n : ℂ) + c) k)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hn k) (norm_nonneg _)).trans_eq ?_
    simp only [g, w, norm_mul, norm_pow, mul_pow, norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ q)]
    ring

/-- Gamma of a shifted index is eventually nonzero. -/
private lemma eventually_gamma_shift_ne_zero (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, Gamma ((n : ℂ) + c) ≠ 0 :=
  (eventually_re_pos c).mono fun _ h => Gamma_ne_zero (ne_neg_nat_of_re_pos h)

/-- A shifted natural index is eventually nonzero. -/
private lemma eventually_shift_ne_zero (c : ℂ) :
    ∀ᶠ n : ℕ in atTop, (n : ℂ) + c ≠ 0 := (eventually_re_pos c).mono fun _ h =>
  fun he => by rw [he, zero_re] at h; exact lt_irrefl _ h

/-- Eventual recurrence for the quotient of shifted Gamma factors. -/
private lemma eventually_gamma_quotient_succ (b c : ℂ) :
    ∀ᶠ n : ℕ in atTop,
      Gamma (((n + 1 : ℕ) : ℂ) + b) / Gamma (((n + 1 : ℕ) : ℂ) + c) =
        (((n : ℂ) + b) / ((n : ℂ) + c)) * (Gamma ((n : ℂ) + b) / Gamma ((n : ℂ) + c)) := by
  filter_upwards [eventually_shift_ne_zero b, eventually_shift_ne_zero c] with n hn hm
  rw [show (((n + 1 : ℕ) : ℂ) + b) = ((n : ℂ) + b) + 1 by push_cast; ring,
    show (((n + 1 : ℕ) : ℂ) + c) = ((n : ℂ) + c) + 1 by push_cast; ring,
    Gamma_add_one _ hn, Gamma_add_one _ hm, mul_div_mul_comm]

/-- Represent the second-kind function at hyperbolic cosine by a Gauss function. -/
private lemma q_cosh_as_gauss (ν μ : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    let w : ℂ := Real.exp (-2 * ξ)
    ∀ᶠ n : ℕ in atTop,
      associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ) =
        (cexp (μ * π * I) * Real.sqrt π * (1 - w) ^ μ) *
          cexp (-(((n : ℂ) + ν + 1) * ξ)) *
          (Gamma ((n : ℂ) + (ν + μ + 1)) / Gamma ((n : ℂ) + (ν + 3 / 2))) *
          ₂F₁ (μ + 1 / 2) ((n : ℂ) + (ν + μ + 1)) ((n : ℂ) + (ν + 3 / 2)) w := by
  dsimp only
  let w : ℂ := Real.exp (-2 * ξ)
  have hw : ‖w‖ < 1 := by
    change ‖((Real.exp (-2 * ξ) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  filter_upwards [eventually_re_pos (ν + 3 / 2)] with n hn
  have hr := ne_neg_nat_of_re_pos hn
  have ht := toroidalQ_hypergeometric ((n : ℂ) + ν + 1 / 2) μ hξ
  rw [show ((n : ℂ) + ν + 1 / 2) - 1 / 2 = (n : ℂ) + ν by ring,
    show (n : ℂ) + ν + 1 / 2 + 1 / 2 = (n : ℂ) + ν + 1 by ring,
    show (n : ℂ) + ν + 1 / 2 + μ + 1 / 2 = (n : ℂ) + (ν + μ + 1) by ring,
    show (n : ℂ) + ν + 1 / 2 + 1 = (n : ℂ) + (ν + 3 / 2) by ring] at ht
  change associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ) = _
  rw [associatedQ_def, ht, regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun
    _ _ _ hw, regularizedGaussHypergeometricFun_eq_div_Gamma hr, Complex.exp_neg]
  simp only [div_eq_mul_inv]
  rw [show (n : ℂ) + ν + μ + 1 = (n : ℂ) + (ν + μ + 1) by ring]
  ring

/-- Limit and eventual nonvanishing for the normalized second-kind sequence. -/
private lemma tendsto_q_and_eventually_nonzero (ν μ : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => associatedQ ((n : ℂ) + ν + 1) μ (Real.cosh ξ) /
      associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ)) atTop (𝓝 (cexp (-(ξ : ℂ)))) ∧
        ∀ᶠ n : ℕ in atTop, associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ) ≠ 0 := by
  let w : ℂ := Real.exp (-2 * ξ)
  let A := μ + 1 / 2
  let B := ν + μ + 1
  let C := ν + 3 / 2
  let K := cexp (μ * π * I) * Real.sqrt π * (1 - w) ^ μ
  let E (n : ℕ) := cexp (-(((n : ℂ) + ν + 1) * ξ))
  let G (n : ℕ) := Gamma ((n : ℂ) + B) / Gamma ((n : ℂ) + C)
  let F (n : ℕ) := ₂F₁ A ((n : ℂ) + B) ((n : ℂ) + C) w
  let Q (n : ℕ) := associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ)
  have hw : ‖w‖ < 1 := by
    change ‖((Real.exp (-2 * ξ) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hw1 : 1 - w ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [← hh, norm_one] at hw
    exact lt_irrefl _ hw
  have hK : K ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.mpr (by positivity)))
    (cpow_ne_zero_iff.mpr (Or.inl hw1))
  have hE (n : ℕ) : E n ≠ 0 := Complex.exp_ne_zero _
  have hEq : ∀ᶠ n in atTop, Q n = K * E n * G n * F n := q_cosh_as_gauss ν μ hξ
  have hG : ∀ᶠ n in atTop, G n ≠ 0 := by
    filter_upwards [eventually_gamma_shift_ne_zero B, eventually_gamma_shift_ne_zero C]
      with n hB hC
    exact div_ne_zero hB hC
  have hF : Tendsto F atTop (𝓝 ((1 - w) ^ (-A))) := tendsto_gauss_of_shift A B C hw
  have hF₀ : (1 - w) ^ (-A) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hw1)
  have hFne := hF.eventually_ne hF₀
  have hQne : ∀ᶠ n in atTop, Q n ≠ 0 := by
    filter_upwards [hEq, hG, hFne] with n hq hg hf
    exact hq.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero hK (hE n)) hg) hf
  refine ⟨?_, hQne⟩
  have hS : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hFquot := (hF.comp hS).div hF hF₀
  rw [div_self hF₀] at hFquot
  have hT := ((tendsto_shift_div B C).mul hFquot).const_mul (cexp (-(ξ : ℂ)))
  simp only [mul_one] at hT
  refine hT.congr' ?_
  filter_upwards [hEq, hS.eventually hEq, hG, hFne, eventually_gamma_quotient_succ B C]
    with n hn hs hg hf hGs
  have hEs : E (n + 1) = cexp (-(ξ : ℂ)) * E n := by
    change cexp (-((((n + 1 : ℕ) : ℂ) + ν + 1) * ξ)) =
      cexp (-(ξ : ℂ)) * cexp (-(((n : ℂ) + ν + 1) * ξ))
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have harg : ((n : ℂ) + ν + 1) = (((n + 1 : ℕ) : ℂ) + ν) := by push_cast; ring
  rw [harg]
  change cexp (-(ξ : ℂ)) * ((((n : ℂ) + B) / ((n : ℂ) + C)) * (F (n + 1) / F n)) =
    Q (n + 1) / Q n
  change Q (n + 1) = K * E (n + 1) * G (n + 1) * F (n + 1) at hs
  change G (n + 1) = (((n : ℂ) + B) / ((n : ℂ) + C)) * G n at hGs
  rw [hs, hn, hEs, hGs]
  field_simp [hK, hE n, hg, hf]

/-- Eventual regularity of shifted second-kind parameters. -/
private lemma eventually_legendreQRegular_shift (ν μ : ℂ) :
    ∀ᶠ n : ℕ in atTop, LegendreQRegular ((n : ℂ) + ν) μ := by
  filter_upwards [eventually_re_pos (ν + μ + 1)] with n hn
  intro k hk
  apply ne_neg_nat_of_re_pos hn k
  linear_combination hk

/-- Limit of the degree recurrence ratio via the Casoratian. -/
private lemma tendsto_ratio_degree_casoratian (ν μ : ℂ) :
    let W (n : ℕ) := cexp (μ * π * I) *
      (Gamma ((n : ℂ) + (ν + μ + 1)) / Gamma ((n : ℂ) + (ν - μ + 2)))
    Tendsto (fun n : ℕ => W (n + 1) / W n) atTop (𝓝 1) ∧ ∀ᶠ n in atTop, W n ≠ 0 := by
  let B := ν + μ + 1
  let C := ν - μ + 2
  let W (n : ℕ) := cexp (μ * π * I) * (Gamma ((n : ℂ) + B) / Gamma ((n : ℂ) + C))
  have hW : ∀ᶠ n in atTop, W n ≠ 0 := by
    filter_upwards [eventually_gamma_shift_ne_zero B, eventually_gamma_shift_ne_zero C]
      with n hB hC
    exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hB hC)
  change Tendsto (fun n : ℕ => W (n + 1) / W n) atTop (𝓝 1) ∧ ∀ᶠ n in atTop, W n ≠ 0
  refine ⟨(tendsto_shift_div B C).congr' ?_, hW⟩
  filter_upwards [hW, eventually_gamma_quotient_succ B C] with n hn hs
  have he : W (n + 1) = (((n : ℂ) + B) / ((n : ℂ) + C)) * W n := by
    dsimp only [W]
    rw [hs]
    ring
  rw [he, mul_div_cancel_right₀ _ hn]

/-- Consecutive first-kind ratio limit at a hyperbolic cosine. -/
private lemma tendsto_p_ratio_cosh (ν μ : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    let P (n : ℕ) := associatedP ((n : ℂ) + ν) μ (Real.cosh ξ)
    Tendsto (fun n : ℕ => P (n + 1) / P n) atTop (𝓝 (cexp (ξ : ℂ))) ∧
        ∀ᶠ n in atTop, P n ≠ 0 := by
  let x := Real.cosh ξ
  let q := cexp (-(ξ : ℂ))
  let P (n : ℕ) := associatedP ((n : ℂ) + ν) μ x
  let Q (n : ℕ) := associatedQ ((n : ℂ) + ν) μ x
  let W (n : ℕ) := cexp (μ * π * I) *
    (Gamma ((n : ℂ) + (ν + μ + 1)) / Gamma ((n : ℂ) + (ν - μ + 2)))
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hq₁ : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp, neg_re, ofReal_re, Real.exp_lt_one_iff]
    linarith
  have hq₂ : ‖q * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg q) hq₁.le).trans_lt hq₁
  have hq₂ne : q * q ≠ 0 := mul_ne_zero hq hq
  have hq₂one : 1 - q * q ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hq₂
    exact lt_irrefl _ hq₂
  have hS : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨hQ, hQne⟩ := tendsto_q_and_eventually_nonzero ν μ hξ
  have hQt : Tendsto (fun n : ℕ => Q (n + 1) / Q n) atTop (𝓝 q) := by
    convert hQ using 1
    funext n
    simp only [Q, x, Nat.cast_add, Nat.cast_one, add_right_comm]
  change ∀ᶠ n in atTop, Q n ≠ 0 at hQne
  obtain ⟨hW, hWne⟩ := tendsto_ratio_degree_casoratian ν μ
  change Tendsto (fun n => W (n + 1) / W n) atTop (𝓝 1) at hW
  change ∀ᶠ n in atTop, W n ≠ 0 at hWne
  let U (n : ℕ) := P n / Q n
  let D (n : ℕ) := W n / (Q n * Q (n + 1))
  have hDne : ∀ᶠ n in atTop, D n ≠ 0 := by
    filter_upwards [hWne, hQne, hS.eventually hQne] with n hW hQ hQ'
    exact div_ne_zero hW (mul_ne_zero hQ hQ')
  have hDrel : ∀ᶠ n in atTop, U (n + 1) = U n + D n := by
    filter_upwards [eventually_legendreQRegular_shift ν μ, hQne, hS.eventually hQne]
      with n hn h₀ h₁
    have hz : (x : ℂ) - 1 ∈ slitPlane := Or.inl (by
      simp only [sub_re, one_re, ofReal_re]
      linarith [Real.one_lt_cosh.mpr hξ.ne'])
    have hw := associatedP_associatedQ_degree_cross_product ((n : ℂ) + ν) μ hn hz
    rw [show (n : ℂ) + ν + 1 = (((n + 1 : ℕ) : ℂ) + ν) by push_cast; ring] at hw
    have he : P (n + 1) * Q n - P n * Q (n + 1) = W n := by
      change _ = _ at hw
      convert hw using 1
      dsimp only [W]
      rw [show (n : ℂ) + (ν + μ + 1) = (n : ℂ) + ν + μ + 1 by ring,
        show (n : ℂ) + (ν - μ + 2) = (n : ℂ) + ν - μ + 2 by ring, ← mul_div_assoc]
    change P (n + 1) / Q (n + 1) = P n / Q n + W n / (Q n * Q (n + 1))
    field_simp [h₀, h₁]
    linear_combination he
  have hD : Tendsto (fun n : ℕ => D (n + 1) / D n) atTop (𝓝 (1 / (q * q))) := by
    refine (hW.div ((hQt.comp hS).mul hQt) hq₂ne).congr' ?_
    filter_upwards [hWne, hQne, hS.eventually hQne, hS.eventually (hS.eventually hQne)]
      with n hw hn hs ht
    change (W (n + 1) / W n) / ((Q (n + 1 + 1) / Q (n + 1)) * (Q (n + 1) / Q n)) =
      (W (n + 1) / (Q (n + 1) * Q (n + 1 + 1))) / (W n / (Q n * Q (n + 1)))
    field_simp [hw, hn, hs, ht]
  let A (n : ℕ) := D n / D (n + 1)
  have hA : Tendsto A atTop (𝓝 (q * q)) := by
    have h := hD.inv₀ (div_ne_zero one_ne_zero hq₂ne)
    simpa only [A, Pi.inv_def, inv_div, div_one, one_div, inv_inv] using h
  let Y (n : ℕ) := U n / D n
  have hrec : ∀ᶠ n in atTop, Y (n + 1) = A n * Y n + A n := by
    filter_upwards [hDrel, hDne, hS.eventually hDne] with n h hD₀ hD₁
    change U (n + 1) / D (n + 1) = D n / D (n + 1) * (U n / D n) + D n / D (n + 1)
    rw [h]
    field_simp [hD₀, hD₁]
  have hY := Complex.tendsto_of_eventually_succ_eq_mul_add hA hA hq₂ hrec
  have hY₀ : (q * q) / (1 - q * q) ≠ 0 := div_ne_zero hq₂ne hq₂one
  have hYne := hY.eventually_ne hY₀
  have hUeq : ∀ᶠ n in atTop, U n = D n * Y n := by
    filter_upwards [hDne] with n hn
    change U n = D n * (U n / D n)
    field_simp [hn]
  have hUne : ∀ᶠ n in atTop, U n ≠ 0 := by
    filter_upwards [hUeq, hDne, hYne] with n h hn hy
    exact h.symm ▸ mul_ne_zero hn hy
  have hYdiv := (hY.comp hS).div hY hY₀
  rw [div_self hY₀] at hYdiv
  have hU : Tendsto (fun n : ℕ => U (n + 1) / U n) atTop (𝓝 (1 / (q * q))) := by
    have h := hD.mul hYdiv
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hUeq, hS.eventually hUeq] with n h₀ h₁
    change (D (n + 1) / D n) * (Y (n + 1) / Y n) = U (n + 1) / U n
    change U (n + 1) = D (n + 1) * Y (n + 1) at h₁
    rw [h₀, h₁, mul_div_mul_comm]
  have hPne : ∀ᶠ n in atTop, P n ≠ 0 := by
    filter_upwards [hUne] with n hn
    exact left_ne_zero_of_mul (by simpa only [U, div_eq_mul_inv] using hn)
  change Tendsto (fun n : ℕ => P (n + 1) / P n) atTop (𝓝 (cexp (ξ : ℂ))) ∧
    ∀ᶠ n in atTop, P n ≠ 0
  refine ⟨?_, hPne⟩
  have h := hQt.mul hU
  have he : q * (1 / (q * q)) = cexp (ξ : ℂ) := by
    have hqinv : q⁻¹ = cexp (ξ : ℂ) := by dsimp [q]; rw [Complex.exp_neg, inv_inv]
    rw [← hqinv]
    field_simp [hq]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hQne, hS.eventually hQne, hPne] with n hn hs hpn
  change (Q (n + 1) / Q n) * ((P (n + 1) / Q (n + 1)) / (P n / Q n)) =
    P (n + 1) / P n
  field_simp [hn, hs, hpn]

/-- Limit of the second-kind to first-kind quotient at a hyperbolic cosine. -/
private lemma tendsto_q_div_p_cosh (ν μ : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ) /
      associatedP ((n : ℂ) + ν) μ (Real.cosh ξ)) atTop (𝓝 0) := by
  let P (n : ℕ) := associatedP ((n : ℂ) + ν) μ (Real.cosh ξ)
  let Q (n : ℕ) := associatedQ ((n : ℂ) + ν) μ (Real.cosh ξ)
  let X (n : ℕ) := Q n / P n
  let A (n : ℕ) := (Q (n + 1) / Q n) / (P (n + 1) / P n)
  obtain ⟨hP, hPne⟩ := tendsto_p_ratio_cosh ν μ hξ
  obtain ⟨hQ, hQne⟩ := tendsto_q_and_eventually_nonzero ν μ hξ
  have hQt : Tendsto (fun n : ℕ => Q (n + 1) / Q n) atTop (𝓝 (cexp (-(ξ : ℂ)))) := by
    convert hQ using 1
    funext n
    simp only [Q, Nat.cast_add, Nat.cast_one, add_right_comm]
  have hA : Tendsto A atTop (𝓝 (cexp (-(ξ : ℂ)) / cexp (ξ : ℂ))) :=
    hQt.div hP (Complex.exp_ne_zero _)
  have hnorm : ‖cexp (-(ξ : ℂ)) / cexp (ξ : ℂ)‖ < 1 := by
    rw [← Complex.exp_sub, Complex.norm_exp, sub_re, neg_re, ofReal_re, Real.exp_lt_one_iff]
    linarith
  have hS : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hrec : ∀ᶠ n in atTop, X (n + 1) = A n * X n + (0 : ℂ) := by
    filter_upwards [hPne, hS.eventually hPne, hQne] with n hn hs hq
    change Q (n + 1) / P (n + 1) = A n * (Q n / P n) + 0
    change P n ≠ 0 at hn
    change P (n + 1) ≠ 0 at hs
    change Q n ≠ 0 at hq
    simp only [A, add_zero]
    field_simp [hn, hs, hq]
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  simpa only [X, P, Q, zero_div] using
    Complex.tendsto_of_eventually_succ_eq_mul_add hA hzero hnorm hrec

end DegreeRatio

open DegreeRatio in
/-- For complex `ν`, `μ` and real `z > 1`, `Q^μ_{n+ν+1}(z) / Q^μ_{n+ν}(z) → z - √(z² - 1)` as
`n → ∞` (Temme, §13.3, Example 3). Finitely many exceptional degrees, where `Q^μ_{n+ν}` uses
Lean's value `Γ = 0`, do not affect the limit. -/
theorem tendsto_associatedQ_degree_ratio (ν μ : ℂ) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedQ (n + ν + 1) μ z / associatedQ (n + ν) μ z)
      atTop (𝓝 (z - Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  let ξ := Real.arcosh z
  have hξ : 0 < ξ := Real.arcosh_pos hz
  have hc : Real.cosh ξ = z := Real.cosh_arcosh hz.le
  have hs : Real.sqrt (z ^ 2 - 1) = Real.sinh ξ := by
    have he := Real.cosh_sq_sub_sinh_sq ξ
    rw [hc] at he
    rw [show z ^ 2 - 1 = Real.sinh ξ ^ 2 by linarith,
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hξ).le]
  have he : cexp (-(ξ : ℂ)) = (z - Real.sqrt (z ^ 2 - 1) : ℂ) := by
    rw [hs, ← hc, ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Real.cosh_sub_sinh]
  have h := (tendsto_q_and_eventually_nonzero ν μ hξ).1
  rwa [hc, he] at h

open DegreeRatio in
/-- For complex `ν`, `μ` and real `z > 1`, `P^μ_{n+ν+1}(z) / P^μ_{n+ν}(z) → z + √(z² - 1)` as
`n → ∞` (Temme, §13.3, Example 3). -/
theorem tendsto_associatedP_degree_ratio (ν μ : ℂ) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedP (n + ν + 1) μ z / associatedP (n + ν) μ z)
      atTop (𝓝 (z + Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  let ξ := Real.arcosh z
  have hξ : 0 < ξ := Real.arcosh_pos hz
  have hc : Real.cosh ξ = z := Real.cosh_arcosh hz.le
  have hs : Real.sqrt (z ^ 2 - 1) = Real.sinh ξ := by
    have he := Real.cosh_sq_sub_sinh_sq ξ
    rw [hc] at he
    rw [show z ^ 2 - 1 = Real.sinh ξ ^ 2 by linarith,
      Real.sqrt_sq (Real.sinh_pos_iff.mpr hξ).le]
  have he : cexp (ξ : ℂ) = (z + Real.sqrt (z ^ 2 - 1) : ℂ) := by
    rw [hs, ← hc, ← Complex.ofReal_add, ← Complex.ofReal_exp, Real.cosh_add_sinh]
  have h := (tendsto_p_ratio_cosh ν μ hξ).1
  rw [hc, he] at h
  convert h using 1
  funext n
  simp only [Nat.cast_add, Nat.cast_one, add_right_comm]

open DegreeRatio in
/-- For complex `ν`, `μ` and real `z > 1`, `Q^μ_{n+ν}(z) / P^μ_{n+ν}(z) → 0` as `n → ∞`: the
second kind is the minimal solution of the degree recurrence (Temme, §13.3, Example 3). -/
theorem tendsto_associatedQ_div_associatedP_degree (ν μ : ℂ)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun n : ℕ => associatedQ (n + ν) μ z / associatedP (n + ν) μ z)
      atTop (𝓝 0) := by
  let ξ := Real.arcosh z
  have hξ : 0 < ξ := Real.arcosh_pos hz
  have hc : Real.cosh ξ = z := Real.cosh_arcosh hz.le
  simpa only [hc] using tendsto_q_div_p_cosh ν μ hξ

namespace OrderRatio

open DegreeRatio DLMF.Hypergeometric

/-- Nonvanishing of Gamma after adding an integral order to a nonintegral degree. -/
private lemma gamma_add_order_ne_zero (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n) (n : ℕ) :
    Gamma ((n : ℂ) + ν + 1) ≠ 0 := by
  apply Gamma_ne_zero
  intro k hk
  apply hν (-(n : ℤ) - (k : ℤ) - 1)
  push_cast
  linear_combination hk

/-- Nonvanishing of Gamma after subtracting an integral order from a nonintegral degree. -/
private lemma gamma_sub_order_ne_zero (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n) (n : ℕ) :
    Gamma (ν - n + 1) ≠ 0 := by
  apply Gamma_ne_zero
  intro k hk
  apply hν ((n : ℤ) - (k : ℤ) - 1)
  push_cast
  linear_combination hk

/-- An integral order shift of a nonintegral degree avoids the Gamma poles. -/
private lemma shift_sub_order_ne_neg_nat (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n) (n k : ℕ) :
    ν - n + 1 ≠ -(k : ℂ) := by
  intro hk
  apply hν ((n : ℤ) - (k : ℤ) - 1)
  push_cast
  linear_combination hk

/-- Infer eventual nonvanishing from a nonzero quotient limit. -/
private lemma eventually_ne_zero_of_ratio {f : ℕ → ℂ} {r : ℂ}
    (hr : r ≠ 0) (h : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 r)) :
    ∀ᶠ n in atTop, f n ≠ 0 :=
  (h.eventually_ne hr).mono fun n hn hf => hn (by rw [hf, div_zero])

/-- Scaled consecutive-order ratio limit for associated Q at exterior real arguments. -/
private theorem tendsto_associatedQ_order_ratio_div_of_one_lt (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedQ ν (m + 1) z / associatedQ ν m z / m)
      atTop (𝓝 (-(z + 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  let s := Real.sqrt (z ^ 2 - 1)
  let y := z / s
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have he : z ^ 2 - 1 = s ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
  have hy : 1 < y := (lt_div_iff₀ hs).mpr (by nlinarith)
  have hysq : y ^ 2 - 1 = (1 / s) ^ 2 := by
    dsimp [y]
    field_simp [hs.ne']
    linarith
  have hr : Real.sqrt (y ^ 2 - 1) = 1 / s :=
    hysq ▸ Real.sqrt_sq (by positivity)
  have hyₛ : (y : ℂ) + Real.sqrt (y ^ 2 - 1) = ((z + 1) / s : ℂ) := by
    rw [hr]
    simp only [y, Complex.ofReal_div, Complex.ofReal_one]
    rw [add_div]
  let P (m : ℕ) := associatedP ((m : ℂ) + (-1 / 2)) (-ν - 1 / 2) y
  let F (m : ℕ) := associatedQ ν (m : ℂ) z
  let K := (π / 2 : ℂ) ^ (1 / 2 : ℂ) * legendreBranchPower (-1 / 2) z
  let E (m : ℕ) := cexp ((m : ℂ) * π * I)
  let G (m : ℕ) := Gamma ((m : ℂ) + ν + 1)
  have hK : K ≠ 0 := by
    apply mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)))
    unfold legendreBranchPower
    exact Complex.exp_ne_zero _
  have hP : Tendsto (fun m : ℕ => P (m + 1) / P m) atTop
      (𝓝 ((y : ℂ) + Real.sqrt (y ^ 2 - 1))) := by
    have h := tendsto_associatedP_degree_ratio (-1 / 2) (-ν - 1 / 2) hy
    convert h using 1
    funext m
    simp only [P, Nat.cast_add, Nat.cast_one, add_right_comm]
  have hP₀ : (y : ℂ) + Real.sqrt (y ^ 2 - 1) ≠ 0 := by
    rw [hyₛ]
    exact div_ne_zero (by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using
        Complex.ofReal_ne_zero.mpr (by linarith : z + 1 ≠ 0))
      (Complex.ofReal_ne_zero.mpr hs.ne')
  have hPne := eventually_ne_zero_of_ratio hP₀ hP
  have hE (m : ℕ) : E (m + 1) = -E m := by
    dsimp only [E]
    push_cast
    rw [show ((m : ℂ) + 1) * π * I = (m : ℂ) * π * I + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hEq (m : ℕ) : F m = K * E m * G m * P m := by
    change associatedQ ν (m : ℂ) z = _
    rw [associatedQ_def, olverQ_whipple_real _ _ _ hz, (ToroidalWhipple.point hz hs he).1,
      show -(m : ℂ) - 1 / 2 = -((m : ℂ) + (-1 / 2)) - 1 by ring,
      ToroidalWhipple.associatedP_neg_sub_one _ _ hy]
    simp only [K, E, G, P]
    rw [add_comm ν (m : ℂ)]
    ring
  have hR : Tendsto (fun m : ℕ => ((m : ℂ) + ν + 1) / (m : ℂ)) atTop (𝓝 1) := by
    simpa only [add_assoc, add_zero] using tendsto_shift_div (ν + 1) 0
  have h := (hR.mul hP).const_mul (-1 : ℂ)
  rw [one_mul, neg_one_mul, hyₛ, ← neg_div] at h
  refine h.congr' ?_
  filter_upwards [hPne, eventually_gt_atTop (0 : ℕ)] with m hp hm
  have hne : (m : ℂ) + ν + 1 ≠ 0 := by
    intro he
    apply hν (-(m : ℤ) - 1)
    push_cast
    linear_combination he
  have hG : G (m + 1) = ((m : ℂ) + ν + 1) * G m := by
    dsimp only [G]
    rw [show (((m + 1 : ℕ) : ℂ) + ν + 1) = ((m : ℂ) + ν + 1) + 1 by push_cast; ring,
      Gamma_add_one _ hne]
  have he' : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
  change (-1 : ℂ) * ((((m : ℂ) + ν + 1) / m) * (P (m + 1) / P m)) =
    associatedQ ν ((m : ℂ) + 1) z / F m / m
  rw [he']
  change _ = F (m + 1) / F m / m
  rw [hEq (m + 1), hEq m, hE, hG]
  have hGm : G m ≠ 0 := gamma_add_order_ne_zero ν hν m
  field_simp [hK, show E m ≠ 0 from Complex.exp_ne_zero _, hGm, hne,
    Nat.cast_ne_zero.mpr hm.ne', hp]

/-- Limit of the quotient involving a negative index shift. -/
private lemma tendsto_negative_shift_div (ν : ℂ) :
    Tendsto (fun m : ℕ => (ν - (m : ℂ)) / (m : ℂ)) atTop (𝓝 (-1)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ν).sub_const 1
  simp only [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [sub_div, div_self (Nat.cast_ne_zero.mpr hm.ne')]

/-- Ratio of gauge factors at a real exterior argument. -/
private lemma gauge_ratio_of_real {z : ℝ} (hz : 1 < z) :
    cexp ((log ((z : ℂ) - 1) - log ((z : ℂ) + 1)) / 2) =
      (z - 1) / (Real.sqrt (z ^ 2 - 1) : ℂ) := by
  let s := Real.sqrt (z ^ 2 - 1)
  let v := (z - 1) / (z + 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs' : s ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have ha : 0 < z - 1 := by linarith
  have hb : 0 < z + 1 := by linarith
  have hv : 0 < v := div_pos ha hb
  have hL : (log ((z : ℂ) - 1) - log ((z : ℂ) + 1)) / 2 =
      ((Real.log v / 2 : ℝ) : ℂ) := by
    rw [show (z : ℂ) - 1 = ((z - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le, ← Complex.ofReal_sub,
      ← Real.log_div ha.ne' hb.ne', Complex.ofReal_div, Complex.ofReal_ofNat]
  have hD : Real.exp (Real.log v / 2) ^ 2 = v := by
    rw [← Real.exp_nat_mul]
    change Real.exp (2 * (Real.log v / 2)) = v
    rw [show (2 : ℝ) * (Real.log v / 2) = Real.log v by ring, Real.exp_log hv]
  have hd : ((z - 1) / s) ^ 2 = v := by
    dsimp [v]
    rw [div_pow, hs']
    field_simp [show z ^ 2 - 1 ≠ 0 by nlinarith, hb.ne']
    ring
  have he : Real.exp (Real.log v / 2) = (z - 1) / s := by
    have hh : 0 ≤ (z - 1) / s := (div_pos ha hs).le
    exact (sq_eq_sq₀ (Real.exp_pos _).le hh).mp (hD.trans hd.symm)
  rw [hL, ← Complex.ofReal_exp, he, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]

/-- Scaled consecutive-order ratio limit for associated P at exterior real arguments. -/
private theorem tendsto_associatedP_order_ratio_div_of_one_lt (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν (m + 1) z / associatedP ν m z / m)
      atTop (𝓝 (-(z - 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  let v : ℂ := (((z - 1) / (z + 1) : ℝ) : ℂ)
  let w : ℂ := (1 - (z : ℂ)) / 2
  let L : ℂ := (log ((z : ℂ) - 1) - log ((z : ℂ) + 1)) / 2
  let K : ℂ := (1 - w) ^ (-(ν + 1))
  let E (m : ℕ) := cexp ((m : ℂ) * L)
  let G (m : ℕ) := Gamma ((m : ℂ) + ν + 1) / Gamma (ν - m + 1) / Gamma ((m : ℂ) + 1)
  let F (m : ℕ) := ₂F₁ (ν + 1) ((m : ℂ) + (ν + 1)) ((m : ℂ) + 1) v
  let P (m : ℕ) := associatedP ν (m : ℂ) z
  have hz' : (z : ℂ) - 1 ∈ slitPlane := Or.inl (by simp only [sub_re, one_re, ofReal_re]; linarith)
  have hw : w ∈ cutPlane := mem_cutPlane_of_one_add (one_add_mem_slitPlane_of_sub_one hz')
  have hv : ‖v‖ < 1 := by
    change ‖(((z - 1) / (z + 1) : ℝ) : ℂ)‖ < 1
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
      div_lt_one (by linarith)]
    linarith
  have hv₀ : 1 - v ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [← hh, norm_one] at hv
    exact lt_irrefl _ hv
  have hw₀ : 1 - w ≠ 0 := by
    dsimp [w]
    have h : (z : ℂ) + 1 ≠ 0 := by
      exact slitPlane_ne_zero (by simpa only [add_comm] using one_add_mem_slitPlane_of_sub_one hz')
    intro hh
    apply h
    linear_combination 2 * hh
  have hK : K ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hw₀)
  have hE (m : ℕ) : E m ≠ 0 := Complex.exp_ne_zero _
  have hGa (m : ℕ) : Gamma ((m : ℂ) + ν + 1) ≠ 0 := gamma_add_order_ne_zero ν hν m
  have hGs (m : ℕ) : Gamma (ν - (m : ℂ) + 1) ≠ 0 := gamma_sub_order_ne_zero ν hν m
  have hr (m : ℕ) : ∀ k : ℕ, (m : ℂ) + 1 ≠ -(k : ℂ) :=
    ne_neg_nat_of_re_pos (by simp only [add_re, natCast_re, one_re]; positivity)
  have hGn (m : ℕ) : Gamma ((m : ℂ) + 1) ≠ 0 := Gamma_ne_zero (hr m)
  have hG (m : ℕ) : G m ≠ 0 := div_ne_zero (div_ne_zero (hGa m) (hGs m)) (hGn m)
  have hPf : w / (w - 1) = v := by
    have h : (z : ℂ) + 1 ≠ 0 := by
      exact slitPlane_ne_zero (by simpa only [add_comm] using one_add_mem_slitPlane_of_sub_one hz')
    have hw' : w - 1 ≠ 0 := by
      intro hz0
      apply h
      dsimp [w] at hz0
      linear_combination -2 * hz0
    rw [show v = ((z : ℂ) - 1) / ((z : ℂ) + 1) by dsimp [v]; push_cast; rfl,
      div_eq_div_iff hw' h]
    dsimp [w]
    ring
  have hEq (m : ℕ) : P m = K * E m * G m * F m := by
    have h := associatedP_negative_integer_order ν m (shift_sub_order_ne_neg_nat ν hν m) hz'
    have h' : (associatedP ν m z) =
        Gamma ((m : ℂ) + ν + 1) / Gamma (ν - m + 1) * associatedP ν (-m) z := by
      rw [h, show (m : ℂ) + ν + 1 = ν + m + 1 by ring]
      field_simp [hGa m, hGs m, show Gamma (ν + m + 1) ≠ 0 by
        simpa [add_comm ν (m : ℂ)] using hGa m]
    have hneg := associatedP_neg_order_eq_hypergeometric ν (m : ℂ) (z := (z : ℂ))
    rw [regularizedGaussHypergeometric_pfaff _ _ _ hw, hPf,
      show (m : ℂ) + 1 - -ν = (m : ℂ) + (ν + 1) by ring,
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hv,
      regularizedGaussHypergeometricFun_eq_div_Gamma (hr m)] at hneg
    change associatedP ν (m : ℂ) z = _
    rw [h', hneg]
    simp only [K, E, G, F, w, L, div_eq_mul_inv]
    ring_nf
  have hF : Tendsto F atTop (𝓝 ((1 - v) ^ (-(ν + 1)))) := tendsto_gauss_of_shift _ _ _ hv
  have hF₀ : (1 - v) ^ (-(ν + 1)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hv₀)
  have hFs := hF.eventually_ne hF₀
  have hS : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hFdiv := (hF.comp hS).div hF hF₀
  rw [div_self hF₀] at hFdiv
  have hN := ((tendsto_shift_div (ν + 1) 1).mul (tendsto_negative_shift_div ν)).mul hFdiv
  have hT := hN.const_mul (cexp L)
  have hL' : -(cexp L) = -(z - 1) / (Real.sqrt (z ^ 2 - 1) : ℂ) := by
    change -(cexp ((log ((z : ℂ) - 1) - log ((z : ℂ) + 1)) / 2)) = _
    rw [gauge_ratio_of_real hz, neg_div]
  rw [one_mul, mul_one, mul_neg_one, hL'] at hT
  refine hT.congr' ?_
  filter_upwards [hFs, eventually_gt_atTop (0 : ℕ)] with m hf hm
  have hEs : E (m + 1) = cexp L * E m := by
    dsimp only [E]
    push_cast
    rw [show ((m : ℂ) + 1) * L = L + (m : ℂ) * L by ring, Complex.exp_add]
  have hV : ν - (m : ℂ) ≠ 0 := by
    intro he
    exact hν m (by push_cast; exact sub_eq_zero.mp he)
  have hGa' : Gamma ((m : ℂ) + ν + 1 + 1) = ((m : ℂ) + ν + 1) * Gamma ((m : ℂ) + ν + 1) :=
    Gamma_add_one _ (by
      intro he
      apply hν (-(m : ℤ) - 1)
      push_cast
      linear_combination he)
  have hGs' := Gamma_add_one (ν - (m : ℂ)) hV
  have hGn' := Gamma_add_one ((m : ℂ) + 1) (by simpa using hr m 0)
  have hGrec : G (m + 1) = (((m : ℂ) + ν + 1) * (ν - (m : ℂ)) / ((m : ℂ) + 1)) * G m := by
    dsimp only [G]
    push_cast
    rw [show (m : ℂ) + 1 + ν + 1 = (m : ℂ) + ν + 1 + 1 by ring, hGa',
      show ν - ((m : ℂ) + 1) + 1 = ν - (m : ℂ) by ring,
      hGn', hGs']
    field_simp [hGa m, hGn m, hr m 0, hV,
      show Gamma (ν - (m : ℂ)) ≠ 0 from Gamma_ne_zero (by
        intro k hk
        apply hν ((m : ℤ) - (k : ℤ))
        push_cast
        linear_combination hk)]
  change cexp L * ((((m : ℂ) + (ν + 1)) / ((m : ℂ) + 1)) *
    ((ν - (m : ℂ)) / m) * (F (m + 1) / F m)) =
      associatedP ν ((m : ℂ) + 1) z / P m / m
  rw [← Nat.cast_one, ← Nat.cast_add]
  change _ = P (m + 1) / P m / m
  rw [hEq (m + 1), hEq m, hEs, hGrec]
  field_simp [hK, hE m, hG m, hf, Nat.cast_ne_zero.mpr hm.ne', hr m 0]
  push_cast
  ring

/-- Large-order limit of the quotient of associated P and associated Q. -/
private theorem tendsto_associatedP_div_associatedQ_order_of_one_lt (ν : ℂ)
    (hν : ∀ n : ℤ, ν ≠ n) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν m z / associatedQ ν m z) atTop (𝓝 0) := by
  let s := Real.sqrt (z ^ 2 - 1)
  let p := -(z - 1) / (s : ℂ)
  let q := -(z + 1) / (s : ℂ)
  let P (m : ℕ) := associatedP ν (m : ℂ) z
  let Q (m : ℕ) := associatedQ ν (m : ℂ) z
  let R (m : ℕ) := P m / Q m
  let A (m : ℕ) := (P (m + 1) / P m / m) / (Q (m + 1) / Q m / m)
  have hc : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := fun m => by push_cast; rfl
  have hp : Tendsto (fun m : ℕ => P (m + 1) / P m / m) atTop (𝓝 p) := by
    simpa only [P, hc] using tendsto_associatedP_order_ratio_div_of_one_lt ν hν hz
  have hq : Tendsto (fun m : ℕ => Q (m + 1) / Q m / m) atTop (𝓝 q) := by
    simpa only [Q, hc] using tendsto_associatedQ_order_ratio_div_of_one_lt ν hν hz
  have hs : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hz₀ : (z : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hz.ne')
  have hz₁ : (z : ℂ) + 1 ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      Complex.ofReal_ne_zero.mpr (by linarith : z + 1 ≠ 0)
  have hp₀ : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz₀) hs
  have hq₀ : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz₁) hs
  have hpne : ∀ᶠ m : ℕ in atTop, P m ≠ 0 :=
    (hp.eventually_ne hp₀).mono fun _ hm hp => hm (by rw [hp, div_zero, zero_div])
  have hqne : ∀ᶠ m : ℕ in atTop, Q m ≠ 0 :=
    (hq.eventually_ne hq₀).mono fun _ hm hq => hm (by rw [hq, div_zero, zero_div])
  have hnorm : ‖p / q‖ < 1 := by
    have he : p / q = (((z - 1) / (z + 1) : ℝ) : ℂ) := by
      simp only [p, q, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_one]
      field_simp [hs, hz₁]
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith)),
      div_lt_one (by linarith)]
    linarith
  have hS : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hrec : ∀ᶠ m in atTop, R (m + 1) = A m * R m + (0 : ℂ) := by
    filter_upwards [hpne, hqne, hS.eventually hqne, eventually_gt_atTop (0 : ℕ)]
      with m hpm hqm hqn hm
    simp only [R, A, add_zero]
    field_simp [hpm, hqm, hqn, Nat.cast_ne_zero.mpr hm.ne']
  have hb : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  simpa only [R, P, Q, zero_div] using
    Complex.tendsto_of_eventually_succ_eq_mul_add (hp.div hq hq₀) hb hnorm hrec

end OrderRatio

open OrderRatio in
/-- For a non-integer degree `ν` and real `z > 1`,
`P^{m+1}_ν(z) / (m P^m_ν(z)) → -(z - 1)/√(z² - 1)` as the integer order `m → ∞` (Temme,
§13.3, Example 2). Integer degrees are excluded because `P^m_n = 0` for `m > n`. -/
theorem tendsto_associatedP_order_ratio_div (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν (m + 1) z / associatedP ν m z / m)
      atTop (𝓝 (-(z - 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  exact tendsto_associatedP_order_ratio_div_of_one_lt ν hν hz

open OrderRatio in
/-- For a non-integer degree `ν` and real `z > 1`,
`Q^{m+1}_ν(z) / (m Q^m_ν(z)) → -(z + 1)/√(z² - 1)` as the integer order `m → ∞` (Temme,
§13.3, Example 2). -/
theorem tendsto_associatedQ_order_ratio_div (ν : ℂ) (hν : ∀ n : ℤ, ν ≠ n)
    {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedQ ν (m + 1) z / associatedQ ν m z / m)
      atTop (𝓝 (-(z + 1) / Real.sqrt (z ^ 2 - 1) : ℂ)) := by
  exact tendsto_associatedQ_order_ratio_div_of_one_lt ν hν hz

open OrderRatio in
/-- For a non-integer degree `ν` and real `z > 1`, `P^m_ν(z) / Q^m_ν(z) → 0` as the integer
order `m → ∞`: the first kind is the minimal solution of the order recurrence (Temme, §13.3,
Example 2). -/
theorem tendsto_associatedP_div_associatedQ_order (ν : ℂ)
    (hν : ∀ n : ℤ, ν ≠ n) {z : ℝ} (hz : 1 < z) :
    Tendsto (fun m : ℕ => associatedP ν m z / associatedQ ν m z) atTop (𝓝 0) := by
  exact tendsto_associatedP_div_associatedQ_order_of_one_lt ν hν hz

end DLMF.Legendre
