/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Basic.AlternatingHurwitz
import DLMF.Zeta.Lerch
public import DLMF.Constants.Dirichlet
public import DLMF.Constants.Basic
import DLMF.Zeta.AlternatingIntegral
import Mathlib.Analysis.Complex.AbelLimit

/-!
# Alternating Hurwitz zeta and Dirichlet beta

The ordered series for real positive orders and shifts are identified with the Lerch
continuation at `z = -1` by Abel's theorem. The Mellin representation specializes the Lerch
integral DLMF 25.14.5. At shift one, the alternating Hurwitz zeta gives the real eta
function, including its value at one and its limit as the order tends to infinity.
At shift one-half, rescaling gives the odd-denominator series for Dirichlet beta.
See Duverney, *An Introduction to Hypergeometric Functions*, Chapter 2, equations
(2.80)–(2.90), and Appendix A.

## Main results

* `hasSum_alternatingHurwitzZeta`, `hasSum_dirichletBeta`: absolute convergence for `s > 1`.
* `tendsto_sum_alternatingHurwitzZeta`, `tendsto_sum_dirichletBeta`: ordered convergence for
  `s > 0`.
* `alternatingHurwitzZeta_eq_lerchPhi`, `alternatingHurwitzZeta_eq_integral`: the Lerch value and
  the Mellin integral.
* `alternatingHurwitzZeta_one_bounds`, `alternatingHurwitzZeta_one_one`,
  `tendsto_alternatingHurwitzZeta_one`: bounds and values of the eta function.
* `dirichletBeta_two`: Catalan's constant is `β(2)`.
-/

public noncomputable section

open Filter MeasureTheory Set Finset
open scoped Topology Real

namespace DLMF.Zeta.Real

/-- The real summand agrees with the principal complex summand at a positive shift. -/
private theorem ofReal_alternatingHurwitzZeta_term {a : ℝ} (ha : 0 < a)
    (s : ℝ) (n : ℕ) :
    (((-1 : ℝ) ^ n / ((n : ℝ) + a) ^ s : ℝ) : ℂ) =
      (-1 : ℂ) ^ n / ((a : ℂ) + n) ^ (s : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [add_comm (n : ℂ)]

/-- Rescaling the shift-one-half summand gives the odd-denominator summand. -/
private theorem dirichletBeta_term (s : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (-s) * ((-1 : ℝ) ^ n / ((n : ℝ) + 1 / 2) ^ s) =
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s := by
  rw [show 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), Real.rpow_neg (by norm_num)]
  ring_nf

/-- The magnitudes of the alternating terms decrease as the index increases. -/
private theorem antitone_alternatingHurwitzZeta_term {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) : Antitone (fun n : ℕ => (((n : ℝ) + a) ^ s)⁻¹) := by
  intro i j hij
  apply inv_anti₀ (by positivity)
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact Real.rpow_le_rpow (by positivity) (add_le_add_left hij' a) hs.le

/-- Abel’s theorem identifies the ordered complex sum with the principal Lerch value. -/
private theorem tendsto_complex_sum_alternatingHurwitzZeta {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℂ) ^ n / ((a : ℂ) + n) ^ (s : ℂ))
      atTop (𝓝 (lerchPhi (-1) s a)) := by
  have hm : Tendsto (fun n : ℕ => (((n : ℝ) + a) ^ s)⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hs).comp
      (tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hanti := antitone_alternatingHurwitzZeta_term hs ha
  obtain ⟨l, hl⟩ := hanti.tendsto_alternating_series_of_tendsto_zero hm
  simp only [← div_eq_mul_inv] at hl
  have hC := (Complex.continuous_ofReal.tendsto l).comp hl
  have hsum : Tendsto
      (fun N : ℕ => ∑ n ∈ range N, (-1 : ℂ) ^ n / ((a : ℂ) + n) ^ (s : ℂ))
      atTop (𝓝 (l : ℂ)) := by
    refine hC.congr fun N => ?_
    simp only [Function.comp_apply, Complex.ofReal_sum, ofReal_alternatingHurwitzZeta_term ha]
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hsum
  rw [tendsto_map'_iff] at hAbel
  have hz : (-1 : ℂ) ∈ slitOne := by norm_num [slitOne]
  have hp := lerchParamAdmissible_of_re_pos
    (show 0 < (a : ℂ).re by simpa using ha) (s : ℂ)
  have hc : ContinuousAt (fun r : ℝ => lerchPhi (-(r : ℂ)) s a) 1 := by
    have h := (analyticOnNhd_lerchPhi hp (-1) hz).continuousAt
    have hr : ContinuousAt (fun r : ℝ => -(r : ℂ)) 1 :=
      Complex.continuous_ofReal.neg.continuousAt
    exact h.comp_of_eq hr (by norm_num)
  have he : Tendsto (fun r : ℝ => lerchPhi (-(r : ℂ)) s a) (𝓝[<] 1) (𝓝 (l : ℂ)) := by
    refine hAbel.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hnorm : ‖-(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr.1] using hr.2
    rw [← (hasSum_lerchPhi hp hnorm).tsum_eq]
    simp only [Function.comp_apply]
    apply tsum_congr
    intro n
    rw [neg_eq_neg_one_mul (r : ℂ), mul_pow]
    ring_nf
  have heq := tendsto_nhds_unique he hc.continuousWithinAt
  simp only [Complex.ofReal_one] at heq
  rwa [← heq]

/-- Absolute convergence above order one. Duverney (2.81). -/
theorem hasSum_alternatingHurwitzZeta {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + a) ^ s)
      (alternatingHurwitzZeta s a) := by
  have h := hasSum_lerchPhi_of_norm_eq_one' (a := (a : ℂ)) (z := -1) (s := (s : ℂ))
    (by simpa using hs) (by simp)
  refine (Complex.reCLM.hasSum h).congr_fun fun n => ?_
  rw [← ofReal_alternatingHurwitzZeta_term ha]
  rfl

/-- Dirichlet beta converges absolutely above order one. Duverney (2.86). -/
theorem hasSum_dirichletBeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s)
      (dirichletBeta s) := by
  rw [dirichletBeta_def]
  exact ((hasSum_alternatingHurwitzZeta hs (by norm_num : (0 : ℝ) < 1 / 2)).mul_left
    ((2 : ℝ) ^ (-s))).congr_fun (fun n => (dirichletBeta_term s n).symm)

/-- Ordered convergence for every positive alternating Hurwitz order.
Duverney (2.81). -/
theorem tendsto_sum_alternatingHurwitzZeta {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℝ) ^ n / ((n : ℝ) + a) ^ s)
      atTop (𝓝 (alternatingHurwitzZeta s a)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_complex_sum_alternatingHurwitzZeta hs ha)
  refine h.congr fun N => ?_
  simp_rw [Function.comp_apply, ← ofReal_alternatingHurwitzZeta_term ha,
    ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Ordered convergence of Dirichlet beta for all positive orders.
Duverney (2.86). -/
theorem tendsto_sum_dirichletBeta {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s)
      atTop (𝓝 (dirichletBeta s)) := by
  rw [dirichletBeta_def]
  have h := tendsto_sum_alternatingHurwitzZeta hs (by norm_num : (0 : ℝ) < 1 / 2)
  refine (h.const_mul ((2 : ℝ) ^ (-s))).congr fun N => ?_
  simp only [mul_sum, dirichletBeta_term]

/-- The real eta function agrees with the existing complex eta series.
Duverney (2.69). -/
theorem alternatingHurwitzZeta_one {s : ℝ} (hs : 1 < s) :
    (alternatingHurwitzZeta s 1 : ℂ) = DLMF.Constants.dirichletEta s := by
  have h := hasSum_lerchPhi_of_norm_eq_one' (a := 1) (s := (s : ℂ)) (z := -1)
    (by simpa using hs) (by simp)
  have hη : lerchPhi (-1) (s : ℂ) 1 = DLMF.Constants.dirichletEta s := by
    rw [← h.tsum_eq, DLMF.Constants.dirichletEta]
    simp only [add_comm (1 : ℂ)]
  have hR := (hasSum_alternatingHurwitzZeta hs zero_lt_one).tsum_eq
  rw [← hR, ← hη, Complex.ofReal_tsum]
  simpa only [Complex.ofReal_one, add_comm (1 : ℂ),
    ofReal_alternatingHurwitzZeta_term zero_lt_one] using h.tsum_eq

/-- Alternating Hurwitz zeta is a boundary Lerch value.
Duverney Appendix A, (A.1)–(A.2). -/
theorem alternatingHurwitzZeta_eq_lerchPhi {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (alternatingHurwitzZeta s a : ℂ) = lerchPhi (-1) s a := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_sum_alternatingHurwitzZeta hs ha)
  refine tendsto_nhds_unique (h.congr fun N => ?_)
    (tendsto_complex_sum_alternatingHurwitzZeta hs ha)
  simp only [Function.comp_apply, Complex.ofReal_sum, ofReal_alternatingHurwitzZeta_term ha]

/-- The real Laplace kernel agrees with the principal complex kernel for positive inputs. -/
private theorem ofReal_alternatingHurwitzZeta_kernel (s a : ℝ) {t : ℝ} (ht : 0 < t) :
    ((t ^ (s - 1) * Real.exp (-a * t) / (1 + Real.exp (-t)) : ℝ) : ℂ) =
      (t : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((a : ℂ) * t)) /
        (1 + Complex.exp (-(t : ℂ))) := by
  push_cast [Complex.ofReal_cpow ht.le, Complex.ofReal_exp]
  ring_nf

/-- The Mellin integral of alternating Hurwitz zeta is absolutely convergent.
Duverney (2.90). -/
theorem integrableOn_alternatingHurwitzZeta_kernel {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-a * t) /
      (1 + Real.exp (-t))) (Ioi 0) := by
  have h := AlternatingIntegral.integrableOn (s := (s : ℂ)) (a := (a : ℂ))
    (by simpa using hs) (by simpa using ha)
  refine (Complex.reCLM.integrable_comp h).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← ofReal_alternatingHurwitzZeta_kernel s a ht]
  exact Complex.ofReal_re _

/-- Mellin representation for alternating Hurwitz zeta.
Duverney (2.90). -/
theorem alternatingHurwitzZeta_eq_integral {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    alternatingHurwitzZeta s a = (Real.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-a * t) / (1 + Real.exp (-t)) := by
  rw [alternatingHurwitzZeta_def, lerchPhi_eq_integral (by simpa using ha)
    (Or.inr ⟨by norm_num [slitOne], by simpa using hs⟩)]
  simp only [neg_one_mul, sub_neg_eq_add]
  have hk : (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((a : ℂ) * t)) /
      (1 + Complex.exp (-(t : ℂ)))) =ᵐ[volume.restrict (Ioi 0)]
      fun t => ((t ^ (s - 1) * Real.exp (-a * t) / (1 + Real.exp (-t)) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ofReal_alternatingHurwitzZeta_kernel s a ht).symm
  rw [integral_congr_ae hk, integral_complex_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, one_div]

/-- The strict alternating-series bounds for eta. Duverney (2.72). -/
theorem alternatingHurwitzZeta_one_bounds {s : ℝ} (hs : 0 < s) :
    1 - (2 : ℝ) ^ (-s) < alternatingHurwitzZeta s 1 ∧
      alternatingHurwitzZeta s 1 < 1 := by
  have h := tendsto_sum_alternatingHurwitzZeta hs zero_lt_one
  simp only [div_eq_mul_inv] at h
  have hl := (antitone_alternatingHurwitzZeta_term hs zero_lt_one).alternating_series_le_tendsto h 2
  have hu := (antitone_alternatingHurwitzZeta_term hs zero_lt_one).tendsto_le_alternating_series h 1
  norm_num [Finset.sum_range_succ, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)] at hl hu
  have h34 : (4 : ℝ) ^ (-s) < (3 : ℝ) ^ (-s) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hs)
  have h23 : (3 : ℝ) ^ (-s) < (2 : ℝ) ^ (-s) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hs)
  simp only [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at hl hu
  constructor <;> linarith

/-- The eta value at one. Duverney (2.73). -/
theorem alternatingHurwitzZeta_one_one : alternatingHurwitzZeta 1 1 = Real.log 2 := by
  have h := (Complex.continuous_re.tendsto _).comp DLMF.Constants.tendsto_dirichletEta_one
  refine tendsto_nhds_unique (tendsto_sum_alternatingHurwitzZeta zero_lt_one zero_lt_one) ?_
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [show (∑ i ∈ range N, (-1 : ℂ) ^ i / (i + 1 : ℂ) ^ (1 : ℂ)) =
      ((∑ i ∈ range N, (-1 : ℝ) ^ i / ((i : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Complex.ofReal_one, add_comm (1 : ℂ)] using
      (ofReal_alternatingHurwitzZeta_term zero_lt_one 1 i).symm]
  rfl

/-- The eta function tends to one at positive infinity. Duverney (2.75). -/
theorem tendsto_alternatingHurwitzZeta_one :
    Tendsto (fun s : ℝ => alternatingHurwitzZeta s 1) atTop (𝓝 1) := by
  have hbase := (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num) :
    Tendsto (fun s : ℝ => (1 / 2 : ℝ) ^ s) atTop (𝓝 0))
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hone.sub hbase
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    exact (alternatingHurwitzZeta_one_bounds hs).1.le
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact (alternatingHurwitzZeta_one_bounds hs).2.le

/-- Catalan's constant is Dirichlet beta at two. Duverney (2.88). -/
theorem dirichletBeta_two : dirichletBeta 2 = DLMF.Constants.catalanConstant := by
  rw [← (hasSum_dirichletBeta (s := 2) (by norm_num)).tsum_eq]
  simp only [DLMF.Constants.catalanConstant, Real.rpow_two]

end DLMF.Zeta.Real
