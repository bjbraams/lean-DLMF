/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMF.Elementary.Basic.LogExp
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMFMathlib.Analysis.SpecialFunctions.Complex.LogBoundary
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Values and limits of logarithms, exponentials and powers

Special values of logarithms and exponentials and limits of complex powers (DLMF §4.4), the
inequalities of DLMF §4.5 and the logarithmic series DLMF 4.6.1 on its closed disc.

## Main definitions

* `logInequalityCutoff`, `expInequalityCutoff`: the exact positive cutoffs of the logarithmic and
  exponential inequalities 4.5.3 and 4.5.14.

## Main results

* `closedLogValues_neg_one`, `exp_pi_div_three`, `exp_two_pi_div_three`, `exp_pi_div_four`,
  `exp_three_pi_div_four`, `I_cpow_ofReal_mul_I`: exact values (DLMF 4.4.2, 4.4.8–4.4.12).
* `log_one_add_bounds`, `abs_log_one_sub_lt`, `norm_log_one_add_le`, `exp_one_sub_bounds`,
  `rpow_one_add_bounds`, `exp_neg_lt_linear`, `norm_exp_sub_one_le`: inequalities
  (DLMF 4.5.1–4.5.16).
* `tendsto_cpow_neg_mul_log`, `tendsto_cpow_mul_log_zero`, `tendsto_cpow_mul_exp_neg`,
  `tendsto_cpow_mul_exp_neg_sector`: limits (DLMF 4.4.13–4.4.16).
* `log_one_add_hasSum_closed`: the series for `ln(1+z)` with all convergent boundary points
  (DLMF 4.6.1).

## Implementation notes

Decimal approximations are omitted. The strict bounds in 4.5.3 and 4.5.14 require a strict
endpoint; at the exact cutoffs equality holds.

-/

public section
open Complex Filter Set Finset Polynomial
open scoped Topology Real
noncomputable section
namespace DLMF.Elementary

/-- Both exact logarithm values at `-1`. -/
@[dlmf 4.4.E2]
theorem closedLogValues_neg_one  : closedLogValues (-1) = {Real.pi * I, -Real.pi * I} := by
  simpa using (closedLogValues_neg (x := -1) (by norm_num))

/-- The two exact sixth-root exponential values. -/
@[dlmf 4.4.E8]
theorem exp_pi_div_three (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (ε * Real.pi / 3 * I) = 1 / 2 + ε * I * (Real.sqrt 3 / 2) := by
  have he : (ε:ℂ)*Real.pi/3*I=((ε*Real.pi/3:ℝ):ℂ)*I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I]
  rcases hε with rfl|rfl <;>
    simp only [one_mul,neg_one_mul,neg_div,Real.cos_neg,Real.sin_neg,
      Real.cos_pi_div_three,Real.sin_pi_div_three] <;> push_cast <;> ring

/-- The two exact third-root exponential values. -/
@[dlmf 4.4.E9]
theorem exp_two_pi_div_three (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (ε * 2 * Real.pi / 3 * I) = -1 / 2 + ε * I * (Real.sqrt 3 / 2) := by
  have he : (ε:ℂ)*2*Real.pi/3*I=((ε*(Real.pi-Real.pi/3):ℝ):ℂ)*I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I]
  rcases hε with rfl|rfl <;>
    simp [Real.cos_sub,Real.sin_sub,Real.cos_pi_div_three,Real.sin_pi_div_three] <;> ring

/-- The two exact eighth-root exponential values. -/
@[dlmf 4.4.E10]
theorem exp_pi_div_four (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (ε * Real.pi / 4 * I) = 1 / (Real.sqrt 2 : ℂ) + ε * I / Real.sqrt 2 := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hi : (1:ℂ)/(Real.sqrt 2:ℂ)=(Real.sqrt 2:ℂ)/2 := by
    field_simp
    linear_combination -hs
  have he : (ε:ℂ)*Real.pi/4*I=((ε*Real.pi/4:ℝ):ℂ)*I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I]
  rcases hε with rfl|rfl <;>
    simp only [one_mul,neg_one_mul,neg_div,Real.cos_neg,Real.sin_neg,
      Real.cos_pi_div_four,Real.sin_pi_div_four] <;> push_cast <;>
    simp only [div_eq_mul_inv,
        show (Real.sqrt 2:ℂ)⁻¹=(Real.sqrt 2:ℂ)/2 by simpa only [one_div] using hi] <;> ring

/-- The two exact remaining eighth-root exponential values. -/
@[dlmf 4.4.E11]
theorem exp_three_pi_div_four (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (ε * 3 * Real.pi / 4 * I) = -1 / (Real.sqrt 2 : ℂ) + ε * I / Real.sqrt 2 := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hi : (1:ℂ)/(Real.sqrt 2:ℂ)=(Real.sqrt 2:ℂ)/2 := by
    field_simp
    linear_combination -hs
  have he : (ε:ℂ)*3*Real.pi/4*I=((ε*(Real.pi-Real.pi/4):ℝ):ℂ)*I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I]
  rcases hε with rfl|rfl <;>
    simp only [one_mul,neg_one_mul,Real.cos_neg,Real.sin_neg,Real.cos_sub,Real.sin_sub,
      Real.cos_pi,Real.sin_pi,zero_mul,one_mul,zero_sub,
      Real.cos_pi_div_four,Real.sin_pi_div_four] <;> push_cast <;>
    simp only [div_eq_mul_inv,
        show (Real.sqrt 2:ℂ)⁻¹=(Real.sqrt 2:ℂ)/2 by simpa only [one_div] using hi] <;> ring

/-- The principal imaginary powers of `I`. -/
@[dlmf 4.4.E12]
theorem I_cpow_ofReal_mul_I (ε : ℝ) :
    I ^ (ε * I) = (Real.exp (-ε * Real.pi / 2) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.log_I]
  have he : (Real.pi/2*I)*(ε*I)=((-ε*Real.pi/2:ℝ):ℂ) := by
    push_cast
    linear_combination (Real.pi/2*ε:ℂ)*Complex.I_mul_I
  rw [he,Complex.ofReal_exp]

/-- Logarithmic growth is smaller than every power with positive real part. -/
@[dlmf 4.4.E13]
theorem tendsto_cpow_neg_mul_log {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ (-a) * Real.log x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).norm
  simp only [norm_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.neg_re,
    Real.rpow_neg hx.le,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  ring

/-- Complex positive-real-part powers suppress the logarithm at zero. -/
@[dlmf 4.4.E14]
theorem tendsto_cpow_mul_log_zero {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_log_mul_rpow_nhdsGT_zero ha).norm
  simp only [norm_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  ring

/-- Real-axis exponential decay for every complex power. -/
@[dlmf 4.4.E15]
theorem tendsto_cpow_mul_exp_neg (a : ℂ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ a * Complex.exp (-x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re 1 (by norm_num)
  simp only [neg_mul,one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_exp]
  simp

/-- Uniform exponential decay in each closed proper right half-sector. -/
@[dlmf 4.4.E16]
theorem tendsto_cpow_mul_exp_neg_sector (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    Tendsto (fun z : ℂ => z ^ a * Complex.exp (-z))
      (DLMF.Core.sector (Real.pi / 2 - δ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set K := Real.exp (Real.pi * |a.im|) with hK
  have hg : Tendsto (fun r : ℝ => K * (r ^ a.re * Real.exp (-Real.sin δ * r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a.re (Real.sin δ) hsd).const_mul K
  have hg' : Tendsto (fun z : ℂ => K * (‖z‖ ^ a.re * Real.exp (-Real.sin δ * ‖z‖)))
      (DLMF.Core.sector (Real.pi / 2 - δ)) (𝓝 0) :=
    (hg.comp (tendsto_comap (f := fun z : ℂ => ‖z‖))).mono_left inf_le_left
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) _ hg'
  have hmem : {z : ℂ | z ≠ 0 ∧ |arg z| ≤ Real.pi / 2 - δ} ∈ DLMF.Core.sector (Real.pi / 2 - δ) :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hmem] with z ⟨hz0, harg⟩
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hz0, Complex.norm_exp, Complex.neg_re]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : (Real.exp (arg z * a.im))⁻¹ ≤ K := by
    rw [← Real.exp_neg, hK, Real.exp_le_exp]
    have : |arg z * a.im| ≤ Real.pi * |a.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((Complex.abs_arg_le_pi z)) (abs_nonneg _)
    linarith [neg_abs_le (arg z * a.im)]
  have h2 : Real.exp (-z.re) ≤ Real.exp (-Real.sin δ * ‖z‖) := by
    rw [Real.exp_le_exp]
    have hc : Real.sin δ ≤ Real.cos (arg z) := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (arg z)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
    rw [Complex.cos_arg hz0, le_div_iff₀ hn] at hc
    linarith
  rw [div_eq_mul_inv]
  calc ‖z‖ ^ a.re * (Real.exp (arg z * a.im))⁻¹ * Real.exp (-z.re)
      ≤ ‖z‖ ^ a.re * K * Real.exp (-Real.sin δ * ‖z‖) := by
        gcongr
    _ = K * (‖z‖ ^ a.re * Real.exp (-Real.sin δ * ‖z‖)) := by ring

/-- Exact positive cutoff for the logarithm inequality, without a decimal approximation. -/
@[expose]
def logInequalityCutoff : ℝ := sSup {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2}

/-- The defining equation of `logInequalityCutoff`. -/
theorem logInequalityCutoff_def :
    logInequalityCutoff = sSup {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} := rfl

/-- Members of the logarithm cutoff set lie below `9/10`. -/
private lemma le_nine_tenths_of_mem_logCutoffSet {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2}) :
    x ≤ 9/10 := by
  obtain ⟨h0, h1, h2⟩ := hx
  by_contra h
  push Not at h
  have hl : Real.log (1 - x) < Real.log (1/10) := Real.log_lt_log (by linarith) (by linarith)
  have h10 : Real.log (1/10) = - Real.log 10 := by rw [one_div, Real.log_inv]
  have h8 : 3 * Real.log 2 < Real.log 10 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have := Real.log_two_gt_d9
  linarith

/-- The logarithm cutoff set is bounded above. -/
private lemma bddAbove_logCutoffSet : BddAbove
    {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} :=
  ⟨9/10, fun _ hx => le_nine_tenths_of_mem_logCutoffSet hx⟩

/-- One half belongs to the logarithm cutoff set. -/
private lemma half_mem_logCutoffSet : (1/2:ℝ) ∈
    {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (1:ℝ) - 1/2 = (2:ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have := Real.log_two_lt_d9
  linarith

/-- Convexity bound: below a member of the cutoff set the strict inequality holds. -/
private lemma neg_log_one_sub_lt_of_lt_mem_logCutoffSet {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2}) :
    -Real.log (1 - x) < 3 * x / 2 := by
  obtain ⟨hy0, hy1, hy2⟩ := hy
  set t := x / y with ht
  have ht0 : 0 < t := div_pos hx hy0
  have ht1 : t < 1 := (div_lt_one hy0).mpr hxy
  have hc := strictConcaveOn_log_Ioi.2 (show 1 - y ∈ Ioi (0:ℝ) by simp; linarith)
    (show (1:ℝ) ∈ Ioi (0:ℝ) by simp) (by linarith) ht0 (show 0 < 1 - t by linarith) (by ring)
  have he : t • (1 - y) + (1 - t) • (1:ℝ) = 1 - x := by
    simp only [smul_eq_mul, ht]; field_simp; ring
  rw [he] at hc
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hc
  have : t * (3 * y / 2) = 3 * x / 2 := by rw [ht]; field_simp
  nlinarith

/-- The logarithm cutoff is at least one half. -/
private lemma half_le_logInequalityCutoff : 1/2 ≤ logInequalityCutoff :=
    le_csSup bddAbove_logCutoffSet half_mem_logCutoffSet

/-- The cutoff is the nonzero root of the equality case. -/
theorem logInequalityCutoff_spec  :
    0 < logInequalityCutoff ∧ logInequalityCutoff < 1 ∧
    -Real.log (1 - logInequalityCutoff) = 3 * logInequalityCutoff / 2 := by
  have hc0 := half_le_logInequalityCutoff
  have hc9 : logInequalityCutoff ≤ 9/10 :=
      csSup_le ⟨_, half_mem_logCutoffSet⟩ (fun _ hx => le_nine_tenths_of_mem_logCutoffSet hx)
  set c := logInequalityCutoff with hcdef
  have hcont : ContinuousOn (fun x : ℝ => -Real.log (1 - x) - 3 * x / 2) (Icc 0 (9/10)) := by
    apply ContinuousOn.sub _ (by fun_prop)
    apply ContinuousOn.neg
    apply ContinuousOn.log (by fun_prop)
    intro x hx; simp at hx; linarith [hx.2]
  refine ⟨by linarith, by linarith, ?_⟩
  apply le_antisymm
  · -- closure: c is a limit of members
    have hT : IsClosed {x ∈ Icc (0:ℝ) (9/10) | -Real.log (1 - x) - 3 * x / 2 ≤ 0} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} ⊆
        {x ∈ Icc (0:ℝ) (9/10) | -Real.log (1 - x) - 3 * x / 2 ≤ 0} := by
      intro x hx
      exact ⟨⟨hx.1.le, le_nine_tenths_of_mem_logCutoffSet hx⟩, by linarith [hx.2.2]⟩
    have hcl : c ∈ closure {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} :=
      csSup_mem_closure ⟨_, half_mem_logCutoffSet⟩ bddAbove_logCutoffSet
    have hmem := hT.closure_subset_iff.mpr hsub hcl
    have := hmem.2
    linarith
  · by_contra hlt
    push Not at hlt
    -- f(c) < 0, so slightly larger points are members
    have hca : ContinuousAt (fun x : ℝ => -Real.log (1 - x) - 3 * x / 2) c := by
      apply ContinuousAt.sub _ (by fun_prop)
      apply ContinuousAt.neg
      apply ContinuousAt.log (by fun_prop)
      linarith
    have hev : ∀ᶠ x in 𝓝 c, -Real.log (1 - x) - 3 * x / 2 < 0 ∧ x < 1 :=
      (hca.eventually (gt_mem_nhds (show -Real.log (1 - c) - 3 * c / 2 < 0 by linarith))).and
          (gt_mem_nhds (show c < 1 by linarith))
    obtain ⟨x, ⟨hx1, hx2⟩, hcx⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi c))).and self_mem_nhdsWithin).exists
    have hxS : x ∈ {x : ℝ | 0 < x ∧ x < 1 ∧ -Real.log (1 - x) ≤ 3 * x / 2} :=
      ⟨by linarith [hcx], hx2, by linarith⟩
    have : x ≤ c := le_csSup bddAbove_logCutoffSet hxS
    linarith [hcx]

/-- Both sharp first-order logarithmic inequalities. -/
@[dlmf 4.5.E1]
theorem log_one_add_bounds {x : ℝ} (hx : -1 < x) (hne : x ≠ 0) :
    x / (1 + x) < Real.log (1 + x) ∧ Real.log (1 + x) < x := by
  have hp : 0 < 1+x := by linarith
  have hn : 1+x ≠ 1 := by intro h; apply hne; linarith
  have hu := Real.log_lt_sub_one_of_pos hp hn
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) (inv_ne_one.mpr hn)
  rw [Real.log_inv] at hl
  have he : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  constructor
  · rw [he]; linarith
  · linarith

/-- The equivalent logarithmic inequalities below one. -/
@[dlmf 4.5.E2]
theorem neg_log_one_sub_bounds {x : ℝ} (hx : x < 1) (hne : x ≠ 0) :
    x < -Real.log (1 - x) ∧ -Real.log (1 - x) < x / (1 - x) := by
  have h := log_one_add_bounds (x := -x) (by linarith) (neg_ne_zero.mpr hne)
  have he : (-x)/(1-x) = -(x/(1-x)) := by ring
  rw [show 1+-x=1-x by ring] at h
  rw [he] at h
  constructor <;> linarith

/-- Strict form inside the exact cutoff; the printed closed endpoint has equality. -/
@[dlmf 4.5.E3]
theorem abs_log_one_sub_lt {x : ℝ} (hx : 0 < x) (hr : x < logInequalityCutoff) :
    |Real.log (1 - x)| < 3 * x / 2 := by
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, half_mem_logCutoffSet⟩ hr
  have h := neg_log_one_sub_lt_of_lt_mem_logCutoffSet hx hxy hy
  have hx1 : x < 1 := lt_trans hxy hy.2.1
  have hl : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [abs_of_neg hl]
  exact h

/-- Weak form through the exact cutoff. -/
@[dlmf 4.5.E3]
theorem abs_log_one_sub_le {x : ℝ} (hx : 0 < x) (hr : x ≤ logInequalityCutoff) :
    |Real.log (1 - x)| ≤ 3 * x / 2 := by
  rcases hr.lt_or_eq with hr | rfl
  · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, half_mem_logCutoffSet⟩ hr
    have h := neg_log_one_sub_lt_of_lt_mem_logCutoffSet hx hxy hy
    have hx1 : x < 1 := lt_trans hxy hy.2.1
    have hl : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [abs_of_neg hl]
    exact h.le
  · obtain ⟨h0, h1, h2⟩ := logInequalityCutoff_spec
    have hl : Real.log (1 - logInequalityCutoff) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [abs_of_neg hl]
    linarith

/-- The positive-parameter power bound for the logarithm. -/
@[dlmf 4.5.E5]
theorem log_le_rpow_sub_one {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ a * (x ^ (1 / a) - 1) := by
  have hy : 0 < x^(1/a) := Real.rpow_pos_of_pos hx _
  have h := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h
  have ha0 : a≠0 := ne_of_gt ha
  have hm := mul_le_mul_of_nonneg_left h ha.le
  convert hm using 1; field_simp

/-- The complex logarithm bound with full unit-disk range. -/
@[dlmf 4.5.E6]
theorem norm_log_one_add_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 + z)‖ ≤ -Real.log (1 - ‖z‖) := by
  have hr : ‖(‖z‖:ℂ)‖<1 := by simpa using hz
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hr)
  have hn : HasSum (fun n : ℕ => ‖(-1:ℂ)^(n+1)*z^n/n‖) (-Real.log (1-‖z‖)) := by
    convert hs using 1
    · ext n
      simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_natCast]
      rw [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
    · simp only [Complex.neg_re,Complex.log_re]
      rw [show (1:ℂ)-(‖z‖:ℂ)=((1-‖z‖:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (sub_pos.mpr hz).le]
  rw [← (Complex.hasSum_taylorSeries_log hz).tsum_eq]
  exact (norm_tsum_le_tsum_norm hn.summable).trans_eq hn.tsum_eq

/-- Exponential bounds for `1-x`. -/
@[dlmf 4.5.E7]
theorem exp_one_sub_bounds {x : ℝ} (hx : x < 1) (hne : x ≠ 0) :
    Real.exp (-x / (1 - x)) < 1 - x ∧ 1 - x < Real.exp (-x) := by
  have hp : 0 < 1-x := by linarith
  have h := neg_log_one_sub_bounds hx hne
  constructor
  · apply (Real.lt_log_iff_exp_lt hp).mp
    simpa only [neg_neg,neg_div] using neg_lt_neg h.2
  · apply (Real.log_lt_iff_lt_exp hp).mp
    linarith [h.1]

/-- The exponential upper bound below one. -/
@[dlmf 4.5.E9]
theorem exp_lt_one_div {x : ℝ} (hx : x < 1) (hne : x ≠ 0) : Real.exp x < 1 / (1 - x) := by
  have hp : 0 < 1-x := by linarith
  have hh := (log_one_add_bounds (x := -x) (by linarith) (neg_ne_zero.mpr hne)).2
  have hlog : x < Real.log ((1-x)⁻¹) := by rw [Real.log_inv];
                                           simp only [sub_eq_add_neg] at *; linarith [hh]
  simpa only [one_div] using (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (inv_pos.mpr hp))

/-- Bounds for `1-exp(-x)`. -/
@[dlmf 4.5.E10]
theorem one_sub_exp_neg_bounds {x : ℝ} (hx : -1 < x) (hne : x ≠ 0) :
    x / (1 + x) < 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) < x := by
  have h := exp_lt_one_div (x := -x) (by linarith) (neg_ne_zero.mpr hne)
  have hp : 1+x≠0 := by linarith
  have he : x/(1+x)=1-1/(1+x) := by field_simp; ring
  constructor
  · rw [he]; simpa only [show 1- -x=1+x by ring] using (sub_lt_sub_left h 1)
  · linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hne)]

/-- Bounds for `exp x-1`. -/
@[dlmf 4.5.E11]
theorem exp_sub_one_bounds {x : ℝ} (hx : x < 1) (hne : x ≠ 0) :
    x < Real.exp x - 1 ∧ Real.exp x - 1 < x / (1 - x) := by
  have he : 1/(1-x)-1=x/(1-x) := by field_simp; ring
  constructor
  · linarith [Real.add_one_lt_exp hne]
  · rw [← he]; exact sub_lt_sub_right (exp_lt_one_div hx hne) 1

/-- Exponential lower approximation to `1+x`. -/
@[dlmf 4.5.E12]
theorem exp_div_one_add_lt {x : ℝ} (hx : -1 < x) (hne : x ≠ 0) : Real.exp
    (x / (1 + x)) < 1 + x := by
  exact (Real.lt_log_iff_exp_lt (by linarith : 0<1+x)).mp
    (log_one_add_bounds hx hne).1

/-- Two-parameter exponential bounds, with both parameters positive. -/
@[dlmf 4.5.E13]
theorem rpow_one_add_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (x * y / (x + y)) < (1 + x / y) ^ y ∧
    (1 + x / y) ^ y < Real.exp x := by
  have hu : 0 < x/y := div_pos hx hy
  have h := log_one_add_bounds (x := x/y) (by linarith) (ne_of_gt hu)
  have he : y*(x/y/(1+x/y))=x*y/(x+y) := by
    field_simp
    ring
  have hleft : x*y/(x+y)<y*Real.log (1+x/y) := by
    rw [← he]; exact mul_lt_mul_of_pos_left h.1 hy
  have hright : y*Real.log (1+x/y)<x := by
    convert mul_lt_mul_of_pos_left h.2 hy using 1; field_simp
  rw [Real.rpow_def_of_pos (by linarith : 0<1+x/y)]
  constructor <;> apply Real.exp_lt_exp.mpr <;> nlinarith

/-- Exact nonzero cutoff for the linear exponential upper bound. -/
@[expose]
def expInequalityCutoff : ℝ := sSup {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2}

/-- The defining equation of `expInequalityCutoff`. -/
theorem expInequalityCutoff_def :
    expInequalityCutoff = sSup {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} := rfl

/-- Members of the exponential cutoff set lie below two. -/
private lemma lt_two_of_mem_expCutoffSet {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2}) :
    x < 2 := by
  have := Real.exp_pos (-x)
  linarith [hx.2]

/-- The exponential cutoff set is bounded above. -/
private lemma bddAbove_expCutoffSet : BddAbove {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} :=
  ⟨2, fun _ hx => (lt_two_of_mem_expCutoffSet hx).le⟩

/-- One belongs to the exponential cutoff set. -/
private lemma one_mem_expCutoffSet : (1:ℝ) ∈ {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} := by
  refine ⟨by norm_num, ?_⟩
  rw [Real.exp_neg]
  have := Real.exp_one_gt_d9
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

/-- Convexity bound below a member of the exponential cutoff set. -/
private lemma exp_neg_lt_of_lt_mem_expCutoffSet {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2}) :
    Real.exp (-x) < 1 - x / 2 := by
  obtain ⟨hy0, hy2⟩ := hy
  set t := x / y with ht
  have ht0 : 0 < t := div_pos hx hy0
  have ht1 : t < 1 := (div_lt_one hy0).mpr hxy
  have hc := strictConvexOn_exp.2 (mem_univ (-y)) (mem_univ (0:ℝ)) (by linarith) ht0
    (show 0 < 1 - t by linarith) (by ring)
  have he : t • (-y) + (1 - t) • (0:ℝ) = -x := by
    simp only [smul_eq_mul, ht, mul_zero, add_zero]; field_simp
  rw [he] at hc
  simp only [smul_eq_mul, Real.exp_zero, mul_one] at hc
  have : t * (1 - y / 2) + (1 - t) = 1 - x / 2 := by rw [ht]; field_simp; ring
  nlinarith

/-- The exponential cutoff and its exact equality case. -/
theorem expInequalityCutoff_spec  :
    0 < expInequalityCutoff ∧ expInequalityCutoff < 2 ∧
    Real.exp (-expInequalityCutoff) = 1 - expInequalityCutoff / 2 := by
  have hc1 : 1 ≤ expInequalityCutoff := le_csSup bddAbove_expCutoffSet one_mem_expCutoffSet
  have hc2 : expInequalityCutoff ≤ 2 :=
    csSup_le ⟨_, one_mem_expCutoffSet⟩ (fun _ hx => (lt_two_of_mem_expCutoffSet hx).le)
  set c := expInequalityCutoff with hcdef
  have hle : Real.exp (-c) - 1 + c / 2 ≤ 0 := by
    have hT : IsClosed {x : ℝ | x ∈ Icc (0:ℝ) 2 ∧ Real.exp (-x) - 1 + x / 2 ≤ 0} :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x) - 1 + x /
            2).continuousOn.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hsub : {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} ⊆
        {x : ℝ | x ∈ Icc (0:ℝ) 2 ∧ Real.exp (-x) - 1 + x / 2 ≤ 0} := by
      intro x hx
      exact ⟨⟨hx.1.le, (lt_two_of_mem_expCutoffSet hx).le⟩, by linarith [hx.2]⟩
    have hcl : c ∈ closure {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} :=
      csSup_mem_closure ⟨_, one_mem_expCutoffSet⟩ bddAbove_expCutoffSet
    exact (hT.closure_subset_iff.mpr hsub hcl).2
  have hlt2 : c < 2 := by
    rcases hc2.lt_or_eq with h | h
    · exact h
    · rw [h] at hle; have := Real.exp_pos (-2); linarith
  refine ⟨by linarith, hlt2, ?_⟩
  apply le_antisymm (by linarith)
  by_contra hlt
  push Not at hlt
  have hca : ContinuousAt (fun x : ℝ => Real.exp (-x) - 1 + x / 2) c := by fun_prop
  have hev : ∀ᶠ x in 𝓝 c, Real.exp (-x) - 1 + x / 2 < 0 :=
    hca.eventually (gt_mem_nhds (show Real.exp (-c) - 1 + c / 2 < 0 by linarith))
  obtain ⟨x, hx1, hcx⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi c))).and self_mem_nhdsWithin).exists
  have hxS : x ∈ {x : ℝ | 0 < x ∧ Real.exp (-x) ≤ 1 - x / 2} :=
    ⟨by linarith [show c < x from hcx], by linarith⟩
  have : x ≤ c := le_csSup bddAbove_expCutoffSet hxS
  linarith [show c < x from hcx]

/-- Strict form inside the exact cutoff. -/
@[dlmf 4.5.E14]
theorem exp_neg_lt_linear {x : ℝ} (hx : 0 < x) (hr : x < expInequalityCutoff) :
    Real.exp (-x) < 1 - x / 2 := by
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, one_mem_expCutoffSet⟩ hr
  exact exp_neg_lt_of_lt_mem_expCutoffSet hx hxy hy

/-- Weak form through the exact cutoff. -/
@[dlmf 4.5.E14]
theorem exp_neg_le_linear {x : ℝ} (hx : 0 < x) (hr : x ≤ expInequalityCutoff) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  rcases hr.lt_or_eq with hr | rfl
  · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, one_mem_expCutoffSet⟩ hr
    exact (exp_neg_lt_of_lt_mem_expCutoffSet hx hxy hy).le
  · exact expInequalityCutoff_spec.2.2.le

/-- Two-sided complex exponential estimate on the punctured unit disk. -/
@[dlmf 4.5.E15]
theorem norm_exp_sub_one_bounds {z : ℂ} (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    ‖z‖ / 4 < ‖Complex.exp z - 1‖ ∧ ‖Complex.exp z - 1‖ < 7 * ‖z‖ / 4 := by
  have he := Complex.exp_bound hz1.le (n := 3) (by norm_num)
  have hsum : (∑ m∈range 3,z^m/(m.factorial:ℂ))=1+z+z^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at he
  have hR : ‖Complex.exp z-1-z-z^2/2‖≤‖z‖^3*(2/9) := by
    convert he using 1
    · congr 1; ring
    · norm_num
  have h3 : ‖z‖^3<‖z‖ := by nlinarith [sq_nonneg ‖z‖,mul_pos hz (sub_pos.mpr hz1)]
  have h2 : ‖z‖^2<‖z‖ := by nlinarith
  have hs := norm_add_le (Complex.exp z-1-z-z^2/2) (z^2/2)
  rw [show (Complex.exp z-1-z-z^2/2)+(z^2/2)=Complex.exp z-1-z by ring] at hs
  have hn : ‖z^2/2‖=‖z‖^2/2 := by norm_num [norm_div,norm_pow]
  rw [hn] at hs
  have hsmall : ‖Complex.exp z-1-z‖<3*‖z‖/4 := by nlinarith
  have hu : ‖Complex.exp z-1‖≤‖Complex.exp z-1-z‖+‖z‖ := by
    simpa using norm_add_le (Complex.exp z-1-z) z
  have hl := norm_sub_norm_le z (Complex.exp z-1)
  rw [show ‖z-(Complex.exp z-1)‖=‖Complex.exp z-1-z‖ from norm_sub_rev _ _] at hl
  constructor <;> nlinarith

/-- Global complex exponential estimate. -/
@[dlmf 4.5.E16]
theorem norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 ∧
    Real.exp ‖z‖ - 1 ≤ ‖z‖ * Real.exp ‖z‖ := by
  constructor
  · simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-‖z‖)) (Real.exp_pos ‖z‖).le
    rw [← Real.exp_add] at h
    simp only [neg_add_cancel,Real.exp_zero] at h
    nlinarith

/-- Logarithm Taylor series with all convergent boundary points. -/
@[dlmf 4.6.E1]
theorem log_one_add_hasSum_closed {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ -1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℂ) ^ n * z ^ (n + 1) / (n + 1))
      atTop (𝓝 (Complex.log (1 + z))) := by
  convert Complex.tendsto_logTaylor_closed hz hne using 1
  funext N
  unfold Complex.logTaylor
  rw [Finset.sum_range_succ']
  simp [pow_add]

/-- Natural-order positive logarithm series on the closed disk, excluding its pole. -/
theorem logBoundary_one_sub {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, w ^ (n + 1) / (n + 1))
      atTop (𝓝 (-Complex.log (1 - w))) := by
  have hn : -w ≠ (-1 : ℂ) := by simpa using hne
  have h := (log_one_add_hasSum_closed (z := -w) (by simpa using hw) hn).neg
  convert h using 1
  · funext N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [neg_pow, pow_succ]
    have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, neg_one_sq, one_pow]
    have hd : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    linear_combination -(w ^ (n + 1)) * hs

/-- The real part of a translated closed-disk point is positive off its endpoint. -/
theorem logBoundary_one_add_re_pos {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ -1) :
    0 < (1 + w).re := by
  have hs := Complex.sq_norm w
  rw [Complex.normSq_apply] at hs
  have hr := (abs_le.mp (Complex.abs_re_le_norm w)).1
  by_contra hbad
  have he : w.re = -1 := by simp only [Complex.add_re, Complex.one_re] at hbad; linarith
  have hi : w.im = 0 := by nlinarith [sq_nonneg w.im, norm_nonneg w]
  apply hne
  exact Complex.ext (by simpa using he) (by simpa using hi)

/-- The principal logarithm quotient law for two points with positive real part. -/
theorem logBoundary_log_div {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (u / v) = Complex.log u - Complex.log v := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hua := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hva := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have he : Complex.exp (Complex.log u - Complex.log v) = u / v := by
    rw [Complex.exp_sub, Complex.exp_log hu0, Complex.exp_log hv0]
  rw [← he]
  apply Complex.log_exp
  · simp only [Complex.sub_im, Complex.log_im]
    linarith
  · simp only [Complex.sub_im, Complex.log_im]
    linarith

end DLMF.Elementary
