/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexKernels
import DLMFMathlib.MeasureTheory.Integral.IntervalIntegral

import DLMF.EllipticIntegrals.SpecialCases.CompleteAndFirstKinds
import DLMF.EllipticIntegrals.LegendrePrincipalValue
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.LegendreIdentities
import Carlson.TwoVariable.Reduction
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

/-!
# Third-kind elliptic integrals and Cauchy principal values

The special values and small-amplitude limits of `Π` combine with the
principal-value interpretation of `RC` (DLMF §19.6). Real integration paths
retain the nonvanishing or principal-value hypotheses stated by each result.

## Main results

* `incompleteEllipticPi_special`.
* `tendsto_incompleteEllipticPi_div`.

## Upstream results

* `TauCeti.ofReal_mul_mem_slitPlane` from `TauCeti.Analysis.Complex.SlitPlane`.
-/

public noncomputable section

open Complex Set Filter
open scoped Real Topology
open DLMF.Core
open DLMF.JacobiElliptic

namespace DLMF.EllipticIntegrals

/-- DLMF 19.6.11: `Π(0, α², k) = 0` and `Π(φ, 0, 0) = φ` for all complex `φ`, `α²`, `k`. -/
@[dlmf 19.6.E11]
theorem incompleteEllipticPi_special (φ α2 k : ℂ) : incompleteEllipticPi 0 α2 k = 0 ∧
    incompleteEllipticPi φ 0 0 = φ := by
  refine ⟨principalValueSegmentIntegral_zero _ _, ?_⟩
  rw [incompleteEllipticPi_zero, (incompleteEllipticF_special φ 0).2.1]

/-- DLMF 19.6.11: `Π(φ, 1, 0) = tan φ` for real `|φ| < π/2`. -/
@[dlmf 19.6.E11]
theorem incompleteEllipticPi_one_zero {φ : ℝ} (hφ : |φ| < π / 2) :
    incompleteEllipticPi φ 1 0 = Real.tan φ := by
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ], by linarith [le_abs_self φ]⟩
  have hsub : ∀ θ ∈ uIcc (0 : ℝ) φ, |θ| ≤ |φ| := by
    intro θ hθ
    rcases le_total 0 φ with h | h
    · rw [uIcc_of_le h] at hθ
      rw [abs_of_nonneg h, abs_of_nonneg hθ.1]; exact hθ.2
    · rw [uIcc_of_ge h] at hθ
      rw [abs_of_nonpos h, abs_of_nonpos hθ.2]; linarith [hθ.1]
  have hcθ : ∀ θ ∈ uIcc (0 : ℝ) φ, Real.cos φ ≤ Real.cos θ := by
    intro θ hθ
    rw [← Real.cos_abs θ, ← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      (hsub θ hθ)
  rw [incompleteEllipticPi_eq_primitive (δ := Real.cos φ ^ 2) (by positivity)]
  · rw [primitive_ofReal]
    have hpt : ∀ θ ∈ uIcc (0 : ℝ) φ, (1 - (1 : ℂ) * Complex.sin (θ : ℂ) ^ 2)⁻¹ *
        (1 - (0 : ℂ) ^ 2 * Complex.sin (θ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
          ((1 / Real.cos θ ^ 2 : ℝ) : ℂ) := by
      intro θ _
      simp only [one_mul, ← Complex.cos_sq', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, sub_zero, one_cpow, mul_one]
      push_cast; simp
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
    congr 1
    have hd : ∀ θ ∈ uIcc (0 : ℝ) φ, HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := fun θ hθ =>
      Real.hasDerivAt_tan (hc.trans_le (hcθ θ hθ)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ => ?_
      exact pow_ne_zero 2 (hc.trans_le (hcθ θ hθ)).ne'
  · intro t ht
    have hθ : (t * φ) ∈ uIcc (0 : ℝ) φ := by
      rcases le_total 0 φ with h | h
      · rw [uIcc_of_le h]; exact ⟨mul_nonneg ht.1 h, mul_le_of_le_one_left h ht.2⟩
      · rw [uIcc_of_ge h]; exact ⟨by nlinarith [ht.2], mul_nonpos_of_nonneg_of_nonpos ht.1 h⟩
    have : (1 - (1 : ℂ) * Complex.sin ((t : ℂ) * (φ : ℂ)) ^ 2) =
        ((Real.cos (t * φ) ^ 2 : ℝ) : ℂ) := by
      rw [one_mul, ← Complex.cos_sq']; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := hcθ _ hθ
    nlinarith

/-- DLMF 19.6.12: with `c = csc²φ ≠ α²`, for real `0 < φ < π/2` and real `α²`
(Cauchy principal values when `α² > c`),
`Π(φ, α², 0) = R_C(c - 1, c - α²)`,
`Π(φ, α², 1) = (R_C(c, c - 1) - α² R_C(c, c - α²))/(1 - α²)` (`α² ≠ 1`), and
`Π(φ, 1, 1) = (R_C(c, c - 1) + √c/(c - 1))/2`. -/
@[dlmf 19.6.E12]
theorem incompleteEllipticPi_special_RC {φ α2 : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2)
    (hα : α2 ≠ 1 / Real.sin φ ^ 2) :
    incompleteEllipticPi φ α2 0 =
        symmetricEllipticRC (1 / Real.sin φ ^ 2 - 1 : ℝ) (1 / Real.sin φ ^ 2 - α2 : ℝ) ∧
      (α2 ≠ 1 → incompleteEllipticPi φ α2 1 =
        (symmetricEllipticRC (1 / Real.sin φ ^ 2 : ℝ) (1 / Real.sin φ ^ 2 - 1 : ℝ) -
          α2 * symmetricEllipticRC (1 / Real.sin φ ^ 2 : ℝ)
              (1 / Real.sin φ ^ 2 - α2 : ℝ)) / (1 - α2)) ∧
      incompleteEllipticPi φ 1 1 =
          (symmetricEllipticRC (1 / Real.sin φ ^ 2 : ℝ) (1 / Real.sin φ ^ 2 - 1 : ℝ) +
        (Real.sqrt (1 / Real.sin φ ^ 2) / (1 / Real.sin φ ^ 2 - 1) : ℝ)) / 2 := by
  let c : ℝ := 1 / Real.sin φ ^ 2
  have hc1 : 1 < c := one_lt_csc_sq h0 h1
  have hc : 0 < c := by linarith
  have hcm : 0 < c - 1 := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcs : c * Real.sin φ ^ 2 = 1 := by dsimp [c]; field_simp [hs.ne']
  have hks0 : 1 - (0 : ℂ) ^ 2 * (Real.sin φ : ℂ) ^ 2 ∈ slitPlane := by
    norm_num
  have hks1 : 1 - (1 : ℂ) ^ 2 * (Real.sin φ : ℂ) ^ 2 ∈ slitPlane := by
    have hr : 0 < 1 - Real.sin φ ^ 2 := by nlinarith [sq_pos_of_pos hs]
    convert ofReal_mem_slitPlane.mpr hr using 1
    push_cast
    ring
  have hP0 := incompleteEllipticPi_eq_symmetricEllipticRF_add_RJ h0 h1.le hks0 hα
  have hP1 := incompleteEllipticPi_eq_symmetricEllipticRF_add_RJ h0 h1.le hks1 hα
  have hP11 := incompleteEllipticPi_eq_symmetricEllipticRF_add_RJ h0 h1.le hks1
    (show (1 : ℝ) ≠ 1 / Real.sin φ ^ 2 by change 1 ≠ c; linarith)
  change incompleteEllipticPi φ α2 0 =
    symmetricEllipticRF ((c : ℂ) - 1) ((c : ℂ) - (0 : ℂ) ^ 2) c + (α2 : ℂ) / 3 *
      symmetricEllipticRJ ((c : ℂ) - 1) ((c : ℂ) - (0 : ℂ) ^ 2) c (c - α2 : ℝ) at hP0
  change incompleteEllipticPi φ α2 1 =
    symmetricEllipticRF ((c : ℂ) - 1) ((c : ℂ) - (1 : ℂ) ^ 2) c + (α2 : ℂ) / 3 *
      symmetricEllipticRJ ((c : ℂ) - 1) ((c : ℂ) - (1 : ℂ) ^ 2) c (c - α2 : ℝ) at hP1
  change incompleteEllipticPi φ 1 1 =
    symmetricEllipticRF ((c : ℂ) - 1) ((c : ℂ) - (1 : ℂ) ^ 2) c + (1 : ℂ) / 3 *
      symmetricEllipticRJ ((c : ℂ) - 1) ((c : ℂ) - (1 : ℂ) ^ 2) c (c - 1 : ℝ) at hP11
  have hp : c - α2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hJ0 := mul_symmetricEllipticRJ_self_right_ofReal hcm hc hp
  have hJ1 := mul_symmetricEllipticRJ_self_right_ofReal hc hcm hp
  rw [symmetricEllipticRJ_comm_left, symmetricEllipticRJ_comm_right] at hJ1
  have hRC0 : symmetricEllipticRF (c - 1 : ℝ) c c = symmetricEllipticRC (c - 1 : ℝ) c :=
    (symmetricEllipticRC_eq_symmetricEllipticRF _
      (not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hc))).symm
  have hRC1 : symmetricEllipticRF (c - 1 : ℝ) (c - 1 : ℝ) c =
      symmetricEllipticRC c (c - 1 : ℝ) := by
    rw [symmetricEllipticRF_comm_right, symmetricEllipticRF_comm_left]
    exact (symmetricEllipticRC_eq_symmetricEllipticRF _
      (not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hcm))).symm
  have hRD := symmetricEllipticRD_self_right_of_mem_slitPlane
    (ofReal_mem_slitPlane.mpr hc) (ofReal_mem_slitPlane.mpr hcm)
    (by exact_mod_cast (show c ≠ c - 1 by linarith))
  rw [Carlson.ofReal_cpow_half hc.le] at hRD
  change incompleteEllipticPi φ α2 0 = symmetricEllipticRC (c - 1 : ℝ) (c - α2 : ℝ) ∧
    (α2 ≠ 1 → incompleteEllipticPi φ α2 1 =
      (symmetricEllipticRC c (c - 1 : ℝ) - α2 * symmetricEllipticRC c (c - α2 : ℝ)) /
        (1 - α2)) ∧
    incompleteEllipticPi φ 1 1 =
      (symmetricEllipticRC c (c - 1 : ℝ) + (Real.sqrt c / (c - 1) : ℝ)) / 2
  constructor
  · push_cast at hRC0 hJ0 hP0 ⊢
    norm_num only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hP0
    rw [hRC0] at hP0
    linear_combination hP0 - (1 / 3 : ℂ) * hJ0
  constructor
  · intro hα1
    push_cast at hRC1 hJ1 hP1 ⊢
    norm_num only [one_pow] at hP1
    rw [hRC1] at hP1
    have ha : (1 : ℂ) - α2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hα1)
    apply (eq_div_iff ha).mpr
    linear_combination (1 - (α2 : ℂ)) * hP1 + (α2 : ℂ) / 3 * hJ1
  · push_cast at hRC1 hP11 hRD ⊢
    norm_num only [one_pow] at hP11
    rw [hRC1, symmetricEllipticRJ_comm_right, symmetricEllipticRJ_comm_left] at hP11
    change incompleteEllipticPi φ 1 1 = _ + (1 : ℂ) / 3 *
      symmetricEllipticRD (c : ℂ) ((c : ℂ) - 1) ((c : ℂ) - 1) at hP11
    norm_num [show (c : ℂ) - 1 - c = -1 by ring] at hRD
    linear_combination hP11 + (1 / 3 : ℂ) * hRD

/-- DLMF 19.6.13: with `Δ = √(1 - k² sin²φ)`, for real `|φ| < π/2` and `k` in the
principal domain `1 - k² ∈ ℂ \ (-∞, 0]`,
`Π(φ, k², k) = (E(φ, k) - k² sin φ cos φ/Δ)/k'²` and
`Π(φ, 1, k) = F(φ, k) - (E(φ, k) - Δ tan φ)/k'²`. -/
@[dlmf 19.6.E13]
theorem incompleteEllipticPi_special_k {φ : ℝ} (hφ : |φ| < π / 2) {k : ℂ}
    (hk : 1 - k ^ 2 ∈ slitPlane) :
    incompleteEllipticPi φ (k ^ 2) k = (incompleteEllipticE φ k - k ^ 2 * Real.sin φ * Real.cos φ /
        (1 - k ^ 2 * (Real.sin φ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) / (1 - k ^ 2) ∧
      incompleteEllipticPi φ 1 k = incompleteEllipticF φ k - (incompleteEllipticE φ k -
        (1 - k ^ 2 * (Real.sin φ : ℂ) ^ 2) ^ (1 / 2 : ℂ) * Real.tan φ) / (1 - k ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := Complex.exists_pos_le_norm_one_sub_mul_sin_sq hk
  refine ⟨by rw [incompleteEllipticPi_ofReal_eq_integral_of_norm_ge hδ (fun t _ => h _),
               integral_inv_ellipticDelta_cube hk], ?_⟩
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ], by linarith [le_abs_self φ]⟩
  have hcθ : ∀ t ∈ Icc (0 : ℝ) 1, Real.cos φ ≤ Real.cos (t * φ) := by
    intro t ht
    rw [← Real.cos_abs (t * φ), ← Real.cos_abs φ]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [incompleteEllipticPi_ofReal_eq_integral_of_norm_ge (δ := Real.cos φ ^ 2) (by positivity),
      SpecialCaseIntegrals.integral_sec_sq_mul_inv_ellipticDelta hk hφ]
  intro t ht
  have : (1 - 1 * (Real.sin (t * φ) : ℂ) ^ 2) = ((Real.cos (t * φ) ^ 2 : ℝ) : ℂ) := by
    have h1 : (Real.sin (t * φ) : ℂ) ^ 2 + (Real.cos (t * φ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (t * φ)
    rw [ofReal_pow]
    linear_combination -h1
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := hcθ t ht
  nlinarith

/-- DLMF 19.6.14: `Π(π/2, α², k) = Π(α², k)`. -/
@[dlmf 19.6.E14]
theorem incompleteEllipticPi_pi_div_two (α2 k : ℂ) : incompleteEllipticPi (π / 2) α2 k =
    completeEllipticPi α2 k := rfl

/-- DLMF 19.6.14: `lim_{φ→0} Π(φ, α², k)/φ = 1`. -/
@[dlmf 19.6.E14]
theorem tendsto_incompleteEllipticPi_div (α2 k : ℂ) :
    Tendsto (fun φ : ℂ => incompleteEllipticPi φ α2 k / φ) (𝓝[≠] 0) (𝓝 1) := by
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (fun θ => (1 - α2 * Complex.sin θ ^ 2)⁻¹ *
      (1 - k ^ 2 * Complex.sin θ ^ 2) ^ (-(1 / 2 : ℂ))) z := by
    have hc : Continuous fun θ : ℂ => 1 - α2 * Complex.sin θ ^ 2 := by fun_prop
    filter_upwards [Complex.eventually_continuousAt_one_sub_mul_sin_sq_cpow (k ^ 2) (-(1/2)),
      hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp : (fun θ : ℂ =>
        1 - α2 * Complex.sin θ ^ 2) 0 ≠ 0))] with z h1 h2
    exact (hc.continuousAt.inv₀ h2).mul h1
  have := Complex.tendsto_integral_mul_comp_mul_div hf
  simp only [Complex.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, inv_one, one_cpow, mul_one] at this
  refine this.congr' ?_
  -- near 0, the principal value is the ordinary integral
  have hc : Continuous fun θ : ℂ => ‖1 - α2 * Complex.sin θ ^ 2‖ := by fun_prop
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) <
      ‖1 - α2 * Complex.sin 0 ^ 2‖)))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)] with φ hφ
  rw [incompleteEllipticPi_eq_primitive (δ := 1 / 2) (by norm_num), primitive_eq_integral]
  intro t ht
  refine le_of_lt (hfr _ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hφ ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖φ‖ ≤ 1 * ‖φ‖ := by gcongr; exact ht.2
    _ < _ := by rwa [one_mul]

/-! ### §19.6(v) `R_C(x, y)` -/

/-! ### Principal values of `R_C` -/

section PrincipalValue

open MeasureTheory

/-- Symmetric excision of a shrinking interval about `c` does not change the limit of a set
integral of an integrable function. -/
theorem tendsto_setIntegral_diff_Icc_nhdsGT {g : ℝ → ℂ} {s : Set ℝ}
    (hg : IntegrableOn g s) (c : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t in s \ Icc (c - ε) (c + ε), g t) (𝓝[>] 0)
      (𝓝 (∫ t in s, g t)) := by
  have he : ∀ ε : ℝ, ∫ t in s \ Icc (c - ε) (c + ε), g t =
      ∫ t in s, (Icc (c - ε) (c + ε))ᶜ.indicator g t := by
    intro ε
    rw [setIntegral_indicator measurableSet_Icc.compl, sdiff_eq]
  simp only [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun ε =>
      (hg.aestronglyMeasurable.indicator measurableSet_Icc.compl)
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ (Icc (c - ε) (c + ε))ᶜ
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  · have hae : ∀ᵐ t ∂(volume.restrict s), t ≠ c :=
      ae_restrict_of_ae (by
        rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton c)
    filter_upwards [hae] with t htc
    have hpos : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr htc)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hmem : t ∈ (Icc (c - ε) (c + ε))ᶜ := by
      intro h
      have : |t - c| ≤ ε := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      linarith [hε.2]
    rw [indicator_of_mem hmem]

/-- Multiplying an integrable function on `(0, ∞)` by `(t + 1)/(t - q)` keeps it integrable
off a neighbourhood of `q`. -/
private lemma integrableOn_mul_add_one_div_sub {k : ℝ → ℂ} (hk : IntegrableOn k (Ioi 0))
    {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => k t * (((t : ℂ) + 1) / ((t : ℂ) - q)))
      (Ioi 0 \ Icc (q - ε) (q + ε)) := by
  have hm : MeasurableSet (Ioi (0 : ℝ) \ Icc (q - ε) (q + ε)) :=
    measurableSet_Ioi.diff measurableSet_Icc
  refine Integrable.mono' ((hk.mono_set sdiff_subset).norm.mul_const (1 + (q + 1) / ε))
    ((hk.mono_set sdiff_subset).aestronglyMeasurable.mul
      (by fun_prop : Measurable fun t : ℝ => ((t : ℂ) + 1) / ((t : ℂ) - q)).aestronglyMeasurable)
    ((ae_restrict_mem hm).mono fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have htq : ε < |t - q| := by
    by_contra hc
    push Not at hc
    exact ht.2 ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩
  rw [norm_mul]
  gcongr
  rw [show ((t : ℂ) + 1) / ((t : ℂ) - q) = ((((t + 1) / (t - q)) : ℝ) : ℂ) by push_cast; rfl,
    norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < t + 1)]
  have hap : 0 < |t - q| := hε.trans htq
  rw [div_le_iff₀ hap]
  have h1 : t + 1 ≤ |t - q| + (q + 1) := by linarith [le_abs_self (t - q)]
  have h2 : (q + 1) / ε * |t - q| ≥ q + 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith
  nlinarith

/-- The kernel `((t + x)^{1/2} (t + 1))⁻¹` is integrable on `(0, ∞)` for admissible `x`. -/
private lemma integrableOn_rc_kernel_one {x : ℂ} (hx : x ∈ slitPlane ∨ x = 0) :
    IntegrableOn (fun t : ℝ => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + 1))⁻¹) (Ioi 0) := by
  have h1 : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  refine (integrableOn_symmetricEllipticRF_integrand hx h1 h1).congr_fun (fun t _ => ?_)
    measurableSet_Ioi
  simp only [mul_assoc, cpow_half_mul_cpow_half]

/-- The `R_C` kernel with a negative pole parameter `-q` is integrable off a neighbourhood of
the pole. -/
private lemma integrableOn_rc_kernel_neg {x : ℂ} (hx : x ∈ slitPlane ∨ x = 0) {q ε : ℝ}
    (hq : 0 < q) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) - q))⁻¹)
      (Ioi 0 \ Icc (q - ε) (q + ε)) := by
  refine (integrableOn_mul_add_one_div_sub (integrableOn_rc_kernel_one hx) hq hε).congr_fun
    (fun t ht => ?_) (measurableSet_Ioi.diff measurableSet_Icc)
  have h1 : (t : ℂ) + 1 ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr (by linarith [ht.1.out])
  simp only [mul_inv, div_eq_mul_inv]
  rw [mul_assoc, ← mul_assoc ((t : ℂ) + 1)⁻¹, inv_mul_cancel₀ h1]; ring


/-- `t ↦ ((t + x)^{1/2})⁻¹` is real-differentiable at `t > 0` for admissible `x`. -/
private lemma differentiableAt_inv_cpow_half {x : ℂ} (hx : x ∈ slitPlane ∨ x = 0) {t : ℝ}
    (ht : 0 < t) :
    DifferentiableAt ℝ (fun u : ℝ => (((u : ℂ) + x) ^ (1 / 2 : ℂ))⁻¹) t := by
  have hs := ofReal_pos_add_mem_slitPlane ht hx
  have he : DifferentiableAt ℂ (fun w : ℂ => ((w + x) ^ (1 / 2 : ℂ))⁻¹) (t : ℂ) :=
    ((differentiableAt_id.add_const x).cpow_const hs).inv (ofReal_pos_add_cpow_half_ne_zero ht hx)
  exact he.hasDerivAt.comp_ofReal.differentiableAt

/-- For `x ∈ ℂ \ (-∞, 0]` and `q > 0` the symmetric truncations of
`∫₀^∞ dt/(√(t + x)(t - q))` about `t = q` converge: the principal value defining
`R_C(x, -q)` exists. -/
private lemma exists_tendsto_integral_rc_truncated {x : ℂ} (hx : x ∈ slitPlane) {q : ℝ}
    (hq : 0 < q) :
    ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (q - ε) (q + ε),
      (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) - q))⁻¹) (𝓝[>] 0) (𝓝 L) := by
  set A : ℝ → Set ℝ := fun ε => Ioi (0 : ℝ) \ Icc (q - ε) (q + ε) with hA
  have hAm : ∀ ε, MeasurableSet (A ε) := fun ε => measurableSet_Ioi.diff measurableSet_Icc
  set f : ℝ → ℂ := fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) - q))⁻¹ with hf
  set h : ℝ → ℂ := fun t => (((t : ℂ) + 0) ^ (1 / 2 : ℂ) * ((t : ℂ) - q))⁻¹ with hh
  set c : ℂ := (q : ℂ) ^ (1 / 2 : ℂ) / ((q : ℂ) + x) ^ (1 / 2 : ℂ) with hc
  set g : ℝ → ℂ := fun t => f t - c * h t with hg
  set φ : ℝ → ℂ := fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ))⁻¹ - c * (((t : ℂ) + 0) ^ (1 / 2 : ℂ))⁻¹
    with hφ
  have hx' : x ∈ slitPlane ∨ x = 0 := Or.inl hx
  have h0' : (0 : ℂ) ∈ slitPlane ∨ (0 : ℂ) = 0 := Or.inr rfl
  have hfi : ∀ ε, 0 < ε → IntegrableOn f (A ε) := fun ε hε =>
    integrableOn_rc_kernel_neg hx' hq hε
  have hhi : ∀ ε, 0 < ε → IntegrableOn h (A ε) := fun ε hε =>
    integrableOn_rc_kernel_neg h0' hq hε
  have hφq : φ q = 0 := by
    have h1 := ofReal_pos_add_cpow_half_ne_zero hq hx'
    have h2 := ofReal_pos_add_cpow_half_ne_zero hq h0'
    simp only [hφ, hc]
    field_simp
    simp
  have hgφ : ∀ t, t ≠ q → g t = dslope φ q t := by
    intro t htq
    rw [dslope_of_ne _ htq, slope_def_module, hφq, sub_zero]
    simp only [hg, hf, hh, hφ, mul_inv, real_smul, ofReal_inv, ofReal_sub]
    ring
  have hφc : ContinuousOn (dslope φ q) (Icc (q / 2) (3 * q / 2)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hd : DifferentiableAt ℝ φ t :=
      (differentiableAt_inv_cpow_half hx' ht0).sub
        ((differentiableAt_inv_cpow_half h0' ht0).const_mul c)
    rcases eq_or_ne t q with rfl | htq
    · exact (continuousAt_dslope_same.mpr hd).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne htq).mpr hd.continuousAt).continuousWithinAt
  have hgm : IntegrableOn g (Icc (q / 2) (3 * q / 2)) := by
    refine hφc.integrableOn_Icc.congr_fun_ae ?_
    have hae : ∀ᵐ t ∂(volume.restrict (Icc (q / 2) (3 * q / 2))), t ≠ q :=
      ae_restrict_of_ae (by
        rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton q)
    filter_upwards [hae] with t ht
    exact (hgφ t ht).symm
  have hgo : IntegrableOn g (A (q / 2)) :=
    (hfi _ (by linarith)).sub ((hhi _ (by linarith)).const_mul c)
  have hgi : IntegrableOn g (Ioi 0) := by
    refine (hgo.union hgm).mono_set fun t ht => ?_
    by_cases h' : t ∈ Icc (q - q / 2) (q + q / 2)
    · right; exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    · left; exact ⟨ht, h'⟩
  have hlh := tendsto_integral_symmetricEllipticRC_truncated (x := 0) (y := -q) le_rfl (by linarith)
  simp only [neg_neg, ofReal_zero, ofReal_neg, ← sub_eq_add_neg] at hlh
  refine ⟨(∫ t in Ioi (0 : ℝ), g t) + c * (2 * symmetricEllipticRC 0 (-(q : ℂ))), ?_⟩
  refine ((tendsto_setIntegral_diff_Icc_nhdsGT hgi q).add (hlh.const_mul c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_const_mul, ← integral_add (hgi.mono_set sdiff_subset)
    ((hhi ε hε).const_mul c)]
  refine setIntegral_congr_fun (hAm ε) fun t _ => ?_
  simp only [hg, hh, hf]
  ring


/-- Scaling of the symmetric truncations of the principal-value `R_C` integral. -/
private lemma integral_rc_truncated_mul {l : ℝ} (hl : 0 < l) (x : ℂ) (q ε : ℝ) :
    ∫ t in Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε),
        (((t : ℂ) + l * x) ^ (1 / 2 : ℂ) * ((t : ℂ) - (l * q : ℝ)))⁻¹ =
      (((l : ℂ) ^ (1 / 2 : ℂ))⁻¹) * ∫ s in Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l),
        (((s : ℂ) + x) ^ (1 / 2 : ℂ) * ((s : ℂ) - q))⁻¹ := by
  set F : ℝ → ℂ := fun t => (((t : ℂ) + l * x) ^ (1 / 2 : ℂ) * ((t : ℂ) - (l * q : ℝ)))⁻¹
    with hF
  set f : ℝ → ℂ := fun s => (((s : ℂ) + x) ^ (1 / 2 : ℂ) * ((s : ℂ) - q))⁻¹ with hf
  have hm1 : MeasurableSet (Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε)) :=
    measurableSet_Ioi.diff measurableSet_Icc
  have hm2 : MeasurableSet (Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l)) :=
    measurableSet_Ioi.diff measurableSet_Icc
  have hFl : ∀ s, F (l * s) = ((l : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (l : ℂ)⁻¹ * f s := by
    intro s
    simp only [hF, hf]
    rw [show ((l * s : ℝ) : ℂ) + l * x = (l : ℂ) * ((s : ℂ) + x) by push_cast; ring,
      TauCeti.ofReal_mul_cpow hl.le,
      show ((l * s : ℝ) : ℂ) - (l * q : ℝ) = (l : ℂ) * ((s : ℂ) - q) by push_cast; ring]
    simp only [mul_inv]
    ring
  have hind : ∀ s, (Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε)).indicator F (l * s) =
      (Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l)).indicator
        (fun s => ((l : ℂ) ^ (1 / 2 : ℂ))⁻¹ * (l : ℂ)⁻¹ * f s) s := by
    intro s
    have hmem : l * s ∈ Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε) ↔
        s ∈ Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l) := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Icc]
      have e1 : l * (q - ε / l) = l * q - ε := by field_simp
      have e2 : l * (q + ε / l) = l * q + ε := by field_simp
      have h1 : l * q - ε ≤ l * s ↔ q - ε / l ≤ s := by
        rw [← e1]; constructor <;> intro h <;> nlinarith
      have h2 : l * s ≤ l * q + ε ↔ s ≤ q + ε / l := by
        rw [← e2]; constructor <;> intro h <;> nlinarith
      rw [mul_pos_iff_of_pos_left hl, h1, h2]
    by_cases hs : s ∈ Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l)
    · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, hFl]
    · rw [indicator_of_notMem (fun h => hs (hmem.mp h)), indicator_of_notMem hs]
  rw [← integral_indicator hm1, ← integral_indicator hm2]
  have h := Measure.integral_comp_mul_left
    ((Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε)).indicator F) l
  simp only [hind] at h
  rw [integral_indicator hm2, integral_const_mul, abs_inv, abs_of_pos hl] at h
  rw [integral_indicator hm2, show (∫ y, (Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε)).indicator
      F y) = l • (l⁻¹ • ∫ y, (Ioi (0 : ℝ) \ Icc (l * q - ε) (l * q + ε)).indicator F y) by
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul], ← h]
  have hl' : (l : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
  rw [real_smul]
  generalize (∫ a in Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l), f a) = I
  field_simp


/-- The principal-value truncations of `R_C(x, -q)` converge for admissible `x`. -/
private lemma exists_tendsto_integral_rc_truncated' {x : ℂ} (hx : IsCarlsonArgument x) {q : ℝ}
    (hq : 0 < q) :
    ∃ L : ℂ, Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (q - ε) (q + ε),
      (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) - q))⁻¹) (𝓝[>] 0) (𝓝 L) := by
  rcases hx with hx | rfl
  · exact exists_tendsto_integral_rc_truncated hx hq
  · have hlh := tendsto_integral_symmetricEllipticRC_truncated (x := 0) (y := -q)
        le_rfl (by linarith)
    simp only [neg_neg, ofReal_zero, ofReal_neg, ← sub_eq_add_neg] at hlh
    exact ⟨_, hlh⟩

/-- DLMF 19.6.15, homogeneity of `R_C` (including the principal-value case). -/
private lemma symmetricEllipticRC_ofReal_mul {l : ℝ} (hl : 0 < l) {x y : ℂ}
    (hx : IsCarlsonArgument x)
    (hy : y ≠ 0) :
    symmetricEllipticRC (l * x) (l * y) = (l : ℂ) ^ (-(1 / 2 : ℂ)) * symmetricEllipticRC x y := by
  by_cases hys : y ∈ slitPlane
  · rcases hx with hx | rfl
    · rw [symmetricEllipticRC_eq_carlsonRC (TauCeti.ofReal_mul_mem_slitPlane hl hx)
        (TauCeti.ofReal_mul_mem_slitPlane hl hys), symmetricEllipticRC_eq_carlsonRC hx hys,
        Carlson.TwoVariable.carlsonRC_mul_of_pos hl hx hys]
      norm_num
    · rw [mul_zero, symmetricEllipticRC_eq_symmetricEllipticRF 0
          (not_isNegReal_of_mem_slitPlane (TauCeti.ofReal_mul_mem_slitPlane hl hys)),
        symmetricEllipticRF_zero_left (TauCeti.ofReal_mul_mem_slitPlane hl hys)
          (TauCeti.ofReal_mul_mem_slitPlane hl hys),
        symmetricEllipticRC_eq_symmetricEllipticRF 0 (not_isNegReal_of_mem_slitPlane hys),
        symmetricEllipticRF_zero_left hys hys]
      have h1 : (![(l : ℂ) * y, (l : ℂ) * y] : Fin 2 → ℂ) = fun _ => (l : ℂ) * y := by
        funext i; fin_cases i <;> rfl
      have h2 : (![y, y] : Fin 2 → ℂ) = fun _ => y := by funext i; fin_cases i <;> rfl
      rw [h1, h2,
        symmetricEllipticR_const _ _ (TauCeti.ofReal_mul_mem_slitPlane hl hys) (by norm_num),
        symmetricEllipticR_const _ _ hys (by norm_num), TauCeti.ofReal_mul_cpow hl.le]
      ring
  · have hneg : IsNegReal y := by
      rw [mem_slitPlane_iff] at hys
      push Not at hys
      refine ⟨hys.2, lt_of_le_of_ne hys.1 fun h => hy ?_⟩
      exact Complex.ext h hys.2
    set q : ℝ := -y.re with hqdef
    have hq : 0 < q := by rw [hqdef]; linarith [hneg.2]
    have hyq : y = -((q : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hqdef, hneg.1]
    have hneg' : IsNegReal ((l : ℂ) * y) := ⟨by simp [hneg.1], by
      simp only [re_ofReal_mul]; exact mul_neg_of_pos_of_neg hl hneg.2⟩
    obtain ⟨L, hL⟩ := exists_tendsto_integral_rc_truncated' hx hq
    have hT1 : ∀ ε : ℝ, (∫ t in Ioi (0 : ℝ) \ Icc (-y.re - ε) (-y.re + ε),
        (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹) =
        ∫ t in Ioi (0 : ℝ) \ Icc (q - ε) (q + ε), (((t : ℂ) + x) ^ (1 / 2 : ℂ) *
          ((t : ℂ) - q))⁻¹ := by
      intro ε; rw [hyq]; simp only [hqdef, neg_re, ofReal_re, neg_neg, ← sub_eq_add_neg]
    have hTl : ∀ ε : ℝ, (∫ t in Ioi (0 : ℝ) \ Icc (-((l : ℂ) * y).re - ε)
        (-((l : ℂ) * y).re + ε), (((t : ℂ) + l * x) ^ (1 / 2 : ℂ) * ((t : ℂ) + l * y))⁻¹) =
        ((l : ℂ) ^ (1 / 2 : ℂ))⁻¹ * ∫ s in Ioi (0 : ℝ) \ Icc (q - ε / l) (q + ε / l),
          (((s : ℂ) + x) ^ (1 / 2 : ℂ) * ((s : ℂ) - q))⁻¹ := by
      intro ε
      rw [← integral_rc_truncated_mul hl x q ε]
      have hre : -((l : ℂ) * y).re = l * q := by
        rw [re_ofReal_mul, hqdef]; ring
      rw [hre]
      congr 1
      funext t
      rw [hyq]
      push_cast
      ring_nf
    have hdiv : Tendsto (fun ε : ℝ => ε / l) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_id.div_const l).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hl
    have hLl : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (-((l : ℂ) * y).re - ε)
        (-((l : ℂ) * y).re + ε), (((t : ℂ) + l * x) ^ (1 / 2 : ℂ) * ((t : ℂ) + l * y))⁻¹)
        (𝓝[>] 0) (𝓝 (((l : ℂ) ^ (1 / 2 : ℂ))⁻¹ * L)) := by
      simp only [hTl]
      exact (hL.comp hdiv).const_mul _
    have hL1 : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (-y.re - ε) (-y.re + ε),
        (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹) (𝓝[>] 0) (𝓝 L) := by
      simp only [hT1]; exact hL
    rw [symmetricEllipticRC_eq_cauchyPV hneg', symmetricEllipticRC_eq_cauchyPV hneg,
        principalValueIoi,
        principalValueIoi,
      hLl.limUnder_eq, hL1.limUnder_eq, cpow_neg]
    ring

end PrincipalValue

/-- DLMF 19.6.15: `R_C(x, x) = x^{-1/2}` (`x ∈ ℂ \ (-∞, 0]`);
`R_C(λx, λy) = λ^{-1/2} R_C(x, y)` (real `λ > 0`, `x` not a negative real, `y ≠ 0`);
`R_C(0, y) = (π/2) y^{-1/2}` for `|ph y| < π`; and `R_C(0, y) = 0` for `y < 0` (principal
value). -/
@[dlmf 19.6.E15]
theorem symmetricEllipticRC_special :
    (∀ x : ℂ, x ∈ slitPlane → symmetricEllipticRC x x = x ^ (-(1 / 2 : ℂ))) ∧
      (∀ (l : ℝ) (x y : ℂ), 0 < l → IsCarlsonArgument x → y ≠ 0 →
        symmetricEllipticRC (l * x) (l * y) = (l : ℂ) ^ (-(1 / 2 : ℂ)) * symmetricEllipticRC x y) ∧
      (∀ y : ℂ, y ∈ slitPlane → symmetricEllipticRC 0 y = π / 2 * y ^ (-(1 / 2 : ℂ))) ∧
      (∀ y : ℝ, y < 0 → symmetricEllipticRC 0 y = 0) := by
  refine ⟨fun x hx => ?_, fun l x y hl hx hy => symmetricEllipticRC_ofReal_mul hl hx hy,
    fun y hy => ?_, fun y hy => ?_⟩
  · rw [symmetricEllipticRC_eq_symmetricEllipticR hx hx]
    have : (![x, x] : Fin 2 → ℂ) = fun _ => x := by funext i; fin_cases i <;> rfl
    rw [this, symmetricEllipticR_const _ _ hx]
    norm_num
    rw [show (3/2 : ℂ) = 1/2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]
    exact mul_ne_zero (by norm_num) Gamma_one_half_ne_zero
  · rw [symmetricEllipticRC_eq_symmetricEllipticRF 0 (not_isNegReal_of_mem_slitPlane hy),
      symmetricEllipticRF_zero_left hy hy]
    have : (![y, y] : Fin 2 → ℂ) = fun _ => y := by funext i; fin_cases i <;> rfl
    rw [this, symmetricEllipticR_const _ _ hy (by norm_num)]
  · rw [← ofReal_zero, (symmetricEllipticRC_of_neg hy le_rfl).2.2]
    simp

/-- DLMF 19.6.15: `R_C(x, y) → +∞` as `y → 0+` or `y → 0-`, for real `x > 0`. -/
@[dlmf 19.6.E15]
theorem tendsto_symmetricEllipticRC_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y : ℝ => (symmetricEllipticRC x y).re) (𝓝[≠] 0) atTop := by
  have hi : Tendsto (fun y : ℝ => y) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun y : ℝ => Real.sqrt (x - y)) (𝓝[≠] 0) (𝓝 (Real.sqrt x)) := by
    simpa using ((tendsto_const_nhds (x := x)).sub hi).sqrt
  have hsum : Tendsto (fun y : ℝ => Real.sqrt x + Real.sqrt (x - y)) (𝓝[≠] 0)
      (𝓝 (2 * Real.sqrt x)) := by simpa [two_mul] using hs.const_add (Real.sqrt x)
  have hlog := (Real.continuousAt_log (by positivity : 2 * Real.sqrt x ≠ 0)).tendsto.comp hsum
  have hmain := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hl := hlog.add_atTop hmain
  have hfinal := hl.atTop_mul_pos (by positivity : 0 < (Real.sqrt x)⁻¹) (hs.inv₀ (by positivity))
  apply hfinal.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds] with y hy0 hyx
  have hy0 : y ≠ 0 := by simpa using hy0
  have hxy : 0 < x - y := by linarith
  have hyabs : 0 < |y| := abs_pos.mpr hy0
  have hr : symmetricEllipticRC x y =
      ((Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt |y|) /
          Real.sqrt (x - y) : ℝ) : ℂ) := by
    rcases hy0.lt_or_gt with hy | hy
    · simpa only [abs_of_neg hy] using (symmetricEllipticRC_of_neg hy hx.le).2.2
    · simpa only [abs_of_pos hy] using (symmetricEllipticRC_of_gt hy hyx).2
  rw [hr, ofReal_re, Real.log_div (by positivity) (by positivity), Real.log_sqrt hyabs.le,
    Real.log_abs]
  dsimp only [Function.comp_def]
  ring

end DLMF.EllipticIntegrals
