/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Artanh
import DLMF.EllipticIntegrals.SymmetricIntegrals
import DLMF.EllipticIntegrals.SymmetricRCAddition
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Carlson.Elliptic.ReductionRelations
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Hypergeometric.Identities.Whipple
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.LegendreDefinitions

/-!
# Legendre's integrals: the function `R_C` of DLMF §19.2(iv)

The definitions of DLMF §19.2 are in `DLMF.EllipticIntegrals.Legendre`; this file states the
results on the function `R_C = symmetricEllipticRC` (§19.2(iv)). The statements of
§19.2(i)–(iii) live in `DLMF.EllipticIntegrals.LegendreDefinitions`.

## Main results

* `symmetricEllipticRC_eq_integral`, `symmetricEllipticRC_eq_cauchyPV`: the integral of `R_C` (DLMF
  19.2.17).
* `symmetricEllipticRC_of_lt`, `symmetricEllipticRC_of_gt`, `symmetricEllipticRC_of_neg`: `R_C` in
  elementary functions (DLMF 19.2.18–19.2.20).
* `symmetricEllipticRC_eq_integral_segment`, `symmetricEllipticRC_eq_integral_RC`: DLMF 19.2.21,
  19.2.22.

## Implementation notes

The complex `R_C` averaging identity follows from the repeated-node `R_F` average in the
right half-plane and analytic continuation along nonnegative real translations. Joint
analyticity under the compact angular integral uses
`TauCeti.analyticAt_integral_smul`.

The negative-real `R_C` formula is proved by evaluating the symmetrically truncated integral
with a logarithmic primitive. Mathlib's FTC lemmas for derivatives of constant sign provide
integrability on both sides, including the square-root singularity at the endpoint `x = 0`.

## References

* NIST DLMF §19.2.
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Real Topology

open DLMF.Core

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### §19.2(iv) The function `R_C(x, y)` -/

/-- DLMF 19.2.17: for `y` not a negative real number, `R_C(x, y) = ½ ∫₀^∞ dt/(√(t+x)(t+y))`
(ACQ19C's `symmetricEllipticRC`; a Cauchy principal value when `y < 0`). -/
@[dlmf 19.2.E17]
theorem symmetricEllipticRC_eq_integral {x y : ℂ} (hy : ¬IsNegReal y) :
    symmetricEllipticRC x y =
      (1 / 2) * ∫ t in Ioi (0 : ℝ), (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹ := by
  simp [symmetricEllipticRC, hy]

/-- DLMF 19.2.17 (principal-value case): for `y < 0`, `R_C(x, y)` is one half of the Cauchy
principal value of `∫₀^∞ dt/(√(t+x)(t+y))` at `t = -y`. -/
@[dlmf 19.2.E17]
theorem symmetricEllipticRC_eq_cauchyPV {x y : ℂ} (hy : IsNegReal y) :
    symmetricEllipticRC x y =
      (1 / 2) * principalValueIoi
          (fun t => (((t : ℂ) + x) ^ (1 / 2 : ℂ) * ((t : ℂ) + y))⁻¹) (-y.re) := by
  simp [symmetricEllipticRC, hy]

/-- `R_C(0, y) = (π/2) y^{-1/2}` for `y ∈ ℂ \ (-∞, 0]` (via `R_F(0, y, y)`, DLMF 19.16.20). -/
private lemma symmetricEllipticRC_zero_left {y : ℂ} (hy : y ∈ slitPlane) :
    symmetricEllipticRC 0 y = π / 2 * y ^ (-(1 / 2 : ℂ)) := by
  rw [symmetricEllipticRC_eq_symmetricEllipticRF 0 (not_isNegReal_of_mem_slitPlane hy),
    symmetricEllipticRF_zero_left hy hy]
  have : (![y, y] : Fin 2 → ℂ) = fun _ => y := by funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_const _ _ hy (by norm_num)]

/-- `R_C(x, x) = x^{-1/2}` for `x ∈ ℂ \ (-∞, 0]` (DLMF 19.16.11 with `R_C = R_{-1/2}(1/2, 1)`). -/
private lemma symmetricEllipticRC_self {x : ℂ} (hx : x ∈ slitPlane) :
    symmetricEllipticRC x x = x ^ (-(1 / 2 : ℂ)) := by
  rw [symmetricEllipticRC_eq_symmetricEllipticR hx hx]
  have : (![x, x] : Fin 2 → ℂ) = fun _ => x := by funext i; fin_cases i <;> rfl
  rw [this, symmetricEllipticR_const _ _ hx]
  norm_num
  rw [show (3/2 : ℂ) = 1/2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]
  exact mul_ne_zero (by norm_num) Gamma_one_half_ne_zero

/-- `R_C(0, y) = (π/2)/√y` for real `y > 0`. -/
private lemma symmetricEllipticRC_zero_left_ofReal {y : ℝ} (hy : 0 < y) :
    symmetricEllipticRC 0 y = ((π / 2 / Real.sqrt y : ℝ) : ℂ) := by
  rw [symmetricEllipticRC_zero_left (by simpa using hy),
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hy.le, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
  push_cast; ring

/-- For `0 < y < x`, `artanh √((x-y)/x) = ln((√x + √(x-y))/√y)`. -/
private lemma artanh_sqrt_eq_log {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    Real.artanh (Real.sqrt ((x - y) / x)) =
      Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt y) := by
  have hx : 0 < x := hy.trans hxy
  have ha : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hb : 0 < Real.sqrt (x - y) := Real.sqrt_pos.2 (by linarith)
  have hc : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hbx : Real.sqrt (x - y) < Real.sqrt x := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hs : Real.sqrt ((x - y) / x) = Real.sqrt (x - y) / Real.sqrt x := Real.sqrt_div' _ hx.le
  have hs1 : Real.sqrt (x - y) / Real.sqrt x < 1 := (div_lt_one ha).2 hbx
  rw [hs, Real.artanh_eq_half_log ⟨by linarith [div_pos hb ha], hs1.le⟩]
  have hsq : (1 + Real.sqrt (x - y) / Real.sqrt x) / (1 - Real.sqrt (x - y) / Real.sqrt x) =
      ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt y) ^ 2 := by
    have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have h2 : Real.sqrt (x - y) ^ 2 = x - y := Real.sq_sqrt (by linarith)
    have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne : Real.sqrt x - Real.sqrt (x - y) ≠ 0 := by linarith
    field_simp
    rw [h3]; nlinarith [h1, h2]
  rw [hsq, Real.log_pow]; push_cast; ring

/-- DLMF 19.2.18: for `0 ≤ x < y`,
`R_C(x, y) = (y-x)^{-1/2} arctan √((y-x)/x) = (y-x)^{-1/2} arccos √(x/y)` (the arctan form for
`x > 0`). -/
@[dlmf 19.2.E18]
theorem symmetricEllipticRC_of_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    symmetricEllipticRC x y = ((Real.arccos (Real.sqrt (x / y)) / Real.sqrt (y - x) : ℝ) : ℂ) ∧
      (0 < x → symmetricEllipticRC x y =
        ((Real.arctan (Real.sqrt ((y - x) / x)) / Real.sqrt (y - x) : ℝ) : ℂ)) := by
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.lt_or_eq with hx | rfl
  · have h : symmetricEllipticRC x y =
        ((Real.arccos (Real.sqrt (x / y)) / Real.sqrt (y - x) : ℝ) : ℂ) := by
      rw [symmetricEllipticRC_eq_carlsonRC (by simpa using hx) (by simpa using hy),
        Carlson.TwoVariable.carlsonRC_of_lt hx hxy]
    refine ⟨h, fun _ => ?_⟩
    rw [h]
    congr 3
    have hz : 0 < Real.sqrt (x / y) := Real.sqrt_pos.mpr (div_pos hx hy)
    rw [Real.arccos_eq_arctan hz]
    congr 1
    have h1 : 1 - Real.sqrt (x / y) ^ 2 = (y - x) / y := by
      rw [Real.sq_sqrt (div_pos hx hy).le]; field_simp
    rw [h1, Real.sqrt_div' _ hy.le, Real.sqrt_div' _ hy.le, Real.sqrt_div' _ hx.le]
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    field_simp
  · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
    rw [show ((0 : ℝ) : ℂ) = 0 by simp, symmetricEllipticRC_zero_left_ofReal hy]
    simp

/-- DLMF 19.2.19: for `0 < y < x`,
`R_C(x, y) = (x-y)^{-1/2} artanh √((x-y)/x) = (x-y)^{-1/2} ln((√x + √(x-y))/√y)`. -/
@[dlmf 19.2.E19]
theorem symmetricEllipticRC_of_gt {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    symmetricEllipticRC x y =
        ((Real.artanh (Real.sqrt ((x - y) / x)) / Real.sqrt (x - y) : ℝ) : ℂ) ∧
      symmetricEllipticRC x y =
        ((Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt y) / Real.sqrt (x - y) : ℝ) :
          ℂ) := by
  have hx : 0 < x := hy.trans hxy
  have h : symmetricEllipticRC x y = ((Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt y) /
      Real.sqrt (x - y) : ℝ) : ℂ) := by
    rw [symmetricEllipticRC_eq_carlsonRC (by simpa using hx) (by simpa using hy),
      Carlson.TwoVariable.carlsonRC_of_gt hy hxy]
  exact ⟨by rw [h, artanh_sqrt_eq_log hy hxy], h⟩

/-- The logarithmic primitive of the real RC kernel away from its pole. -/
private lemma hasDerivAt_rcNeg_primitive {x y t : ℝ} (hx : 0 ≤ x) (hy : y < 0) (ht : 0 < t)
    (h : t + y ≠ 0) :
    HasDerivAt (fun u : ℝ => (Real.log (u + y) -
      2 * Real.log (Real.sqrt (u + x) + Real.sqrt (x - y))) / Real.sqrt (x - y))
      (Real.sqrt (t + x) * (t + y))⁻¹ t := by
  have hs : 0 < Real.sqrt (t + x) := Real.sqrt_pos.mpr (by linarith)
  have ha : 0 < Real.sqrt (x - y) := Real.sqrt_pos.mpr (by linarith)
  have hsq := Real.sq_sqrt (show 0 ≤ t + x by linarith)
  have haq := Real.sq_sqrt (show 0 ≤ x - y by linarith)
  have hd := (((hasDerivAt_id t).add_const y).log h).sub
    (((((hasDerivAt_id t).add_const x).sqrt (by dsimp; linarith)).add_const (Real.sqrt (x - y))).log
      (show Real.sqrt (t + x) + Real.sqrt (x - y) ≠ 0 by positivity) |>.const_mul 2)
  simp only [id_eq] at hd
  convert hd.div_const (Real.sqrt (x - y)) using 1
  field_simp [h, hs.ne', ha.ne', show Real.sqrt (t + x) + Real.sqrt (x - y) ≠ 0 by positivity]
  nlinarith
/-- The logarithmic RC primitive vanishes at infinity. -/
private lemma tendsto_rcNeg_primitive_atTop {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    Tendsto (fun t : ℝ => (Real.log (t + y) -
      2 * Real.log (Real.sqrt (t + x) + Real.sqrt (x - y))) / Real.sqrt (x - y))
      atTop (𝓝 0) := by
  let a := Real.sqrt (x - y)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ht : Tendsto (fun t : ℝ => Real.sqrt (t + x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ x tendsto_id)
  have hi : Tendsto (fun t : ℝ => a / Real.sqrt (t + x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hr : Tendsto (fun t : ℝ =>
      (1 - a / Real.sqrt (t + x)) / (1 + a / Real.sqrt (t + x))) atTop (𝓝 1) := by
    convert ((tendsto_const_nhds.sub hi).div (tendsto_const_nhds.add hi)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)) using 1; norm_num
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
  have hld := hl.div_const a
  simp only [Real.log_one, zero_div] at hld
  apply hld.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-y))] with t ht'
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht'
  have hty : 0 < t + y := by have := lt_of_le_of_lt (le_max_right 0 (-y)) ht'; linarith
  have hs : 0 < Real.sqrt (t + x) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 0 < Real.sqrt (t + x) - a := by
    have hsq := Real.sq_sqrt (show 0 ≤ t + x by linarith)
    have haq := Real.sq_sqrt (show 0 ≤ x - y by linarith)
    change 0 < Real.sqrt (t + x) - Real.sqrt (x - y)
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have he : t + y = (Real.sqrt (t + x) - a) * (Real.sqrt (t + x) + a) := by
    have hsq := Real.sq_sqrt (show 0 ≤ t + x by linarith)
    have haq := Real.sq_sqrt (show 0 ≤ x - y by linarith)
    dsimp [a]
    nlinarith
  have hrat : (1 - a / Real.sqrt (t + x)) / (1 + a / Real.sqrt (t + x)) =
      (Real.sqrt (t + x) - a) / (Real.sqrt (t + x) + a) := by field_simp
  dsimp only [Function.comp_def]
  rw [hrat, Real.log_div hs1.ne' (by positivity), he, Real.log_mul hs1.ne' (by positivity)]
  dsimp [a]
  ring
/-- The RC primitive is continuous away from its logarithmic pole, including at zero. -/
private lemma continuousAt_rcNeg_primitive {x y t : ℝ} (hx : 0 ≤ x) (hy : y < 0) (ht : t + y ≠ 0) :
    ContinuousAt (fun u : ℝ => (Real.log (u + y) -
      2 * Real.log (Real.sqrt (u + x) + Real.sqrt (x - y))) / Real.sqrt (x - y)) t := by
  have ha : 0 < Real.sqrt (x - y) := Real.sqrt_pos.mpr (by linarith)
  apply ContinuousAt.div_const
  apply ContinuousAt.sub
  · exact (continuousAt_id.add_const y).log ht
  · apply ContinuousAt.const_mul
    apply ContinuousAt.log
    · fun_prop
    · positivity
/-- The real RC integral with a symmetric interval removed is the sum of its two primitive
differences. -/
private lemma integral_rcNeg_kernel_truncated {x y ε : ℝ} (hx : 0 ≤ x) (hy : y < 0) (he : 0 < ε)
    (hec : ε < -y) :
    let F := fun u : ℝ => (Real.log (u + y) -
      2 * Real.log (Real.sqrt (u + x) + Real.sqrt (x - y))) / Real.sqrt (x - y)
    (∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε), (Real.sqrt (t + x) * (t + y))⁻¹) =
      F (-y - ε) - F 0 - F (-y + ε) := by
  let F := fun u : ℝ => (Real.log (u + y) -
    2 * Real.log (Real.sqrt (u + x) + Real.sqrt (x - y))) / Real.sqrt (x - y)
  let f := fun t : ℝ => (Real.sqrt (t + x) * (t + y))⁻¹
  have hF (t : ℝ) (ht : t + y ≠ 0) : ContinuousAt F t := continuousAt_rcNeg_primitive hx hy ht
  have hD (t : ℝ) (ht : 0 < t) (hty : t + y ≠ 0) : HasDerivAt F (f t) t :=
    hasDerivAt_rcNeg_primitive hx hy ht hty
  have hleftcont : ContinuousOn F (Icc 0 (-y - ε)) := by
    intro t ht
    exact (hF t (by linarith [ht.2])).continuousWithinAt
  have hleft : IntegrableOn f (Ioo 0 (-y - ε)) := by
    have hi := intervalIntegral.integrableOn_deriv_of_nonneg hleftcont.neg
      (fun t ht => (hD t ht.1 (by linarith [ht.2])).neg) (fun t ht => ?_)
    · rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      simpa using hi.neg
    · dsimp [f]
      have : t + y < 0 := by linarith [ht.2]
      exact neg_nonneg.mpr (inv_nonpos.mpr (by nlinarith [Real.sqrt_nonneg (t + x)]))
  have hleftval : (∫ t in Ioo 0 (-y - ε), f t) = F (-y - ε) - F 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : 0 ≤ -y - ε)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hleftcont
      (fun t ht => hD t ht.1 (by linarith [ht.2]))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hrightD : ∀ t ∈ Ioi (-y + ε), HasDerivAt F (f t) t := by
    intro t ht
    change -y + ε < t at ht
    exact hD t (by linarith [ht]) (by linarith [ht])
  have hrightpos : ∀ t ∈ Ioi (-y + ε), 0 ≤ f t := by
    intro t ht
    change -y + ε < t at ht
    dsimp [f]
    have : 0 < t + y := by linarith [ht]
    positivity
  have hright := integrableOn_Ioi_deriv_of_nonneg
    (hF (-y + ε) (by linarith)).continuousWithinAt hrightD hrightpos
        (tendsto_rcNeg_primitive_atTop hx hy)
  have hrightval := integral_Ioi_of_hasDerivAt_of_nonneg
    (hF (-y + ε) (by linarith)).continuousWithinAt hrightD hrightpos
        (tendsto_rcNeg_primitive_atTop hx hy)
  have hset : Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε) = Ioo 0 (-y - ε) ∪ Ioi (-y + ε) := by
    ext t
    simp only [Set.mem_sdiff, mem_Ioi, mem_Icc, mem_union, mem_Ioo]
    constructor
    · rintro ⟨ht, h⟩
      by_cases h1 : t < -y - ε
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge fun h2 => h ⟨by linarith, h2⟩)
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨h1, by rintro ⟨h3, h4⟩; linarith⟩
      · exact ⟨show 0 < t by linarith, by rintro ⟨h3, h4⟩; linarith⟩
  change (∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε), f t) = _
  rw [hset, setIntegral_union (by
    apply disjoint_left.mpr
    intro t ht1 ht2
    have h1 := ht1.2
    have h2 : -y + ε < t := ht2
    linarith) measurableSet_Ioi hleft hright, hleftval, hrightval]
  ring
/-- The logarithms at the two sides of the RC pole cancel in the symmetric truncation limit. -/
private lemma tendsto_integral_rcNeg_kernel_truncated {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε),
      (Real.sqrt (t + x) * (t + y))⁻¹) (𝓝[>] 0)
      (𝓝 (-(Real.log y - 2 * Real.log (Real.sqrt x + Real.sqrt (x - y))) / Real.sqrt (x - y))) := by
  let a := Real.sqrt (x - y)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hc : Continuous (fun ε : ℝ =>
      (2 * Real.log (Real.sqrt (-y + ε + x) + a) - 2 * Real.log (Real.sqrt (-y - ε + x) + a)) / a -
      (Real.log y - 2 * Real.log (Real.sqrt x + a)) / a) := by
    have hp (s : ℝ → ℝ) (hs : Continuous s) :
        Continuous (fun ε => Real.log (Real.sqrt (s ε) + a)) :=
      ((Real.continuous_sqrt.comp hs).add_const a).log
        (fun ε => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha).ne')
    exact (((hp _ (by fun_prop)).const_mul 2).sub
      ((hp _ (by fun_prop)).const_mul 2) |>.div_const a).sub continuous_const
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [add_zero, sub_zero, sub_self, zero_div, zero_sub] at hl
  have hl' : Tendsto (fun ε : ℝ =>
      (2 * Real.log (Real.sqrt (-y + ε + x) + a) - 2 * Real.log (Real.sqrt (-y - ε + x) + a)) / a -
      (Real.log y - 2 * Real.log (Real.sqrt x + a)) / a) (𝓝[>] 0)
      (𝓝 (-(Real.log y - 2 * Real.log (Real.sqrt x + Real.sqrt (x - y))) / Real.sqrt (x - y))) := by
    simpa only [a, neg_div] using hl
  apply hl'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < -y by linarith)).filter_mono nhdsWithin_le_nhds]
    with ε he hec
  rw [integral_rcNeg_kernel_truncated hx hy he hec]
  dsimp [a]
  rw [show -y - ε + y = -ε by ring, show -y + ε + y = ε by ring, Real.log_neg_eq_log]
  ring_nf
/-- The complex symmetric truncations of the RC kernel converge to the real logarithmic value. -/
private lemma tendsto_integral_rcNeg_kernel_truncated_complex {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε),
      (((t : ℂ) + (x : ℂ)) ^ (1 / 2 : ℂ) * ((t : ℂ) + (y : ℂ)))⁻¹) (𝓝[>] 0)
      (𝓝 ((-(Real.log y - 2 * Real.log (Real.sqrt x + Real.sqrt (x - y))) /
        Real.sqrt (x - y) : ℝ) : ℂ)) := by
  have hcast (ε : ℝ) :
      (∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε),
        (((t : ℂ) + (x : ℂ)) ^ (1 / 2 : ℂ) * ((t : ℂ) + (y : ℂ)))⁻¹) =
        ((∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε),
          (Real.sqrt (t + x) * (t + y))⁻¹ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Icc)
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpow : ((t : ℂ) + (x : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (t + x) : ℂ) := by
      rw [← ofReal_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by linarith : 0 ≤ t + x), ← Real.sqrt_eq_rpow]
    dsimp only
    rw [hpow]
    push_cast
    rfl
  have hl := Complex.continuous_ofReal.tendsto _ |>.comp
      (tendsto_integral_rcNeg_kernel_truncated hx hy)
  simpa only [Function.comp_def, hcast] using hl

/-- For real `x ≥ 0 > y`, the symmetric truncations of `∫₀^∞ dt/(√(t+x)(t+y))` about `t = -y`
converge to `2 R_C(x, y)`: the Cauchy principal value defining `R_C` exists. -/
theorem tendsto_integral_symmetricEllipticRC_truncated {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ) \ Icc (-y - ε) (-y + ε),
      (((t : ℂ) + (x : ℂ)) ^ (1 / 2 : ℂ) * ((t : ℂ) + (y : ℂ)))⁻¹) (𝓝[>] 0)
      (𝓝 (2 * symmetricEllipticRC x y)) := by
  have hl' := tendsto_integral_rcNeg_kernel_truncated_complex hx hy
  convert hl' using 2
  rw [symmetricEllipticRC_eq_cauchyPV
      (show IsNegReal (y : ℂ) by exact ⟨by simp, by simpa using hy⟩),
    principalValueIoi, ofReal_re, hl'.limUnder_eq]
  ring

/-- The negative-real RC principal value equals its real logarithmic expression. -/
private lemma symmetricEllipticRC_of_neg_log {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
    symmetricEllipticRC x y = ((Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt (-y)) /
      Real.sqrt (x - y) : ℝ) : ℂ) := by
  have ha : 0 < Real.sqrt (x - y) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < Real.sqrt (-y) := Real.sqrt_pos.mpr (by linarith)
  have hl' := tendsto_integral_rcNeg_kernel_truncated_complex hx hy
  rw [symmetricEllipticRC_eq_cauchyPV
      (show IsNegReal (y : ℂ) by exact ⟨by simp, by simpa using hy⟩),
    principalValueIoi, ofReal_re, hl'.limUnder_eq]
  rw [Real.log_div (by positivity) hb.ne', Real.log_sqrt (by linarith : 0 ≤ -y),
    ← Real.log_neg_eq_log y]
  push_cast
  ring

/-- DLMF 19.2.20: for `y < 0 ≤ x` the Cauchy principal value is hyperbolic:
`R_C(x, y) = √(x/(x-y)) R_C(x-y, -y) = (x-y)^{-1/2} artanh √(x/(x-y))
= (x-y)^{-1/2} ln((√x + √(x-y))/√(-y))`. -/
@[dlmf 19.2.E20]
theorem symmetricEllipticRC_of_neg {x y : ℝ} (hy : y < 0) (hx : 0 ≤ x) :
    symmetricEllipticRC x y = (Real.sqrt (x / (x - y)) : ℂ) * symmetricEllipticRC (x - y) (-y) ∧
      symmetricEllipticRC x y =
        ((Real.artanh (Real.sqrt (x / (x - y))) / Real.sqrt (x - y) : ℝ) : ℂ) ∧
      symmetricEllipticRC x y =
        ((Real.log ((Real.sqrt x + Real.sqrt (x - y)) / Real.sqrt (-y)) / Real.sqrt (x - y) : ℝ) :
          ℂ) := by
  have hlog := symmetricEllipticRC_of_neg_log hx hy
  have hxy : 0 < x - y := by linarith
  have hy' : 0 < -y := by linarith
  rcases hx.eq_or_lt with hx0 | hx
  · subst x
    have hs : Real.sqrt (-y) ≠ 0 := (Real.sqrt_pos.mpr hy').ne'
    simp only [Real.sqrt_zero, zero_add, zero_sub, div_self hs, Real.log_one,
      zero_div, ofReal_zero] at hlog
    simp only [ofReal_zero]
    rw [hlog]
    simp [hs]
  · have ha : 0 < Real.sqrt (x - y) := Real.sqrt_pos.mpr hxy
    have hb : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hc := symmetricEllipticRC_of_gt hy' (by linarith : -y < x - y)
    have hat := artanh_sqrt_eq_log hy' (by linarith : -y < x - y)
    rw [show x - y- -y = x by ring, add_comm (Real.sqrt (x - y))] at hc hat
    have he : Real.sqrt (x / (x - y)) = Real.sqrt x / Real.sqrt (x - y) := Real.sqrt_div' _ hxy.le
    refine ⟨?_, ?_, hlog⟩
    · rw [hlog, ← ofReal_sub, ← ofReal_neg, hc.2, he]
      push_cast
      field_simp [ofReal_ne_zero.mpr hb.ne', ofReal_ne_zero.mpr ha.ne']
    · rw [hlog, hat]

/-- The substitution `u = v²` in a unit-interval integral. -/
private lemma integral_sq_subst (h : ℂ → ℂ) :
    ∫ v in (0 : ℝ)..1, h ((v : ℂ) ^ 2) =
      (1 / 2) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (-(1 / 2) : ℂ) * h u := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have himg : (fun v : ℝ => v ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨by nlinarith [hv.1], by nlinarith [hv.1, hv.2]⟩
    · intro hu
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1, ?_⟩, Real.sq_sqrt hu.1.le⟩
      rw [Real.sqrt_lt' one_pos]; simpa using hu.2
  have H := integral_image_eq_integral_abs_deriv_smul (f := fun v : ℝ => v ^ 2)
    (f' := fun v => 2 * v) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun v _ => by simpa using (hasDerivAt_pow 2 v).hasDerivWithinAt)
    (fun a ha b hb hab => (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).mp hab)
    (fun u : ℝ => (u : ℂ) ^ (-(1 / 2) : ℂ) * h u)
  rw [himg] at H
  rw [H, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv0 : 0 < v := hv.1
  have hc : ((v ^ 2 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = (v : ℂ)⁻¹ := by
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (sq_nonneg v), ← ofReal_inv]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    norm_num [Real.rpow_neg_one]
  rw [hc, abs_of_pos (by positivity : 0 < 2 * v), real_smul, ofReal_pow]
  push_cast
  field_simp [ofReal_ne_zero.mpr hv0.ne']

/-- DLMF 19.2.21: if the segment with endpoints `x` and `y` lies in `ℂ \ (-∞, 0]`,
`R_C(x, y) = ∫₀¹ (v²x + (1-v²)y)^{-1/2} dv`. It follows from Euler's integral (19.23.10) after
factoring `y^{-1/2}` along the segment and substituting `u = v²`. -/
@[dlmf 19.2.E21]
theorem symmetricEllipticRC_eq_integral_segment {x y : ℂ} (h : segment ℝ x y ⊆ slitPlane) :
    symmetricEllipticRC x y =
      ∫ v in (0 : ℝ)..1, ((v : ℂ) ^ 2 * x + (1 - (v : ℂ) ^ 2) * y) ^ (-(1 / 2 : ℂ)) := by
  have hx : x ∈ slitPlane := h (left_mem_segment ℝ x y)
  have hy : y ∈ slitPlane := h (right_mem_segment ℝ x y)
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u : ℂ) * y + (u : ℂ) * x ∈ slitPlane := by
    intro u hu
    refine h ⟨u, 1 - u, hu.1, by linarith [hu.2], by ring, ?_⟩
    simp only [real_smul]; push_cast; ring
  have hy0 : y ≠ 0 := slitPlane_ne_zero hy
  set w := x / y with hw
  obtain ⟨hw1, harg1⟩ := Carlson.arg_add_arg_segment_mem hseg (u := 1) ⟨zero_le_one, le_rfl⟩
  simp only [ofReal_one, sub_self, one_mul, zero_add] at hw1 harg1
  have hwmem : (![w, 1] : Fin 2 → ℂ) ∈ Carlson.carlsonRSlitDomain :=
    vec2_mem_carlsonRSlitDomain hw1 one_mem_slitPlane
  have hyarg := mem_slitPlane_iff_arg.mp hy
  have hxarg := mem_slitPlane_iff_arg.mp hx
  have harg : ∀ i, arg y + arg ((![w, 1] : Fin 2 → ℂ) i) ∈ Ioo (-π) π := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine ⟨harg1.1, lt_of_le_of_ne harg1.2 fun he => hxarg.1 ?_⟩
      rw [show x = y * w by rw [hw]; field_simp, arg_mul hy0 (slitPlane_ne_zero hw1) harg1, he]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        arg_one, add_zero]
      exact ⟨neg_pi_lt_arg y, lt_of_le_of_ne (arg_le_pi y) hyarg.1⟩
  have hR := symmetricEllipticR_mul (1 / 2) ![1 / 2, 1] hwmem hy harg
  have hxy : (fun i => y * (![w, 1] : Fin 2 → ℂ) i) = ![x, y] := by
    funext i; fin_cases i
    · simp [hw]; field_simp
    · simp
  rw [hxy] at hR
  rw [symmetricEllipticRC_eq_symmetricEllipticR hx hy, hR,
    symmetricEllipticR_eq_integral_unitInterval (a' := 1) (by norm_num) (by norm_num)
      (by simp [Fin.sum_univ_two]) hwmem,
    inv_betaIntegral (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, Carlson.Gamma_three_halves, Gamma_one, mul_one]
  have hcongr : ∀ v ∈ uIcc (0 : ℝ) 1,
      ((v : ℂ) ^ 2 * x + (1 - (v : ℂ) ^ 2) * y) ^ (-(1 / 2 : ℂ)) =
        y ^ (-(1 / 2 : ℂ)) * (fun u : ℂ => (1 - u + u * w) ^ (-(1 / 2 : ℂ))) ((v : ℂ) ^ 2) := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have hv2 : v ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg v, by nlinarith [hv.1, hv.2]⟩
    have := Carlson.segment_cpow_eq hseg hv2 (-(1 / 2 : ℂ))
    push_cast at this
    simp only
    rw [← hw] at this
    rw [show (v : ℂ) ^ 2 * x + (1 - (v : ℂ) ^ 2) * y = (1 - (v : ℂ) ^ 2) * y + (v : ℂ) ^ 2 * x by
      ring, this]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sq_subst (fun u : ℂ => (1 - u + u * w) ^ (-(1 / 2 : ℂ))),
    mul_div_assoc, div_self Gamma_one_half_ne_zero, mul_one]
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_self, cpow_zero, mul_one, sub_add_cancel, one_cpow]
  norm_num

/-- DLMF 19.2.22: if the segment with endpoints `x` and `y` lies in
`ℂ \ (-∞, 0]`, `R_C(x, y) = (2/π) ∫₀^{π/2} R_C(y, x cos²θ + y sin²θ) dθ`. -/
@[dlmf 19.2.E22]
theorem symmetricEllipticRC_eq_integral_RC {x y : ℂ} (h : segment ℝ x y ⊆ slitPlane) :
    symmetricEllipticRC x y = 2 / π * ∫ θ in (0 : ℝ)..(π / 2),
      symmetricEllipticRC y (x * (Real.cos θ : ℂ) ^ 2 + y * (Real.sin θ : ℂ) ^ 2) := by
  have hx : x ∈ slitPlane := h (left_mem_segment ℝ x y)
  have hy : y ∈ slitPlane := h (right_mem_segment ℝ x y)
  -- Nonnegative real translations remain in the slit plane and eventually enter the
  -- right half-plane.
  let S : Set ℂ := Complex.ofReal '' Ici (0 : ℝ)
  let F : ℂ → ℂ := fun ζ => symmetricEllipticRC (x + ζ) (y + ζ)
  let f : ℂ × ℂ → ℂ := fun q => symmetricEllipticRC (y + q.1)
    (x * q.2 + y * (1 - q.2) + q.1)
  let G : ℂ → ℂ := fun ζ => 2 / π * ∫ θ in Ioc (0 : ℝ) (π / 2),
    f (ζ, (Real.cos θ : ℂ) ^ 2)
  have hshift {w : ℂ} (hw : w ∈ slitPlane) {r : ℝ} (hr : 0 ≤ r) :
      w + (r : ℂ) ∈ slitPlane := by
    simpa only [add_comm] using TauCeti.ofReal_add_mem_slitPlane hw hr
  have hS : IsPreconnected S := isPreconnected_Ici.image _ continuous_ofReal.continuousOn
  have hF : AnalyticOnNhd ℂ F S := by
    rintro ζ ⟨r, hr, rfl⟩
    exact analyticAt_symmetricEllipticRC_comp (by fun_prop) (by fun_prop)
      (hshift hx hr) (hshift hy hr)
  -- Joint analyticity and compactness of the angular parameter permit integration.
  have hG : AnalyticOnNhd ℂ G S := by
    rintro ζ ⟨r, hr, rfl⟩
    let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_Icc.image continuous_ofReal
    have hφ : Continuous (fun θ : ℝ => (Real.cos θ : ℂ) ^ 2) := by fun_prop
    have hφK (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 ∈ K := by
      refine ⟨Real.cos θ ^ 2, ⟨sq_nonneg _, ?_⟩, by push_cast; rfl⟩
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    have hf : ∀ v ∈ K, AnalyticAt ℂ f ((r : ℂ), v) := by
      rintro v ⟨u, hu, rfl⟩
      refine analyticAt_symmetricEllipticRC_comp
        (analyticAt_const.add analyticAt_fst)
        (((analyticAt_const.mul analyticAt_snd).add
          (analyticAt_const.mul (analyticAt_const.sub analyticAt_snd))).add analyticAt_fst)
        (hshift hy hr) ?_
      apply hshift (h ?_) hr
      exact ⟨u, 1 - u, hu.1, sub_nonneg.mpr hu.2, by ring, by
        simp only [Complex.real_smul]
        push_cast
        ring⟩
    have hi : Integrable (fun _ : ℝ => (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) (π / 2))) :=
      integrable_const _
    have ha := TauCeti.analyticAt_integral_smul hK hφ hφK hf hi
    exact analyticAt_const.mul (by simpa only [one_smul] using ha)
  -- The right-half-plane identity is the repeated-node specialization of the RF average.
  have hbase {ζ : ℂ} (hζx : 0 < (x + ζ).re) (hζy : 0 < (y + ζ).re) : F ζ = G ζ := by
    dsimp only [F, G]
    rw [symmetricEllipticRC_eq_symmetricEllipticRF _
      (not_isNegReal_of_mem_slitPlane (Or.inl hζy)), symmetricEllipticRF_comm_left,
      symmetricEllipticRF_eq_integral_symmetricEllipticRC (Or.inl (Or.inl hζy)) hζx hζy,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π/2)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    dsimp only [f]
    congr 1
    have hs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    linear_combination (y + ζ) * hs
  let T : ℝ := max 0 (max (-x.re) (-y.re)) + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTx : 0 < (x + (T : ℂ)).re := by
    simp only [add_re, ofReal_re]
    have ht := le_max_left (-x.re) (-y.re)
    have ht' := le_max_right 0 (max (-x.re) (-y.re))
    dsimp only [T]
    linarith
  have hTy : 0 < (y + (T : ℂ)).re := by
    simp only [add_re, ofReal_re]
    have ht := le_max_right (-x.re) (-y.re)
    have ht' := le_max_right 0 (max (-x.re) (-y.re))
    dsimp only [T]
    linarith
  have hEq : F =ᶠ[𝓝 (T : ℂ)] G := by
    have hxN : ∀ᶠ ζ in 𝓝 (T : ℂ), 0 < (x + ζ).re :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hTx
    have hyN : ∀ᶠ ζ in 𝓝 (T : ℂ), 0 < (y + ζ).re :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hTy
    filter_upwards [hxN, hyN] with ζ hζx hζy
    exact hbase hζx hζy
  have h0 := hF.eqOn_of_preconnected_of_eventuallyEq hG hS ⟨T, hT, rfl⟩ hEq
    (show (0 : ℂ) ∈ S from ⟨0, le_rfl, by simp⟩)
  dsimp only [F, G] at h0
  simp only [add_zero] at h0
  rw [h0, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π/2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  dsimp only [f]
  simp only [add_zero]
  congr 1
  have hs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination -y * hs

end DLMF.EllipticIntegrals
