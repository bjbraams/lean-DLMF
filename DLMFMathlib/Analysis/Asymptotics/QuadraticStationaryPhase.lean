/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import DLMFMathlib.Analysis.Asymptotics.NonstationaryPhaseEndpoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic stationary phase on a finite interval

The endpoint quadratic Fresnel estimate and its smooth-amplitude version are Duverney,
*An Introduction to Hypergeometric Functions*, Appendix D, Lemmas D.1 and D.2.
The stationary-point estimate is Theorem 7.4, equation (7.32). All remainders are
`O(x⁻¹)` as the real frequency tends to positive infinity.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology Real Asymptotics ContDiff Interval

namespace Asymptotics

/-- The substitution `s = u ^ 2` turns the quadratic Fresnel integral on `[0, A]` into half the
oscillatory Gamma moment `∫_0^{A ^ 2} s ^ (-1/2) exp (-i x s) ds`. -/
theorem integral_exp_neg_I_mul_sq_eq {A x : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..A, exp (-I * x * u ^ 2) =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..A ^ 2,
        ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) * exp (-((I * x) * s)) := by
  set g : ℝ → ℂ := (Ioc 0 (A ^ 2)).indicator
    fun s => ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) * exp (-((I * x) * s))
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) two_pos
  have hR : ∫ y in Ioi (0 : ℝ), g y = ∫ s in (0 : ℝ)..A ^ 2,
      ((s ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) * exp (-((I * x) * s)) := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le (by positivity)]
  have hL : ∫ u in Ioi (0 : ℝ), ((2 : ℝ) * u ^ ((2 : ℝ) - 1)) • g (u ^ (2 : ℝ)) =
      ∫ u in Ioi (0 : ℝ), (Ioc 0 A).indicator (fun u => 2 * exp (-I * x * u ^ 2)) u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := hu
    have hsq : u ^ (2 : ℝ) = u ^ 2 := Real.rpow_two u
    have hmem : u ^ 2 ∈ Ioc 0 (A ^ 2) ↔ u ∈ Ioc 0 A := by
      simp only [mem_Ioc, hu0, true_and, pow_pos hu0 2]
      exact pow_le_pow_iff_left₀ hu0.le hA.le two_ne_zero
    simp only [g, hsq, indicator, hmem]
    split_ifs
    · have hpow : (u ^ 2) ^ ((1 / 2 : ℝ) - 1) = u⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]
        norm_num
        exact Real.rpow_neg_one u
      rw [hpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_smul]
      have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
      push_cast
      field_simp
    · simp
  rw [← hR, ← h, hL, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hA.le,
    integral_const_mul]
  ring

/-- The finite-endpoint Fresnel asymptotic. Duverney Appendix D, Lemma D.1,
equation (D.1). -/
theorem isBigO_integral_exp_neg_I_mul_sq {A : ℝ} (hA : 0 < A) :
    (fun x : ℝ => (∫ u in (0 : ℝ)..A, exp (-I * x * u ^ 2)) -
      exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x))) =O[atTop]
        (fun x : ℝ => (x : ℂ)⁻¹) := by
  refine IsBigO.of_bound (1 / A) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hr0 : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hre : (I * (x : ℂ)).re = 0 := by simp
  have hc : (0 : ℝ) < A ^ 2 := by positivity
  have hsplit := integral_rpow_mul_exp_neg_add_tail (α := 1 / 2) (by norm_num) (by norm_num)
    hre.ge hr0 hc
  have hform := oscillatoryGammaForm_eq_Gamma_of_re_eq_zero (α := 1 / 2) (by norm_num)
    (by norm_num) hre hr0
  have hmain : (1 / 2 : ℂ) * (Gamma ((1 / 2 : ℝ) : ℂ) * (I * x) ^ (-((1 / 2 : ℝ) : ℂ))) =
      exp (-I * Real.pi / 4) * (Real.sqrt Real.pi / (2 * Real.sqrt x)) := by
    rw [I_mul_cpow_neg hx, Gamma_ofReal, Real.Gamma_one_half_eq, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow, show -(I * Real.pi * ((1 / 2 : ℝ) : ℂ) / 2) = -I * Real.pi / 4 by
        push_cast; ring]
    push_cast
    ring
  have htail := norm_oscillatoryGammaTail_le (α := 1 / 2) (by norm_num) hre.ge hr0 hc
  have hAp : (A ^ 2) ^ ((1 / 2 : ℝ) - 1) = A⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hA.le]; norm_num; exact Real.rpow_neg_one A
  have hnorm : ‖I * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx.le]
  rw [hAp, hnorm] at htail
  rw [integral_exp_neg_I_mul_sq_eq hA, ← hmain, ← hform, ← hsplit,
    show ∀ a b : ℂ, 1 / 2 * a - 1 / 2 * (a + b) = -(1 / 2 * b) by intros; ring, norm_neg,
    norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  calc ‖(1 / 2 : ℂ)‖ * ‖oscillatoryGammaTail (1 / 2) (I * x) (A ^ 2)‖
      ≤ 1 / 2 * (2 * A⁻¹ / x) := by gcongr; norm_num
    _ = 1 / A * x⁻¹ := by field_simp

/-- A smooth function on `[0, A]` has its within-derivative as derivative within `[0, A]`. -/
theorem hasDerivWithinAt_derivWithin_Icc {A : ℝ} {k : ℝ → ℂ}
    (hk : ContDiffOn ℝ ∞ k (Icc 0 A)) {u : ℝ} (hu : u ∈ Icc 0 A) :
    HasDerivWithinAt k (derivWithin k (Icc 0 A) u) (Icc 0 A) u :=
  ((hk.differentiableOn (by simp)) u hu).hasDerivWithinAt

/-- The within-derivative of a smooth function on `[0, A]` is smooth on `[0, A]`. -/
theorem contDiffOn_derivWithin_Icc {A : ℝ} (hA : 0 < A) {k : ℝ → ℂ}
    (hk : ContDiffOn ℝ ∞ k (Icc 0 A)) : ContDiffOn ℝ ∞ (derivWithin k (Icc 0 A)) (Icc 0 A) :=
  hk.derivWithin (uniqueDiffOn_Icc hA) (by simp)

/-- Mean-value bound `‖k u - k 0‖ ≤ M u` from a bound `M` on the within-derivative. -/
theorem norm_sub_le_of_derivWithin_le {A M : ℝ} {k : ℝ → ℂ}
    (hk : ContDiffOn ℝ ∞ k (Icc 0 A))
    (hM : ∀ u ∈ Icc 0 A, ‖derivWithin k (Icc 0 A) u‖ ≤ M) {u : ℝ} (hu : u ∈ Icc 0 A) :
    ‖k u - k 0‖ ≤ M * u := by
  have hsub : Icc 0 u ⊆ Icc 0 A := Icc_subset_Icc_right hu.2
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u) (C := M)
    (fun t ht => (hasDerivWithinAt_derivWithin_Icc hk (hsub ht)).mono hsub)
    (fun t ht => hM t (hsub (Ico_subset_Icc_self ht))) u ⟨hu.1, le_rfl⟩
  simpa using this

/-- Second-order bound `‖u k'(u) - (k u - k 0)‖ ≤ M u ^ 2` from a bound `M` on `k''`. -/
theorem norm_mul_derivWithin_sub_le {A M : ℝ} (hA : 0 < A) {k : ℝ → ℂ}
    (hk : ContDiffOn ℝ ∞ k (Icc 0 A))
    (hM : ∀ u ∈ Icc 0 A,
      ‖derivWithin (derivWithin k (Icc 0 A)) (Icc 0 A) u‖ ≤ M) {u : ℝ} (hu : u ∈ Icc 0 A) :
    ‖(u : ℂ) * derivWithin k (Icc 0 A) u - (k u - k 0)‖ ≤ M * u ^ 2 := by
  set s := Icc (0 : ℝ) A
  have hsub : Icc 0 u ⊆ s := Icc_subset_Icc_right hu.2
  have hk' := contDiffOn_derivWithin_Icc hA hk
  have hG : ∀ t ∈ Icc 0 u, HasDerivWithinAt
      (fun t : ℝ => (t : ℂ) * derivWithin k s t - (k t - k 0))
      ((t : ℂ) * derivWithin (derivWithin k s) s t) (Icc 0 u) t := fun t ht => by
    have h1 := (hasDerivWithinAt_derivWithin_Icc hk (hsub ht)).mono hsub
    have h2 := (hasDerivWithinAt_derivWithin_Icc hk' (hsub ht)).mono hsub
    have h3 := ((hasDerivWithinAt_id t (Icc 0 u)).ofReal_comp).mul h2
    convert h3.sub (h1.sub_const (k 0)) using 1
    · ext; simp [s]
    · simp [s]
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := u) (C := M * u) hG
    (fun t ht => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, mul_comm]
      exact mul_le_mul (hM t (hsub (Ico_subset_Icc_self ht))) ht.2.le ht.1
        ((norm_nonneg _).trans (hM t (hsub (Ico_subset_Icc_self ht)))))
    u ⟨hu.1, le_rfl⟩
  simpa [sq, mul_assoc] using this

/-- An antiderivative of `u exp (-i x u ^ 2)`, of modulus `1 / (2 x)`. -/
theorem hasDerivAt_exp_neg_I_mul_sq_div {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-I * x * u ^ 2) * (I / (2 * x)))
      ((u : ℂ) * exp (-I * x * u ^ 2)) u := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := ((((hasDerivAt_id (u : ℂ)).pow 2).const_mul (-I * x)).cexp.mul_const
    (I / (2 * x))).comp_ofReal
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, id, Nat.cast_ofNat, mul_one]
    field_simp
    rw [I_sq]
    ring

/-- Integration by parts away from the endpoint: on `[δ, A]`, `0 < δ`, the integral of
`(k u - k 0) exp (-i x u ^ 2)` is `O(1 / x)` uniformly in `δ`. -/
theorem norm_integral_sub_mul_exp_neg_I_mul_sq_Icc {A δ x M₁ M₂ : ℝ} (hA : 0 < A)
    {k : ℝ → ℂ} (hk : ContDiffOn ℝ ∞ k (Icc 0 A))
    (hM₁ : ∀ u ∈ Icc 0 A, ‖derivWithin k (Icc 0 A) u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc 0 A, ‖derivWithin (derivWithin k (Icc 0 A)) (Icc 0 A) u‖ ≤ M₂)
    (hδ : 0 < δ) (hδA : δ ≤ A) (hx : 0 < x) :
    ‖∫ u in δ..A, (k u - k 0) * exp (-I * x * u ^ 2)‖ ≤ (2 * M₁ + A * M₂) / (2 * x) := by
  have hsub : uIcc δ A ⊆ Icc 0 A := by
    rw [uIcc_of_le hδA]; exact Icc_subset_Icc_left hδ.le
  have hpos : ∀ u ∈ uIcc δ A, 0 < u := fun u hu => by
    rw [uIcc_of_le hδA] at hu; linarith [hu.1]
  have hne : ∀ u ∈ uIcc δ A, (u : ℂ) ≠ 0 := fun u hu => ofReal_ne_zero.mpr (hpos u hu).ne'
  have hk' := contDiffOn_derivWithin_Icc hA hk
  set E : ℝ → ℂ := fun u => exp (-I * x * u ^ 2) * (I / (2 * x))
  have hE : ∀ u, ‖E u‖ = 1 / (2 * x) := fun u => by
    have hre : (-I * (x : ℂ) * (u : ℂ) ^ 2).re = 0 := by simp [← ofReal_pow]
    simp only [E, norm_mul, norm_div, norm_I, norm_ofNat, norm_real,
      Real.norm_of_nonneg hx.le, norm_exp, hre, Real.exp_zero]
    ring
  have hv : ∀ u ∈ uIcc δ A, HasDerivWithinAt (fun u : ℝ => (k u - k 0) / u)
      (((u : ℂ) * derivWithin k (Icc 0 A) u - (k u - k 0)) / (u : ℂ) ^ 2) (uIcc δ A) u :=
    fun u hu => by
      have h1 := ((hasDerivWithinAt_derivWithin_Icc hk (hsub hu)).mono hsub).sub_const (k 0)
      have h2 := (hasDerivWithinAt_id u (uIcc δ A)).ofReal_comp
      convert h1.div h2 (hne u hu) using 1
      · rfl
      · simp only [id, ofReal_one]
        ring
  have hcont : ContinuousOn (fun u : ℝ =>
      ((u : ℂ) * derivWithin k (Icc 0 A) u - (k u - k 0)) / (u : ℂ) ^ 2) (uIcc δ A) :=
    ((continuous_ofReal.continuousOn.mul (hk'.continuousOn.mono hsub)).sub
      ((hk.continuousOn.mono hsub).sub continuousOn_const)).div
      (continuous_ofReal.continuousOn.pow 2) fun u hu => pow_ne_zero 2 (hne u hu)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hv
    (fun u _ => (hasDerivAt_exp_neg_I_mul_sq_div hx u).hasDerivWithinAt)
    hcont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)
  have heq : ∫ u in δ..A, (k u - k 0) * exp (-I * x * u ^ 2) =
      ∫ u in δ..A, (k u - k 0) / u * ((u : ℂ) * exp (-I * x * u ^ 2)) :=
    intervalIntegral.integral_congr fun u hu => by
      field_simp [hne u hu]
  have hvb : ∀ u ∈ uIcc δ A, ‖(k u - k 0) / u‖ ≤ M₁ := fun u hu => by
    rw [norm_div, norm_real, Real.norm_of_nonneg (hpos u hu).le,
      div_le_iff₀ (hpos u hu)]
    exact norm_sub_le_of_derivWithin_le hk hM₁ (hsub hu)
  have hdb : ∀ u ∈ Ι δ A, ‖((u : ℂ) * derivWithin k (Icc 0 A) u - (k u - k 0)) /
      (u : ℂ) ^ 2 * E u‖ ≤ M₂ * (1 / (2 * x)) := fun u hu => by
    have hu' : u ∈ uIcc δ A := uIoc_subset_uIcc hu
    rw [norm_mul, hE, norm_div, norm_pow, norm_real, Real.norm_of_nonneg (hpos u hu').le]
    gcongr
    rw [div_le_iff₀ (pow_pos (hpos u hu') 2)]
    exact norm_mul_derivWithin_sub_le hA hk hM₂ (hsub hu')
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hdb
  have hA' : |A - δ| ≤ A := by rw [abs_of_nonneg (by linarith)]; linarith
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hA.le⟩)
  rw [heq, hibp]
  calc ‖(k A - k 0) / A * E A - (k δ - k 0) / δ * E δ - ∫ u in δ..A,
        ((u : ℂ) * derivWithin k (Icc 0 A) u - (k u - k 0)) / (u : ℂ) ^ 2 * E u‖
      ≤ M₁ * (1 / (2 * x)) + M₁ * (1 / (2 * x)) + M₂ * (1 / (2 * x)) * A := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ?_ ?_)) (hint.trans ?_))
        · rw [norm_mul, hE]; gcongr; exact hvb A right_mem_uIcc
        · rw [norm_mul, hE]; gcongr; exact hvb δ left_mem_uIcc
        · gcongr
    _ = (2 * M₁ + A * M₂) / (2 * x) := by ring

/-- The quadratic phase factor has modulus one. -/
theorem norm_exp_neg_I_mul_sq (x u : ℝ) : ‖exp (-I * x * u ^ 2)‖ = 1 := by
  have hre : (-I * (x : ℂ) * (u : ℂ) ^ 2).re = 0 := by simp [← ofReal_pow]
  rw [norm_exp, hre, Real.exp_zero]

/-- An amplitude vanishing at the endpoint contributes `O(1 / x)`: split at `δ = x ^ (-1/2)`. -/
theorem isBigO_integral_sub_mul_exp_neg_I_mul_sq {A : ℝ} (hA : 0 < A)
    {k : ℝ → ℂ} (hk : ContDiffOn ℝ ∞ k (Icc 0 A)) :
    (fun x : ℝ => ∫ u in (0 : ℝ)..A, (k u - k 0) * exp (-I * x * u ^ 2)) =O[atTop]
        (fun x : ℝ => (x : ℂ)⁻¹) := by
  have hk' := contDiffOn_derivWithin_Icc hA hk
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hk'.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiffOn_derivWithin_Icc hA hk').continuousOn
  refine IsBigO.of_bound (M₁ + (2 * M₁ + A * M₂) / 2) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (A ^ 2)⁻¹] with x hx hxA
  have hxA' : x⁻¹ ≤ A ^ 2 := by rw [inv_le_comm₀ hx (by positivity)]; exact hxA
  set δ := Real.sqrt x⁻¹
  have hδ : 0 < δ := Real.sqrt_pos.mpr (inv_pos.mpr hx)
  have hδA : δ ≤ A := Real.sqrt_le_iff.mpr ⟨hA.le, hxA'⟩
  have hδ2 : δ * δ = x⁻¹ := Real.mul_self_sqrt (inv_pos.mpr hx).le
  have hcont : ContinuousOn (fun u : ℝ => (k u - k 0) * exp (-I * x * u ^ 2)) (Icc 0 A) :=
    (hk.continuousOn.sub continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
  have hi : ∀ a b, a ∈ Icc 0 A → b ∈ Icc 0 A → IntervalIntegrable
      (fun u : ℝ => (k u - k 0) * exp (-I * x * u ^ 2)) volume a b := fun a b ha hb =>
    (hcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, hA.le⟩
  have hδm : δ ∈ Icc 0 A := ⟨hδ.le, hδA⟩
  have hb : ∀ u ∈ Ι (0 : ℝ) δ, ‖(k u - k 0) * exp (-I * x * u ^ 2)‖ ≤ M₁ * δ := fun u hu => by
    rw [uIoc_of_le hδ.le] at hu
    rw [norm_mul, norm_exp_neg_I_mul_sq, mul_one]
    exact (norm_sub_le_of_derivWithin_le hk hM₁ ⟨hu.1.le, hu.2.trans hδA⟩).trans
      (mul_le_mul_of_nonneg_left hu.2 ((norm_nonneg _).trans (hM₁ 0 h0)))
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h2 := norm_integral_sub_mul_exp_neg_I_mul_sq_Icc hA hk hM₁ hM₂ hδ hδA hx
  rw [sub_zero, abs_of_pos hδ, mul_assoc, hδ2] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ h0 hδm) (hi δ A hδm
    ⟨hA.le, le_rfl⟩), norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  field_simp

/-- Smooth amplitudes at a quadratic endpoint.
Duverney Appendix D, Lemma D.2, equation (D.3).
Complex amplitudes give a stronger form of the book's real-amplitude statement. -/
theorem isBigO_integral_mul_exp_neg_I_mul_sq {A : ℝ} (hA : 0 < A)
    {k : ℝ → ℂ} (hk : ContDiffOn ℝ ∞ k (Icc 0 A)) :
    (fun x : ℝ => (∫ u in (0 : ℝ)..A, k u * exp (-I * x * u ^ 2)) -
      k 0 * exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x))) =O[atTop]
        (fun x : ℝ => (x : ℂ)⁻¹) := by
  have hcont : ContinuousOn k (uIcc 0 A) := by rw [uIcc_of_le hA.le]; exact hk.continuousOn
  have hsplit : ∀ x : ℝ, ∫ u in (0 : ℝ)..A, k u * exp (-I * x * u ^ 2) =
      (∫ u in (0 : ℝ)..A, (k u - k 0) * exp (-I * x * u ^ 2)) +
        k 0 * ∫ u in (0 : ℝ)..A, exp (-I * x * u ^ 2) := fun x => by
    have h1 : IntervalIntegrable (fun u : ℝ => (k u - k 0) * exp (-I * x * u ^ 2)) volume 0 A :=
      ((hcont.sub continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
        |>.intervalIntegrable)
    have h2 : IntervalIntegrable (fun u : ℝ => k 0 * exp (-I * x * u ^ 2)) volume 0 A :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun u _ => by ring
  refine ((isBigO_integral_sub_mul_exp_neg_I_mul_sq hA hk).add
    ((isBigO_integral_exp_neg_I_mul_sq hA).const_mul_left (k 0))).congr_left fun x => ?_
  rw [hsplit]
  ring

/-- Hadamard's lemma on an open interval: a smooth `f` is `f c + (t - c) φ t` with `φ` smooth
and `φ c = f' c`. -/
theorem exists_hadamard {f : ℝ → ℝ} {l r c : ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo l r))
    (hc : c ∈ Ioo l r) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo l r) ∧ (∀ t ∈ Ioo l r, f t = f c + (t - c) * φ t) ∧
      φ c = deriv f c := by
  have hd : ContDiffOn ℝ ∞ (deriv f) (Ioo l r) := hf.deriv_of_isOpen isOpen_Ioo (by simp)
  have hmem : ∀ t ∈ Ioo l r, ∀ s ∈ Icc (0 : ℝ) 1, c + s * (t - c) ∈ Ioo l r := by
    intro t ht s hs
    have := (convex_Ioo l r).add_smul_sub_mem hc ht hs
    simpa [smul_eq_mul] using this
  refine ⟨fun t => ∫ s in (0 : ℝ)..1, deriv f (c + s * (t - c)), ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => c + p.2 * (p.1 - c)) :=
      contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
    refine ContDiffOn.parametric_intervalIntegral (f := fun t s => deriv f (c + s * (t - c)))
      isOpen_Ioo (hd.comp hlin.contDiffOn ?_)
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rw [uIcc_of_le zero_le_one] at hs
    exact hmem t ht s hs
  · intro t ht
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => f (c + s * (t - c)))
        (deriv f (c + s * (t - c)) * (t - c)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hdf : DifferentiableAt ℝ f (c + s * (t - c)) :=
        (hf.contDiffAt (isOpen_Ioo.mem_nhds (hmem t ht s hs))).differentiableAt (by simp)
      have := hdf.hasDerivAt.comp s (((hasDerivAt_id s).mul_const (t - c)).const_add c)
      convert this using 1
      · rfl
      · ring
    have hcont : ContinuousOn (fun s => deriv f (c + s * (t - c)) * (t - c)) (uIcc 0 1) := by
      refine (hd.continuousOn.comp (by fun_prop) fun s hs => ?_).mul continuousOn_const
      rw [uIcc_of_le zero_le_one] at hs
      exact hmem t ht s hs
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [one_mul, zero_mul, add_zero] at h
    rw [intervalIntegral.integral_mul_const, add_sub_cancel] at h
    simp only
    linarith
  · simp

/-- An open set around `t₀` contains a symmetric open interval around `t₀`. -/
theorem exists_Ioo_subset_of_isOpen {s : Set ℝ} (hs : IsOpen s) {t₀ : ℝ} (ht : t₀ ∈ s) :
    ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs t₀ ht
  refine ⟨ε, hε, fun t htt => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [htt.1, htt.2]

/-- The Morse coordinate at a nondegenerate maximum: near `t₀`, `h = h t₀ - U ^ 2` with `U`
smooth, `U t₀ = 0` and `U' > 0`. -/
theorem exists_morse_coordinate {h : ℝ → ℝ} {l r t₀ : ℝ} (hh : ContDiffOn ℝ ∞ h (Ioo l r))
    (ht₀ : t₀ ∈ Ioo l r) (h1 : deriv h t₀ = 0) (h2 : iteratedDeriv 2 h t₀ < 0) :
    ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioo l r ∧ ∃ U : ℝ → ℝ,
      ContDiffOn ℝ ∞ U (Ioo (t₀ - ε) (t₀ + ε)) ∧ U t₀ = 0 ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), h t = h t₀ - U t ^ 2) ∧
      (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), 0 < deriv U t) ∧
      deriv U t₀ = Real.sqrt (-iteratedDeriv 2 h t₀ / 2) := by
  obtain ⟨φ₁, hφ₁, hφ₁eq, hφ₁0⟩ := exists_hadamard hh ht₀
  rw [h1] at hφ₁0
  obtain ⟨φ₂, hφ₂, hφ₂eq, -⟩ := exists_hadamard hφ₁ ht₀
  simp only [hφ₁0, zero_add] at hφ₂eq
  have hsq : ∀ t ∈ Ioo l r, h t = h t₀ + (t - t₀) ^ 2 * φ₂ t := fun t ht => by
    rw [hφ₁eq t ht, hφ₂eq t ht]; ring
  -- the second derivative
  have hopen : Ioo l r ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hφ₂d : ∀ t ∈ Ioo l r, HasDerivAt φ₂ (deriv φ₂ t) t := fun t ht =>
    ((hφ₂.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdφ₂ : ContDiffOn ℝ ∞ (deriv φ₂) (Ioo l r) := hφ₂.deriv_of_isOpen isOpen_Ioo (by simp)
  have hdφ₂d : DifferentiableAt ℝ (deriv φ₂) t₀ :=
    (hdφ₂.contDiffAt hopen).differentiableAt (by simp)
  have hD : deriv h =ᶠ[𝓝 t₀] fun t => 2 * (t - t₀) * φ₂ t + (t - t₀) ^ 2 * deriv φ₂ t := by
    filter_upwards [hopen] with t ht
    have heq : h =ᶠ[𝓝 t] fun t => h t₀ + (t - t₀) ^ 2 * φ₂ t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hsq s hs
    rw [heq.deriv_eq]
    refine HasDerivAt.deriv ?_
    convert ((((hasDerivAt_id t).sub_const t₀).pow 2).mul (hφ₂d t ht)).const_add (h t₀)
      using 1
    · funext y; simp only [Pi.pow_apply, Pi.mul_apply, id]
    · simp only [id, Pi.pow_apply]; ring
  have hφ₂val : φ₂ t₀ = iteratedDeriv 2 h t₀ / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hD.deriv_eq]
    have : HasDerivAt (fun t => 2 * (t - t₀) * φ₂ t + (t - t₀) ^ 2 * deriv φ₂ t)
        (2 * φ₂ t₀) t₀ := by
      convert ((((hasDerivAt_id t₀).sub_const t₀).const_mul 2).mul (hφ₂d t₀ ht₀)).add
        ((((hasDerivAt_id t₀).sub_const t₀).pow 2).mul hdφ₂d.hasDerivAt) using 1
      · funext y; simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id]
      · simp only [id, sub_self, Pi.pow_apply]; ring
    rw [this.deriv]
    ring
  have hφ₂neg : φ₂ t₀ < 0 := by rw [hφ₂val]; linarith
  -- the coordinate
  set U : ℝ → ℝ := fun t => (t - t₀) * Real.sqrt (-φ₂ t) with hU
  set s₁ := Ioo l r ∩ φ₂ ⁻¹' Iio 0
  have hs₁ : IsOpen s₁ := hφ₂.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hUs : ContDiffOn ℝ ∞ U s₁ := by
    refine ((contDiff_id.sub contDiff_const).contDiffOn).mul fun t ht => ?_
    have hpos : -φ₂ t ≠ 0 := by have : φ₂ t < 0 := ht.2; linarith
    exact ((Real.contDiffAt_sqrt hpos).comp t
      ((hφ₂.contDiffAt (isOpen_Ioo.mem_nhds ht.1)).neg)).contDiffWithinAt
  have hUd' : ContDiffOn ℝ ∞ (deriv U) s₁ := hUs.deriv_of_isOpen hs₁ (by simp)
  have hUd : ContinuousOn (deriv U) s₁ := hUd'.continuousOn
  have ht₀s : t₀ ∈ s₁ := ⟨ht₀, hφ₂neg⟩
  have hUd0 : deriv U t₀ = Real.sqrt (-φ₂ t₀) := by
    have hsd : DifferentiableAt ℝ (fun t => Real.sqrt (-φ₂ t)) t₀ :=
      ((Real.contDiffAt_sqrt (by linarith)).comp t₀
        ((hφ₂.contDiffAt hopen).neg)).differentiableAt (by simp)
    have : HasDerivAt U (Real.sqrt (-φ₂ t₀)) t₀ := by
      convert ((hasDerivAt_id t₀).sub_const t₀).mul hsd.hasDerivAt using 1
      · funext y; simp only [hU, Pi.mul_apply, id]
      · simp
    exact this.deriv
  set s₂ := s₁ ∩ deriv U ⁻¹' Ioi 0
  have hs₂ : IsOpen s₂ := hUd.isOpen_inter_preimage hs₁ isOpen_Ioi
  have ht₀s₂ : t₀ ∈ s₂ := ⟨ht₀s, by
    rw [mem_preimage, mem_Ioi, hUd0]; exact Real.sqrt_pos.2 (by linarith)⟩
  obtain ⟨ε, hε, hsub⟩ := exists_Ioo_subset_of_isOpen hs₂ ht₀s₂
  refine ⟨ε, hε, fun t ht => (hsub ht).1.1, U, hUs.mono fun t ht => (hsub ht).1, by simp [hU],
    fun t ht => ?_, fun t ht => (hsub ht).2, by rw [hUd0, hφ₂val]; ring_nf⟩
  have ht' := (hsub ht).1
  rw [hsq t ht'.1, hU]
  simp only
  rw [mul_pow, Real.sq_sqrt (by have : φ₂ t < 0 := ht'.2; linarith)]
  ring

/-- A smooth increasing coordinate near `t₀` with `U t₀ = 0` has a smooth inverse near `0`. -/
theorem exists_smooth_inverse {U : ℝ → ℝ} {t₀ ε : ℝ}
    (hU : ContDiffOn ℝ ∞ U (Ioo (t₀ - ε) (t₀ + ε))) (hε : 0 < ε) (hU0 : U t₀ = 0)
    (hpos : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), 0 < deriv U t) :
    ∃ A > 0, ∃ τ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Ioo (0 - A) (0 + A)) ∧ τ 0 = t₀ ∧
      ∀ u ∈ Ioo (0 - A) (0 + A), τ u ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ U (τ u) = u := by
  set J := Ioo (t₀ - ε) (t₀ + ε)
  have hJ : IsOpen J := isOpen_Ioo
  have ht₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  have hca : ∀ t ∈ J, ContDiffAt ℝ ∞ U t := fun t ht => hU.contDiffAt (hJ.mem_nhds ht)
  have hda : ∀ t ∈ J, HasDerivAt U (deriv U t) t := fun t ht =>
    ((hca t ht).differentiableAt (by simp)).hasDerivAt
  set Φ₀ := (hca t₀ ht₀).toOpenPartialHomeomorph U
    ((hda t₀ ht₀).hasFDerivAt_equiv (hpos t₀ ht₀).ne') (by simp)
  set Φ := Φ₀.restrOpen J hJ
  have hsrc : t₀ ∈ Φ.source := ⟨(hca t₀ ht₀).mem_toOpenPartialHomeomorph_source _ _, ht₀⟩
  have hcoe : (Φ : ℝ → ℝ) = U := rfl
  have h0 : (0 : ℝ) ∈ Φ.target := by
    have := Φ.map_source hsrc
    rwa [hcoe, hU0] at this
  obtain ⟨A, hA, hsub⟩ := exists_Ioo_subset_of_isOpen Φ.open_target h0
  have hsymm_src : ∀ v ∈ Φ.target, Φ.symm v ∈ J := fun v hv => (Φ.map_target hv).2
  refine ⟨A, hA, Φ.symm, fun v hv => ?_, ?_, fun u hu => ⟨hsymm_src u (hsub hu), ?_⟩⟩
  · have hv' := hsub hv
    have hJv := hsymm_src v hv'
    exact (Φ.contDiffAt_symm_deriv (hpos _ hJv).ne' hv' (hda _ hJv)
      (hca _ hJv)).contDiffWithinAt
  · have := Φ.left_inv hsrc
    rwa [hcoe, hU0] at this
  · have := Φ.right_inv (hsub hu)
    rwa [hcoe] at this

/-- A nonstationary smooth phase on `[α, β]` gives an `O(1 / x)` oscillatory integral. -/
theorem isBigO_integral_mul_exp_I_mul_of_derivWithin_ne {α β : ℝ} (hαβ : α < β)
    {g : ℝ → ℂ} {p : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc α β))
    (hp : ContDiffOn ℝ ∞ p (Icc α β)) (hne : ∀ t ∈ Icc α β, derivWithin p (Icc α β) t ≠ 0) :
    (fun x : ℝ => ∫ t in α..β, g t * exp (I * x * p t)) =O[atTop] (fun x : ℝ => (x : ℂ)⁻¹) := by
  have hu : UniqueDiffOn ℝ (Icc α β) := uniqueDiffOn_Icc hαβ
  set p' := derivWithin p (Icc α β)
  have hp' : ContDiffOn ℝ ∞ p' (Icc α β) := hp.derivWithin hu (by simp)
  set G : ℝ → ℂ := fun t => g t * (((p' t)⁻¹ : ℝ) : ℂ)
  have hG : ContDiffOn ℝ ∞ G (Icc α β) :=
    hg.mul (ofRealCLM.contDiff.comp_contDiffOn (hp'.inv fun t ht => hne t ht))
  set G' := derivWithin G (Icc α β)
  have hG'd : ContDiffOn ℝ ∞ G' (Icc α β) := hG.derivWithin hu (by simp)
  have hG'c : ContinuousOn G' (Icc α β) := hG'd.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG'c
  refine IsBigO.of_bound (‖G β‖ + ‖G α‖ + C * (β - α)) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have heq : ∫ t in α..β, g t * exp (I * x * p t) =
      ∫ t in α..β, exp (I * x * p t) * (p' t * G t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hαβ.le] at ht
    simp only [G]
    have h1 : (p' t : ℂ) * (((p' t)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, mul_inv_cancel₀ (hne t ht), ofReal_one]
    linear_combination (-(exp (I * x * p t) * g t)) * h1
  rw [heq, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  refine (norm_integral_exp_mul_phase_mul_le hαβ.le hx (p' := p') (g' := G')
    (fun t ht => ((hp.differentiableOn (by simp)) t ht).hasDerivWithinAt)
    (fun t ht => ((hG.differentiableOn (by simp)) t ht).hasDerivWithinAt)
    hp'.continuousOn hG'c hC).trans_eq ?_
  rw [div_eq_mul_inv]

/-- If `h` is `C^∞` near `t₀ ∈ (a, b)` with `h' > 0` on `[a, t₀)` and `h' < 0` on `(t₀, b]`,
then `h'(t₀) = 0`. -/
theorem deriv_eq_zero_of_deriv_pos_of_deriv_neg {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {h : ℝ → ℝ}
    (hho : ContDiffOn ℝ ∞ h (Ioo a b))
    (hleft : ∀ t ∈ Ico a t₀, 0 < deriv h t) (hright : ∀ t ∈ Ioc t₀ b, deriv h t < 0) :
    deriv h t₀ = 0 := by
  have hdcont : ContinuousAt (deriv h) t₀ := by
    have : ContDiffOn ℝ ∞ (deriv h) (Ioo a b) := hho.deriv_of_isOpen isOpen_Ioo (by simp)
    exact this.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht₀)
  have hl : 0 ≤ deriv h t₀ := ge_of_tendsto (hdcont.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsLT ht₀.1] with t ht using (hleft t ⟨ht.1.le, ht.2⟩).le)
  have hr : deriv h t₀ ≤ 0 := le_of_tendsto (hdcont.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht using (hright t ⟨ht.1, ht.2.le⟩).le)
  linarith

/-- If `τ` inverts on `(-A, A)` a smooth coordinate `U` with `U' > 0` near `t₀`, then
`U'(τ u) τ'(u) = 1` and `τ'(u) > 0` for `u ∈ (-A, A)`. -/
theorem deriv_inverse_coordinate {U τ : ℝ → ℝ} {t₀ ε A : ℝ}
    (hU : ContDiffOn ℝ ∞ U (Ioo (t₀ - ε) (t₀ + ε)))
    (hτ : ContDiffOn ℝ ∞ τ (Ioo (0 - A) (0 + A)))
    (hτmem : ∀ u ∈ Ioo (0 - A) (0 + A), τ u ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ U (τ u) = u)
    (hUpos : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), 0 < deriv U t) {u : ℝ}
    (hu : u ∈ Ioo (0 - A) (0 + A)) :
    deriv U (τ u) * deriv τ u = 1 ∧ 0 < deriv τ u := by
  have hτd := ((hτ.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hUd := ((hU.contDiffAt (isOpen_Ioo.mem_nhds (hτmem u hu).1)).differentiableAt
    (by simp)).hasDerivAt
  have h2 : HasDerivAt (U ∘ τ) 1 u := by
    refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv using (hτmem v hv).2
  have hprod := (hUd.comp u hτd).unique h2
  refine ⟨hprod, ?_⟩
  by_contra hneg
  have : deriv U (τ u) * deriv τ u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hUpos _ (hτmem u hu).1).le (not_lt.1 hneg)
  linarith

/-- A smooth amplitude and a smooth phase without critical points on `[c, d]` give an
`O(1 / x)` oscillatory integral. -/
theorem isBigO_integral_mul_exp_I_mul_of_deriv_ne {c d : ℝ} (hcd : c < d)
    {g : ℝ → ℂ} {h : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc c d))
    (hh : ContDiffOn ℝ ∞ h (Icc c d)) (hd : ∀ t ∈ Icc c d, deriv h t ≠ 0) :
    (fun x : ℝ => ∫ t in c..d, g t * exp (I * x * h t)) =O[atTop]
      (fun x : ℝ => (x : ℂ)⁻¹) := by
  refine isBigO_integral_mul_exp_I_mul_of_derivWithin_ne hcd hg hh fun t ht => ?_
  have hdiff : DifferentiableAt ℝ h t := differentiableAt_of_deriv_ne_zero (hd t ht)
  rw [hdiff.derivWithin (uniqueDiffOn_Icc hcd t ht)]
  exact hd t ht

/-- The Morse substitution `t = τ(u)` with `h(τ u) = h(t₀) - u ^ 2` turns the oscillatory
integral over `[τ(-A'), τ(A')]` into `e^{i x h(t₀)}` times two quadratic Fresnel integrals on
`[0, A']` with amplitudes `k(u)` and `k(-u)`, where `k(u) = g(τ u) τ'(u)`. -/
theorem integral_mul_exp_I_mul_eq_of_morse {g k : ℝ → ℂ} {h τ : ℝ → ℝ} {t₀ A' x : ℝ}
    (hA' : 0 < A') (hk : ∀ u, k u = g (τ u) * ((deriv τ u : ℝ) : ℂ))
    (hτd : ∀ u ∈ Icc (-A') A', HasDerivAt τ (deriv τ u) u)
    (hτ'c : ContinuousOn (deriv τ) (Icc (-A') A'))
    (hFc : ContinuousOn (fun t => g t * exp (I * x * h t)) (τ '' Icc (-A') A'))
    (hkc : ContinuousOn k (Icc (-A') A'))
    (hhτ : ∀ u ∈ Icc (-A') A', h (τ u) = h t₀ - u ^ 2) :
    ∫ t in τ (-A')..τ A', g t * exp (I * x * h t) = exp (I * x * h t₀) *
      ((∫ u in (0 : ℝ)..A', k u * exp (-I * x * u ^ 2)) +
        ∫ u in (0 : ℝ)..A', k (-u) * exp (-I * x * u ^ 2)) := by
  have hI : uIcc (-A') A' = Icc (-A') A' := uIcc_of_le (by linarith)
  rw [← intervalIntegral.integral_deriv_smul_comp' (fun u hu => hτd u (hI ▸ hu))
    (hI ▸ hτ'c) (hI ▸ hFc)]
  have hcongr : ∫ u in -A'..A', deriv τ u • ((fun t => g t * exp (I * x * h t)) ∘ τ) u =
      ∫ u in -A'..A', exp (I * x * h t₀) * (k u * exp (-I * x * u ^ 2)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [hI] at hu
    simp only [Function.comp_apply, hk, real_smul]
    have he : cexp (I * x * ((h t₀ - u ^ 2 : ℝ) : ℂ)) =
        cexp (I * x * h t₀) * cexp (-I * x * u ^ 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hhτ u hu, he]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
  · rw [add_comm]
    congr 2
    have := intervalIntegral.integral_comp_neg (a := 0) (b := A')
      (fun u => k u * exp (-I * x * u ^ 2))
    simp only [neg_zero, ofReal_neg, neg_sq] at this
    exact this.symm
  · exact ((hkc.mono (by
      rw [uIcc_of_le (by linarith)]; exact fun u hu => ⟨hu.1, by linarith [hu.2]⟩)).mul
      (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  · exact ((hkc.mono (by
      rw [uIcc_of_le hA'.le]; exact fun u hu => ⟨by linarith [hu.1], hu.2⟩)).mul
      (Continuous.continuousOn (by fun_prop))).intervalIntegrable

/-- The stationary-phase leading term `g(t₀) e^{i(x h(t₀) - π/4)} √(-2π / (x H))`, `H < 0`,
is the sum of the two quadratic Fresnel leading terms of the Morse amplitude `k`, whose value
at `0` is `g(t₀) / √(-H/2)`. -/
theorem stationary_leading_eq_fresnel_leading {g₀ k₀ : ℂ} {h₀ H x : ℝ} (hH : H < 0)
    (hx : 0 < x) (hk0 : k₀ = g₀ * ((1 / Real.sqrt (-H / 2) : ℝ) : ℂ)) :
    g₀ * exp (I * (x * h₀ - π / 4)) * (Real.sqrt (-2 * π / (x * H)) : ℂ) =
      exp (I * x * h₀) * (k₀ * exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x)) +
        k₀ * exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x))) := by
  have hH2 : 0 < -H / 2 := by linarith
  have hs : Real.sqrt (-2 * π / (x * H)) =
      2 * (1 / Real.sqrt (-H / 2)) * (Real.sqrt π / (2 * Real.sqrt x)) := by
    rw [show -2 * π / (x * H) = π / (x * (-H / 2)) by field_simp [hH.ne],
      Real.sqrt_div' _ (by positivity), Real.sqrt_mul hx.le]
    field_simp
  have hexp : exp (I * (x * h₀ - π / 4)) = exp (I * x * h₀) * exp (-I * π / 4) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hk0, hs, hexp]
  push_cast
  ring
/-- Stationary phase at a single nondegenerate maximum.
Duverney Chapter 7, Theorem 7.4, equation (7.32). -/
theorem isBigO_integral_exp_mul_phase_of_maximum {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Ioo a b) {g : ℝ → ℂ} {h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (hh : ContDiffOn ℝ ∞ h (Icc a b))
    (hleft : ∀ t ∈ Ico a t₀, 0 < deriv h t)
    (hright : ∀ t ∈ Ioc t₀ b, deriv h t < 0)
    (hsecond : iteratedDeriv 2 h t₀ < 0) :
    (fun x : ℝ => (∫ t in a..b, g t * exp (I * x * h t)) -
      g t₀ * exp (I * (x * h t₀ - π / 4)) *
        Real.sqrt (-2 * π / (x * iteratedDeriv 2 h t₀))) =O[atTop]
          (fun x : ℝ => (x : ℂ)⁻¹) := by
  have hho : ContDiffOn ℝ ∞ h (Ioo a b) := hh.mono Ioo_subset_Icc_self
  obtain ⟨ε, hε, hJ, U, hU, hU0, hhU, hUpos, hUd0⟩ := exists_morse_coordinate hho ht₀
    (deriv_eq_zero_of_deriv_pos_of_deriv_neg ht₀ hho hleft hright) hsecond
  obtain ⟨A, hA, τ, hτ, hτ0, hτmem⟩ := exists_smooth_inverse hU hε hU0 hUpos
  set V := Ioo (0 - A) (0 + A)
  have hτd : ∀ u ∈ V, HasDerivAt τ (deriv τ u) u := fun u hu =>
    ((hτ.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have h0V : (0 : ℝ) ∈ V := ⟨by linarith, by linarith⟩
  have hτ'0 : deriv τ 0 = 1 / Real.sqrt (-iteratedDeriv 2 h t₀ / 2) := by
    have := (deriv_inverse_coordinate hU hτ hτmem hUpos h0V).1
    rw [hτ0, hUd0] at this
    rw [eq_div_iff (Real.sqrt_pos.2 (by linarith)).ne']
    linarith
  set A' := A / 2
  have hA' : 0 < A' := half_pos hA
  have hIccV : Icc (-A') A' ⊆ V := fun u hu => ⟨by simp only [A'] at hu; linarith [hu.1],
    by simp only [A'] at hu; linarith [hu.2]⟩
  have hmono : StrictMonoOn τ (Icc (-A') A') :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hτ.continuousOn.mono hIccV) fun u hu =>
        (deriv_inverse_coordinate hU hτ hτmem hUpos (hIccV (interior_subset hu))).2
  set α := τ (-A')
  set β := τ A'
  have hαt : α < t₀ := by
    rw [← hτ0]; exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have htβ : t₀ < β := by
    rw [← hτ0]; exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hA'
  have hαab : α ∈ Ioo a b := hJ (hτmem _ (hIccV ⟨le_rfl, by linarith⟩)).1
  have hβab : β ∈ Ioo a b := hJ (hτmem _ (hIccV ⟨by linarith, le_rfl⟩)).1
  -- the oscillatory integrand
  set F : ℝ → ℝ → ℂ := fun x t => g t * exp (I * x * h t) with hF
  have hFc : ∀ x : ℝ, ContinuousOn (F x) (Icc a b) := fun x =>
    hg.continuousOn.mul (ContinuousOn.cexp (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn hh.continuousOn)))
  have hFi : ∀ x : ℝ, ∀ c d : ℝ, c ∈ Icc a b → d ∈ Icc a b → IntervalIntegrable (F x) volume c d :=
    fun x c d hc hd => ((hFc x).mono (uIcc_subset_Icc hc hd)).intervalIntegrable
  -- the nonstationary outer pieces
  have hO1 := isBigO_integral_mul_exp_I_mul_of_deriv_ne hαab.1
    (hg.mono (Icc_subset_Icc le_rfl hαab.2.le)) (hh.mono (Icc_subset_Icc le_rfl hαab.2.le))
    fun t ht => (hleft t ⟨ht.1, ht.2.trans_lt hαt⟩).ne'
  have hO2 := isBigO_integral_mul_exp_I_mul_of_deriv_ne hβab.2
    (hg.mono (Icc_subset_Icc hβab.1.le le_rfl)) (hh.mono (Icc_subset_Icc hβab.1.le le_rfl))
    fun t ht => (hright t ⟨htβ.trans_le ht.1, ht.2⟩).ne
  -- the middle piece in the Morse coordinate
  have hτV : MapsTo τ V (Icc a b) := fun u hu => Ioo_subset_Icc_self (hJ (hτmem u hu).1)
  set k : ℝ → ℂ := fun u => g (τ u) * ((deriv τ u : ℝ) : ℂ) with hk
  have hdτ : ContDiffOn ℝ ∞ (deriv τ) V := hτ.deriv_of_isOpen isOpen_Ioo (by simp)
  have hkV : ContDiffOn ℝ ∞ k V := (hg.comp hτ hτV).mul (ofRealCLM.contDiff.comp_contDiffOn hdτ)
  have hmid : ∀ x : ℝ, ∫ t in α..β, F x t = exp (I * x * h t₀) *
      ((∫ u in (0 : ℝ)..A', k u * exp (-I * x * u ^ 2)) +
        ∫ u in (0 : ℝ)..A', k (-u) * exp (-I * x * u ^ 2)) := fun x =>
    integral_mul_exp_I_mul_eq_of_morse hA' (fun _ => rfl) (fun u hu => hτd u (hIccV hu))
      (hdτ.continuousOn.mono hIccV) ((hFc x).mono (hτV.mono_left hIccV).image_subset)
      (hkV.continuousOn.mono hIccV) fun u hu => by rw [hhU _ (hτmem u (hIccV hu)).1,
        (hτmem u (hIccV hu)).2]
  -- assembly
  have hR := isBigO_integral_mul_exp_neg_I_mul_sq hA'
    (hkV.mono fun u hu => hIccV ⟨by linarith [hu.1], hu.2⟩)
  have hL := isBigO_integral_mul_exp_neg_I_mul_sq hA' (k := fun u => k (-u))
    (hkV.comp (contDiff_neg.contDiffOn) fun u hu =>
      hIccV ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hE : (fun x : ℝ => exp (I * x * h t₀) *
      (((∫ u in (0 : ℝ)..A', k u * exp (-I * x * u ^ 2)) -
        k 0 * exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x))) +
      ((∫ u in (0 : ℝ)..A', k (-u) * exp (-I * x * u ^ 2)) -
        k (-0) * exp (-I * π / 4) * (Real.sqrt π / (2 * Real.sqrt x))))) =O[atTop]
      (fun x : ℝ => (x : ℂ)⁻¹) := by
    refine IsBigO.trans ?_ (hR.add hL)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_exp_I_mul_phase x (h t₀), one_mul]
  refine ((hO1.add hO2).add hE).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsplit : ∫ t in a..b, F x t =
      (∫ t in a..α, F x t) + (∫ t in α..β, F x t) + ∫ t in β..b, F x t := by
    have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hα' : α ∈ Icc a b := Ioo_subset_Icc_self hαab
    have hβ' : β ∈ Icc a b := Ioo_subset_Icc_self hβab
    rw [intervalIntegral.integral_add_adjacent_intervals (hFi x a α ha' hα') (hFi x α β hα' hβ'),
      intervalIntegral.integral_add_adjacent_intervals (hFi x a β ha' hβ') (hFi x β b hβ' hb')]
  have hlead := stationary_leading_eq_fresnel_leading (g₀ := g t₀) (h₀ := h t₀) hsecond hx
    (k₀ := k 0) (by simp only [hk, hτ0, hτ'0])
  rw [hsplit, hmid x, neg_zero, hlead]
  ring
end Asymptotics
