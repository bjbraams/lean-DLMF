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
  sorry

end Asymptotics
