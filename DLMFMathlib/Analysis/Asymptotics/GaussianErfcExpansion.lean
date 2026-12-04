/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Uniform Gaussian tail and mass expansions

For a sequence of amplitudes `p n`, write `p n u = p n 0 + u * q n u` and
`deriv (q n) = p (n + 1)`. Integration by parts gives a recurrence for the
Gaussian integrals of these amplitudes. Subtracting the Gaussian tail fraction times
the whole integral removes the constant terms.

Bounded `q n` gives a normalized tail remainder bound independent of the truncation
point. For a truncation on the positive half-line, estimate the right tail by taking the
complement. The whole-integral remainder is bounded by the central value and a
Gaussian first absolute moment.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Asymptotics

/-- The unnormalized Gaussian with quadratic coefficient `t / 2`. -/
@[expose]
def gaussianWeight (t u : ℝ) : ℝ := Real.exp (-(t / 2) * u ^ 2)

/-- The Gaussian weight is strictly positive. -/
theorem gaussianWeight_pos (t u : ℝ) : 0 < gaussianWeight t u := Real.exp_pos _

private theorem gaussianWeight_even (t u : ℝ) : gaussianWeight t (-u) = gaussianWeight t u := by
  simp only [gaussianWeight, neg_sq]

private theorem integrable_gaussianWeight {t : ℝ} (ht : 0 < t) : Integrable (gaussianWeight t) :=
  integrable_exp_neg_mul_sq (by positivity : 0 < t / 2)

private theorem integrable_id_mul_gaussianWeight {t : ℝ} (ht : 0 < t) :
    Integrable (fun u : ℝ => u * gaussianWeight t u) :=
  integrable_mul_exp_neg_mul_sq (by positivity : 0 < t / 2)

private theorem integral_gaussianWeight (t : ℝ) :
    (∫ u : ℝ, gaussianWeight t u) = Real.sqrt (2 * π / t) := by
  unfold gaussianWeight
  rw [integral_gaussian, show π / (t / 2) = 2 * π / t by ring]

private theorem hasDerivAt_gaussianWeight (t u : ℝ) :
    HasDerivAt (gaussianWeight t) (-t * u * gaussianWeight t u) u := by
  have H := (((hasDerivAt_id u).fun_pow 2).const_mul (-(t / 2))).exp
  refine (show HasDerivAt (gaussianWeight t) _ u from H).congr_deriv ?_
  simp only [gaussianWeight, id_eq, Nat.cast_ofNat]
  ring

private theorem tendsto_gaussianWeight_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (gaussianWeight t) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) :
    Tendsto (fun u : ℝ => u ^ 2) atTop atTop)
  exact Real.tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity : 0 < t / 2)))

private theorem tendsto_gaussianWeight_atBot {t : ℝ} (ht : 0 < t) :
    Tendsto (gaussianWeight t) atBot (𝓝 0) := by
  have H := (tendsto_gaussianWeight_atTop ht).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, gaussianWeight_even] using H

/-- The exact left Gaussian mass in terms of the complementary error function. -/
theorem integral_gaussianWeight_Iic {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ x in Iic u, gaussianWeight t x) =
      Real.sqrt (2 * π / t) * TauCeti.Real.erfc (-u * Real.sqrt (t / 2)) / 2 := by
  let r := Real.sqrt (t / 2)
  let c := Real.sqrt (2 * π / t) / 2
  let F (u : ℝ) := c * TauCeti.Real.erfc (-u * r)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hs : r ^ 2 = t / 2 := Real.sq_sqrt (by positivity)
  have hc : c = Real.sqrt π / (2 * r) := by
    dsimp only [c, r]
    rw [show 2 * π / t = π / (t / 2) by ring, Real.sqrt_div Real.pi_pos.le]
    ring
  have hD (u : ℝ) : HasDerivAt F (gaussianWeight t u) u := by
    have H := ((hasDerivAt_id u).neg.mul_const r)
    have H' := ((TauCeti.Real.hasDerivAt_erfc (-u * r)).comp u H).const_mul c
    refine (show HasDerivAt F _ u from H').congr_deriv ?_
    have he : (-u * r) ^ 2 = u ^ 2 * (t / 2) := by rw [mul_pow, neg_sq, hs]
    rw [hc, he]
    dsimp only [gaussianWeight]
    rw [show -(t / 2) * u ^ 2 = -(u ^ 2 * (t / 2)) by ring]
    field_simp [hr.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hArg : Tendsto (fun x : ℝ => -x * r) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_mul_const hr
  have hF : Tendsto F atBot (𝓝 0) := by
    simpa only [F, Function.comp_def, mul_zero] using
      (TauCeti.Real.tendsto_erfc_atTop.comp hArg).const_mul c
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hD x)
    (integrable_gaussianWeight ht).integrableOn hF, sub_zero]
  dsimp only [F, c, r]
  ring

private theorem integral_neg_id_mul_gaussianWeight_Iic {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ x in Iic u, -x * gaussianWeight t x) = gaussianWeight t u / t := by
  let F (x : ℝ) := gaussianWeight t x / t
  have hD (x : ℝ) : HasDerivAt F (-x * gaussianWeight t x) x := by
    refine ((hasDerivAt_gaussianWeight t x).div_const t).congr_deriv ?_
    field_simp [ht.ne']
  have hI := ((integrable_id_mul_gaussianWeight ht).neg).integrableOn (s := Iic u)
  have hF : Tendsto F atBot (𝓝 0) := by
    simpa only [F, zero_div] using (tendsto_gaussianWeight_atBot ht).div_const t
  have hI' : IntegrableOn (fun x : ℝ => -x * gaussianWeight t x) (Iic u) := by
    refine hI.congr ?_
    exact ae_of_all _ fun x => (neg_mul x (gaussianWeight t x)).symm
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hD x) hI' hF, sub_zero]

private theorem integral_id_mul_gaussianWeight_Ioi {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∫ x in Ioi u, x * gaussianWeight t x) = gaussianWeight t u / t := by
  let F (x : ℝ) := -(gaussianWeight t x / t)
  have hD (x : ℝ) : HasDerivAt F (x * gaussianWeight t x) x := by
    refine ((hasDerivAt_gaussianWeight t x).div_const t).neg.congr_deriv ?_
    field_simp [ht.ne']
  have hI := (integrable_id_mul_gaussianWeight ht).integrableOn (s := Ioi u)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, zero_div, neg_zero] using ((tendsto_gaussianWeight_atTop ht).div_const t).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hD x) hI hF]
  simp [F]

private theorem integral_abs_mul_gaussianWeight {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, |x| * gaussianWeight t x) = 2 / t := by
  have hI : Integrable (fun x : ℝ => |x| * gaussianWeight t x) := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos t _)] using
      (integrable_id_mul_gaussianWeight ht).norm
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hI.integrableOn hI.integrableOn]
  rw [setIntegral_congr_fun measurableSet_Iic (fun x hx => by rw [abs_of_nonpos hx]),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])]
  rw [integral_neg_id_mul_gaussianWeight_Iic ht 0, integral_id_mul_gaussianWeight_Ioi ht 0]
  simp only [gaussianWeight, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero]
  ring

private theorem integral_gaussianWeight_Iic_le {t u : ℝ} (ht : 0 < t) (hu : u ≤ 0) :
    (∫ x in Iic u, gaussianWeight t x) ≤ gaussianWeight t u * (Real.sqrt (2 * π / t) / 2) := by
  have hshift :
      (∫ x in Iic u, gaussianWeight t x) = ∫ x in Iic (0 : ℝ), gaussianWeight t (x + u) := by
    have he : (fun x : ℝ => x + u) ⁻¹' Iic u = Iic 0 := by
      ext x
      simp only [mem_preimage, mem_Iic, add_le_iff_nonpos_left]
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) u)
    have hEmb : MeasurableEmbedding (fun x : ℝ => x + u) :=
      (Homeomorph.addRight u).toMeasurableEquiv.measurableEmbedding
    simpa only [he] using (hmp.setIntegral_preimage_emb hEmb (gaussianWeight t) (Iic u)).symm
  rw [hshift]
  have hG := (integrable_gaussianWeight ht).integrableOn (s := Set.Iic (0 : ℝ))
  have hI : IntegrableOn (fun x : ℝ => gaussianWeight t (x + u)) (Iic 0) := by
    exact (measurePreserving_add_right (volume : Measure ℝ) u).integrable_comp_of_integrable
      (integrable_gaussianWeight ht) |>.integrableOn
  have he (x : ℝ) (hx : x ∈ Iic (0 : ℝ)) :
      gaussianWeight t (x + u) ≤ gaussianWeight t u * gaussianWeight t x := by
    unfold gaussianWeight
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₀ : 0 ≤ x * u := mul_nonneg_of_nonpos_of_nonpos hx hu
    have h₁ := mul_nonneg ht.le h₀
    linarith
  calc
    _ ≤ ∫ x in Iic (0 : ℝ), gaussianWeight t u * gaussianWeight t x :=
      integral_mono_ae hI (hG.const_mul _) (ae_restrict_of_forall_mem measurableSet_Iic he)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_gaussianWeight_Iic ht 0]
      simp only [neg_zero, zero_mul, TauCeti.Real.erfc_zero, mul_one]

private theorem integral_gaussianWeight_Ioi_le {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    (∫ x in Ioi u, gaussianWeight t x) ≤ gaussianWeight t u * (Real.sqrt (2 * π / t) / 2) := by
  have H := integral_gaussianWeight_Iic_le ht (neg_nonpos.mpr hu)
  rw [← integral_comp_neg_Ioi u (gaussianWeight t)] at H
  simpa only [gaussianWeight_even] using H

/-- The whole mass of the Gaussian of positive precision `t`. -/
@[expose]
def gaussianMass (t : ℝ) : ℝ := Real.sqrt (2 * π / t)

/-- The left Gaussian integral of an amplitude. -/
@[expose]
def gaussianLeft (t u : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in Iic u, gaussianWeight t x * f x

/-- The whole Gaussian integral of an amplitude. -/
@[expose]
def gaussianWhole (t : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, gaussianWeight t x * f x

/-- The fraction of the Gaussian mass to the left of the truncation point. -/
@[expose]
def gaussianTailRatio (t u : ℝ) : ℝ := (∫ x in Iic u, gaussianWeight t x) / gaussianMass t

/-- The left Gaussian integral after subtracting the same fraction of the whole mass. -/
@[expose]
def gaussianTailDifference (t u : ℝ) (f : ℝ → ℝ) : ℝ :=
  gaussianLeft t u f - gaussianTailRatio t u * gaussianWhole t f

/-- The whole Gaussian mass is positive for positive precision. -/
theorem gaussianMass_pos {t : ℝ} (ht : 0 < t) : 0 < gaussianMass t := by
  unfold gaussianMass
  positivity

private theorem gaussianTailRatio_nonneg (t u : ℝ) : 0 ≤ gaussianTailRatio t u :=
  div_nonneg (integral_nonneg (fun _ => (gaussianWeight_pos t _).le)) (Real.sqrt_nonneg _)

private theorem one_sub_gaussianTailRatio {t : ℝ} (ht : 0 < t) (u : ℝ) :
    1 - gaussianTailRatio t u = (∫ x in Ioi u, gaussianWeight t x) / gaussianMass t := by
  have H := intervalIntegral.integral_Iic_add_Ioi (b := u)
    (integrable_gaussianWeight ht).integrableOn (integrable_gaussianWeight ht).integrableOn
  rw [integral_gaussianWeight] at H
  change _ + _ = gaussianMass t at H
  unfold gaussianTailRatio
  field_simp [(gaussianMass_pos ht).ne']
  linarith

private theorem gaussianTailRatio_le {t u : ℝ} (ht : 0 < t) (hu : u ≤ 0) :
    gaussianTailRatio t u ≤ gaussianWeight t u / 2 := by
  rw [gaussianTailRatio, div_le_iff₀ (gaussianMass_pos ht)]
  have H := integral_gaussianWeight_Iic_le ht hu
  change _ ≤ gaussianWeight t u * (gaussianMass t / 2) at H
  linarith

private theorem one_sub_gaussianTailRatio_le {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    1 - gaussianTailRatio t u ≤ gaussianWeight t u / 2 := by
  rw [one_sub_gaussianTailRatio ht, div_le_iff₀ (gaussianMass_pos ht)]
  have H := integral_gaussianWeight_Ioi_le ht hu
  change _ ≤ gaussianWeight t u * (gaussianMass t / 2) at H
  linarith

private theorem integrable_abs_id_mul_gaussianWeight {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => |x| * gaussianWeight t x) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos t _)] using
    (integrable_id_mul_gaussianWeight ht).norm

private theorem integrable_gaussianWeight_mul_displacement {t M : ℝ} (ht : 0 < t)
    {q : ℝ → ℝ} (hq : Continuous q) (hb : ∀ u, |q u| ≤ M) :
    Integrable (fun u : ℝ => gaussianWeight t u * (u * q u)) := by
  refine ((integrable_abs_id_mul_gaussianWeight ht).const_mul M).mono' ?_ (ae_of_all _ ?_)
  · have hg : Continuous (gaussianWeight t) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussianWeight t x).continuousAt
    exact (hg.mul (continuous_id.mul hq)).aestronglyMeasurable
  · intro u
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos t _)]
    calc
      _ = |u| * gaussianWeight t u * |q u| := by ring
      _ ≤ |u| * gaussianWeight t u * M :=
        mul_le_mul_of_nonneg_left (hb u) (mul_nonneg (abs_nonneg _) (gaussianWeight_pos _ _).le)
      _ = _ := by ring

/-- A sequence of amplitudes for Gaussian integration by parts. -/
structure GaussianAmplitudeSequence (p q : ℕ → ℝ → ℝ) (M : ℕ → ℝ) : Prop where
  split : ∀ n u, p n u = p n 0 + u * q n u
  derivative : ∀ n u, HasDerivAt (q n) (p (n + 1) u) u
  bound : ∀ n u, |q n u| ≤ M n

private theorem GaussianAmplitudeSequence.continuous {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (h : GaussianAmplitudeSequence p q M) (n : ℕ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun x => (h.derivative n x).continuousAt

/-- Gaussian weighting makes the amplitudes integrable. -/
theorem GaussianAmplitudeSequence.integrable {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (h : GaussianAmplitudeSequence p q M) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun u : ℝ => gaussianWeight t u * p n u) := by
  have H := ((integrable_gaussianWeight ht).mul_const (p n 0)).add
    (integrable_gaussianWeight_mul_displacement ht (h.continuous n) (h.bound n))
  convert H using 1
  funext u
  rw [h.split n u, mul_add, Pi.add_apply]

private theorem GaussianAmplitudeSequence.integral_step {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (h : GaussianAmplitudeSequence p q M) {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    gaussianLeft t u (p n) =
      p n 0 * (∫ x in Iic u, gaussianWeight t x) -
        gaussianWeight t u * q n u / t + gaussianLeft t u (p (n + 1)) / t ∧
    gaussianWhole t (p n) =
      p n 0 * gaussianMass t + gaussianWhole t (p (n + 1)) / t := by
  let G := gaussianWeight t
  let E (v : ℝ) := G v * q n v
  let E' (v : ℝ) := G v * p (n + 1) v - t * (G v * (v * q n v))
  have hE (v : ℝ) : HasDerivAt E (E' v) v := by
    refine ((hasDerivAt_gaussianWeight t v).mul (h.derivative n v)).congr_deriv ?_
    dsimp only [E', G]
    ring
  have hIq := integrable_gaussianWeight_mul_displacement ht (h.continuous n) (h.bound n)
  have hIp := h.integrable ht (n + 1)
  have hconst := (integrable_gaussianWeight ht).const_mul (p n 0)
  have hIE : Integrable E' := hIp.sub (hIq.const_mul t)
  have hb (v : ℝ) : ‖E v‖ ≤ M n * ‖G v‖ := by
    simp only [E, G, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos _ _)]
    rw [mul_comm (M n)]
    exact mul_le_mul_of_nonneg_left (h.bound n v) (gaussianWeight_pos _ _).le
  have hEt : Tendsto E atTop (𝓝 0) :=
    (IsBigO.of_bound _ (Eventually.of_forall hb)).trans_tendsto (tendsto_gaussianWeight_atTop ht)
  have hEb : Tendsto E atBot (𝓝 0) :=
    (IsBigO.of_bound _ (Eventually.of_forall hb)).trans_tendsto (tendsto_gaussianWeight_atBot ht)
  have hL : (∫ v in Iic u, E' v) = E u := by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun v _ => hE v) hIE.integrableOn hEb, sub_zero]
  have hR : (∫ v in Ioi u, E' v) = -E u := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hE v) hIE.integrableOn hEt, zero_sub]
  have hW : (∫ v : ℝ, E' v) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := u) hIE.integrableOn hIE.integrableOn,
      hL, hR, add_neg_cancel]
  have hEq : (fun v : ℝ => G v * p n v) =
      fun v : ℝ => p n 0 * G v + G v * (v * q n v) := by
    funext v
    rw [h.split n v]
    ring
  constructor
  · rw [gaussianLeft]
    change (∫ v in Iic u, G v * p n v) = _
    rw [hEq, integral_add hconst.integrableOn hIq.integrableOn, integral_const_mul]
    dsimp only [E', E, G] at hL
    rw [integral_sub hIp.integrableOn (hIq.const_mul _).integrableOn, integral_const_mul] at hL
    let J := ∫ v in Iic u, G v * (v * q n v)
    let L := gaussianLeft t u (p (n + 1))
    change L - t * J = E u at hL
    change p n 0 * (∫ v in Iic u, G v) + J =
      p n 0 * (∫ v in Iic u, G v) - E u / t + L / t
    field_simp [ht.ne']
    linear_combination -hL
  · rw [gaussianWhole]
    change (∫ v : ℝ, G v * p n v) = _
    rw [hEq, integral_add hconst hIq, integral_const_mul]
    dsimp only [E', G] at hW
    rw [integral_sub hIp (hIq.const_mul _), integral_const_mul] at hW
    let J := ∫ v : ℝ, G v * (v * q n v)
    let L := gaussianWhole t (p (n + 1))
    change L - t * J = 0 at hW
    rw [integral_gaussianWeight]
    change p n 0 * gaussianMass t + J = p n 0 * gaussianMass t + L / t
    field_simp [ht.ne']
    linear_combination -hW

private theorem GaussianAmplitudeSequence.tailDiff_step
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (h : GaussianAmplitudeSequence p q M) {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    gaussianTailDifference t u (p n) =
      -(gaussianWeight t u * q n u) / t + gaussianTailDifference t u (p (n + 1)) / t := by
  obtain ⟨hl, hw⟩ := h.integral_step ht n u
  rw [gaussianTailDifference, hl, hw, gaussianTailDifference, gaussianTailRatio]
  field_simp [ht.ne', (gaussianMass_pos ht).ne']
  ring

private theorem abs_setIntegral_gaussianWeight_displacement_le {t M : ℝ} (ht : 0 < t)
    {q : ℝ → ℝ} (hq : Continuous q) (hb : ∀ u, |q u| ≤ M) (U : Set ℝ) :
    |∫ v in U, gaussianWeight t v * (v * q v)| ≤
      M * ∫ v in U, |v| * gaussianWeight t v := by
  let F (v : ℝ) := gaussianWeight t v * (v * q v)
  have hF := integrable_gaussianWeight_mul_displacement ht hq hb
  have hG := integrable_abs_id_mul_gaussianWeight ht
  change |∫ v in U, F v| ≤ _
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm F).trans ?_
  refine integral_mono_ae hF.norm.integrableOn (hG.const_mul M).integrableOn (ae_of_all _ ?_)
  intro v
  simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos t _)]
  calc
    _ = (|v| * gaussianWeight t v) * |q v| := by ring
    _ ≤ (|v| * gaussianWeight t v) * M :=
      mul_le_mul_of_nonneg_left (hb v) (mul_nonneg (abs_nonneg _) (gaussianWeight_pos _ _).le)
    _ = _ := by ring

private theorem GaussianAmplitudeSequence.tailDiff_abs_le
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    |gaussianTailDifference t u (p n)| ≤ (2 * M n / t) * gaussianWeight t u := by
  let G := gaussianWeight t
  let F (v : ℝ) := G v * (v * q n v)
  let W := ∫ v : ℝ, F v
  let L := ∫ v in Iic u, F v
  let R := ∫ v in Ioi u, F v
  let θ := gaussianTailRatio t u
  have hI := integrable_gaussianWeight_mul_displacement ht (h.continuous n) (h.bound n)
  have hC := (integrable_gaussianWeight ht).const_mul (p n 0)
  have hG₀ : 0 ≤ G u / 2 := div_nonneg (gaussianWeight_pos t u).le (by norm_num)
  have hEq : (fun v : ℝ => G v * p n v) = fun v => p n 0 * G v + F v := by
    funext v
    dsimp only [F]
    rw [h.split n v, mul_add, mul_comm (G v)]
  have hL : gaussianLeft t u (p n) = p n 0 * (∫ v in Iic u, G v) + L := by
    change (∫ v in Iic u, G v * p n v) = _
    rw [hEq, integral_add hC.integrableOn hI.integrableOn, integral_const_mul]
  have hW : gaussianWhole t (p n) = p n 0 * gaussianMass t + W := by
    change (∫ v : ℝ, G v * p n v) = _
    rw [hEq, integral_add hC hI, integral_const_mul]
    exact congrArg (fun z : ℝ => p n 0 * z + W) (integral_gaussianWeight t)
  have hD : gaussianTailDifference t u (p n) = L - θ * W := by
    rw [gaussianTailDifference, hL, hW]
    dsimp only [θ, gaussianTailRatio]
    change p n 0 * (∫ v in Iic u, G v) + L -
      ((∫ v in Iic u, G v) / gaussianMass t) * (p n 0 * gaussianMass t + W) =
        L - ((∫ v in Iic u, G v) / gaussianMass t) * W
    field_simp [(gaussianMass_pos ht).ne']
    ring
  have hAbsW : |W| ≤ M n * (2 / t) := by
    have H := abs_setIntegral_gaussianWeight_displacement_le ht (h.continuous n) (h.bound n) univ
    rw [setIntegral_univ, setIntegral_univ, integral_abs_mul_gaussianWeight ht] at H
    exact H
  rcases le_total u 0 with hu | hu
  · have hθ : |θ| ≤ G u / 2 := by
      rw [abs_of_nonneg (gaussianTailRatio_nonneg t u)]
      exact gaussianTailRatio_le ht hu
    have hAbsL : |L| ≤ M n * (G u / t) := by
      have H := abs_setIntegral_gaussianWeight_displacement_le ht (h.continuous n) (h.bound n)
        (Iic u)
      have H' : (∫ x in Iic u, |x| * G x) = ∫ x in Iic u, -x * G x := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        dsimp only
        rw [abs_of_nonpos ((show x ≤ u from hx).trans hu)]
      change _ ≤ M n * ∫ v in Iic u, |v| * G v at H
      rw [H', integral_neg_id_mul_gaussianWeight_Iic ht] at H
      exact H
    rw [hD]
    calc
      _ ≤ |L| + |θ| * |W| := by
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul] using abs_add_le L (-(θ * W))
      _ ≤ M n * (G u / t) + (G u / 2) * (M n * (2 / t)) :=
        add_le_add hAbsL (mul_le_mul hθ hAbsW (abs_nonneg W) hG₀)
      _ = _ := by dsimp only [G]; ring
  · have hθ₁ : 0 ≤ 1 - θ := by
      change 0 ≤ 1 - gaussianTailRatio t u
      rw [one_sub_gaussianTailRatio ht]
      exact div_nonneg (integral_nonneg (fun _ => (gaussianWeight_pos t _).le))
        (gaussianMass_pos ht).le
    have hθ : |1 - θ| ≤ G u / 2 := by
      rw [abs_of_nonneg hθ₁]
      exact one_sub_gaussianTailRatio_le ht hu
    have hAbsR : |R| ≤ M n * (G u / t) := by
      have H := abs_setIntegral_gaussianWeight_displacement_le ht (h.continuous n) (h.bound n)
        (Ioi u)
      have H' : (∫ x in Ioi u, |x| * G x) = ∫ x in Ioi u, x * G x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [abs_of_pos (hu.trans_lt (show u < x from hx))]
      change _ ≤ M n * ∫ v in Ioi u, |v| * G v at H
      rw [H', integral_id_mul_gaussianWeight_Ioi ht] at H
      exact H
    have hSum : L + R = W :=
      intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn
    have hRefl : L - θ * W = (1 - θ) * W - R := by linarith
    rw [hD, hRefl]
    calc
      _ ≤ |1 - θ| * |W| + |R| := by
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul] using abs_add_le ((1 - θ) * W) (-R)
      _ ≤ (G u / 2) * (M n * (2 / t)) + M n * (G u / t) :=
        add_le_add (mul_le_mul hθ hAbsW (abs_nonneg W) hG₀) hAbsR
      _ = _ := by dsimp only [G]; ring

/-- The left Gaussian tail difference in the scale of its first boundary term. -/
@[expose]
def gaussianNormalizedTail (t u : ℝ) (f : ℝ → ℝ) : ℝ :=
  t / gaussianWeight t u * gaussianTailDifference t u f

/-- The whole Gaussian integral divided by the Gaussian mass. -/
@[expose]
def gaussianNormalizedMass (t : ℝ) (f : ℝ → ℝ) : ℝ :=
  gaussianWhole t f / gaussianMass t

/-- A bound for the normalized tail at any truncation point. -/
theorem GaussianAmplitudeSequence.normalizedTail_abs_le
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    |gaussianNormalizedTail t u (p n)| ≤ 2 * M n := by
  have hg := gaussianWeight_pos t u
  rw [gaussianNormalizedTail, abs_mul, abs_of_pos (div_pos ht hg)]
  refine (mul_le_mul_of_nonneg_left (h.tailDiff_abs_le ht n u) (div_nonneg ht.le hg.le)).trans_eq ?_
  field_simp [ht.ne', hg.ne']

private theorem GaussianAmplitudeSequence.normalizedTail_step
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (u : ℝ) :
    gaussianNormalizedTail t u (p n) = -q n u + gaussianNormalizedTail t u (p (n + 1)) / t := by
  rw [gaussianNormalizedTail, h.tailDiff_step ht n u, gaussianNormalizedTail]
  field_simp [ht.ne', (gaussianWeight_pos t u).ne']

/-- Integration by parts for the normalized whole mass. -/
theorem GaussianAmplitudeSequence.normalizedMass_step
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    gaussianNormalizedMass t (p n) = p n 0 + gaussianNormalizedMass t (p (n + 1)) / t := by
  rw [gaussianNormalizedMass, (h.integral_step ht n 0).2, gaussianNormalizedMass]
  field_simp [ht.ne', (gaussianMass_pos ht).ne']

/-- Finite Gaussian tail expansion with its exact remainder. -/
theorem GaussianAmplitudeSequence.normalizedTail_expand
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (N : ℕ) (u : ℝ) :
    gaussianNormalizedTail t u (p 0) =
      (∑ n ∈ Finset.range N, -q n u / t ^ n) + gaussianNormalizedTail t u (p N) / t ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, h.normalizedTail_step ht N u, Finset.sum_range_succ, pow_succ]
    field_simp [ht.ne', pow_ne_zero _ ht.ne']
    ring

/-- Finite whole Gaussian mass expansion with its exact remainder. -/
theorem GaussianAmplitudeSequence.normalizedMass_expand
    {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (h : GaussianAmplitudeSequence p q M)
    {t : ℝ} (ht : 0 < t) (N : ℕ) :
    gaussianNormalizedMass t (p 0) =
      (∑ n ∈ Finset.range N, p n 0 / t ^ n) + gaussianNormalizedMass t (p N) / t ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, h.normalizedMass_step ht N, Finset.sum_range_succ, pow_succ]
    field_simp [ht.ne', pow_ne_zero _ ht.ne']
    ring

/-- The reciprocal Gaussian normalization multiplied by the precision. -/
theorem sqrt_mul_gaussianMass {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * π * t) = t * gaussianMass t := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg ht.le (gaussianMass_pos ht).le)).mpr
  unfold gaussianMass
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * π / t)]
  field_simp [ht.ne']

/-- A bound for the nonconstant part of the normalized whole mass. -/
theorem abs_gaussianNormalizedMass_sub_const {p q : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (h : GaussianAmplitudeSequence p q M) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    |gaussianNormalizedMass t (p n) - p n 0| ≤ M n * (2 / Real.sqrt (2 * π)) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hC : Continuous (q n) := h.continuous n
  have hI := integrable_gaussianWeight_mul_displacement ht₀ hC (h.bound n)
  have hc := (integrable_gaussianWeight ht₀).mul_const (p n 0)
  have hM : 0 ≤ M n := (abs_nonneg _).trans (h.bound n 0)
  have hE : gaussianWhole t (p n) = gaussianMass t * p n 0 +
      ∫ w : ℝ, gaussianWeight t w * (w * q n w) := by
    have hSplit : (fun w : ℝ => gaussianWeight t w * p n w) =
        (fun w : ℝ => gaussianWeight t w * p n 0 + gaussianWeight t w * (w * q n w)) := by
      funext w
      rw [h.split n w, mul_add]
    rw [gaussianWhole, hSplit, integral_add hc hI, integral_mul_const, integral_gaussianWeight]
    rfl
  have hN : |∫ w : ℝ, gaussianWeight t w * (w * q n w)| ≤ M n * (2 / t) := by
    have H := abs_setIntegral_gaussianWeight_displacement_le ht₀ hC (h.bound n) univ
    rw [setIntegral_univ, setIntegral_univ, integral_abs_mul_gaussianWeight ht₀] at H
    exact H
  rw [gaussianNormalizedMass, hE, add_div, mul_comm (gaussianMass t),
    mul_div_assoc, div_self (gaussianMass_pos ht₀).ne', mul_one, add_sub_cancel_left, abs_div,
    abs_of_pos (gaussianMass_pos ht₀)]
  calc
    _ ≤ (M n * (2 / t)) / gaussianMass t :=
      div_le_div_of_nonneg_right hN (gaussianMass_pos ht₀).le
    _ = M n * (2 / (t * gaussianMass t)) := by ring
    _ ≤ _ := by
      rw [← sqrt_mul_gaussianMass ht₀]
      have hR : Real.sqrt (2 * π) ≤ Real.sqrt (2 * π * t) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) ht)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hR) hM

end Asymptotics
