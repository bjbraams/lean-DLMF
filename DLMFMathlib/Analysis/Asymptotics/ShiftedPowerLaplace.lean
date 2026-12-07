/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace moments of shifted power weights

For `a > -1`, the first moment of `(t (b+t))^a exp (-τ t)` on the positive ray is bounded by
its mass times a constant divided by `τ`, uniformly over positive shifts `b`. A dilation by two
absorbs half the exponential decay into the dilated weight.
-/

public noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology
namespace Real

/-- The power weight `(t (b+t))^a`, used on the positive ray when `b > 0`. -/
@[expose] def shiftedPowerWeight (a b t : ℝ) : ℝ := (t * (b + t)) ^ a

/-- The defining formula for the shifted power weight. -/
theorem shiftedPowerWeight_def (a b t : ℝ) :
    shiftedPowerWeight a b t = (t * (b + t)) ^ a := rfl

/-- The shifted power weight is positive for positive argument and positive shift. -/
theorem shiftedPowerWeight_pos (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 < shiftedPowerWeight a b t := Real.rpow_pos_of_pos (mul_pos ht (by linarith)) _

private theorem shiftedPowerWeight_le (a : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    shiftedPowerWeight a b t ≤ (max (b ^ a) ((b + 1) ^ a)) * (t ^ a + t ^ (a + max a 0)) := by
  have hbt : 0 < b + t := by positivity
  rw [shiftedPowerWeight, Real.mul_rpow ht.le hbt.le, Real.rpow_add ht,
    show t ^ a + t ^ a * t ^ max a 0 = t ^ a * (1 + t ^ max a 0) by ring,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  have h0 := Real.rpow_nonneg ht.le (max a 0)
  have hC : 0 ≤ max (b ^ a) ((b + 1) ^ a) := le_trans (Real.rpow_nonneg hb.le _) (le_max_left _ _)
  rcases le_total a 0 with ha | ha
  · exact (Real.rpow_le_rpow_of_nonpos hb (by linarith) ha).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right hC (by linarith)))
  · rcases le_total t 1 with h | h
    · exact (Real.rpow_le_rpow hbt.le (by linarith) ha).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hC (by linarith)))
    · have h' : b + t ≤ (b + 1) * t := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h)]
      calc
        _ ≤ ((b + 1) * t) ^ a := Real.rpow_le_rpow hbt.le h' ha
        _ = ((b + 1) ^ a) * t ^ a := Real.mul_rpow (by positivity) ht.le
        _ ≤ _ := by
          rw [max_eq_left ha]
          exact mul_le_mul (le_max_right _ _) (by linarith) (Real.rpow_nonneg ht.le _)
            hC

/-- Exponential damping makes the shifted power weight times `t^q` integrable on the
positive ray as soon as the combined power at zero is greater than `-1`. -/
theorem integrableOn_rpow_mul_shiftedPowerWeight_exp_neg {a b τ q : ℝ}
    (ha : -1 < a + q) (hb : 0 < b) (hτ : 0 < τ) :
    IntegrableOn (fun t => t ^ q * shiftedPowerWeight a b t * Real.exp (-(τ * t))) (Ioi 0) := by
  let C := max (b ^ a) ((b + 1) ^ a)
  have hA : -1 < a + max a 0 + q := by linarith [le_max_right a 0]
  have h₀ := integrableOn_rpow_mul_exp_neg_mul ha hτ
  have h₁ := integrableOn_rpow_mul_exp_neg_mul hA hτ
  have h := (h₀.add h₁).const_mul C
  refine h.mono' (by unfold shiftedPowerWeight; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _)
    (shiftedPowerWeight_pos a hb ht').le) (Real.exp_pos _).le)]
  calc
    _ ≤ t ^ q * (C * (t ^ a + t ^ (a + max a 0))) * Real.exp (-(τ * t)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shiftedPowerWeight_le a hb ht') (Real.rpow_nonneg ht'.le _))
        (Real.exp_pos _).le
    _ = _ := by
      simp only [Pi.add_apply, Real.rpow_add ht']
      ring

private theorem shiftedPowerWeight_dilate_le (a : ℝ) {b t c : ℝ}
    (hb : 0 < b) (ht : 0 < t) (hc : 1 ≤ c) :
    shiftedPowerWeight a b (c * t) ≤ (c ^ 2) ^ |a| * shiftedPowerWeight a b t := by
  let s := c * (b + c * t) / (b + t)
  have hbt : 0 < b + t := by positivity
  have h₀ : 1 ≤ s := (le_div_iff₀ hbt).mpr (by
    calc
      _ = b + t := one_mul _
      _ ≤ b + c * t := add_le_add le_rfl (le_mul_of_one_le_left ht.le hc)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hc)
  have h₁ : s ≤ c ^ 2 := (div_le_iff₀ hbt).mpr (by
    have hh := le_mul_of_one_le_left hb.le hc
    nlinarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)])
  have hs : 0 ≤ s := zero_le_one.trans h₀
  unfold shiftedPowerWeight
  rw [show c * t * (b + c * t) = s * (t * (b + t)) by dsimp [s]; field_simp [hbt.ne'],
    Real.mul_rpow hs (mul_nonneg ht.le hbt.le)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le h₀ (le_abs_self a)).trans
      (Real.rpow_le_rpow hs h₁ (abs_nonneg a))) (Real.rpow_nonneg (mul_nonneg ht.le hbt.le) _)

/-- The normalized first moment of a shifted power weight times `exp (-τ t)` on the
positive ray is bounded by `4 * 4^|a| / τ`, uniformly over positive shifts. -/
theorem integral_shiftedPowerWeight_first_moment_le {a b τ : ℝ}
    (ha : -1 < a) (hb : 0 < b) (hτ : 0 < τ) :
    (∫ t in Ioi (0 : ℝ), t * shiftedPowerWeight a b t * Real.exp (-(τ * t))) ≤
      (4 * 4 ^ |a| / τ) * ∫ t in Ioi (0 : ℝ), shiftedPowerWeight a b t * Real.exp (-(τ * t)) := by
  let F (t : ℝ) := shiftedPowerWeight a b t * Real.exp (-(τ * t))
  let G (t : ℝ) := shiftedPowerWeight a b t * Real.exp (-(τ / 2 * t))
  have hF : IntegrableOn F (Ioi 0) := by
    simpa only [F, Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (q := 0) (by linarith : -1 < a + 0) hb hτ
  have hG : IntegrableOn G (Ioi 0) := by
    simpa only [G, Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (q := 0)
        (by linarith : -1 < a + 0) hb (half_pos hτ)
  have hF' : IntegrableOn (fun t => t * shiftedPowerWeight a b t * Real.exp (-(τ * t)))
      (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (q := 1) (by linarith : -1 < a + 1) hb hτ
  have hscale := integral_comp_mul_left_Ioi G 0 (b := 2) two_pos
  rw [mul_zero] at hscale
  have hG' : IntegrableOn (fun t => G (2 * t)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff G 0 (a := 2) two_pos).2
    rwa [mul_zero]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), (2 / τ) * G t := by
      refine setIntegral_mono_on hF' (hG.const_mul _) measurableSet_Ioi fun t ht => ?_
      have ht' : 0 < t := ht
      have he := Real.add_one_le_exp (τ / 2 * t)
      have h := mul_le_mul_of_nonneg_right (show τ / 2 * t ≤ Real.exp (τ / 2 * t) by linarith)
        (Real.exp_pos (-(τ / 2 * t))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      have hT : t * Real.exp (-(τ / 2 * t)) ≤ 2 / τ := by
        apply (le_div_iff₀ hτ).mpr
        linarith only [h, show t * Real.exp (-(τ / 2 * t)) * τ =
          2 * ((τ / 2 * t) * Real.exp (-(τ / 2 * t))) by ring]
      unfold G
      rw [show -(τ * t) = -(τ / 2 * t) + -(τ / 2 * t) by ring, Real.exp_add]
      calc
        _ = (t * Real.exp (-(τ / 2 * t))) *
            (shiftedPowerWeight a b t * Real.exp (-(τ / 2 * t))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hT (mul_nonneg (shiftedPowerWeight_pos a hb ht').le
          (Real.exp_pos _).le)
    _ = (4 / τ) * ∫ t in Ioi (0 : ℝ), G (2 * t) := by
      rw [integral_const_mul, hscale, smul_eq_mul]
      ring
    _ ≤ (4 / τ) * ∫ t in Ioi (0 : ℝ), (4 : ℝ) ^ |a| * F t := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hG' (hF.const_mul _)
        measurableSet_Ioi fun t ht => ?_) (by positivity)
      unfold G F
      rw [show τ / 2 * (2 * t) = τ * t by ring, ← mul_assoc]
      have hW := shiftedPowerWeight_dilate_le a hb ht (show (1 : ℝ) ≤ 2 by norm_num)
      rw [show (2 : ℝ)^2 = 4 by norm_num] at hW
      exact mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le
    _ = _ := by rw [integral_const_mul]; ring

/-- On the positive axis the reciprocal function bounds the decaying exponential. -/
theorem exp_neg_le_inv {p : ℝ} (hp : 0 < p) : Real.exp (-p) ≤ p⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hp (by linarith [Real.add_one_le_exp p])

/-- The tilted first moment is integrable when the tilt is strictly below the decay rate. -/
theorem integrableOn_tilted_shiftedPowerWeight_first_moment {a b k η : ℝ}
    (ha : -1 < a) (hb : 0 < b) (hη : η < k) :
    IntegrableOn (fun r => r * Real.exp (η * r) *
      (shiftedPowerWeight a b r * Real.exp (-(k * r)))) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (q := 1) (b := b)
    (show -1 < a + 1 by linarith) hb (sub_pos.mpr hη)
  refine hi.congr_fun (fun r _ => ?_) measurableSet_Ioi
  change r ^ (1 : ℝ) * shiftedPowerWeight a b r * Real.exp (-((k - η) * r)) = _
  rw [Real.rpow_one, show -((k - η) * r) = η * r + -(k * r) by ring, Real.exp_add]
  ring

private theorem mul_exp_neg_div_le {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (r : ℝ) :
    r * Real.exp (-(k / c * r)) ≤ c / k := by
  have h := mul_le_mul_of_nonneg_right
    (show k / c * r ≤ Real.exp (k / c * r) by linarith [Real.add_one_le_exp (k / c * r)])
    (Real.exp_pos (-(k / c * r))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  apply (le_div_iff₀ hk).mpr
  have he : r * Real.exp (-(k / c * r)) * k =
      c * ((k / c * r) * Real.exp (-(k / c * r))) := by
    field_simp [hc.ne']
  rw [he]
  exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_one c)

/-- The normalized first moment of a shifted power Laplace weight remains `O(1/k)` after an
exponential tilt of rate at most `k/2`. The bound is uniform over all positive shifts. -/
theorem integral_tilted_shiftedPowerWeight_first_moment_le {a k η b : ℝ}
    (ha : -1 < a) (hk : 0 < k) (hb : 0 < b) (hη : η ≤ k / 2) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (η * r) *
      (shiftedPowerWeight a b r * Real.exp (-(k * r)))) ≤
      (16 * 16 ^ |a| / k) * ∫ r in Ioi (0 : ℝ), shiftedPowerWeight a b r * Real.exp (-(k * r)) := by
  let F (r : ℝ) := shiftedPowerWeight a b r * Real.exp (-(k * r))
  let G (r : ℝ) := shiftedPowerWeight a b r * Real.exp (-(k / 4 * r))
  let J (r : ℝ) := r * Real.exp (η * r) * F r
  have hq : 0 < k / 4 := by positivity
  have hI (p : ℝ) (hp : 0 < p) :
      IntegrableOn (fun r => shiftedPowerWeight a b r * Real.exp (-(p * r))) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_shiftedPowerWeight_exp_neg (b := b) (q := 0)
        (show -1 < a + 0 by rwa [add_zero]) hb hp
  have hG : IntegrableOn G (Ioi 0) := hI (k / 4) hq
  have hG' : IntegrableOn (fun r => G (4 * r)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff G 0 (a := 4) (by norm_num)).2
    rwa [mul_zero]
  have hJ : IntegrableOn J (Ioi 0) :=
    integrableOn_tilted_shiftedPowerWeight_first_moment ha hb (show η < k by linarith)
  have hscale := integral_comp_mul_left_Ioi G 0 (b := 4) (by norm_num)
  rw [mul_zero, smul_eq_mul] at hscale
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), (4 / k) * G r := by
      refine setIntegral_mono_on hJ (hG.const_mul _) measurableSet_Ioi fun r hr => ?_
      have hr' : 0 < r := hr
      have hw := (Real.shiftedPowerWeight_pos a hb hr').le
      have hT : r * Real.exp (-(k / 4 * r)) ≤ 4 / k :=
        mul_exp_neg_div_le hk (by norm_num) r
      have hE : Real.exp (η * r + -(k * r)) ≤
          Real.exp (-(k / 4 * r)) * Real.exp (-(k / 4 * r)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hη hr'.le])
      unfold G
      calc
        _ = (r * shiftedPowerWeight a b r) * Real.exp (η * r + -(k * r)) := by
          rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (mul_nonneg hr'.le hw)
        _ = (r * Real.exp (-(k / 4 * r))) *
            (shiftedPowerWeight a b r * Real.exp (-(k / 4 * r))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hT (mul_nonneg hw (Real.exp_pos _).le)
    _ = (16 / k) * ∫ r in Ioi (0 : ℝ), G (4 * r) := by
      rw [integral_const_mul, hscale]
      ring
    _ ≤ (16 / k) * ∫ r in Ioi (0 : ℝ), (16 : ℝ) ^ |a| * F r := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hG' ((hI k hk).const_mul _)
        measurableSet_Ioi fun r hr => ?_) (by positivity)
      unfold G F
      rw [show k / 4 * (4 * r) = k * r by ring, ← mul_assoc]
      have hW := shiftedPowerWeight_dilate_le a hb hr (show (1 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ)^2 = 16 by norm_num] at hW
      exact mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le
    _ = _ := by rw [integral_const_mul]; ring

end Real
