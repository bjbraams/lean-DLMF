/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.VolterraHankel
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Logarithmic moments and the Volterra remainder

Differentiating the fixed Hankel contour produces reciprocal Gamma derivatives.
A finite geometric identity in the logarithmic denominator then gives the
all-orders expansion, with a uniform integral bound on its remainder.
-/

public noncomputable section

open Complex MeasureTheory Set Filter Finset
open scoped Real Topology Interval

namespace DLMF.Gamma.VolterraHankel

/-- The Hankel kernel multiplied by the logarithmic moment factor `(-w)ⁿ`. -/
private def moment (n : ℕ) (s w : ℂ) : ℂ := kernel s w * (-w) ^ n

/-- The moment norm factors into the kernel norm and the corresponding power of `‖w‖`. -/
private theorem norm_moment (n : ℕ) (s w : ℂ) :
    ‖moment n s w‖ = ‖kernel s w‖ * ‖w‖ ^ n := by
  simp only [moment, norm_mul, norm_pow, norm_neg]

/-- The moment is jointly continuous in the order and logarithmic coordinate. -/
private theorem continuous_moment (n : ℕ) : Continuous (fun p : ℂ × ℂ => moment n p.1 p.2) := by
  unfold moment kernel
  fun_prop

/-- A horizontal line at fixed height is continuously parametrized by its real coordinate. -/
private theorem continuous_horizontal (y : ℝ) : Continuous (fun u => point u y) := by
  unfold point
  fun_prop

/-- The imaginary-axis parametrization is continuous. -/
private theorem continuous_vertical : Continuous (point 0) := by
  unfold point
  fun_prop

/-- Differentiating the moment in the order increases the moment index by one. -/
private theorem hasDerivAt_moment (n : ℕ) (s w : ℂ) :
    HasDerivAt (fun z => moment n z w) (moment (n + 1) s w) s := by
  have hlin : HasDerivAt (fun z : ℂ => exp w + (1 - z) * w) (-w) s := by
    simpa only [id_eq, neg_one_mul] using
      (((hasDerivAt_id s).const_sub 1).mul_const w).const_add (exp w)
  have he : moment (n + 1) s w = exp (exp w + (1 - s) * w) * (-w) * (-w) ^ n := by
    rw [moment, kernel, pow_succ]
    ring
  rw [he]
  exact hlin.cexp.mul_const _

/-- Double exponential decay dominates the polynomial moment on either bank for bounded order. -/
private theorem norm_moment_bank_le {B : ℝ} {s : ℂ} (hs : ‖1 - s‖ ≤ B)
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ) {y : ℝ} (hy : y = π ∨ y = -π) :
    ‖moment n s (point u y)‖ ≤
      Real.exp (B * π) * (Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ n) := by
  rw [norm_moment]
  rcases hy with rfl | rfl
  · exact (norm_kernel_bank_mul_pow_le hs hu n).1
  · exact (norm_kernel_bank_mul_pow_le hs hu n).2

/-- Each moment is integrable along either Hankel bank. -/
private theorem integrableOn_moment_bank (n : ℕ) (s : ℂ) {y : ℝ} (hy : y = π ∨ y = -π) :
    IntegrableOn (fun u => moment n s (point u y)) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun u => moment n s (point u y)) :=
    (continuous_moment n).comp (continuous_const.prodMk (continuous_horizontal y))
  refine ((integrableOn_bankWeight ‖1 - s‖ n 0).const_mul
    (Real.exp (‖1 - s‖ * π))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_moment_bank_le le_rfl hu.le n hy

/-- Order differentiation under a bank integral raises the moment by one. -/
private theorem hasDerivAt_integral_bank (n : ℕ) (s : ℂ) {y : ℝ} (hy : y = π ∨ y = -π) :
    HasDerivAt (fun z => ∫ u in Ioi (0 : ℝ), moment n z (point u y))
      (∫ u in Ioi (0 : ℝ), moment (n + 1) s (point u y)) s := by
  let B : ℝ := ‖1 - s‖ + 1
  let M (u : ℝ) := Real.exp (B * π) *
    (Real.exp (-Real.exp u + B * u) * (1 + u + π) ^ (n + 1))
  have hcont (k : ℕ) (z : ℂ) : Continuous (fun u => moment k z (point u y)) :=
    (continuous_moment k).comp (continuous_const.prodMk (continuous_horizontal y))
  have hB (z : ℂ) (hz : z ∈ Metric.ball s 1) : ‖1 - z‖ ≤ B := by
    have hz' : ‖s - z‖ < 1 := by simpa only [Metric.mem_ball, dist_comm z s, dist_eq_norm] using hz
    rw [show (1 - z : ℂ) = (1 - s) + (s - z) by ring]
    exact (norm_add_le _ _).trans (add_le_add_right hz'.le _)
  have hInt : IntegrableOn M (Ioi (0 : ℝ)) :=
    (integrableOn_bankWeight B (n + 1) 0).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z u => moment n z (point u y))
    (F' := fun z u => moment (n + 1) z (point u y))
    (bound := M) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun z => (hcont n z).aestronglyMeasurable)
    (integrableOn_moment_bank n s hy) ((hcont (n + 1) s).aestronglyMeasurable)
    ?_ hInt (Eventually.of_forall fun u z _ => hasDerivAt_moment n z (point u y))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
  exact norm_moment_bank_le (hB z hz) hu.le (n + 1) hy

/-- Order differentiation under the vertical integral raises the moment by one. -/
private theorem hasDerivAt_integral_vertical (n : ℕ) (s : ℂ) :
    HasDerivAt (fun z => ∫ y in -π..π, moment n z (point 0 y))
      (∫ y in -π..π, moment (n + 1) s (point 0 y)) s := by
  have hcont (k : ℕ) :
      Continuous (fun p : ℂ × ℝ => moment k p.1 (point 0 p.2)) :=
    (continuous_moment k).comp (continuous_fst.prodMk (continuous_vertical.comp continuous_snd))
  have hcs (k : ℕ) (z : ℂ) : Continuous (fun y => moment k z (point 0 y)) :=
    (hcont k).comp (Continuous.prodMk_right z)
  have hK : IsCompact (Metric.closedBall s 1 ×ˢ Icc (-π) π) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont (n + 1)).continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun z y => moment n z (point 0 y))
    (F' := fun z y => moment (n + 1) z (point 0 y))
    (bound := fun _ => C) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun z => (hcs n z).aestronglyMeasurable)
    ((hcs n s).intervalIntegrable _ _) ((hcs (n + 1) s).aestronglyMeasurable)
    (Eventually.of_forall fun y hy z hz => ?_) (intervalIntegrable_const)
    (Eventually.of_forall fun y _ z _ => hasDerivAt_moment n z (point 0 y))).2
  rw [uIoc_of_le (neg_le_self Real.pi_pos.le)] at hy
  exact hC (z, y) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self hy⟩

/-- The Hankel moment at abscissa zero divided by `2πi`. -/
private def normalizedMoment (n : ℕ) (s : ℂ) : ℂ :=
  contourIntegral (moment n s) 0 / (2 * (π : ℂ) * I)

/-- Differentiation raises the index of the normalized Hankel moment. -/
private theorem hasDerivAt_normalizedMoment (n : ℕ) (s : ℂ) :
    HasDerivAt (normalizedMoment n) (normalizedMoment (n + 1) s) s := by
  have hU := hasDerivAt_integral_bank n s (Or.inl rfl : (π : ℝ) = π ∨ π = -π)
  have hL := hasDerivAt_integral_bank n s (Or.inr rfl : (-π : ℝ) = π ∨ -π = -π)
  have hV := hasDerivAt_integral_vertical n s
  exact (((hU.sub hL).add (hV.const_mul I)).div_const _)

/-- The real reciprocal Gamma derivative is the real part of the corresponding normalized moment.
-/
private theorem iteratedDeriv_eq_normalizedMoment_re (n : ℕ) (a : ℝ) :
    iteratedDeriv n (fun v => (Real.Gamma v)⁻¹) a = (normalizedMoment n a).re := by
  induction n generalizing a with
  | zero =>
    have h := inv_Gamma_eq_contourIntegral (a : ℂ) (c := 0) le_rfl
    have he : moment 0 (a : ℂ) = kernel a := by
      funext w
      simp only [moment, pow_zero, mul_one]
    rw [iteratedDeriv_zero, normalizedMoment, he, ← h, Gamma_ofReal, ← ofReal_inv, ofReal_re]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hasDerivAt_normalizedMoment n (a : ℂ)).real_of_complex.deriv

/-- Integrability of `f` on both infinite rays and the connecting segment of the logarithmic
Hankel contour. -/
private structure ContourIntegrable (f : ℂ → ℂ) : Prop where
  /-- Integrability along the upper ray of imaginary part `π`. -/
  upper : IntegrableOn (fun u => f (point u π)) (Ioi (0 : ℝ))
  /-- Integrability along the lower ray of imaginary part `-π`. -/
  lower : IntegrableOn (fun u => f (point u (-π))) (Ioi (0 : ℝ))
  /-- Integrability along the segment joining the two rays on the imaginary axis. -/
  vertical : IntervalIntegrable (fun y => f (point 0 y)) volume (-π) π

/-- The contour integral at abscissa zero is additive on integrable summands. -/
private theorem contourIntegral_add_zero {f g : ℂ → ℂ} (hf : ContourIntegrable f)
    (hg : ContourIntegrable g) :
    contourIntegral (fun z => f z + g z) 0 = contourIntegral f 0 + contourIntegral g 0 := by
  unfold contourIntegral
  rw [integral_add hf.upper hg.upper, integral_add hf.lower hg.lower,
    intervalIntegral.integral_add hf.vertical hg.vertical]
  ring

/-- A constant multiple factors out of the Hankel integral at abscissa zero. -/
private theorem contourIntegral_const_mul_zero (k : ℂ) (f : ℂ → ℂ) :
    contourIntegral (fun z => k * f z) 0 = k * contourIntegral f 0 := by
  unfold contourIntegral
  simp only [integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Finite sums preserve integrability on all three contour pieces. -/
private theorem contourIntegrable_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, ContourIntegrable (f i)) :
    ContourIntegrable (fun z => ∑ i ∈ S, f i z) := by
  refine ⟨?_, ?_, ?_⟩
  · exact integrable_finsetSum S (fun i hi => (hf i hi).upper)
  · exact integrable_finsetSum S (fun i hi => (hf i hi).lower)
  · rw [intervalIntegrable_iff]
    exact integrable_finsetSum S (fun i hi => intervalIntegrable_iff.mp (hf i hi).vertical)

/-- The Hankel integral at abscissa zero distributes over finite integrable sums. -/
private theorem contourIntegral_finsetSum_zero {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, ContourIntegrable (f i)) :
    contourIntegral (fun z => ∑ i ∈ S, f i z) 0 = ∑ i ∈ S, contourIntegral (f i) 0 := by
  unfold contourIntegral
  rw [integral_finsetSum S (fun i hi => (hf i hi).upper),
    integral_finsetSum S (fun i hi => (hf i hi).lower),
    intervalIntegral.integral_finsetSum (s := S) (fun i hi => (hf i hi).vertical)]
  simp only [sum_add_distrib, sum_sub_distrib, mul_sum]

/-- Neither horizontal bank meets the real axis. -/
private theorem bank_ne_real (u : ℝ) {y : ℝ} (hy : y = π ∨ y = -π) (ℓ : ℝ) :
    point u y ≠ (ℓ : ℂ) := by
  have hy' : |y| = π := by rcases hy with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
  exact sub_ne_zero.mp (norm_pos_iff.mp (Real.pi_pos.trans_le (norm_sub_real_ge_pi u hy' ℓ)))

/-- The imaginary axis avoids a positive real pole. -/
private theorem vertical_ne_real {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) :
    point 0 y ≠ (ℓ : ℂ) := by
  intro h
  have hh := congrArg Complex.re h
  simp only [point_re, ofReal_re] at hh
  exact hℓ.ne hh

/-- Agreement away from a real pole off the contour suffices for equality of the integrals. -/
private theorem contourIntegral_congr_off_real_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {f g : ℂ → ℂ}
    (hfg : ∀ w ≠ (ℓ : ℂ), f w = g w) :
    contourIntegral f 0 = contourIntegral g 0 := by
  unfold contourIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ => hfg _ (bank_ne_real _ (Or.inl rfl) _),
    setIntegral_congr_fun measurableSet_Ioi fun _ _ => hfg _ (bank_ne_real _ (Or.inr rfl) _),
    intervalIntegral.integral_congr fun _ _ => hfg _ (vertical_ne_real hℓ _)]

/-- The Hankel kernel with a simple pole at the real coordinate `ℓ`. -/
private def polar (a ℓ : ℝ) (w : ℂ) : ℂ := kernel a w / (w - (ℓ : ℂ))

/-- The geometric remainder multiplied by the compensating power of the pole coordinate. -/
private def scaledRemainder (a ℓ : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  kernel a w * w ^ N * ((ℓ : ℂ) / (w - (ℓ : ℂ)))

/-- The signed moment term of order `n` in the inverse-power expansion. -/
private def seriesTerm (a ℓ : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * moment n a w

/-- A positive real pole leaves the polar kernel integrable along the Hankel contour. -/
private theorem contourIntegrable_polar (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContourIntegrable (polar a ℓ) := by
  refine ⟨integrableOn_polar_bank a ℓ le_rfl (Or.inl rfl),
    integrableOn_polar_bank a ℓ le_rfl (Or.inr rfl), ?_⟩
  have h : Continuous (fun y => polar a ℓ (point 0 y)) := by
    refine Continuous.div ?_ ?_ fun y => sub_ne_zero.mpr (vertical_ne_real hℓ y)
    · unfold kernel point
      fun_prop
    · exact continuous_vertical.sub continuous_const
  exact h.intervalIntegrable _ _

/-- Each inverse-power coefficient times its moment is contour integrable. -/
private theorem contourIntegrable_seriesTerm (a ℓ : ℝ) (n : ℕ) :
    ContourIntegrable (seriesTerm a ℓ n) := by
  refine ⟨(integrableOn_moment_bank n a (Or.inl rfl)).const_mul _,
    (integrableOn_moment_bank n a (Or.inr rfl)).const_mul _, ?_⟩
  have h : Continuous (fun y => moment n (a : ℂ) (point 0 y)) :=
    (continuous_moment n).comp (continuous_const.prodMk continuous_vertical)
  exact (h.const_mul _).intervalIntegrable _ _

/-- A finite geometric sum isolates the scaled remainder of the reciprocal difference. -/
private theorem scaled_geom_sum (w z : ℂ) (hz : z ≠ 0) (hw : w ≠ z) (N : ℕ) :
    (w - z)⁻¹ + (∑ n ∈ range N, (w / z) ^ n / z) =
      (w ^ N * (z / (w - z))) / z ^ (N + 1) := by
  have h := geom_sum_mul (w / z) N
  have h0 : w / z - 1 = (w - z) / z := by field_simp [hz]
  rw [h0] at h
  have h' : (w - z)⁻¹ + (∑ n ∈ range N, (w / z) ^ n / z) =
      (w / z) ^ N / (w - z) := by
    apply (eq_div_iff (sub_ne_zero.mpr hw)).mpr
    rw [add_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hw), ← sum_div, div_mul_eq_mul_div,
      mul_div_assoc, h]
    ring
  rw [h', div_pow, pow_succ]
  field_simp [hz, sub_ne_zero.mpr hw]

/-- The signs in the moment expansion cancel to give the geometric kernel term. -/
private theorem seriesTerm_eq (a ℓ : ℝ) (n : ℕ) (w : ℂ) :
    seriesTerm a ℓ n w = kernel a w * ((w / (ℓ : ℂ)) ^ n / (ℓ : ℂ)) := by
  have h : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
  rw [seriesTerm, moment, show (-w) ^ n = (-1 : ℂ) ^ n * w ^ n from neg_pow _ _]
  simp only [pow_succ, div_eq_mul_inv, mul_inv]
  linear_combination (kernel a w * w ^ n * ((ℓ : ℂ)⁻¹) ^ n * (ℓ : ℂ)⁻¹) * h

/-- The finite moment expansion has an exact contour integral remainder. -/
private theorem contour_expansion (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    contourIntegral (polar a ℓ) 0 +
      (∑ n ∈ range N, ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * contourIntegral (moment n a) 0) =
      contourIntegral (scaledRemainder a ℓ N) 0 / (ℓ : ℂ) ^ (N + 1) := by
  let S := range N
  have hsum : ContourIntegrable (fun w => ∑ n ∈ S, seriesTerm a ℓ n w) :=
    contourIntegrable_finset_sum S fun n _ => contourIntegrable_seriesTerm a ℓ n
  have he := contourIntegral_add_zero (contourIntegrable_polar a hℓ) hsum
  rw [contourIntegral_finsetSum_zero S (fun n _ => contourIntegrable_seriesTerm a ℓ n)] at he
  have hterm (n : ℕ) : contourIntegral (seriesTerm a ℓ n) 0 =
      ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * contourIntegral (moment n a) 0 :=
    contourIntegral_const_mul_zero _ _
  simp only [hterm] at he
  rw [← he]
  calc
    _ = contourIntegral (fun w => ((ℓ : ℂ) ^ (N + 1))⁻¹ * scaledRemainder a ℓ N w) 0 := by
      apply contourIntegral_congr_off_real_zero hℓ
      intro w hw
      dsimp only [polar, S, scaledRemainder]
      simp only [seriesTerm_eq, ← mul_sum]
      rw [div_eq_mul_inv, ← mul_add, scaled_geom_sum w (ℓ : ℂ) (ofReal_ne_zero.mpr hℓ.ne') hw]
      ring
    _ = _ := by rw [contourIntegral_const_mul_zero]; ring

/-- The distance from a bank to the real axis bounds the pole ratio by `1 + ‖w‖/π`. -/
private theorem norm_ratio_bank_le (u : ℝ) {y : ℝ} (hy : |y| = π) (ℓ : ℝ) :
    ‖(ℓ : ℂ) / (point u y - (ℓ : ℂ))‖ ≤ 1 + ‖point u y‖ / π := by
  let w := point u y
  have hp : π ≤ ‖w - (ℓ : ℂ)‖ := norm_sub_real_ge_pi u hy ℓ
  have hp' : 0 < ‖w - (ℓ : ℂ)‖ := Real.pi_pos.trans_le hp
  have h := norm_sub_le w (w - (ℓ : ℂ))
  rw [sub_sub_cancel] at h
  rw [norm_div]
  calc
    _ ≤ (‖w‖ + ‖w - (ℓ : ℂ)‖) / ‖w - (ℓ : ℂ)‖ := div_le_div_of_nonneg_right h hp'.le
    _ = 1 + ‖w‖ / ‖w - (ℓ : ℂ)‖ := by rw [add_div, div_self hp'.ne', add_comm]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos hp) _

/-- The pole ratio has norm at most one on the imaginary axis. -/
private theorem norm_ratio_vertical_le {ℓ : ℝ} (hℓ : 0 < ℓ) (y : ℝ) :
    ‖(ℓ : ℂ) / (point 0 y - (ℓ : ℂ))‖ ≤ 1 := by
  have h : ℓ ≤ ‖point 0 y - (ℓ : ℂ)‖ := by
    simpa only [sub_re, point_re, ofReal_re, zero_sub, abs_neg, abs_of_pos hℓ] using
      Complex.abs_re_le_norm (point 0 y - (ℓ : ℂ))
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
  exact (div_le_one (hℓ.trans_le h)).mpr h

/-- Along a continuous path avoiding the pole the scaled remainder is continuous. -/
private theorem continuous_scaledRemainder_of_avoid (a ℓ : ℝ) (N : ℕ) {q : ℝ → ℂ}
    (hq : Continuous q) (hne : ∀ u, q u ≠ (ℓ : ℂ)) :
    Continuous (fun u => scaledRemainder a ℓ N (q u)) := by
  have h₁ : Continuous (fun u => kernel a (q u) * q u ^ N) := by unfold kernel; fun_prop
  have h₂ : Continuous (fun u => (ℓ : ℂ) / (q u - (ℓ : ℂ))) :=
    continuous_const.div (hq.sub continuous_const) fun u => sub_ne_zero.mpr (hne u)
  exact h₁.mul h₂

/-- The sum of two successive moment norms with the higher one divided by `π`. -/
private def bankBound (a : ℝ) (N : ℕ) (y u : ℝ) : ℝ :=
  ‖moment N a (point u y)‖ + ‖moment (N + 1) a (point u y)‖ / π

/-- The two-moment majorant bounds the scaled remainder along either bank. -/
private theorem norm_scaledRemainder_bank_le (a ℓ : ℝ) (N : ℕ) {y : ℝ}
    (hy : y = π ∨ y = -π) (u : ℝ) :
    ‖scaledRemainder a ℓ N (point u y)‖ ≤ bankBound a N y u := by
  have hy' : |y| = π := by rcases hy with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
  rw [scaledRemainder, norm_mul, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_ratio_bank_le u hy' ℓ) (by positivity)).trans_eq ?_
  simp only [bankBound, norm_moment, pow_succ]
  ring

/-- The integrated two-moment bound controls each bank contribution. -/
private theorem norm_scaledRemainder_bank_integral_le (a ℓ : ℝ) (N : ℕ) {y : ℝ}
    (hy : y = π ∨ y = -π) :
    ‖∫ u in Ioi (0 : ℝ), scaledRemainder a ℓ N (point u y)‖ ≤
      ∫ u in Ioi (0 : ℝ), bankBound a N y u := by
  have hB : IntegrableOn (bankBound a N y) (Ioi (0 : ℝ)) :=
    (integrableOn_moment_bank N a hy).norm.add
      ((integrableOn_moment_bank (N + 1) a hy).norm.div_const π)
  have hc := continuous_scaledRemainder_of_avoid a ℓ N (continuous_horizontal y)
    (fun u => bank_ne_real u hy ℓ)
  have hb := norm_scaledRemainder_bank_le a ℓ N hy
  have hR : IntegrableOn (fun u => scaledRemainder a ℓ N (point u y)) (Ioi (0 : ℝ)) :=
    hB.mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hR.norm hB measurableSet_Ioi fun u _ => hb u)

/-- The integrated moment norm controls the vertical remainder contribution. -/
private theorem norm_scaledRemainder_vertical_integral_le (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    ‖∫ y in -π..π, scaledRemainder a ℓ N (point 0 y)‖ ≤
      ∫ y in -π..π, ‖moment N a (point 0 y)‖ := by
  have hp : -π ≤ π := neg_le_self Real.pi_pos.le
  have hC := continuous_scaledRemainder_of_avoid a ℓ N continuous_vertical
    (vertical_ne_real hℓ)
  have hM : Continuous (fun y => moment N (a : ℂ) (point 0 y)) :=
    (continuous_moment N).comp (continuous_const.prodMk continuous_vertical)
  refine (intervalIntegral.norm_integral_le_integral_norm hp).trans ?_
  rw [intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp]
  refine setIntegral_mono_on (hC.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hM.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun y _ => ?_
  simp only [scaledRemainder, norm_moment, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_ratio_vertical_le hℓ y)

/-- The normalized scaled contour remainder is bounded uniformly in the positive pole coordinate.
-/
private theorem exists_norm_scaledRemainder_le (a : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ →
      ‖contourIntegral (scaledRemainder a ℓ N) 0 / (2 * (π : ℂ) * I)‖ ≤ C := by
  let B := (∫ u in Ioi (0 : ℝ), bankBound a N π u) +
    (∫ u in Ioi (0 : ℝ), bankBound a N (-π) u) +
    ∫ y in -π..π, ‖moment N a (point 0 y)‖
  refine ⟨B / ‖2 * (π : ℂ) * I‖, fun ℓ hℓ => ?_⟩
  rw [norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  unfold contourIntegral B
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans (add_le_add
      (norm_scaledRemainder_bank_integral_le a ℓ N (Or.inl rfl))
      (norm_scaledRemainder_bank_integral_le a ℓ N (Or.inr rfl)))
  · rw [norm_mul, norm_I, one_mul]
    exact norm_scaledRemainder_vertical_integral_le a hℓ N

/-- Division by `2πi` gives the expansion in normalized moments with explicit remainder. -/
private theorem normalized_expansion (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    contourIntegral (polar a ℓ) 0 / (2 * (π : ℂ) * I) +
      (∑ n ∈ range N, ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * normalizedMoment n a) =
      (contourIntegral (scaledRemainder a ℓ N) 0 / (2 * (π : ℂ) * I)) /
        (ℓ : ℂ) ^ (N + 1) := by
  have h := congrArg (· / (2 * (π : ℂ) * I)) (contour_expansion a hℓ N)
  rw [add_div, sum_div] at h
  have he (n : ℕ) :
      ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * normalizedMoment n a =
        (((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * contourIntegral (moment n a) 0) /
          (2 * (π : ℂ) * I) := by unfold normalizedMoment; ring
  simp only [he]
  rw [h]
  ring

/-- After removal of the first logarithmic terms the normalized
fixed Hankel integral has a uniform remainder bound. -/
theorem exists_logarithmic_remainder_bound (a : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ →
      |(contourIntegral (fun w => kernel a w / (w - (ℓ : ℂ))) 0 / (2 * (π : ℂ) * I)).re +
        ∑ n ∈ range N, (-1 : ℝ) ^ n * iteratedDeriv n (fun v => (Real.Gamma v)⁻¹) a /
          ℓ ^ (n + 1)| ≤ C / ℓ ^ (N + 1) := by
  obtain ⟨C, hC⟩ := exists_norm_scaledRemainder_le a N
  refine ⟨C, fun ℓ hℓ => ?_⟩
  let K := contourIntegral (polar a ℓ) 0 / (2 * (π : ℂ) * I)
  let T (n : ℕ) := ((-1 : ℂ) ^ n / (ℓ : ℂ) ^ (n + 1)) * normalizedMoment n a
  let R := contourIntegral (scaledRemainder a ℓ N) 0 / (2 * (π : ℂ) * I)
  have h := normalized_expansion a hℓ N
  change K + ∑ n ∈ range N, T n = R / (ℓ : ℂ) ^ (N + 1) at h
  have hT (n : ℕ) :
      (T n).re = (-1 : ℝ) ^ n * iteratedDeriv n (fun v => (Real.Gamma v)⁻¹) a /
        ℓ ^ (n + 1) := by
    rw [iteratedDeriv_eq_normalizedMoment_re]
    unfold T
    rw [← ofReal_one, ← ofReal_neg, ← ofReal_pow, ← ofReal_pow, ← ofReal_div,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring
  calc
    _ = |(K + ∑ n ∈ range N, T n).re| := by
      have hsum : (∑ n ∈ range N, T n).re = ∑ n ∈ range N, (T n).re :=
        map_sum Complex.reCLM T (range N)
      rw [add_re, hsum]
      simp only [hT, K]
      rfl
    _ ≤ ‖K + ∑ n ∈ range N, T n‖ := Complex.abs_re_le_norm _
    _ = ‖R‖ / ℓ ^ (N + 1) := by
      rw [h, norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
    _ ≤ _ := div_le_div_of_nonneg_right (hC ℓ hℓ) (by positivity)

end DLMF.Gamma.VolterraHankel
