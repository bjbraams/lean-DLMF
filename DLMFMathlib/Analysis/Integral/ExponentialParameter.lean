/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Exponentially weighted parameter integrals

On an open set of absolute convergence, the integrand at the four nearby corners of a box
dominates the derivative with respect to the complex parameter. This gives both absolute
integrability of the differentiated integrand and the derivative of the integral.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology Real

namespace MeasureTheory

/-- Exponential weighting can be differentiated on an open set of absolute convergence. -/
theorem integrable_and_hasDerivAt_integral_mul_exp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Set ℂ}
    (hU : IsOpen U) (s c : α → ℂ) (hs : AEStronglyMeasurable s μ)
    (hI : ∀ z ∈ U, Integrable (fun t => c t * exp (s t * z)) μ)
    {w : ℂ} (hw : w ∈ U) :
    Integrable (fun t => s t * (c t * exp (s t * w))) μ ∧
    HasDerivAt (fun z => ∫ t, c t * exp (s t * z) ∂μ)
      (∫ t, s t * (c t * exp (s t * w)) ∂μ) w := by
  let F (z : ℂ) (t : α) := c t * exp (s t * z)
  let F' (z : ℂ) (t : α) := s t * F z t
  have hdiff (t : α) (z : ℂ) : HasDerivAt (F · t) (F' z t) z := by
    have H := (((hasDerivAt_id z).const_mul (s t)).cexp).const_mul (c t)
    convert H using 1
    · rfl
    · simp only [id_eq, F, F']
      ring
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU w hw
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A : Finset ℝ := {-δ, δ}
  let V := Finset.product A A
  let q (p : ℝ × ℝ) : ℂ := p.1 + (p.2 : ℂ) * I
  have hA (x : ℝ) (hx : x ∈ A) : |x| = δ := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [abs_of_pos hδ]
  have hV (p : ℝ × ℝ) (hp : p ∈ V) : w + q p ∈ U := by
    have hm := Finset.mem_product.mp hp
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hn : ‖q p‖ ≤ δ + δ := calc
      _ ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * I‖ := norm_add_le _ _
      _ = _ := by
        simp only [norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs, hA _ hm.1, hA _ hm.2]
    exact hn.trans_lt (by dsimp only [δ]; linarith)
  let g (t : α) : ℝ := ∑ p ∈ V, ‖F (w + q p) t‖
  have hg : Integrable g μ := by
    exact integrable_finsetSum V fun p hp => (hI (w + q p) (hV p hp)).norm
  have hm : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact (hI z hz).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' w) μ :=
    hs.mul
      (hI w hw).aestronglyMeasurable
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun t => r⁻¹ * g t)
    (Metric.ball_mem_nhds w hr) hm (hI w hw) hm' ?_
    (hg.const_mul _) (Eventually.of_forall fun t z _ => hdiff t z))
  filter_upwards [] with t z hz
  let ξ := s t
  let p : ℝ × ℝ :=
    (if 0 ≤ ξ.re then δ else -δ, if 0 ≤ ξ.im then -δ else δ)
  have hp : p ∈ V := by
    simp only [V, p, A]
    split_ifs <;> simp
  have hz' : ‖z - w‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzr : |(z - w).re| ≤ r := (abs_re_le_norm _).trans hz'.le
  have hzi : |(z - w).im| ≤ r := (abs_im_le_norm _).trans hz'.le
  have hR : ξ.re * p.1 = δ * |ξ.re| := by
    simp only [p]
    split
    · next h => rw [abs_of_nonneg h, mul_comm]
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hJ : ξ.im * p.2 = -δ * |ξ.im| := by
    simp only [p]
    split
    · next h => rw [abs_of_nonneg h, mul_comm]
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hRbound : (ξ * (z - w)).re ≤ r * (|ξ.re| + |ξ.im|) := calc
    _ ≤ |ξ.re * (z - w).re| + |ξ.im * (z - w).im| := by
      rw [mul_re]
      linarith [le_abs_self (ξ.re * (z - w).re), neg_le_abs (ξ.im * (z - w).im)]
    _ ≤ r * (|ξ.re| + |ξ.im|) := by
      rw [mul_add]
      simp only [abs_mul, mul_comm r]
      exact add_le_add (mul_le_mul_of_nonneg_left hzr (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hzi (abs_nonneg _))
  have hQP : (ξ * q p).re = δ * (|ξ.re| + |ξ.im|) := by
    simp only [q, mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, hR, hJ]
    ring
  have hrew : r * ‖ξ‖ + (ξ * z).re ≤ (ξ * (w + q p)).re := by
    have h := mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im ξ) hr.le
    rw [show ξ * z = ξ * w + ξ * (z - w) by ring, add_re, mul_add, add_re, hQP]
    dsimp only [r] at h hRbound ⊢
    linarith
  have hn (v : ℂ) : ‖F v t‖ = ‖c t‖ * Real.exp ((ξ * v).re) := by
    simp only [F, ξ, norm_mul, norm_exp]
  have hExp : ‖ξ‖ ≤ r⁻¹ * Real.exp (r * ‖ξ‖) := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hr]
    linarith [Real.add_one_le_exp (r * ‖ξ‖)]
  calc
    ‖F' z t‖ = ‖ξ‖ * (‖c t‖ * Real.exp ((ξ * z).re)) := by
      change ‖ξ * F z t‖ = _
      rw [norm_mul, hn z]
    _ ≤ (r⁻¹ * Real.exp (r * ‖ξ‖)) * (‖c t‖ * Real.exp ((ξ * z).re)) :=
      mul_le_mul_of_nonneg_right hExp (by positivity)
    _ = r⁻¹ * (‖c t‖ * Real.exp (r * ‖ξ‖ + (ξ * z).re)) := by
      rw [Real.exp_add]
      ring
    _ ≤ r⁻¹ * ‖F (w + q p) t‖ := by
      rw [hn (w + q p)]
      gcongr
    _ ≤ r⁻¹ * g t := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun p _ => norm_nonneg (F (w + q p) t)) hp)
      (inv_nonneg.mpr hr.le)

end MeasureTheory
