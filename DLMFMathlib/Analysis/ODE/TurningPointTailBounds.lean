/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoefficients
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMFMathlib.Analysis.Asymptotics.SingularFourierRemainders
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Turning-point coefficient bounds on real rays

Differentiated decay of the perturbation propagates through the two turning-point
recurrences. In the B recurrence, multiplying by the square root of the distance
to the turning point gives an integrable derivative and hence a finite variation.
See Olver, *Asymptotics and Special Functions*, Chapter 11, §7, pp. 411–412.
-/

public noncomputable section

open Set Filter MeasureTheory Asymptotics Complex
open scoped Real Topology NNReal ENNReal ContDiff Interval

namespace ODE

/-- An absolutely integrable derivative bounds the total variation on its half-line. -/
private lemma boundedVariationOn_Ici_of_integrable_hasDerivAt {f g : ℝ → ℂ} {a : ℝ}
    (hfg : ∀ t ∈ Ici a, HasDerivAt f (g t) t) (hg : IntegrableOn g (Ici a)) :
    BoundedVariationOn f (Ici a) := by
  let C := ∫ t in Ici a, ‖g t‖
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  have hint (i j : ℕ) (hij : i ≤ j) :
      IntervalIntegrable g volume (u i) (u j) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu hij)).mpr
      (hg.mono_set fun t ht => (hus i).trans ht.1.le)
  have hC (i : ℕ) : edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal (∫ t in u i..u (i + 1), ‖g t‖) := by
    have hu' := hu (Nat.le_succ i)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := u i) (b := u (i + 1)) (fun t ht => hfg t (by
        rw [uIcc_of_le hu'] at ht
        exact (hus i).trans ht.1)) (hint i (i + 1) (Nat.le_succ i))
    rw [edist_dist, dist_eq_norm, ← hFTC]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hu')
  refine (Finset.sum_le_sum fun i _ => hC i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    intervalIntegral.integral_nonneg (hu (Nat.le_succ i)) (fun _ _ => norm_nonneg _))]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
    (hint k (k + 1) (Nat.le_succ k)).norm)]
  rw [intervalIntegral.integral_of_le (hu (Nat.zero_le n))]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_mono_set hg.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun t ht => (hus 0).trans ht.1.le))

/-- A continuous function with an integrable power bound at infinity is integrable on
the closed tail starting at one. -/
private lemma integrableOn_Ici_one_of_isBigO_rpow {g : ℝ → ℂ} {r : ℝ}
    (hg : ContinuousOn g (Ici 1)) (hr : r < -1)
    (hO : g =O[atTop] fun t : ℝ => t ^ r) :
    IntegrableOn g (Ici 1) :=
  (hg.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop hO
    ⟨Ioi 1, Ioi_mem_atTop _, integrableOn_Ioi_rpow_of_lt hr zero_lt_one⟩

/-- A half-line with continuous, power-bounded derivative admits a finite endpoint limit. -/
private lemma tendsto_of_isBigO_deriv_rpow_atTop {f g : ℝ → ℂ} {r : ℝ}
    (hfg : ∀ t ∈ Ici 1, HasDerivAt f (g t) t) (hg : ContinuousOn g (Ici 1))
    (hr : r < -1) (hO : g =O[atTop] fun t : ℝ => t ^ r) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := (boundedVariationOn_Ici_of_integrable_hasDerivAt hfg
    (integrableOn_Ici_one_of_isBigO_rpow hg hr hO)).exists_tendsto_atTop
  exact ⟨L, hL.mono_left (le_inf (le_principal_iff.mpr (Ici_mem_atTop _)) le_rfl)⟩

/-- Derivatives with a common power scale at infinity, losing one power per derivative. -/
private def HasDerivativeBoundsAtTop (f : ℝ → ℂ) (r : ℝ) : Prop :=
  ∀ j : ℕ, iteratedDeriv j f =O[atTop] fun t : ℝ => t ^ (r - j)

/-- The smaller exponent gives the stronger power bound at infinity. -/
private lemma isBigO_rpow_atTop_of_le_exponent {r s : ℝ} (h : r ≤ s) :
    (fun t : ℝ => t ^ r) =O[atTop] fun t : ℝ => t ^ s := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _)] using
    Real.rpow_le_rpow_of_exponent_le ht h

/-- Pointwise multiplication adds the exponents of two power bounds. -/
private lemma isBigO_atTop_rpow_mul {f g : ℝ → ℂ} {r s : ℝ}
    (hf : f =O[atTop] fun t : ℝ => t ^ r) (hg : g =O[atTop] fun t : ℝ => t ^ s) :
    (fun t => f t * g t) =O[atTop] fun t : ℝ => t ^ (r + s) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (Real.rpow_add ht _ _).symm

/-- Taking a derivative loses one power. -/
private lemma HasDerivativeBoundsAtTop.deriv {f : ℝ → ℂ} {r : ℝ}
    (h : HasDerivativeBoundsAtTop f r) : HasDerivativeBoundsAtTop (deriv f) (r - 1) := by
  intro j
  rw [← iteratedDeriv_succ']
  refine (h (j + 1)).congr_right fun t => ?_
  push_cast
  ring_nf

/-- A difference of equally bounded functions has the same bounds. -/
private lemma HasDerivativeBoundsAtTop.sub {f g : ℝ → ℂ} {r : ℝ}
    (hf : HasDerivativeBoundsAtTop f r) (hg : HasDerivativeBoundsAtTop g r)
    (hfC : ContDiffOn ℝ ∞ f (Ioi 0)) (hgC : ContDiffOn ℝ ∞ g (Ioi 0)) :
    HasDerivativeBoundsAtTop (f - g) r := by
  intro j
  refine ((hf j).sub (hg j)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (iteratedDeriv_sub ((hfC.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp))
    ((hgC.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp))).symm

/-- The derivative bounds for a product follow from Leibniz's rule. -/
private lemma HasDerivativeBoundsAtTop.mul {f g : ℝ → ℂ} {r s : ℝ}
    (hf : HasDerivativeBoundsAtTop f r) (hg : HasDerivativeBoundsAtTop g s)
    (hfC : ContDiffOn ℝ ∞ f (Ioi 0)) (hgC : ContDiffOn ℝ ∞ g (Ioi 0)) :
    HasDerivativeBoundsAtTop (f * g) (r + s) := by
  intro j
  have hi (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      (fun t => (j.choose i : ℂ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t) =O[atTop]
      fun t : ℝ => t ^ (r + s - j) := by
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ((isBigO_atTop_rpow_mul (hf i) (hg (j - i))).const_mul_left
      (j.choose i : ℂ)).congr' (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm) ?_
    exact Eventually.of_forall fun t => by rw [Nat.cast_sub hij]; ring_nf
  refine (IsBigO.fun_sum hi).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (iteratedDeriv_mul ((hfC.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp))
    ((hgC.contDiffAt (Ioi_mem_nhds ht)).of_le (by simp))).symm

/-- The derivative bounds persist at a weaker power scale. -/
private lemma HasDerivativeBoundsAtTop.mono_exponent {f : ℝ → ℂ} {r s : ℝ} (hrs : r ≤ s)
    (hf : HasDerivativeBoundsAtTop f r) : HasDerivativeBoundsAtTop f s := fun j =>
  (hf j).trans (isBigO_rpow_atTop_of_le_exponent (sub_le_sub_right hrs _))

/-- Eventual equality on a tail is preserved by each derivative. -/
private lemma iteratedDeriv_eventuallyEq_atTop {f g : ℝ → ℂ} (h : f =ᶠ[atTop] g) (j : ℕ) :
    iteratedDeriv j f =ᶠ[atTop] iteratedDeriv j g := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop R] with t ht
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact hR _ hx.le

/-- Eventual equality preserves the derivative bounds. -/
private lemma HasDerivativeBoundsAtTop.congr {f g : ℝ → ℂ} {r : ℝ}
    (h : HasDerivativeBoundsAtTop f r) (he : f =ᶠ[atTop] g) :
    HasDerivativeBoundsAtTop g r := fun j =>
  (h j).congr' (iteratedDeriv_eventuallyEq_atTop he j) EventuallyEq.rfl

/-- Multiplication by a constant leaves the derivative exponents unchanged. -/
private lemma HasDerivativeBoundsAtTop.const_mul {f : ℝ → ℂ} {r : ℝ}
    (h : HasDerivativeBoundsAtTop f r) (c : ℂ) :
    HasDerivativeBoundsAtTop (fun t => c * f t) r := by
  intro j
  refine ((h j).const_mul_left c).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun t => (iteratedDeriv_const_mul_field c f (n := j) (x := t)).symm

/-- Smoothness up to every finite point of the open ray persists under differentiation. -/
private lemma contDiffOn_iteratedDeriv_positive {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv j f) (Ioi 0) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

/-- The next iterated derivative is defined everywhere on the open ray. -/
private lemma hasDerivAt_iteratedDeriv_positive {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f t) t := by
  rw [iteratedDeriv_succ]
  have hC := (contDiffOn_iteratedDeriv_positive hf j).contDiffAt (Ioi_mem_nhds ht)
  exact (hC.differentiableAt (by simp)).hasDerivAt

/-- Differentiating a weighted Euler relation gives the same relation at higher order. -/
private lemma iteratedDeriv_weighted_euler {B G : ℝ → ℂ}
    (hB : ContDiffOn ℝ ∞ B (Ioi 0))
    (hEq : ∀ (t : ℝ), 0 < t → 2 * (t : ℂ) * deriv B t + B t = G t) :
    ∀ j (t : ℝ), 0 < t →
      2 * (t : ℂ) * iteratedDeriv (j + 1) B t + (2 * (j : ℂ) + 1) * iteratedDeriv j B t =
        iteratedDeriv j G t := by
  intro j
  induction j with
  | zero =>
    intro t ht
    simpa only [Nat.cast_zero, mul_zero, zero_add, one_mul, iteratedDeriv_zero, iteratedDeriv_one]
      using hEq t ht
  | succ j ih =>
    intro t ht
    have hu : HasDerivAt (fun t : ℝ => (2 : ℂ) * (t : ℂ)) 2 t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (t : ℂ)).const_mul (2 : ℂ)).comp_ofReal
    have h := (hu.mul (hasDerivAt_iteratedDeriv_positive hB (j + 1) ht)).add
      ((hasDerivAt_iteratedDeriv_positive hB j ht).const_mul (2 * (j : ℂ) + 1))
    have hed : (fun t : ℝ => 2 * (t : ℂ) * iteratedDeriv (j + 1) B t +
        (2 * (j : ℂ) + 1) * iteratedDeriv j B t) =ᶠ[𝓝 t] iteratedDeriv j G := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact ih x hx
    have hG : iteratedDeriv (j + 1) G t = deriv (iteratedDeriv j G) t := by
      rw [iteratedDeriv_succ]
    have h' := h.deriv
    change deriv (fun x : ℝ => 2 * (x : ℂ) * iteratedDeriv (j + 1) B x +
      (2 * (j : ℂ) + 1) * iteratedDeriv j B x) t = _ at h'
    rw [hG, ← hed.deriv_eq, h']
    push_cast
    ring

/-- The order-zero inverse square-root bound propagates to all derivatives in the Euler
recursion when the right-hand side already has a complete derivative bound. -/
private lemma hasDerivativeBoundsAtTop_of_weighted_euler {B G : ℝ → ℂ}
    (hB : ContDiffOn ℝ ∞ B (Ioi 0))
    (hEq : ∀ (t : ℝ), 0 < t → 2 * (t : ℂ) * deriv B t + B t = G t)
    (hG : HasDerivativeBoundsAtTop G (-(1 / 2)))
    (hB₀ : B =O[atTop] fun t : ℝ => t ^ (-(1 / 2) : ℝ)) :
    HasDerivativeBoundsAtTop B (-(1 / 2)) := by
  intro j
  induction j with
  | zero => simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hB₀
  | succ j ih =>
    have hInv : (fun t : ℝ => (2 * (t : ℂ))⁻¹) =O[atTop] fun t : ℝ => t ^ (-1 : ℝ) := by
      refine IsBigO.of_bound (1 / 2) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg ht.le,
        Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_inv]
      norm_num
    have hNum := (hG j).sub (ih.const_mul_left (2 * (j : ℂ) + 1))
    refine (isBigO_atTop_rpow_mul hNum hInv).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h := iteratedDeriv_weighted_euler hB hEq j t ht
      have hne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
      field_simp [hne]
      linear_combination -h
    · exact Eventually.of_forall fun t => by push_cast; ring_nf

/-- Differentiating the square-root-weighted coefficient removes its Euler term. -/
private lemma hasDerivAt_sqrt_mul_of_weighted_euler {B G : ℝ → ℂ}
    (hB : ContDiffOn ℝ ∞ B (Ioi 0)) {t : ℝ} (ht : 0 < t)
    (hEq : 2 * (t : ℂ) * deriv B t + B t = G t) :
    HasDerivAt (fun t : ℝ => (Real.sqrt t : ℂ) * B t)
      ((1 / 2 : ℂ) * ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * G t) t := by
  have hd := ((hB.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  refine (((Real.hasDerivAt_sqrt ht.ne').ofReal_comp).mul hd).congr_deriv ?_
  have hPow : t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le]
  have hSq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  rw [hPow, ← hEq, ← hSq]
  push_cast
  field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne']
  ring

/-- An integrable source for the Euler relation gives the square-root bound and finite
weighted variation. -/
private lemma hasDerivativeBoundsAtTop_and_boundedVariation_of_weighted_euler {B G : ℝ → ℂ}
    (hB : ContDiffOn ℝ ∞ B (Ioi 0)) (hGc : ContinuousOn G (Ioi 0))
    (hEq : ∀ (t : ℝ), 0 < t → 2 * (t : ℂ) * deriv B t + B t = G t)
    {δ : ℝ} (hδ : 0 < δ) (hG : HasDerivativeBoundsAtTop G (-(1 / 2) - δ)) :
    HasDerivativeBoundsAtTop B (-(1 / 2)) ∧
      BoundedVariationOn (fun t : ℝ => (Real.sqrt t : ℂ) * B t) (Ici 1) := by
  let g : ℝ → ℂ := fun t => (1 / 2 : ℂ) * ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * G t
  have hg {t : ℝ} (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivAt (fun t : ℝ => (Real.sqrt t : ℂ) * B t) (g t) t :=
    hasDerivAt_sqrt_mul_of_weighted_euler hB (zero_lt_one.trans_le ht)
      (hEq t (zero_lt_one.trans_le ht))
  have hgC : ContinuousOn g (Ici 1) := by
    have hPow : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ici 1) := by
      intro t ht
      have ht₀ := zero_lt_one.trans_le ht
      exact (Real.continuousAt_rpow_const _ _ (Or.inl ht₀.ne')).continuousWithinAt
    exact ((continuous_ofReal.comp_continuousOn hPow).const_mul _).mul
      (hGc.mono (Ici_subset_Ioi.mpr zero_lt_one))
  have hp : (fun t : ℝ => ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) =O[atTop]
      fun t : ℝ => t ^ (-(1 / 2) : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      simp only [Complex.norm_real, one_mul, le_rfl])
  have hgO : g =O[atTop] fun t : ℝ => t ^ (-1 - δ) := by
    have H := hG 0
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at H
    exact (isBigO_atTop_rpow_mul (hp.const_mul_left (1 / 2 : ℂ)) H).congr_right fun t => by
      congr 1
      ring
  have hV := boundedVariationOn_Ici_of_integrable_hasDerivAt (fun t ht => hg ht)
    (integrableOn_Ici_one_of_isBigO_rpow hgC (by linarith) hgO)
  refine ⟨hasDerivativeBoundsAtTop_of_weighted_euler hB hEq
    (hG.mono_exponent (by linarith)) ?_, hV⟩
  let F : ℝ → ℂ := fun t => (Real.sqrt t : ℂ) * B t
  let C := ‖F 1‖ + (eVariationOn F (Ici 1)).toReal
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 := zero_lt_one.trans_le ht
  have hS := Real.sqrt_pos.mpr ht0
  have he := Asymptotics.SingularFourier.norm_le_of_boundedVariationOn hV ht
  rw [norm_mul, norm_real, Real.norm_of_nonneg hS.le] at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ hS).mpr
  rw [mul_comm]
  exact he

/-- An integrable derivative with differentiated power bounds gives bounds for the function
and all of its derivatives. -/
private lemma hasDerivativeBoundsAtTop_zero_of_deriv {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {δ : ℝ} (hδ : 0 < δ)
    (hd : HasDerivativeBoundsAtTop (deriv f) (-1 - δ)) :
    HasDerivativeBoundsAtTop f 0 := by
  intro j
  cases j with
  | zero =>
    have hC : ContinuousOn (deriv f) (Ici 1) :=
      (hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).continuousOn.mono
        (Ici_subset_Ioi.mpr zero_lt_one)
    have hF (t : ℝ) (ht : t ∈ Ici 1) : HasDerivAt f (deriv f t) t := by
      exact ((hf.contDiffAt (Ioi_mem_nhds (zero_lt_one.trans_le ht))).differentiableAt
        (by simp)).hasDerivAt
    obtain ⟨L, hL⟩ := tendsto_of_isBigO_deriv_rpow_atTop hF hC (show -1 - δ < -1 by linarith)
      (by simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hd 0)
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero] using hL.isBigO_one ℝ
  | succ j =>
    rw [iteratedDeriv_succ']
    refine (hd j).trans (isBigO_rpow_atTop_of_le_exponent ?_)
    push_cast
    linarith

/-- The first turning-point recurrence gives the derivative bounds for the B coefficient
from bounds for the A coefficient. -/
private lemma turningPoint_boundsB_of_boundsA {ψ a b : ℝ → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) (ha : ContDiffOn ℝ ∞ a (Ioi 0))
    (hb : ContDiffOn ℝ ∞ b (Ioi 0))
    (hB : ∀ (t : ℝ), 0 < t → 2 * (t : ℂ) * deriv b t + b t = ψ t * a t - deriv (deriv a) t)
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hψb : HasDerivativeBoundsAtTop ψ (-(1 / 2) - δ)) (hab : HasDerivativeBoundsAtTop a 0) :
    HasDerivativeBoundsAtTop b (-(1 / 2)) ∧
      BoundedVariationOn (fun t : ℝ => (Real.sqrt t : ℂ) * b t) (Ici 1) := by
  let G : ℝ → ℂ := ψ * a - deriv (deriv a)
  have hc : ContDiffOn ℝ ∞ (deriv (deriv a)) (Ioi 0) :=
    (ha.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).deriv_of_isOpen isOpen_Ioi (by simp)
  have hprod : HasDerivativeBoundsAtTop (ψ * a) (-(1 / 2) - δ) := by
    simpa only [add_zero] using hψb.mul hab hψ ha
  have hA₂ : HasDerivativeBoundsAtTop (deriv (deriv a)) (-(1 / 2) - δ) :=
    hab.deriv.deriv.mono_exponent (by linarith)
  have hGb : HasDerivativeBoundsAtTop G (-(1 / 2) - δ) := hprod.sub hA₂ (hψ.mul ha) hc
  exact hasDerivativeBoundsAtTop_and_boundedVariation_of_weighted_euler hb
    ((hψ.mul ha).sub hc).continuousOn hB hδ hGb

/-- The second turning-point recurrence gives the derivative bounds for the next A
coefficient from bounds for the B coefficient. -/
private lemma turningPoint_boundsA_of_boundsB {ψ a b : ℝ → ℂ} {c : ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) (ha : ContDiffOn ℝ ∞ a (Ioi 0))
    (hb : ContDiffOn ℝ ∞ b (Ioi 0))
    (hA : ∀ (t : ℝ), 0 < t → deriv a t = c * (ψ t * b t - deriv (deriv b) t))
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hψb : HasDerivativeBoundsAtTop ψ (-(1 / 2) - δ))
    (hbb : HasDerivativeBoundsAtTop b (-(1 / 2))) :
    HasDerivativeBoundsAtTop a 0 := by
  have hc : ContDiffOn ℝ ∞ (deriv (deriv b)) (Ioi 0) :=
    (hb.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).deriv_of_isOpen isOpen_Ioi (by simp)
  have hprod : HasDerivativeBoundsAtTop (ψ * b) (-1 - δ) := by
    convert hψb.mul hbb hψ hb using 1
    ring
  have hB₂ : HasDerivativeBoundsAtTop (deriv (deriv b)) (-1 - δ) :=
    hbb.deriv.deriv.mono_exponent (by linarith)
  have hderiv := ((hprod.sub hB₂ (hψ.mul hb) hc).const_mul c).congr
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hA t ht).symm)
  exact hasDerivativeBoundsAtTop_zero_of_deriv ha hδ hderiv

/-- The turning-point recurrences on the positive ray propagate bounds to all coefficient
derivatives and give finite variation for the weighted B coefficients. -/
private lemma turningPoint_derivative_bounds_positive
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ} {c : ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0))
    (hAB : ∀ s, ContDiffOn ℝ ∞ (A s) (Ioi 0) ∧ ContDiffOn ℝ ∞ (B s) (Ioi 0))
    (hzero : ∀ t > 0, A 0 t = 1)
    (hB : ∀ s (t : ℝ), 0 < t → 2 * (t : ℂ) * deriv (B s) t + B s t =
      ψ t * A s t - deriv (deriv (A s)) t)
    (hA : ∀ s (t : ℝ), 0 < t → deriv (A (s + 1)) t =
      c * (ψ t * B s t - deriv (deriv (B s)) t))
    {δ : ℝ} (hδ : 0 < δ)
    (hψb : HasDerivativeBoundsAtTop ψ (-(1 / 2) - δ)) (n : ℕ) :
    HasDerivativeBoundsAtTop (A n) 0 ∧ HasDerivativeBoundsAtTop (B n) (-(1 / 2)) ∧
      BoundedVariationOn (fun t : ℝ => (Real.sqrt t : ℂ) * B n t) (Ici 1) := by
  let ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεle : ε ≤ 1 / 2 := min_le_right _ _
  have hψ' : HasDerivativeBoundsAtTop ψ (-(1 / 2) - ε) :=
    hψb.mono_exponent (by linarith [min_le_left δ (1 / 2)])
  have hBofA (s : ℕ) (hAb : HasDerivativeBoundsAtTop (A s) 0) :=
    turningPoint_boundsB_of_boundsA hψ (hAB s).1 (hAB s).2 (hB s) hε hεle hψ' hAb
  have hb (s : ℕ) : HasDerivativeBoundsAtTop (A s) 0 := by
    induction s with
    | zero =>
      have hOne : HasDerivativeBoundsAtTop (fun _ : ℝ => (1 : ℂ)) 0 := by
        intro j
        cases j with
        | zero =>
          simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero] using
            (isBigO_const_const (c := (1 : ℂ)) (c' := (1 : ℝ)) one_ne_zero atTop)
        | succ j =>
          have hf : iteratedDeriv (j + 1) (fun _ : ℝ => (1 : ℂ)) = 0 := by
            funext t
            simp only [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _), Pi.zero_apply]
          rw [hf]
          exact isBigO_zero _ _
      exact hOne.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hzero t ht).symm)
    | succ s ih =>
      exact turningPoint_boundsA_of_boundsB hψ (hAB (s + 1)).1 (hAB s).2
        (hA s) hε hεle hψ' (hBofA s ih).1
  exact ⟨hb n, hBofA n (hb n)⟩

/-- A star-shaped domain with a tail along a signed ray contains its entire positive
parametrization. -/
private lemma mem_domain_signed_ray {D : Set ℝ} (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    {t : ℝ} (ht : 0 ≤ t) : σ * t ∈ D := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [mul_zero] using hzero
  have hr : Tendsto (fun v : ℝ => σ * v) atTop (comap (fun x : ℝ => σ * x) atTop) := by
    refine tendsto_comap_iff.mpr ((tendsto_id (α := ℝ)).congr' (Eventually.of_forall fun x => ?_))
    rcases hσ with rfl | rfl <;> simp
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hr.eventually hDtail)
  let u := max R t
  have hu : 0 ≤ u := ht.le.trans (le_max_right _ _)
  have hDu : σ * u ∈ D := hR _ (le_max_left _ _)
  have hS : StarConvex ℝ 0 ((fun v => σ * v) ⁻¹' D) := by
    have H : StarConvex ℝ (σ • (0 : ℝ)) D := by simpa only [smul_zero] using hstar
    simpa only [smul_eq_mul] using H.preimage_smul
  have hSeg := hS.segment_subset (y := u) hDu
  rw [segment_eq_Icc hu] at hSeg
  exact hSeg (show t ∈ Icc 0 u from ⟨ht.le, le_max_right _ _⟩)

/-- The coefficient decay on a signed ray can be estimated in a positive coordinate. -/
private lemma turningPoint_derivative_bounds_signed_ray
    {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ} (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    (hdecay : ∀ j : ℕ, (iteratedDeriv j ψ) =O[comap (fun x : ℝ => σ * x) atTop]
      (fun x : ℝ => |x| ^ (-(j : ℝ) - 1 / 2 - δ))) (n : ℕ) :
    HasDerivativeBoundsAtTop (fun t => A n (σ * t)) 0 ∧
      HasDerivativeBoundsAtTop (fun t => B n (σ * t)) (-(1 / 2)) ∧
      BoundedVariationOn (fun t : ℝ => (Real.sqrt t : ℂ) * B n (σ * t)) (Ici 1) := by
  let r : ℝ → ℝ := fun t => σ * t
  have hdom (t : ℝ) (ht : 0 < t) : r t ∈ D := mem_domain_signed_ray hstar hzero hσ hDtail ht.le
  have hC {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f D) : ContDiffOn ℝ ∞ (f ∘ r) (Ioi 0) := by
    intro t ht
    have hr : ContDiffAt ℝ ∞ r t := by unfold r; fun_prop
    exact ((hf.contDiffAt (hD.mem_nhds (hdom t ht))).comp t hr).contDiffWithinAt
  have hi (f : ℝ → ℂ) (j : ℕ) (t : ℝ) :
      iteratedDeriv j (f ∘ r) t = (σ ^ j : ℝ) • iteratedDeriv j f (r t) := by
    rcases hσ with rfl | rfl
    · simp [r, Function.comp_def]
    · simpa only [r, neg_mul, one_mul, Function.comp_def] using iteratedDeriv_comp_neg j f t
  have hd (f : ℝ → ℂ) (t : ℝ) :
      deriv (f ∘ r) t = (σ : ℂ) * deriv f (r t) := by
    simpa only [iteratedDeriv_one, pow_one, Complex.real_smul] using hi f 1 t
  have hdd (f : ℝ → ℂ) (t : ℝ) :
      deriv (deriv (f ∘ r)) t = deriv (deriv f) (r t) := by
    have hp : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hp, one_smul] using hi f 2 t
  have hr : Tendsto r atTop (comap r atTop) := by
    refine tendsto_comap_iff.mpr ((tendsto_id (α := ℝ)).congr' (Eventually.of_forall fun x => ?_))
    rcases hσ with rfl | rfl <;> simp [r]
  have hb (j : ℕ) : iteratedDeriv j (ψ ∘ r) =O[atTop]
      fun t : ℝ => t ^ (-(1 / 2) - δ - j) := by
    obtain ⟨C, hC⟩ := ((hdecay j).comp_tendsto hr).isBigOWith
    refine IsBigO.of_bound C ?_
    filter_upwards [hC.bound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [hi, norm_smul]
    have hσpow : ‖σ ^ j‖ = 1 := by rcases hσ with rfl | rfl <;> simp [norm_pow]
    have habs : |r t| = t := by rcases hσ with rfl | rfl <;> simp [r, abs_of_nonneg ht0]
    simp only [Function.comp_apply, habs] at ht
    rw [hσpow, one_mul, show -(1 / 2) - δ - (j : ℝ) = -(j : ℝ) - 1 / 2 - δ by ring]
    exact ht
  apply turningPoint_derivative_bounds_positive (c := (σ : ℂ) / 2) (hC hcoeff.1)
    (fun s => ⟨hC (hcoeff.2.1 s).1, hC (hcoeff.2.1 s).2⟩)
    (fun t ht => hcoeff.2.2.1 (r t) (hdom t ht)) ?_ ?_ hδ hb n
  · intro j t ht
    have h := hcoeff.2.2.2.1 j (r t) (hdom t ht)
    change 2 * ((r t : ℝ) : ℂ) * deriv (B j) (r t) + B j (r t) =
      ψ (r t) * A j (r t) - deriv (deriv (A j)) (r t) at h
    rw [hd, hdd]
    simp only [Function.comp_apply, r, ofReal_mul] at h ⊢
    linear_combination h
  · intro j t ht
    have h := hcoeff.2.2.2.2 j (r t) (hdom t ht)
    rw [hd, hdd]
    simp only [Function.comp_apply] at *
    linear_combination ((σ : ℂ) / 2) * h

/-- Differentiated power decay gives bounded turning-point coefficients and finite weighted
variation on either signed ray. Olver, Chapter 11, §7, pp. 411–412. -/
theorem exists_bounded_turningPoint_coefficients_and_finite_variation
    {D : Set ℝ} (hD : IsOpen D) (hstar : StarConvex ℝ 0 D) (hzero : 0 ∈ D)
    {ψ : ℝ → ℂ} {A B : ℕ → ℝ → ℂ}
    (hcoeff : IsTurningPointCoefficientSequence ψ A B D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (hDtail : ∀ᶠ x : ℝ in comap (fun x : ℝ => σ * x) atTop, x ∈ D)
    (hdecay : ∀ s : ℕ, (iteratedDeriv s ψ) =O[comap (fun x : ℝ => σ * x) atTop]
      (fun x : ℝ => |x| ^ (-(s : ℝ) - 1 / 2 - δ))) (n : ℕ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ {x : ℝ | R ≤ σ * x} ⊆ D ∧
      (∀ x : ℝ, R ≤ σ * x → ‖A n x‖ ≤ C ∧ ‖B n x‖ ≤ C / Real.sqrt |x|) ∧
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x)
        {x : ℝ | R ≤ σ * x} := by
  obtain ⟨hA, hB, hV⟩ := turningPoint_derivative_bounds_signed_ray hD hstar
    hzero hcoeff hδ hσ hDtail hdecay n
  have hA' : (fun t : ℝ => A n (σ * t)) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero] using hA 0
  have hB' : (fun t : ℝ => B n (σ * t)) =O[atTop] fun t : ℝ => t ^ (-(1 / 2) : ℝ) := by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] using hB 0
  obtain ⟨CA, hCA, CA'⟩ := hA'.exists_pos
  obtain ⟨CB, hCB, CB'⟩ := hB'.exists_pos
  obtain ⟨RA, hRA⟩ := eventually_atTop.mp CA'.bound
  obtain ⟨RB, hRB⟩ := eventually_atTop.mp CB'.bound
  let R := max 1 (max RA RB)
  let C := max CA CB
  have hR : 1 ≤ R := le_max_left _ _
  have hrr (t : ℝ) : σ * (σ * t) = t := by rcases hσ with rfl | rfl <;> simp
  have hAbs (t : ℝ) (ht : 0 ≤ σ * t) : |t| = σ * t := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using abs_of_nonneg ht
    · simpa only [neg_mul, one_mul] using abs_of_nonpos (by linarith)
  refine ⟨R, C, hR, hCA.le.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro x hx
    have hu := mem_domain_signed_ray hstar hzero hσ hDtail (zero_le_one.trans (hR.trans hx))
    rwa [hrr] at hu
  · intro x hx
    have hpos := zero_lt_one.trans_le (hR.trans hx)
    have hAn := hRA (σ * x) ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
    have hBn := hRB (σ * x) ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
    simp only [hrr, norm_one, mul_one] at hAn hBn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← hAbs x hpos.le] at hBn
    exact ⟨hAn.trans (le_max_left _ _), hBn.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  · let S : Set ℝ := {x : ℝ | R ≤ σ * x}
    let F (t : ℝ) : ℂ := (Real.sqrt t : ℂ) * B n (σ * t)
    let r : ℝ → ℝ := fun t => σ * t
    have hmap : MapsTo r S (Ici 1) := fun x hx => hR.trans hx
    have he : EqOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B n x) (F ∘ r) S := by
      intro x hx
      have hx' : 0 ≤ σ * x := zero_le_one.trans (hmap hx)
      simp only [Function.comp_apply, F, r, hrr, hAbs x hx']
    unfold BoundedVariationOn
    rw [eVariationOn.eq_of_eqOn he]
    apply ne_top_of_le_ne_top hV
    rcases hσ with rfl | rfl
    · exact eVariationOn.comp_le_of_monotoneOn F r
        (fun x _ y _ h => by simpa only [r, one_mul] using h) hmap
    · exact eVariationOn.comp_le_of_antitoneOn F r
        (fun x _ y _ h => by simpa only [r, neg_mul, one_mul] using neg_le_neg h) hmap

end ODE
