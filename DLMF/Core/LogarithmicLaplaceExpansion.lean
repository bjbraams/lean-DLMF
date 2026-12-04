/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
public import DLMFMathlib.Analysis.Integral.RayLaplace
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Core.LogarithmicLaplace
import DLMFMathlib.Analysis.Complex.OfRealNhdsNE
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Watson expansion on logarithmic sectors

A Laplace density that is holomorphic near admissible rays, analytic at the origin
and bounded at infinity has an all-orders Watson expansion. An entire function of
the logarithmic parameter that agrees with the Laplace transform on the real axis
has the same expansion on the closed sectors covered by rotating the ray.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Set DLMF.Confluent
open scoped Real Topology Interval

namespace DLMF.Core

/-- Boundedness at the origin and infinity gives uniform bounds on every closed
interval of ray angles. -/
private theorem hasRayLaplaceBounds_of_bounded_far {β R K : ℝ} {q : ℂ → ℂ}
    (hDiff : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ, |θ| < β →
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)))
    (h0 : ContinuousAt q 0) (hK : 0 ≤ K)
    (hFar : ∀ (r : ℝ), R ≤ r → ∀ θ : ℝ, |θ| < β → ‖q ((r : ℂ) * exp (θ * I))‖ ≤ K) :
    HasRayLaplaceBounds q 0 1 (Ioo (-β) β) := by
  have hmem {x y θ : ℝ} (hx : x ∈ Ioo (-β) β) (hy : y ∈ Ioo (-β) β) (hθ : θ ∈ uIcc x y) :
      |θ| < β := abs_lt.mpr ⟨(lt_min hx.1 hy.1).trans_le hθ.1,
        hθ.2.trans_lt (max_lt hx.2 hy.2)⟩
  apply hasRayLaplaceBounds_of_local_bounds
  · intro θ hθ θ' hθ' r hr y hy
    exact (hDiff r hr y (hmem hθ hθ' hy)).continuousAt
  · intro θ _ θ' _
    have hc : ContinuousAt (fun u : ℂ => ‖q u‖) 0 := h0.norm
    obtain ⟨ε, hε, hq⟩ := Metric.eventually_nhds_iff.mp
      (hc.eventually_lt_const (show ‖q 0‖ < ‖q 0‖ + 1 by linarith))
    refine ⟨ε / 2, ‖q 0‖ + 1, half_pos hε, by positivity, fun r hr hrε y _ => ?_⟩
    have ht : ‖(r : ℂ) * exp (y * I)‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    have hdist : dist ((r : ℂ) * exp (y * I)) 0 < ε := by
      rw [dist_zero_right, ht]
      linarith
    simpa only [sub_self, Real.rpow_zero, mul_one] using (hq hdist).le
  · intro θ hθ θ' hθ'
    refine ⟨R, K, hK, fun r hr y hy => ?_⟩
    simpa only [zero_mul, Real.exp_zero, mul_one] using hFar r hr y (hmem hθ hθ' hy)

/-- If an entire function agrees with the real Laplace integral, it agrees with
each rotated ray on its strip of convergence. -/
private theorem eq_rayLaplace_of_eqOn_real {q G : ℂ → ℂ} {β : ℝ}
    (hβ : 0 < β) (hβπ : β ≤ π) (hG : ∀ w : ℂ, AnalyticAt ℂ G w)
    (hAnchor : ∀ w : ℝ, G w = rayLaplace q 0 w)
    (hDiff : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ, |θ| < β →
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)))
    (hB : HasRayLaplaceBounds q 0 1 (Ioo (-β) β))
    {θ : ℝ} (hθ : |θ| < β) {w : ℂ} (hw : |w.im + θ| < π / 2) :
    G w = rayLaplace q θ w := by
  have hstrip (y : ℝ) : rayLaplaceDomain 0 y = {v | |v.im + y| < π / 2} := by
    ext v
    refine and_iff_left_of_imp ?_
    intro h
    rw [exp_add, re_cexp_mul_exp]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))
  have hconv (y : ℝ) : Convex ℝ (rayLaplaceDomain 0 y) := by
    rw [hstrip]
    convert (convex_halfSpace_im_gt (r := -π / 2 - y)).inter
      (convex_halfSpace_im_lt (r := π / 2 - y)) using 1
    ext v
    change |v.im + y| < π / 2 ↔ -π / 2 - y < v.im ∧ v.im < π / 2 - y
    rw [abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hD (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : y ∈ Ioo (-β) β) :=
    hDiff r hr y (abs_lt.mpr hy)
  have h := rayLaplace_differentiableOn_and_eqOn (q := q) (σ := 0) le_rfl
    (by norm_num : (0 : ℝ) < 1) hD hB
  have h₀ : (0 : ℝ) ∈ Ioo (-β) β := ⟨neg_neg_of_pos hβ, hβ⟩
  have hD0 := (h.1 0 h₀).analyticOnNhd (isOpen_rayLaplaceDomain 0 0)
  have hEq0 : EqOn G (rayLaplace q 0) (rayLaplaceDomain 0 0) := by
    have hmem : (0 : ℂ) ∈ rayLaplaceDomain 0 0 := by rw [hstrip]; simp [Real.pi_pos]
    have hGA : AnalyticOnNhd ℂ G (rayLaplaceDomain 0 0) := fun v _ => hG v
    refine hGA.eqOn_of_preconnected_of_frequently_eq hD0 (hconv 0).isPreconnected hmem ?_
    have ht := Complex.tendsto_ofReal_nhdsNE 0
    apply ht.frequently
    exact Eventually.frequently (Eventually.of_forall hAnchor)
  have hθdom : θ ∈ Ioo (-β) β := abs_lt.mp hθ
  have hDθ := (h.1 θ hθdom).analyticOnNhd (isOpen_rayLaplaceDomain 0 θ)
  let w₀ : ℂ := (↑(-θ / 2 : ℝ) : ℂ) * I
  have hw₀im : w₀.im = -θ / 2 := by simp [w₀]
  have hθπ := hθ.trans_le hβπ
  have hw₀ : w₀ ∈ rayLaplaceDomain 0 θ := by
    rw [hstrip]
    change |w₀.im + θ| < π / 2
    rw [hw₀im, show -θ / 2 + θ = θ / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hw₀₀ : w₀ ∈ rayLaplaceDomain 0 0 := by
    rw [hstrip]
    change |w₀.im + 0| < π / 2
    rw [add_zero, hw₀im, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hev : G =ᶠ[𝓝 w₀] rayLaplace q θ := by
    filter_upwards [(isOpen_rayLaplaceDomain 0 0).mem_nhds hw₀₀,
      (isOpen_rayLaplaceDomain 0 θ).mem_nhds hw₀] with v hv₀ hv
    exact (hEq0 hv₀).trans (h.2 0 h₀ θ hθdom ⟨hv₀, hv⟩)
  have hGA : AnalyticOnNhd ℂ G (rayLaplaceDomain 0 θ) := fun v _ => hG v
  have hwdom : w ∈ rayLaplaceDomain 0 θ := by rw [hstrip]; exact hw
  exact hGA.eqOn_of_preconnected_of_eventuallyEq hDθ (hconv θ).isPreconnected hw₀ hev hwdom

/-- Watson's expansion of the normalized Laplace transform on one strip. -/
private theorem hasAsymptoticExpansion_logStripAtTop_of_rayLaplace {q G : ℂ → ℂ} {β : ℝ}
    (hβ : 0 < β) (hβπ : β ≤ π) (hG : ∀ w : ℂ, AnalyticAt ℂ G w)
    (hAnchor : ∀ w : ℝ, G w = rayLaplace q 0 w)
    (hDiff : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ, |θ| < β →
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)))
    (hB : HasRayLaplaceBounds q 0 1 (Ioo (-β) β))
    (hAnalytic : AnalyticAt ℂ q 0) {θ δ : ℝ} (hθ : |θ| < β) (hδ : 0 < δ) :
    HasAsymptoticExpansion (logStripAtTop θ δ)
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + 1) * w)) (fun n => iteratedDeriv n q 0) G := by
  let D (n : ℕ) := iteratedDeriv n q 0
  have hθπ := hθ.trans_le hβπ
  obtain ⟨C, hC, hRayBound⟩ := hB θ (abs_lt.mp hθ) θ (abs_lt.mp hθ)
  have hc : ContinuousOn (fun r : ℝ => q ((r : ℂ) * exp (θ * I))) (Ioi 0) := by
    intro r hr
    exact ((hDiff r hr θ hθ).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ) * exp (θ * I)) (by fun_prop)).continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-1 * r) • q ((r : ℂ) * exp (θ * I)))
      (Ioi 0) := by
    convert integrableOn_rayLaplace_kernel (by norm_num : (0 : ℝ) ≤ 0) (zero_lt_one : (0 : ℝ) < 1)
      (z := 1) (by norm_num) hc (hRayBound θ (by simp)).1 (hRayBound θ (by simp)).2 using 1
    funext r
    simp only [real_smul, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_one, neg_mul]
  have hF (N : ℕ) : (fun r : ℝ => q ((r : ℂ) * exp (θ * I)) -
        ∑ n ∈ Finset.range N, (((r : ℂ) * exp (θ * I)) ^ ((n : ℂ) + 1 - 1)) •
          (D n / (n.factorial : ℂ))) =O[𝓝[>] 0] fun r => r ^ ((N : ℝ) + (1 : ℂ).re - 1) := by
    have ht : Tendsto (fun r : ℝ => (r : ℂ) * exp (θ * I)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (r : ℂ) * exp (θ * I)) := by fun_prop
      simpa only [ofReal_zero, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ((hAnalytic.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N).comp_tendsto ht).congr'
      (Eventually.of_forall fun r => ?_) ?_
    · simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.ofScalars_apply_eq, add_sub_cancel_right, cpow_natCast,
        smul_eq_mul, D]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      simp only [Function.comp_apply, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg hr'.le, one_re, add_sub_cancel_right, Real.rpow_natCast]
  have hs : 0 < Real.sin (min δ (π / 2)) := Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ (by positivity)) (by linarith [min_le_right δ (π / 2), Real.pi_pos])
  have hW := (hasAsymptoticExpansion_integral_cexp_smul_rotate (μ := 1) (c := 1)
    (abs_lt.mp hθπ).1 (abs_lt.mp hθπ).2.le (by norm_num) hs hint hF).comp_tendsto
      (tendsto_cexp_mul_logStripAtTop θ hδ)
  refine ((hW.smul_scale (κ := fun n => exp (θ * I * (-((n : ℂ) + 1))))
    (ψ := fun n w => exp (-((n : ℂ) + 1) * w))
    fun n => Eventually.of_forall fun w => ?_).congr' ?_).congr_coeff (congrFun ?_)
  · dsimp only
    rw [show -((n : ℂ) + 1) = -((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast,
      ← exp_add, ← exp_nat_mul, ← exp_neg, ← exp_add]
    congr 1
    push_cast
    ring
  · refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hw' : |w.im + θ| < π / 2 := lt_of_le_of_lt hw (by linarith)
    simp only [Function.comp_apply]
    rw [eq_rayLaplace_of_eqOn_real hβ hβπ hG hAnchor hDiff hB hθ hw', rayLaplace_def]
    simp only [smul_eq_mul, exp_add]
  · funext n
    have hΓ := Complex.Gamma_nat_eq_factorial n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [smul_eq_mul, hΓ]
    have he : exp (θ * I * (-((n : ℂ) + 1))) * exp (θ * I * ((n : ℂ) + 1)) = 1 := by
      rw [← exp_add, show θ * I * (-((n : ℂ) + 1)) + θ * I * ((n : ℂ) + 1) = 0 by ring, exp_zero]
    calc
      _ = (exp (θ * I * (-((n : ℂ) + 1))) * exp (θ * I * ((n : ℂ) + 1))) *
          ((n.factorial : ℂ) * (D n / n.factorial)) := by ring
      _ = _ := by rw [he, one_mul, mul_div_cancel₀ _ hfac]

/-- Cover a proper closed subsector of a continued Laplace transform by three strips. -/
private theorem logSector_le_sup_logStripAtTop {β δ : ℝ} (hβ : 0 < β) (hβπ : β ≤ π)
    (hδ : 0 < δ) :
    logSector (π / 2 + β - δ) ≤
      logStripAtTop (β - min δ β / 2) (min δ β / 4) ⊔ logStripAtTop 0 (min δ β / 4) ⊔
        logStripAtTop (-(β - min δ β / 2)) (min δ β / 4) := by
  let d := min δ β
  have hdδ : d ≤ δ := min_le_left _ _
  have hdβ : d ≤ β := min_le_right _ _
  have hd0 : 0 < d := lt_min hδ hβ
  let A : Set ℂ := {w | |w.im| ≤ π / 2 + β - δ}
  let U₁ : Set ℂ := {w | |w.im + (β - d / 2)| ≤ π / 2 - d / 4}
  let U₂ : Set ℂ := {w | |w.im + 0| ≤ π / 2 - d / 4}
  let U₃ : Set ℂ := {w | |w.im + -(β - d / 2)| ≤ π / 2 - d / 4}
  have hsub : A ⊆ (U₁ ∪ U₂) ∪ U₃ := by
    intro w hw
    have h := abs_le.mp (show |w.im| ≤ π / 2 + β - δ from hw)
    by_cases h₁ : w.im ≤ -(π / 2 - d / 4)
    · refine Or.inl (Or.inl ?_)
      change |w.im + (β - d / 2)| ≤ π / 2 - d / 4
      exact abs_le.mpr ⟨by linarith only [h.1, hdδ, hd0], by linarith only [h₁, hβπ, hd0]⟩
    by_cases h₂ : w.im ≤ π / 2 - d / 4
    · refine Or.inl (Or.inr ?_)
      change |w.im + 0| ≤ π / 2 - d / 4
      rw [add_zero]
      exact abs_le.mpr ⟨(lt_of_not_ge h₁).le, h₂⟩
    · refine Or.inr ?_
      change |w.im + -(β - d / 2)| ≤ π / 2 - d / 4
      exact abs_le.mpr ⟨by linarith only [lt_of_not_ge h₂, hβπ, hd0],
        by linarith only [h.2, hdδ, hd0]⟩
  have hleft := inf_le_inf_left (comap (fun w : ℂ => Real.exp w.re) atTop) (principal_mono.mpr hsub)
  simpa only [← sup_principal, inf_sup_left, logSector, logStripAtTop, A, U₁, U₂, U₃, d] using hleft

/-- Watson expansions on all admissible rays give a single expansion of the entire
function of the logarithmic parameter. The coefficients are the successive derivatives
of the Laplace density at the origin. -/
theorem hasAsymptoticExpansion_logSector_of_rayLaplace {q G : ℂ → ℂ} {β δ R K : ℝ}
    (hβ : 0 < β) (hβπ : β ≤ π) (hδ : 0 < δ)
    (hG : ∀ w : ℂ, AnalyticAt ℂ G w) (hAnchor : ∀ w : ℝ, G w = rayLaplace q 0 w)
    (hDiff : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ, |θ| < β →
      DifferentiableAt ℂ q ((r : ℂ) * exp (θ * I)))
    (hAnalytic : AnalyticAt ℂ q 0) (hK : 0 ≤ K)
    (hFar : ∀ (r : ℝ), R ≤ r → ∀ θ : ℝ, |θ| < β → ‖q ((r : ℂ) * exp (θ * I))‖ ≤ K) :
    HasAsymptoticExpansion (logSector (π / 2 + β - δ))
      (fun (n : ℕ) (w : ℂ) => exp (-((n : ℂ) + 1) * w)) (fun n => iteratedDeriv n q 0) G := by
  have hB := hasRayLaplaceBounds_of_bounded_far hDiff hAnalytic.continuousAt hK hFar
  let d := min δ β
  have hd : 0 < d := lt_min hδ hβ
  have hdβ : d ≤ β := min_le_right _ _
  have hθ : |β - d / 2| < β := by
    rw [abs_lt]
    constructor <;> linarith
  have hsmall : 0 < d / 4 := by positivity
  have hstrip {y d : ℝ} (hy : |y| < β) (hd : 0 < d) :=
    hasAsymptoticExpansion_logStripAtTop_of_rayLaplace hβ hβπ hG hAnchor hDiff hB hAnalytic hy hd
  have h₁ := hstrip hθ hsmall
  have h₂ := hstrip (y := 0) (by simpa using hβ) hsmall
  have h₃ := hstrip (y := -(β - d / 2))
    (by rwa [abs_neg]) hsmall
  exact ((h₁.sup h₂).sup h₃).mono (logSector_le_sup_logStripAtTop hβ hβπ hδ)

end DLMF.Core
