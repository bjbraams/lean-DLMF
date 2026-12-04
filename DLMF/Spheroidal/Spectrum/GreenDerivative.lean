/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Spectrum.EigenvalueDependence
public import DLMF.Spheroidal.Parity
import DLMF.Spheroidal.Existence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The angular Green integrals and the spheroidal eigenvalue derivative

Differentiating a simple spectral zero yields the derivative of the angular eigenvalue
with respect to the coupling. The quotient of positive Green integrals also bounds the
shift from the uncoupled eigenvalue.
-/

public noncomputable section

open Set Filter
open scoped Topology Real

namespace DLMF.Spheroidal

/-- The nonzero midpoint datum stays nonzero along the local eigenvalue branch, so
the midpoint Wronskian with the original solution vanishes. -/
private theorem eventually_frobeniusReal_midpoint_wronskian_eq_zero {n m : ℕ}
    (hmn : m ≤ n) (t : ℝ) :
    let l := spheroidalEigenvalue n m
    let Y := frobeniusSolutionReal m
    let Y' := frobeniusSolutionRealDeriv m
    ∀ᶠ g : ℝ in 𝓝 t, Y t (l t) 0 * Y' g (l g) 0 - Y g (l g) 0 * Y' t (l t) 0 = 0 := by
  intro l Y Y'
  have hl : Continuous l := continuous_iff_continuousAt.2
    fun g => (analyticAt_spheroidalEigenvalue hmn g).continuousAt
  have hparam : Continuous fun g => (g, l g, (0 : ℝ)) :=
    continuous_id.prodMk (hl.prodMk continuous_const)
  have hparam_mem (g : ℝ) : (g, l g, (0 : ℝ)) ∈
      (univ ×ˢ univ ×ˢ Ioo (-1 / 2 : ℝ) (3 / 2)) :=
    ⟨mem_univ _, mem_univ _, by norm_num⟩
  have hY : Continuous (fun g => Y g (l g) 0) :=
    (continuousOn_frobeniusReal_and_deriv_joint m).1.comp_continuous hparam hparam_mem
  have hY' : Continuous (fun g => Y' g (l g) 0) :=
    (continuousOn_frobeniusReal_and_deriv_joint m).2.comp_continuous hparam hparam_mem
  have hspec (g : ℝ) : Y g (l g) 0 * Y' g (l g) 0 = 0 := by
    apply (mem_factorSpectrum_iff m g (l g)).1
    have h := (spheroidalEigenvalue_spec hmn g).1
    rwa [spheroidalSpectrum_eq_factorSpectrum] at h
  have hsimple (h : Y t (l t) 0 = 0) : Y' t (l t) 0 ≠ 0 :=
    frobeniusRealDeriv_ne_zero_of_frobeniusReal_eq_zero m t (l t) (by norm_num) h
  rcases mul_eq_zero.mp (hspec t) with hy | hy'
  · filter_upwards [hY'.continuousAt.eventually_ne (hsimple hy)] with g hne
    have hg := (mul_eq_zero.mp (hspec g)).resolve_right hne
    simp [hy, hg]
  · have hne : Y t (l t) 0 ≠ 0 := fun h => hsimple h hy'
    filter_upwards [hY.continuousAt.eventually_ne hne] with g hne'
    have hg' := (mul_eq_zero.mp (hspec g)).resolve_left hne'
    simp [hy', hg']

/-- Differentiating the spectral condition gives a ratio of diagonal Green integrals. -/
theorem hasDerivAt_spheroidalEigenvalue_greenIntegral {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    let l := spheroidalEigenvalue n m γ2
    HasDerivAt (fun t => spheroidalEigenvalue n m t)
      (-frobeniusRealGreenIntegral m (m + 1) γ2 l γ2 l /
        frobeniusRealGreenIntegral m m γ2 l γ2 l) γ2 := by
  let l := spheroidalEigenvalue n m
  let Y := frobeniusSolutionReal m
  let Y' := frobeniusSolutionRealDeriv m
  let G (k : ℕ) (g : ℝ) := frobeniusRealGreenIntegral m k γ2 (l γ2) g (l g)
  have hl : Continuous l := continuous_iff_continuousAt.2
    fun g => (analyticAt_spheroidalEigenvalue hmn g).continuousAt
  have hW := eventually_frobeniusReal_midpoint_wronskian_eq_zero hmn γ2
  have hG (k : ℕ) : Continuous (G k) :=
    (continuous_frobeniusRealGreenIntegral m k γ2 (l γ2)).comp (continuous_id.prodMk hl)
  have hG₀ : 0 < G m γ2 := frobeniusRealGreenIntegral_pos m m γ2 (l γ2)
  change HasDerivAt l (-G (m + 1) γ2 / G m γ2) γ2
  rw [hasDerivAt_iff_tendsto_slope]
  have hR : Tendsto (fun g => -G (m + 1) g / G m g) (𝓝[≠] γ2)
      (𝓝 (-G (m + 1) γ2 / G m γ2)) :=
    (((hG (m + 1)).continuousAt.tendsto.neg).div (hG m).continuousAt.tendsto hG₀.ne').mono_left
      nhdsWithin_le_nhds
  apply hR.congr'
  filter_upwards [hW.filter_mono (nhdsWithin_le_nhds (s := {γ2}ᶜ)), self_mem_nhdsWithin,
    ((hG m).continuousAt.eventually_ne hG₀.ne').filter_mono nhdsWithin_le_nhds] with g hg hne hg₀
  have hg' : g ≠ γ2 := hne
  have he : Y γ2 (l γ2) 0 * Y' g (l g) 0 - Y g (l g) 0 * Y' γ2 (l γ2) 0 =
      (l g - l γ2) * G m g + (g - γ2) * G (m + 1) g :=
    frobeniusReal_green_identity_params m γ2 (l γ2) g (l g)
  rw [hg] at he
  rw [slope_def_field]
  apply (div_eq_div_iff hg₀ (sub_ne_zero.mpr hg')).2
  linear_combination he

/-- The coupling displaces each angular eigenvalue by at most its absolute value. -/
private theorem abs_spheroidalEigenvalue_sub_zero_le {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    |spheroidalEigenvalue n m t - spheroidalEigenvalue n m 0| ≤ |t| := by
  let l := spheroidalEigenvalue n m
  have hd (g : ℝ) := hasDerivAt_spheroidalEigenvalue_greenIntegral hmn g
  have hD (g : ℝ) : ‖deriv l g‖ ≤ 1 := by
    let G (j : ℕ) := frobeniusRealGreenIntegral m j g (l g) g (l g)
    have h₀ : 0 < G m := frobeniusRealGreenIntegral_pos m m g (l g)
    have h₁ : 0 < G (m + 1) := frobeniusRealGreenIntegral_pos m (m + 1) g (l g)
    have hlt : G (m + 1) < G m := frobeniusRealGreenIntegral_succ_lt m m g (l g)
    rw [(hd g).deriv, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (div_pos h₁ h₀),
      div_le_one₀ h₀]
    exact hlt.le
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun g _ => (hd g).differentiableAt) (fun g _ => hD g) (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [l, Real.norm_eq_abs, sub_zero, one_mul] using h

end DLMF.Spheroidal
