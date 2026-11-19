/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.BetaAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import DLMFMathlib.Analysis.Analytic.RealSaddleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The real beta-to-gamma transition coordinate

For a positive shape ratio `μ`, the phase-matching coordinate `Real.betaZeta μ`
is a strictly decreasing bijection from `(0,1)` onto `(0,∞)`. Its two sides are
fixed by the real beta saddle `1/(1+μ)` and gamma saddle `μ`, as in DLMF 8.18.15.
The branchwise logarithmic phase functions prove existence at every positive
coordinate and continuity. Implicit differentiation gives the derivative away
from the common saddle. A normalized analytic matching of the two quadratic
critical phases proves analyticity through the saddle and its prescribed negative
derivative there.

Temme, *Special Functions* (1996), Chapter 11, equations (11.47)–(11.49),
pages 295–296.

## Main results

* `Real.betaZeta_strictAntiOn_bijOn`: strict decrease and the full positive range.
* `Real.continuousAt_betaZeta`: continuity throughout the beta interval.
* `Real.hasDerivAt_betaZeta`: the explicit off-saddle derivative.
* `Real.hasDerivAt_betaZeta_saddle`: the derivative at the removable saddle.
* `Real.analyticAt_betaZeta_saddle`: analyticity of the chosen decreasing branch.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace DLMF.Statistical
namespace Real

/-- The real beta-to-gamma coordinate lies below or above its saddle precisely when
the beta variable lies to the right or left of its own saddle. -/
theorem betaZeta_side_iff {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    (betaZeta μ x < μ ↔ 1 / (1 + μ) < x) ∧
      (μ < betaZeta μ x ↔ x < 1 / (1 + μ)) := by
  by_cases hxs : x = 1 / (1 + μ)
  · simp only [betaZeta, hxs, ite_true, lt_self_iff_false, iff_self, and_self]
  have hsgn := (betaZeta_spec hμ hx hx1).2.2.2 hxs
  rcases div_pos_iff.mp hsgn with h | h
  · constructor <;> constructor <;> intro hh <;> linarith [h.1, h.2]
  · constructor <;> constructor <;> intro hh <;> linarith [h.1, h.2]

/-- The real beta-to-gamma transition coordinate is strictly decreasing on `(0,1)`
for each positive shape ratio. -/
theorem strictAntiOn_betaZeta {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (betaZeta μ) (Ioo 0 1) := by
  intro u hu v hv huv
  let m := 1 / (1 + μ)
  have hsu := betaZeta_spec hμ hu.1 hu.2
  have hsv := betaZeta_spec hμ hv.1 hv.2
  have hsignu := betaZeta_side_iff hμ hu.1 hu.2
  have hsignv := betaZeta_side_iff hμ hv.1 hv.2
  by_cases hvleft : v ≤ m
  · have huleft : u < m := huv.trans_le hvleft
    have hzu : μ < betaZeta μ u := hsignu.2.mpr huleft
    have hzv : μ ≤ betaZeta μ v := le_of_not_gt fun h => not_lt_of_ge hvleft (hsignv.1.mp h)
    have hR := IncompleteBetaUniform.betaR_strictMonoOn hμ ⟨hu.1, huleft.le⟩
      ⟨hv.1, hvleft⟩ huv
    dsimp only at hR
    rw [← hsu.2.1, ← hsv.2.1] at hR
    by_contra! h
    have hc := (IncompleteBetaUniform.betaPhi_strictAntiOn hμ).antitoneOn
      hzu.le hzv h
    exact (not_le_of_gt hR) hc
  have hvright : m < v := lt_of_not_ge hvleft
  have hzv : betaZeta μ v < μ := hsignv.1.mpr hvright
  by_cases huright : m ≤ u
  · have hzu : betaZeta μ u ≤ μ := le_of_not_gt fun h => not_lt_of_ge huright (hsignu.2.mp h)
    have hR := IncompleteBetaUniform.betaR_strictAntiOn hμ ⟨huright, hu.2⟩
      ⟨hvright.le, hv.2⟩ huv
    dsimp only at hR
    rw [← hsu.2.1, ← hsv.2.1] at hR
    exact (IncompleteBetaUniform.betaPhi_strictMonoOn μ).lt_iff_lt ⟨hsv.1, hzv.le⟩
      ⟨hsu.1, hzu⟩ |>.mp hR
  have hzu : μ < betaZeta μ u := hsignu.2.mpr (lt_of_not_ge huright)
  exact hzv.trans hzu

/-- Every real level below the maximum beta log phase is attained strictly to the
left of its interior saddle, for a positive shape ratio. -/
theorem exists_betaPhase_eq_left {μ y : ℝ} (hμ : 0 < μ) (hy : y < μ * Real.log μ - μ) :
    ∃ x ∈ Ioo (0 : ℝ) (1 / (1 + μ)),
      Real.log x + μ * Real.log (1 - x) + (1 + μ) * Real.log (1 + μ) - μ = y := by
  let m := 1 / (1 + μ)
  let C := (1 + μ) * Real.log (1 + μ) - μ
  let T := |Real.log m + C - y| + 1
  let a := m * Real.exp (-T)
  let R : ℝ → ℝ := fun x => Real.log x + μ * Real.log (1 - x) + C
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have ha : 0 < a := mul_pos hm (Real.exp_pos _)
  have ham : a < m := by
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
    simpa only [a, mul_one] using mul_lt_mul_of_pos_left he hm
  have ha1 : a < 1 := ham.trans hm1
  have hla : Real.log a = Real.log m - T := by
    rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]
  have hRa : R a < y := by
    have hl : Real.log (1 - a) ≤ 0 := Real.log_nonpos (by linarith [ha1]) (by linarith [ha])
    have hb : Real.log m + C - y ≤ |Real.log m + C - y| := le_abs_self _
    dsimp only [R]
    rw [hla]
    dsimp only [T] at *
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ.le hl]
  have hRm : R m = μ * Real.log μ - μ := by
    simpa only [R, C, m, add_sub_assoc] using IncompleteBetaUniform.betaR_turning hμ
  have hc : ContinuousOn R (Icc a m) := by
    intro x hx
    convert (IncompleteBetaUniform.betaR_continuousAt (μ := μ) (ha.trans_le hx.1)
      (hx.2.trans_lt hm1)).continuousWithinAt using 1
    funext z
    dsimp only [R, C]
    ring
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc ham.le hc
    (show y ∈ Icc (R a) (R m) from ⟨hRa.le, by rw [hRm]; exact hy.le⟩)
  have hxm : x < m := by
    by_contra! h
    have he : x = m := le_antisymm hx.2 h
    rw [he, hRm] at hxy
    exact hy.ne hxy.symm
  exact ⟨x, ⟨ha.trans_le hx.1, hxm⟩, by simpa only [R, C, add_sub_assoc] using hxy⟩

/-- Every real level below the maximum beta log phase is attained strictly to the
right of its interior saddle, for a positive shape ratio. -/
theorem exists_betaPhase_eq_right {μ y : ℝ} (hμ : 0 < μ) (hy : y < μ * Real.log μ - μ) :
    ∃ x ∈ Ioo (1 / (1 + μ)) (1 : ℝ),
      Real.log x + μ * Real.log (1 - x) + (1 + μ) * Real.log (1 + μ) - μ = y := by
  let m := 1 / (1 + μ)
  let C := (1 + μ) * Real.log (1 + μ) - μ
  let T := |μ * Real.log (1 - m) + C - y| / μ + 1
  let a := 1 - (1 - m) * Real.exp (-T)
  let R : ℝ → ℝ := fun x => Real.log x + μ * Real.log (1 - x) + C
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hT : 0 < T := by dsimp only [T]; positivity
  have ha1 : a < 1 := by dsimp only [a]; linarith [mul_pos (sub_pos.mpr hm1) (Real.exp_pos (-T))]
  have hma : m < a := by
    have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hT)
    have hh := mul_lt_mul_of_pos_left he (sub_pos.mpr hm1)
    dsimp only [a]
    linarith
  have ha : 0 < a := hm.trans hma
  have hla : Real.log (1 - a) = Real.log (1 - m) - T := by
    rw [show 1 - a = (1 - m) * Real.exp (-T) by dsimp only [a]; ring,
      Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hRa : R a < y := by
    have hl : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1.le
    have hb : μ * Real.log (1 - m) + C - y ≤ |μ * Real.log (1 - m) + C - y| := le_abs_self _
    have hTμ : μ * T = |μ * Real.log (1 - m) + C - y| + μ := by
      dsimp only [T]
      field_simp
    dsimp only [R]
    rw [hla]
    nlinarith
  have hRm : R m = μ * Real.log μ - μ := by
    simpa only [R, C, m, add_sub_assoc] using IncompleteBetaUniform.betaR_turning hμ
  have hc : ContinuousOn R (Icc m a) := by
    intro x hx
    convert (IncompleteBetaUniform.betaR_continuousAt (μ := μ) (hm.trans_le hx.1)
      (hx.2.trans_lt ha1)).continuousWithinAt using 1
    funext z
    dsimp only [R, C]
    ring
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hma.le hc
    (show y ∈ Icc (R a) (R m) from ⟨hRa.le, by rw [hRm]; exact hy.le⟩)
  have hmx : m < x := by
    by_contra! h
    have he : x = m := le_antisymm h hx.1
    rw [he, hRm] at hxy
    exact hy.ne hxy.symm
  exact ⟨x, ⟨hmx, hx.2.trans_lt ha1⟩, by simpa only [R, C, add_sub_assoc] using hxy⟩

end Real

open DLMF.Statistical.Real

/-- The real phase coordinate decreases bijectively from `(0,1)` onto `(0,∞)`.
Temme (11.47)–(11.49), synopsis TEM-11-15. -/
theorem Real.betaZeta_strictAntiOn_bijOn {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (Real.betaZeta μ) (Ioo 0 1) ∧
      BijOn (Real.betaZeta μ) (Ioo 0 1) (Ioi 0) := by
  have hanti := strictAntiOn_betaZeta hμ
  refine ⟨hanti, ⟨fun x hx => (betaZeta_spec hμ hx.1 hx.2).1, hanti.injOn, ?_⟩⟩
  intro ζ hζ
  have hm : 0 < 1 / (1 + μ) := by positivity
  have hm1 : 1 / (1 + μ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rcases lt_trichotomy ζ μ with hlt | heq | hgt
  · have hφ := IncompleteBetaUniform.betaPhi_strictMonoOn μ
      (show ζ ∈ Ioc 0 μ from ⟨hζ, hlt.le⟩) ⟨hμ, le_rfl⟩ hlt
    obtain ⟨x, hx, hR⟩ := exists_betaPhase_eq_right hμ hφ
    have hx0 := hm.trans hx.1
    have hz := betaZeta_spec hμ hx0 hx.2
    have hzμ := (betaZeta_side_iff hμ hx0 hx.2).1.mpr hx.1
    have hzφ : μ * Real.log (betaZeta μ x) - betaZeta μ x = μ * Real.log ζ - ζ :=
      hz.2.1.trans hR
    have hzx := (IncompleteBetaUniform.betaPhi_strictMonoOn μ).injOn
      ⟨hz.1, hzμ.le⟩ ⟨hζ, hlt.le⟩ hzφ
    exact ⟨x, ⟨hx0, hx.2⟩, hzx⟩
  · exact ⟨1 / (1 + μ), ⟨hm, hm1⟩, by simp [betaZeta, heq]⟩
  · have hφ := IncompleteBetaUniform.betaPhi_strictAntiOn hμ
      (show μ ∈ Ici μ from le_rfl) (show ζ ∈ Ici μ from hgt.le) hgt
    obtain ⟨x, hx, hR⟩ := exists_betaPhase_eq_left hμ hφ
    have hx1 := hx.2.trans hm1
    have hz := betaZeta_spec hμ hx.1 hx1
    have hzμ := (betaZeta_side_iff hμ hx.1 hx1).2.mpr hx.2
    have hzφ : μ * Real.log (betaZeta μ x) - betaZeta μ x = μ * Real.log ζ - ζ :=
      hz.2.1.trans hR
    have hzx := (IncompleteBetaUniform.betaPhi_strictAntiOn hμ).injOn hzμ.le hgt.le hzφ
    exact ⟨x, ⟨hx.1, hx1⟩, hzx⟩

namespace Real

/-- The real beta-to-gamma transition coordinate is continuous at every interior
beta argument for a positive shape ratio. -/
theorem continuousAt_betaZeta {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hx1 : x < 1) :
    ContinuousAt (betaZeta μ) x := by
  have hb := (betaZeta_strictAntiOn_bijOn hμ).2
  have hi : betaZeta μ '' Ioo 0 1 = Ioi 0 := hb.image_eq
  have hm := (strictAntiOn_betaZeta hμ).dual_left
  have hc := hm.continuousAt_of_image_mem_nhds
    (isOpen_Ioo.mem_nhds (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx, hx1⟩))
    (show (betaZeta μ) '' Ioo 0 1 ∈ 𝓝 (betaZeta μ x) by
      rw [hi]
      exact isOpen_Ioi.mem_nhds ((betaZeta_spec hμ hx hx1).1))
  exact hc

end Real

/-- The derivative away from the saddle follows the explicit phase equation.
Temme (11.49), synopsis TEM-11-15. -/
theorem Real.hasDerivAt_betaZeta {μ x : ℝ} (hμ : 0 < μ)
    (hx : 0 < x) (hx1 : x < 1) (hxs : x ≠ 1 / (1 + μ)) :
    HasDerivAt (Real.betaZeta μ)
      (((1 + μ) * x - 1) * Real.betaZeta μ x /
        (x * (1 - x) * (Real.betaZeta μ x - μ))) x := by
  have hs := betaZeta_spec hμ hx hx1
  have hζ : betaZeta μ x ≠ 0 := hs.1.ne'
  have hζμ : betaZeta μ x - μ ≠ 0 := by
    have h := hs.2.2.2 hxs
    exact (div_pos_iff.mp h).elim (fun h => h.1.ne') (fun h => h.1.ne)
  have hf : HasDerivAt (fun t : ℝ => μ * Real.log t - t)
      (μ * (betaZeta μ x)⁻¹ - 1) (betaZeta μ x) :=
    ((Real.hasDerivAt_log hζ).const_mul μ).sub (hasDerivAt_id _)
  have hf0 : μ * (betaZeta μ x)⁻¹ - 1 ≠ 0 := by
    intro h
    have he : μ = betaZeta μ x := by
      have he : μ * (betaZeta μ x)⁻¹ = 1 := by linarith
      exact (mul_inv_eq_one₀ hζ).mp he
    exact hζμ (sub_eq_zero.mpr he.symm)
  have he : (fun t : ℝ => μ * Real.log t - t) ∘ betaZeta μ =ᶠ[𝓝 x]
      (fun t : ℝ => Real.log t + μ * Real.log (1 - t) + (1 + μ) * Real.log (1 + μ) - μ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx, hx1⟩)] with t ht
    exact (betaZeta_spec hμ ht.1 ht.2).2.1
  have hd := HasDerivAt.of_comp_left (continuousAt_betaZeta hμ hx hx1) hf
    (IncompleteBetaUniform.betaR_hasDerivAt hx hx1) hf0 he
  convert hd using 1
  field_simp [hζμ, hζ, sub_ne_zero.mpr (sub_ne_zero.mp hζμ).symm,
    hx.ne', (sub_pos.mpr hx1).ne']
  ring

namespace Real
namespace BetaGammaTransition

/-- The real logarithmic Gamma phase has zero first derivative and curvature `-1/μ`
at its positive saddle. -/
theorem gammaPhase_derivatives {μ : ℝ} (hμ : 0 < μ) :
    deriv (fun t : ℝ => μ * _root_.Real.log t - t) μ = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => μ * _root_.Real.log t - t) μ = -1 / μ := by
  let F : ℝ → ℝ := fun t => μ * _root_.Real.log t - t
  have hd {t : ℝ} (ht : t ≠ 0) : HasDerivAt F (μ * t⁻¹ - 1) t :=
    ((_root_.Real.hasDerivAt_log ht).const_mul μ).sub (hasDerivAt_id t)
  have hd0 : deriv F μ = 0 := by rw [(hd hμ.ne').deriv, mul_inv_cancel₀ hμ.ne', sub_self]
  have he : deriv F =ᶠ[𝓝 μ] (fun t => μ * t⁻¹ - 1) := by
    filter_upwards [eventually_ne_nhds hμ.ne'] with t ht
    exact (hd ht).deriv
  refine ⟨hd0, ?_⟩
  change iteratedDeriv 2 F μ = -1 / μ
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have h := (((hasDerivAt_id μ).inv hμ.ne').const_mul μ).sub_const 1
  simp only [Pi.inv_def, id_eq] at h
  rw [h.deriv]
  field_simp [hμ.ne']

/-- The real beta log phase has zero first derivative and curvature
`-(1+μ)^3/μ` at its interior saddle. -/
theorem betaPhase_derivatives {μ : ℝ} (hμ : 0 < μ) :
    let m := 1 / (1 + μ)
    let R := fun t : ℝ => _root_.Real.log t + μ * _root_.Real.log (1 - t) +
      (1 + μ) * _root_.Real.log (1 + μ) - μ
    deriv R m = 0 ∧ iteratedDeriv 2 R m = -(1 + μ) ^ 3 / μ := by
  let m := 1 / (1 + μ)
  let R := fun t : ℝ => _root_.Real.log t + μ * _root_.Real.log (1 - t) +
    (1 + μ) * _root_.Real.log (1 + μ) - μ
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hμ1 : 1 + μ ≠ 0 := by linarith
  have hd0 : deriv R m = 0 := by
    rw [(IncompleteBetaUniform.betaR_hasDerivAt (μ := μ) hm hm1).deriv]
    dsimp only [m]
    field_simp [hμ.ne', hμ1]
    ring
  have he : deriv R =ᶠ[𝓝 m] (fun t => t⁻¹ - μ * (1 - t)⁻¹) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show m ∈ Ioo (0 : ℝ) 1 from ⟨hm, hm1⟩)] with t ht
    exact (IncompleteBetaUniform.betaR_hasDerivAt (μ := μ) ht.1 ht.2).deriv
  refine ⟨hd0, ?_⟩
  change iteratedDeriv 2 R m = -(1 + μ) ^ 3 / μ
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have h := ((hasDerivAt_id m).inv hm.ne').sub
    ((((hasDerivAt_id m).const_sub 1).inv (sub_pos.mpr hm1).ne').const_mul μ)
  simp only [Pi.sub_def, Pi.inv_def, id_eq] at h
  rw [h.deriv]
  dsimp only [m]
  field_simp [hμ.ne', hμ1]
  ring

/-- The beta and Gamma log phases admit a real analytic local matching map with
the negative derivative `-(1+μ)^(3/2)` and value `μ` at the beta saddle. -/
theorem exists_analytic_phase_map {μ : ℝ} (hμ : 0 < μ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (1 / (1 + μ)) ∧ g (1 / (1 + μ)) = μ ∧
      HasDerivAt g (-((1 + μ) ^ (3 / 2 : ℝ))) (1 / (1 + μ)) ∧
      ∀ᶠ x in 𝓝 (1 / (1 + μ)),
        μ * _root_.Real.log (g x) - g x = _root_.Real.log x +
          μ * _root_.Real.log (1 - x) + (1 + μ) * _root_.Real.log (1 + μ) - μ := by
  let m := 1 / (1 + μ)
  let F := fun t : ℝ => μ * _root_.Real.log t - t
  let R := fun t : ℝ => _root_.Real.log t + μ * _root_.Real.log (1 - t) +
    (1 + μ) * _root_.Real.log (1 + μ) - μ
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  have hμ1 : 0 < 1 + μ := by linarith
  have hF : AnalyticAt ℝ F μ := by dsimp only [F]; fun_prop
  have hR : AnalyticAt ℝ R m := by
    dsimp only [R]
    fun_prop (disch := positivity)
  have hfd := gammaPhase_derivatives hμ
  have hrd := betaPhase_derivatives hμ
  have hd2 : (-((1 + μ) ^ (3 / 2 : ℝ))) ^ 2 = (1 + μ) ^ 3 := by
    rw [neg_sq, ← _root_.Real.rpow_mul_natCast hμ1.le]
    norm_num
  obtain ⟨g, hg, hg0, hgd, he⟩ := _root_.Real.exists_analytic_saddle_map hF hR hfd.1 hrd.1
    (by rw [hfd.2]; exact div_ne_zero (by norm_num) hμ.ne')
    (neg_ne_zero.mpr (_root_.Real.rpow_pos_of_pos hμ1 _).ne')
    (by rw [hfd.2, hrd.2, hd2]; ring)
  refine ⟨g, hg, hg0, hgd, ?_⟩
  have hcenter : R m = F μ := IncompleteBetaUniform.betaR_turning hμ
  filter_upwards [he] with x hx
  dsimp only [F, R] at *
  linarith

/-- The chosen real beta-to-gamma coordinate is analytic at the common saddle and
has derivative `-(1+μ)^(3/2)`. Its side condition selects the decreasing analytic germ. -/
theorem betaZeta_saddle_regularity {μ : ℝ} (hμ : 0 < μ) :
    AnalyticAt ℝ (betaZeta μ) (1 / (1 + μ)) ∧
      HasDerivAt (betaZeta μ) (-((1 + μ) ^ (3 / 2 : ℝ))) (1 / (1 + μ)) := by
  let m := 1 / (1 + μ)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm1 : m < 1 := by dsimp only [m]; rw [div_lt_one (by linarith)]; linarith
  obtain ⟨g, hg, hg0, hgd, he⟩ := exists_analytic_phase_map hμ
  have hdneg : -((1 + μ) ^ (3 / 2 : ℝ)) < 0 :=
    neg_neg_of_pos (_root_.Real.rpow_pos_of_pos (by linarith) _)
  have hslope : ∀ᶠ x in 𝓝[≠] m, (g x - μ) / (x - m) < 0 := by
    simpa only [slope_def_field, hg0] using
      hgd.tendsto_slope.eventually (eventually_lt_nhds hdneg)
  have hpos : ∀ᶠ x in 𝓝 m, 0 < g x := by
    have hc : ContinuousAt g m := hg.continuousAt
    have hh : g m ∈ Ioi (0 : ℝ) := by
      change 0 < g (1 / (1 + μ))
      rw [hg0]
      exact hμ
    exact hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hh)
  have heq : betaZeta μ =ᶠ[𝓝 m] g := by
    filter_upwards [he, hpos, eventually_nhdsWithin_iff.mp hslope,
      isOpen_Ioo.mem_nhds (show m ∈ Ioo (0 : ℝ) 1 from ⟨hm, hm1⟩)] with x hphase hgpos hsl hx
    by_cases hxm : x = m
    · rw [hxm]
      dsimp only [m]
      rw [hg0]
      simp only [betaZeta, ite_true]
    have hsl' : (g x - μ) / (x - m) < 0 := hsl hxm
    have hs := betaZeta_spec hμ hx.1 hx.2
    have hφ : μ * _root_.Real.log (betaZeta μ x) - betaZeta μ x =
        μ * _root_.Real.log (g x) - g x := hs.2.1.trans hphase.symm
    rcases lt_or_gt_of_ne hxm with hleft | hright
    · have hβ : μ < betaZeta μ x := (betaZeta_side_iff hμ hx.1 hx.2).2.mpr hleft
      have hgμ : μ < g x := by
        rcases div_neg_iff.mp hsl' with hh | hh
        · linarith [hh.2]
        · linarith [hh.1]
      exact (IncompleteBetaUniform.betaPhi_strictAntiOn hμ).injOn hβ.le hgμ.le hφ
    · have hβ : betaZeta μ x < μ := (betaZeta_side_iff hμ hx.1 hx.2).1.mpr hright
      have hgμ : g x < μ := by
        rcases div_neg_iff.mp hsl' with hh | hh
        · linarith [hh.1]
        · linarith [hh.2]
      exact (IncompleteBetaUniform.betaPhi_strictMonoOn μ).injOn
        ⟨hs.1, hβ.le⟩ ⟨hgpos, hgμ.le⟩ hφ
  exact ⟨hg.congr heq.symm, hgd.congr_of_eventuallyEq heq⟩

end BetaGammaTransition

/-- The real beta-to-gamma coordinate is analytic through its removable saddle
for every positive shape ratio. -/
theorem analyticAt_betaZeta_saddle {μ : ℝ} (hμ : 0 < μ) :
    AnalyticAt ℝ (betaZeta μ) (1 / (1 + μ)) :=
  (BetaGammaTransition.betaZeta_saddle_regularity hμ).1

end Real

/-- The derivative at the removable real saddle has the stated negative value.
Temme (11.49), synopsis TEM-11-15. -/
theorem Real.hasDerivAt_betaZeta_saddle {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (Real.betaZeta μ) (-((1 + μ) ^ (3 / 2 : ℝ))) (1 / (1 + μ)) := by
  exact (Real.BetaGammaTransition.betaZeta_saddle_regularity hμ).2

end DLMF.Statistical
