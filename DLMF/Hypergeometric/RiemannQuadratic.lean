/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Riemann
import DLMFMathlib.Analysis.ODE.BallInitialValue
import DLMF.Hypergeometric.FurtherTransformations.Cubic
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness

/-!
# The quadratic pullback of Riemann's equation

Andrews, Askey and Roy, *Special Functions*, Theorem 3.9.1. The substitution
x=t² followed by u=(1+t)/2 places the two finite singularities at u=0,1.
Local inverse branches avoid u=1/2, where x=0 is a branch value. The second-order
chain rule scales the normalized operator by the square of the map derivative.

## Main results

* `riemannNormalOperator_quadratic_iff`: equivalence of the two differential equations.
* `exists_linearMap_bijOn_riemannNormalSolutions_quadratic`: equivalence of the
  zero-extended solution spaces for an analytic square-root branch.
* `exists_analytic_quadratic_pullback`: extension through the ordinary point `u=1/2`
  from the half-disc selecting the principal sheet.
-/

public section

open Filter
open scoped Classical Topology

namespace DLMF.Hypergeometric

/-- The quadratic operator pullback holds for arbitrary displayed exponents. Its interpretation
as a Riemann solution equation imposes the Fuchs sum condition separately. -/
theorem riemannNormalOperator_quadratic_iff' (b₁ b₂ c₁ c₂ : ℂ)
    (f : ℂ → ℂ) {u : ℂ} (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) (humid : u ≠ 1 / 2)
    (hf : ContDiffAt ℂ 2 f ((2 * u - 1) ^ 2)) :
    riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f ((2 * u - 1) ^ 2) = 0 ↔
      riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂)
        (fun v : ℂ => f ((2 * v - 1) ^ 2)) u = 0 := by
  let T (v : ℂ) := (2 * v - 1) ^ 2
  have hA : AnalyticAt ℂ T u := by dsimp only [T]; fun_prop
  have hT' (v : ℂ) : HasDerivAt T (4 * (2 * v - 1)) v := by
    apply ((((hasDerivAt_id v).const_mul 2).sub_const 1).pow 2).congr_deriv
    simp only [id_eq, mul_one, Nat.cast_ofNat]
    ring
  have hT'' : HasDerivAt (deriv T) 8 u := by
    rw [show deriv T = fun v => 4 * (2 * v - 1) from funext fun v => (hT' v).deriv]
    convert (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul 4 using 1 <;> norm_num
  have hfa : AnalyticAt ℂ f (T u) := analyticAt_of_contDiffAt_two hf
  have h1 := (hfa.differentiableAt.hasDerivAt.comp u (hT' u)).deriv
  have h2 := deriv_deriv_comp hA hfa
  rw [(hT' u).deriv, hT''.deriv] at h2
  simp only [Function.comp_def] at h1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h2
  have hu : 2 * u - 1 ≠ 0 := by
    intro he
    exact humid (by linear_combination he / 2)
  have hu1' := sub_ne_zero.mpr hu₁
  have h1u := sub_ne_zero.mpr (Ne.symm hu₁)
  have hscale :
      riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂) (fun v => f (T v)) u =
        (4 * (2 * u - 1)) ^ 2 * riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f (T u) := by
    simp only [riemannNormalOperator, iteratedDeriv_succ, iteratedDeriv_zero]
    rw [h1, h2]
    have eT0 : T u = (2 * u - 1) ^ 2 := rfl
    have eT1 : T u - 1 = 4 * u * (u - 1) := by rw [eT0]; ring
    have e1T : 1 - T u = 4 * u * (1 - u) := by rw [eT0]; ring
    rw [eT1, e1T]
    generalize f (T u) = F0
    generalize deriv f (T u) = F1
    generalize deriv (deriv f) (T u) = F2
    rw [eT0]
    field_simp [hu₀, hu1', h1u, hu]
    ring
  -- Fold the polynomial map to use the computed operator scaling.
  change _ = 0 ↔ riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂)
    (fun v => f (T v)) u = 0
  rw [hscale, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero (by norm_num) hu))]

/-- Quadratic pullback identifies the two local Riemann solution equations.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.9.1. The exponent 1/2 at the branch value becomes
ordinary,
while the exponents at infinity double. The Fuchs relation `_hfuchs` is AAR's hypothesis; the
identity holds without it (`riemannNormalOperator_quadratic_iff'`). -/
-- `_hfuchs` is the Fuchs relation stated in AAR Theorem 3.9.1; the proof does not need it.
theorem riemannNormalOperator_quadratic_iff (b₁ b₂ c₁ c₂ : ℂ)
    (_hfuchs : 1 / 2 + c₁ + c₂ + b₁ + b₂ = 1)
    (f : ℂ → ℂ) {u : ℂ} (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) (humid : u ≠ 1 / 2)
    (hf : ContDiffAt ℂ 2 f ((2 * u - 1) ^ 2)) :
    riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f ((2 * u - 1) ^ 2) = 0 ↔
      riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂)
        (fun v : ℂ => f ((2 * v - 1) ^ 2)) u = 0 :=
  riemannNormalOperator_quadratic_iff' b₁ b₂ c₁ c₂ f hu₀ hu₁ humid hf

/-- The coefficients of the transformed equation are analytic at the former branch point.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.9.1. -/
theorem analyticAt_riemannQuadratic_coefficients (b₁ b₂ c₁ c₂ : ℂ) :
    AnalyticAt ℂ (fun u : ℂ =>
      (1 - b₁ - b₂) / u + (1 - b₁ - b₂) / (u - 1)) (1 / 2) ∧
    AnalyticAt ℂ (fun u : ℂ =>
      (b₁ * b₂ / u + b₁ * b₂ / (1 - u) - (2 * c₁) * (2 * c₂)) /
        (u * (1 - u))) (1 / 2) := by
  constructor <;> fun_prop (disch := norm_num)

/-- Evaluation of the normalized operator depends only on the solution germ. -/
private theorem riemannNormalOperator_congr_germ (a₁ a₂ b₁ b₂ c₁ c₂ : ℂ)
    {f g : ℂ → ℂ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    riemannNormalOperator a₁ a₂ b₁ b₂ c₁ c₂ f u =
      riemannNormalOperator a₁ a₂ b₁ b₂ c₁ c₂ g u := by
  simp only [riemannNormalOperator, h.iteratedDeriv_eq 2, h.deriv_eq, h.eq_of_nhds]

/-- A chosen analytic square-root branch gives a linear equivalence of the two local
Riemann solution spaces. Andrews–Askey–Roy, *Special Functions*, Theorem 3.9.1,
pp. 160–162. The map is the actual quadratic pullback;
zero extension outside the open domains removes irrelevant function values. -/
theorem exists_linearMap_bijOn_riemannNormalSolutions_quadratic
    (b₁ b₂ c₁ c₂ : ℂ) (hfuchs : 1 / 2 + c₁ + c₂ + b₁ + b₂ = 1)
    (V : Set ℂ) (hV : IsOpen V) (hregular : ∀ z ∈ V, z ≠ 0 ∧ z ≠ 1)
    (σ : ℂ → ℂ) (hσ : AnalyticOnNhd ℂ σ V) (hsquare : ∀ z ∈ V, σ z ^ 2 = z) :
    let U := (fun z : ℂ => (1 + σ z) / 2) '' V
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ),
      (∀ f u, L f u = U.indicator (fun v => f ((2 * v - 1) ^ 2)) u) ∧
      Set.BijOn L
        {f | ContDiffOn ℂ 2 f V ∧
          (∀ z ∈ V, riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f z = 0) ∧
          ∀ z, z ∉ V → f z = 0}
        {g | ContDiffOn ℂ 2 g U ∧
          (∀ u ∈ U, riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂) g u = 0) ∧
          ∀ u, u ∉ U → g u = 0} := by
  let S (z : ℂ) := (1 + σ z) / 2
  let T (u : ℂ) := (2 * u - 1) ^ 2
  let U := S '' V
  have hS : AnalyticOnNhd ℂ S V := by
    intro z hz
    exact (analyticAt_const.fun_add (hσ z hz)).div_const
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hTd : ContDiff ℂ 2 T := by dsimp only [T]; fun_prop
  have hTS (z : ℂ) (hz : z ∈ V) : T (S z) = z := by
    dsimp only [T, S]
    rw [show 2 * ((1 + σ z) / 2) - 1 = σ z by ring, hsquare z hz]
  have hTU : Set.MapsTo T U V := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hTS z hz]
  have hST (u : ℂ) (hu : u ∈ U) : S (T u) = u := by
    rcases hu with ⟨z, hz, rfl⟩
    rw [hTS z hz]
  have hregularU (u : ℂ) (hu : u ∈ U) : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 1 / 2 := by
    have hv := hregular (T u) (hTU hu)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hv.2 (by rw [h]; norm_num [T])
    · intro h
      exact hv.2 (by rw [h]; norm_num [T])
    · intro h
      exact hv.1 (by rw [h]; norm_num [T])
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hv : T u ∈ V := hTU hu
    have hS' : ContinuousAt (fun v => S (T v) - v) u :=
      ((hS (T u) hv).continuousAt.comp hT.continuousAt).sub continuousAt_id
    have hbound : ContinuousAt (fun v : ℂ => ‖2 * v - 1‖) u := by fun_prop
    have hpos : ‖S (T u) - u‖ < ‖2 * u - 1‖ := by
      rw [hST u hu, sub_self, norm_zero, norm_pos_iff]
      exact fun h => (hregularU u hu).2.2 (by linear_combination h / 2)
    filter_upwards [hT.continuousAt.eventually_mem (hV.mem_nhds hv),
      hS'.norm.eventually_lt hbound hpos] with v hv hlt
    have hs := hTS (T v) hv
    change (2 * S (T v) - 1) ^ 2 = (2 * v - 1) ^ 2 at hs
    have he : (S (T v) - v) * (S (T v) + v - 1) = 0 := by linear_combination hs / 4
    rcases mul_eq_zero.mp he with h | h
    · exact ⟨T v, hv, sub_eq_zero.mp h⟩
    · have hh : S (T v) - v = -(2 * v - 1) := by linear_combination h
      rw [hh, norm_neg] at hlt
      exact (lt_irrefl _ hlt).elim
  let L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f => U.indicator (f ∘ T)
      map_add' := fun f g => by
        ext u
        by_cases hu : u ∈ U <;> simp [Set.indicator, hu]
      map_smul' := fun c f => by
        ext u
        by_cases hu : u ∈ U <;> simp [Set.indicator, hu] }
  have hL (f : ℂ → ℂ) (u : ℂ) : L f u = U.indicator (f ∘ T) u := rfl
  have germ (f : ℂ → ℂ) (u : ℂ) (hu : u ∈ U) : L f =ᶠ[𝓝 u] f ∘ T := by
    filter_upwards [hU.mem_nhds hu] with v hv using by rw [hL, Set.indicator_of_mem hv]
  have hiff (f : ℂ → ℂ) (hf : ContDiffOn ℂ 2 f V) (u : ℂ) (hu : u ∈ U) :
      riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f (T u) = 0 ↔
        riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂) (L f) u = 0 := by
    obtain ⟨hu₀, hu₁, hum⟩ := hregularU u hu
    rw [riemannNormalOperator_congr_germ _ _ _ _ _ _ (germ f u hu)]
    exact riemannNormalOperator_quadratic_iff b₁ b₂ c₁ c₂ hfuchs f hu₀ hu₁ hum
      ((hf (T u) (hTU hu)).contDiffAt (hV.mem_nhds (hTU hu)))
  change ∃ L : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ), _
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · rintro f ⟨hf, hfEq, _⟩
    refine ⟨(hf.comp hTd.contDiffOn hTU).congr (fun u hu => ?_), ?_, ?_⟩
    · exact (germ f u hu).eq_of_nhds
    · intro u hu
      exact (hiff f hf u hu).mp (hfEq (T u) (hTU hu))
    · intro u hu
      rw [hL, Set.indicator_of_notMem hu]
  · rintro f ⟨_, _, hf⟩ g ⟨_, _, hg⟩ he
    funext z
    by_cases hz : z ∈ V
    · have hu : S z ∈ U := ⟨z, hz, rfl⟩
      simpa only [hL, Set.indicator_of_mem hu, Function.comp_apply, hTS z hz] using
        congrFun he (S z)
    · rw [hf z hz, hg z hz]
  · rintro g ⟨hg, hgEq, hg0⟩
    let f := V.indicator (g ∘ S)
    have hSV : Set.MapsTo S V U := fun z hz => ⟨z, hz, rfl⟩
    have hf (z : ℂ) (hz : z ∈ V) : f z = g (S z) :=
      Set.indicator_of_mem hz _
    have hfd : ContDiffOn ℂ 2 f V :=
      (hg.comp (fun z hz => (hS z hz).contDiffAt.contDiffWithinAt) hSV).congr hf
    have he : L f = g := by
      funext u
      by_cases hu : u ∈ U
      · rw [hL, Set.indicator_of_mem hu, Function.comp_apply, hf _ (hTU hu), hST u hu]
      · rw [hL, Set.indicator_of_notMem hu, hg0 u hu]
    refine ⟨f, ⟨hfd, ?_, fun z hz => Set.indicator_of_notMem hz _⟩, he⟩
    intro z hz
    have hz' := hSV hz
    rw [← hTS z hz]
    exact (hiff f hfd (S z) hz').mpr (he.symm ▸ hgEq _ hz')

/-- Every local solution at the exponent pair `0,1/2` pulls back to an analytic solution
through the former quadratic branch point. Andrews–Askey–Roy, *Special Functions*,
Theorem 3.9.1, pp. 160–162. The positive-real-part
half-neighborhood chooses the principal square-root sheet before continuation. -/
theorem exists_analytic_quadratic_pullback (b₁ b₂ c₁ c₂ : ℂ)
    (hfuchs : 1 / 2 + c₁ + c₂ + b₁ + b₂ = 1)
    {r : ℝ} (hr : 0 < r) (hrone : r < 1) (f : ℂ → ℂ)
    (hf : ContDiffOn ℂ 2 f (Metric.ball 0 r ∩ Complex.slitPlane))
    (heq : ∀ z ∈ Metric.ball 0 r ∩ Complex.slitPlane,
      riemannNormalOperator 0 (1 / 2) b₁ b₂ c₁ c₂ f z = 0) :
    ∃ ε > 0, ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball (1 / 2) ε) ∧
      (∀ u ∈ Metric.ball (1 / 2) ε, 0 < (2 * u - 1).re →
        G u = f ((2 * u - 1) ^ 2)) ∧
      ∀ u ∈ Metric.ball (1 / 2) ε,
        riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂) G u = 0 := by
  let ε := r / 4
  let B := Metric.ball (1 / 2 : ℂ) ε
  let H : Set ℂ := {u | 1 / 2 < u.re}
  let U := B ∩ H
  let V := Metric.ball (0 : ℂ) r ∩ Complex.slitPlane
  let T (u : ℂ) := (2 * u - 1) ^ 2
  let g := f ∘ T
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hUc : IsPreconnected U :=
    ((convex_ball _ _).inter (convex_halfSpace_re_gt _)).isPreconnected
  have hV : IsOpen V := Metric.isOpen_ball.inter Complex.isOpen_slitPlane
  have hT (u : ℂ) : AnalyticAt ℂ T u := by dsimp only [T]; fun_prop
  have hnorm (u : ℂ) (hu : u ∈ B) : ‖T u‖ < r := by
    have hu' : ‖u - 1 / 2‖ < r / 4 := by simpa only [B, ε, Metric.mem_ball, dist_eq_norm] using hu
    have hscale : ‖2 * u - 1‖ < r / 2 := by
      rw [show 2 * u - 1 = 2 * (u - 1 / 2) by ring, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    dsimp only [T]
    rw [norm_pow]
    refine (pow_lt_pow_left₀ hscale (norm_nonneg _) two_ne_zero).trans ?_
    nlinarith [mul_pos hr (sub_pos.mpr hrone)]
  have hreg (u : ℂ) (hu : u ∈ B) : u ≠ 0 ∧ u ≠ 1 := by
    have hn := (hnorm u hu).trans hrone
    constructor
    · intro h
      rw [h] at hn
      norm_num [T] at hn
    · intro h
      rw [h] at hn
      norm_num [T] at hn
  have hH (u : ℂ) : u ∈ H ↔ 0 < (2 * u - 1).re := by
    change 1 / 2 < u.re ↔ _
    norm_num [Complex.sub_re, Complex.mul_re]
    constructor <;> intro h <;> linarith
  have hTU (u : ℂ) (hu : u ∈ U) : T u ∈ V := by
    have hre := (hH u).mp hu.2
    refine ⟨mem_ball_zero_iff.mpr (hnorm u hu.1), Complex.mem_slitPlane_iff.mpr ?_⟩
    set w := 2 * u - 1
    change 0 < (w ^ 2).re ∨ (w ^ 2).im ≠ 0
    by_cases him : w.im = 0
    · left
      rw [pow_two, Complex.mul_re, him, mul_zero, sub_zero]
      exact mul_pos hre hre
    · right
      rw [pow_two, Complex.mul_im, mul_comm w.im w.re, ← two_mul]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hre.ne' him)
  let p (u : ℂ) := -((1 - b₁ - b₂) / u + (1 - b₁ - b₂) / (u - 1))
  let q (u : ℂ) :=
    -((b₁ * b₂ / u + b₁ * b₂ / (1 - u) - (2 * c₁) * (2 * c₂)) / (u * (1 - u)))
  have hp : AnalyticOnNhd ℂ p B := by
    intro u hu
    obtain ⟨h0, h1⟩ := hreg u hu
    have hne := sub_ne_zero.mpr h1
    dsimp only [p]
    fun_prop
  have hq : AnalyticOnNhd ℂ q B := by
    intro u hu
    obtain ⟨h0, h1⟩ := hreg u hu
    have hne := sub_ne_zero.mpr h1.symm
    have hm := mul_ne_zero h0 hne
    dsimp only [q]
    fun_prop
  have hode (F : ℂ → ℂ) (u : ℂ) :
      riemannNormalOperator b₁ b₂ b₁ b₂ (2 * c₁) (2 * c₂) F u = 0 ↔
        deriv (deriv F) u = p u * deriv F u + q u * F u := by
    simp only [riemannNormalOperator, iteratedDeriv_succ, iteratedDeriv_zero, p, q]
    constructor <;> intro h <;> linear_combination h
  have hg : AnalyticOnNhd ℂ g U := by
    intro u hu
    exact (analyticAt_of_contDiffAt_two ((hf _ (hTU u hu)).contDiffAt
      (hV.mem_nhds (hTU u hu)))).comp (hT u)
  have hge (u : ℂ) (hu : u ∈ U) :
      deriv (deriv g) u = p u * deriv g u + q u * g u := by
    obtain ⟨h0, h1⟩ := hreg u hu.1
    have hmid : u ≠ 1 / 2 := by
      intro h
      have hre := (hH u).mp hu.2
      rw [h] at hre
      norm_num at hre
    exact (hode g u).mp ((riemannNormalOperator_quadratic_iff b₁ b₂ c₁ c₂ hfuchs f h0 h1 hmid
      ((hf _ (hTU u hu)).contDiffAt (hV.mem_nhds (hTU u hu)))).mp (heq _ (hTU u hu)))
  let u₀ : ℂ := 1 / 2 + (ε / 2 : ℝ)
  have hu₀ : u₀ ∈ U := by
    constructor
    · change dist u₀ (1 / 2) < ε
      rw [dist_eq_norm, show u₀ - 1 / 2 = (ε / 2 : ℝ) by dsimp only [u₀]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 1 / 2 < u₀.re
      simp only [u₀, Complex.add_re, Complex.ofReal_re]
      have hhalf : ((1 : ℂ) / 2).re = (1 : ℝ) / 2 := by norm_num [Complex.div_re]
      rw [hhalf]
      linarith
  obtain ⟨G, hG, hGe, hval, hd⟩ :=
    ODE.exists_ball_solution_linear_ode_at hp hq hu₀.1 (g u₀) (deriv g u₀)
  have hEq : Set.EqOn G g U := ODE.eqOn_of_ode hU hUc
    (fun u hu => hG u hu.1) hg hu₀ (hp u₀ hu₀.1).contDiffAt (hq u₀ hu₀.1).contDiffAt
    (fun u hu => hGe u hu.1) hge hval hd
  refine ⟨ε, hε, G, hG, ?_, fun u hu => (hode G u).mpr (hGe u hu)⟩
  intro u hu hpos
  exact hEq ⟨hu, (hH u).mpr hpos⟩

end DLMF.Hypergeometric
