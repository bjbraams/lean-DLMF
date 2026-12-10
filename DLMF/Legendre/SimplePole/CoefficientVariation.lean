/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.SimplePole.CoefficientData
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import DLMFMathlib.MeasureTheory.Integral.IntervalVariation
import TauCeti.Analysis.Complex.Sqrt

/-!
# Uniform variation bounds for Legendre simple-pole coefficients

On a nested family of wedges avoiding the perturbation poles, Cauchy estimates
and radial integration bound the canonical coefficients with the weights
one and inverse square root. The first coefficient recurrence bounds the Euler
derivative of the second family, giving an integrable majorant for the variation
of the square-root-weighted coefficient on the admissible real ray. See Olver,
*Asymptotics and Special Functions*, Chapter 12, §§12–13. The perturbation
estimate uses TauCeti's nonnegativity theorem for the real part of the principal
square root.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory ODE
open scoped Real Topology ContDiff

namespace DLMF.Legendre.SimplePole.Variation

/-- An open wedge whose vertex and two sloping boundaries move with the aperture. -/
private def wedge (r d t : ℝ) : Set ℂ :=
  {z : ℂ | -(r + d * t) < z.re ∧ |z.im| < t * (z.re + r + d * t)}

/-- The three strict linear inequalities define an open set. -/
private lemma isOpen_wedge (r d t : ℝ) : IsOpen (wedge r d t) := by
  refine (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs ?_)
  fun_prop

/-- The wedge is the intersection of three real half-spaces. -/
private lemma convex_wedge (r d t : ℝ) : Convex ℝ (wedge r d t) := by
  let L : ℂ →ₗ[ℝ] ℝ := imCLM.toLinearMap - t • reCLM.toLinearMap
  let U : ℂ →ₗ[ℝ] ℝ := -imCLM.toLinearMap - t • reCLM.toLinearMap
  have he : wedge r d t = {z : ℂ | -(r + d * t) < z.re} ∩
      ({z : ℂ | L z < t * (r + d * t)} ∩ {z : ℂ | U z < t * (r + d * t)}) := by
    ext z
    simp only [wedge, mem_ofPred_eq, mem_inter_iff, L, U, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, reCLM_apply,
      imCLM_apply, smul_eq_mul, abs_lt]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith only [h₂], by linarith only [h₁]⟩
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith only [h₂], by linarith only [h₁]⟩
  rw [he]
  have H : Convex ℝ {z : ℂ | -(r + d * t) < z.re} := convex_halfSpace_re_gt _
  exact H.inter ((convex_halfSpace_lt L.isLinear _).inter (convex_halfSpace_lt U.isLinear _))

/-- Every wedge used for integration contains zero. -/
private lemma zero_mem_wedge {r d t : ℝ} (hr : 0 < r) (hd : 0 < d) (ht : 0 < t) :
    0 ∈ wedge r d t := by
  constructor
  · simp only [zero_re, neg_lt_zero]
    positivity
  · simp only [zero_im, abs_zero, zero_re, zero_add]
    positivity

/-- Increasing the parameter widens the wedge. -/
private lemma wedge_mono {r d u v : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (huv : u ≤ v) :
    wedge r d u ⊆ wedge r d v := by
  intro z hz
  have hpos : 0 ≤ z.re + r + d * u := by linarith only [hz.1]
  have hle := mul_le_mul_of_nonneg_left huv hd
  refine ⟨by linarith only [hz.1, hle], hz.2.trans_le ?_⟩
  exact mul_le_mul huv (by linarith only [hle]) hpos (hu.trans huv)

/-- The wedges stay strictly to the right of the first action pole. -/
private lemma wedge_subset {r d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ 1) (hrd : r + d < π ^ 2) :
    wedge r d t ⊆ {z : ℂ | -(π ^ 2) < z.re} := by
  intro z hz
  have h := mul_le_mul_of_nonneg_left ht hd
  exact lt_trans (by linarith only [h, hrd]) hz.1

/-- The real ray strictly to the right of the vertex bound lies in each wedge. -/
private lemma mem_wedge_of_real {r d t x : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (hx : -r < x) :
    (x : ℂ) ∈ wedge r d t := by
  have hr : -(r + d * t) < x := by linarith only [hx, mul_nonneg hd ht.le]
  exact ⟨by simpa only [ofReal_re] using hr, by
    simp only [ofReal_im, abs_zero, ofReal_re]
    exact mul_pos ht (by linarith only [hr])⟩

/-- The sum of the two coordinate magnitudes bounds the complex norm. -/
private lemma norm_le_abs_re_add_abs_im (z : ℂ) :
    ‖z‖ ≤ |z.re| + |z.im| := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * I = z := by
    apply Complex.ext <;> simp
  have H := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
  rw [hz, norm_mul, norm_I, mul_one, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at H
  exact H

/-- The norm on a wedge is controlled by the horizontal displacement from its vertex. -/
private lemma one_add_norm_le_wedge_scale {r d t : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ} (hz : z ∈ wedge r d t) :
    1 + ‖z‖ ≤ (2 + r + d) * (1 + (z.re + r + d * t)) := by
  let a := z.re + r + d * t
  have ha : 0 < a := by dsimp only [a]; linarith only [hz.1]
  have hrho : 0 ≤ r + d * t := by positivity
  have hRe : |z.re| ≤ a + (r + d * t) := by
    rw [show z.re = a - (r + d * t) by dsimp only [a]; ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_pos ha, abs_of_nonneg hrho])
  have hIm : |z.im| ≤ a := hz.2.le.trans (mul_le_of_le_one_left ha.le ht1)
  have hρ : r + d * t ≤ r + d := by linarith only [mul_le_mul_of_nonneg_left ht1 hd]
  have hnorm := (norm_le_abs_re_add_abs_im z).trans (add_le_add hRe hIm)
  change 1 + ‖z‖ ≤ (2 + r + d) * (1 + a)
  nlinarith only [hnorm, hρ, mul_nonneg hr ha.le, mul_nonneg hd ha.le]

/-- A larger wedge contains a disc with radius proportional to the norm scale around each inner
point. -/
private lemma exists_wedge_clearance {r d u v : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hu : 0 < u) (huv : u < v) (hv1 : v ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ z ∈ wedge r d u,
      Metric.closedBall z (η * (1 + ‖z‖)) ⊆ wedge r d v := by
  let C := 2 + r + d
  let e := min 1 (v * d)
  let η := (v - u) * e / (4 * (1 + v) * C)
  have hv := hu.trans huv
  have he : 0 < e := lt_min zero_lt_one (mul_pos hv hd)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr huv) he) (by positivity)
  have hη' : η ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + v) * C)]
    have h₁ : (v - u) * e ≤ 1 :=
      (mul_le_of_le_one_right (sub_nonneg.mpr huv.le) (min_le_left _ _)).trans
        (by linarith only [hv1, hu])
    have h₂ : (1 / 2 : ℝ) * (4 * (1 + v) * C) ≥ 1 := by
      dsimp only [C]
      nlinarith only [hr, hd, hv, mul_nonneg hv.le hr.le, mul_nonneg hv.le hd.le]
    exact h₁.trans h₂
  refine ⟨η, hη, hη', fun z hz w hw => ?_⟩
  let a := z.re + r + d * u
  let R := η * (1 + ‖z‖)
  have ha : 0 < a := by dsimp only [a]; linarith only [hz.1]
  have hdist : ‖w - z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm, R] using hw
  have hRe : z.re - R ≤ w.re := by
    have H := (abs_re_le_norm (w - z)).trans hdist
    simp only [sub_re] at H
    linarith only [(abs_le.mp H).1]
  have hIm : |w.im| ≤ u * a + R := by
    have H := (abs_im_le_norm (w - z)).trans hdist
    simp only [sub_im] at H
    have H' : |w.im| ≤ |w.im - z.im| + |z.im| := by
      simpa only [sub_add_cancel] using abs_add_le (w.im - z.im) z.im
    exact H'.trans ((add_le_add H hz.2.le).trans_eq (add_comm _ _))
  have hk : (1 + v) * R < (v - u) * (a + v * d) := by
    have hnorm := one_add_norm_le_wedge_scale hr.le hd.le hu.le (huv.le.trans hv1) hz
    have H : e * (1 + a) ≤ a + v * d := by
      rw [mul_add, mul_one, add_comm a]
      exact add_le_add (min_le_right _ _) (mul_le_of_le_one_left ha.le (min_le_left _ _))
    calc
      _ ≤ (1 + v) * (η * (C * (1 + a))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hη.le) (by positivity)
      _ = (v - u) / 4 * (e * (1 + a)) := by
        dsimp only [η]
        field_simp [hC.ne', show 1 + v ≠ 0 from (by positivity : 0 < 1 + v).ne']
      _ ≤ (v - u) / 4 * (a + v * d) :=
        mul_le_mul_of_nonneg_left H (div_nonneg (sub_nonneg.mpr huv.le) (by norm_num))
      _ < _ := by
        exact mul_lt_mul_of_pos_right (by linarith only [huv]) (by positivity)
  have hwIm : |w.im| < v * (w.re + r + d * v) := by
    refine hIm.trans_lt ?_
    dsimp only [a] at hk ⊢
    have H := mul_le_mul_of_nonneg_left hRe hv.le
    linear_combination H + hk
  refine ⟨?_, hwIm⟩
  have H := (mul_pos_iff_of_pos_left hv).mp ((abs_nonneg _).trans_lt hwIm)
  linarith only [H]


/-- The real part is bounded by the square of the real part of the principal square root. -/
private lemma re_sqrt_sq_ge_re (z : ℂ) : z.re ≤ (Complex.sqrt z).re ^ 2 := by
  have H := congrArg Complex.re (Complex.sq_sqrt z)
  simp only [pow_two, mul_re] at H
  nlinarith only [H, sq_nonneg (Complex.sqrt z).im]

/-- The exponential representation bounds sinh from below in the right half-plane. -/
private lemma re_le_norm_sinh {z : ℂ} (hz : 0 ≤ z.re) : z.re ≤ ‖Complex.sinh z‖ := by
  calc
    _ ≤ Real.sinh z.re := Real.self_le_sinh_iff.mpr hz
    _ = (‖exp z‖ - ‖exp (-z)‖) / 2 := by
      rw [norm_exp, norm_exp, neg_re]
      exact Real.sinh_eq _
    _ ≤ ‖exp z - exp (-z)‖ / 2 := div_le_div_of_nonneg_right (norm_sub_norm_le _ _) (by norm_num)
    _ = _ := by rw [Complex.sinh, norm_div, Complex.norm_two]

/-- The perturbation depends on the order only through a constant quadratic factor. -/
private lemma perturbation_scale (m ζ : ℂ) :
    perturbation m ζ = (1 - 4 * m ^ 2) * perturbation 0 ζ := by
  rw [perturbation_def, perturbation_def]
  split <;> ring_nf

/-- In a wedge tail the perturbation decays at least inversely in the norm. -/
private lemma norm_perturbation_zero_tail {r d : ℝ} (hr : 0 < r) (hd : 0 < d) {z : ℂ}
    (hz : z ∈ wedge r d 1) (hzR : 2 * (r + d + 1) ≤ ‖z‖) :
    ‖perturbation 0 z‖ ≤ 6 / (1 + ‖z‖) := by
  have hr₁ : 1 ≤ ‖z‖ := by linarith only [hr, hd, hzR]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hr₁])
  have hIm : |z.im| ≤ z.re + r + d := by
    simpa only [one_mul, mul_one] using hz.2.le
  have hNorm := norm_le_abs_re_add_abs_im z
  have hzRe : 0 < z.re := by
    by_contra hn
    have hre := le_of_not_gt hn
    rw [abs_of_nonpos hre] at hNorm
    linarith only [hNorm, hIm, hzR, hr, hd]
  rw [abs_of_nonneg hzRe.le] at hNorm
  have hRe : (1 + ‖z‖) / 4 ≤ z.re := by linarith only [hNorm, hIm, hzR]
  have hS0 := Complex.sqrt_re_nonneg z
  have hs : (1 + ‖z‖) / 4 ≤ ‖Complex.sinh (Complex.sqrt z)‖ ^ 2 :=
    hRe.trans ((re_sqrt_sq_ge_re z).trans (pow_le_pow_left₀ hS0 (re_le_norm_sinh hS0) 2))
  have hs0 : 0 < (1 + ‖z‖) / 4 := by positivity
  have hI : ‖(sinh (sqrt z))⁻¹ ^ 2‖ ≤ 4 / (1 + ‖z‖) := by
    rw [norm_pow, norm_inv, inv_pow, ← one_div]
    refine (div_le_div_of_nonneg_left zero_le_one hs0 hs).trans_eq ?_
    field_simp
  have hZ : ‖z⁻¹‖ ≤ 2 / (1 + ‖z‖) := by
    rw [norm_inv, ← one_div, div_le_div_iff₀ (norm_pos_iff.mpr hz0) (by positivity)]
    linarith only [hr₁]
  have hC : ‖((0 : ℂ) ^ 2 - 1 / 4) / 4‖ ≤ 1 := by
    norm_num [norm_div]
  rw [perturbation_def, ite_eq_right hz0, norm_mul]
  calc
    _ ≤ 1 * (4 / (1 + ‖z‖) + 2 / (1 + ‖z‖)) :=
      mul_le_mul hC ((norm_sub_le _ _).trans (add_le_add hI hZ)) (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- The perturbation is analytic in the half-plane to the right of its first pole. -/
private lemma analyticOnNhd_perturbation_leftBound (m : ℂ) :
    AnalyticOnNhd ℂ (perturbation m) {z : ℂ | -(π ^ 2) < z.re} := by
  apply analyticOnNhd_perturbation (isOpen_lt continuous_const continuous_re) _ m
  intro k hk h
  have he : (-((k : ℂ) * π) ^ 2).re = -((k : ℝ) * π) ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [mem_ofPred_eq, he] at h
  have H : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [h, pow_le_pow_left₀ Real.pi_pos.le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right H Real.pi_pos.le) 2]

/-- A compact bound and the tail estimate give one inverse-linear bound at order zero. -/
private lemma exists_norm_perturbation_zero_le {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hrd : r + d < π ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ wedge r d 1, ‖perturbation 0 z‖ ≤ C / (1 + ‖z‖) := by
  let R := 2 * (r + d + 1)
  let K := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | -(r + d) ≤ z.re}
  let f (z : ℂ) := ‖perturbation 0 z‖ * (1 + ‖z‖)
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_re)
  have hK : K ⊆ {z : ℂ | -(π ^ 2) < z.re} :=
    fun z hz => (by linarith only [hrd] : -(π ^ 2) < -(r + d)).trans_le hz.2
  have hcont : ContinuousOn f K :=
    ((analyticOnNhd_perturbation_leftBound 0).continuousOn.mono hK).norm.mul
      (continuous_const.add continuous_norm).continuousOn
  have hK0 : (0 : ℂ) ∈ K := ⟨Metric.mem_closedBall_self (by dsimp only [R]; positivity), by
    simp only [mem_ofPred_eq, zero_re, Left.neg_nonpos_iff]
    positivity⟩
  obtain ⟨z₀, _, hMax⟩ := hc.exists_isMaxOn ⟨0, hK0⟩ hcont
  refine ⟨max 6 (f z₀), le_max_of_le_left (by norm_num), fun z hz => ?_⟩
  by_cases hR : R ≤ ‖z‖
  · exact (norm_perturbation_zero_tail hr hd hz hR).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hzK : z ∈ K := ⟨by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hR),
      by
        change -(r + d) ≤ z.re
        simpa only [mul_one] using hz.1.le⟩
    exact (le_div_iff₀ (by positivity)).2 ((hMax hzK).trans (le_max_right _ _))

/-- An order interval multiplies the order-zero bound by a fixed factor. -/
private lemma norm_perturbation_le_of_zero {M C : ℝ}
    {m : ℝ} (hm : m ∈ Icc (-M) M) {z : ℂ} (h : ‖perturbation 0 z‖ ≤ C / (1 + ‖z‖)) :
    ‖perturbation (m : ℂ) z‖ ≤ (1 + 4 * M ^ 2) * C / (1 + ‖z‖) := by
  have hmSq := pow_le_pow_left₀ (abs_nonneg m) (abs_le.mpr hm) 2
  have hfac : ‖(1 : ℂ) - 4 * (m : ℂ) ^ 2‖ ≤ 1 + 4 * M ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    have hfour : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [hfour]
    linarith only [hmSq]
  rw [perturbation_scale, norm_mul]
  exact (mul_le_mul hfac h (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The perturbation has an inverse-linear bound uniform over a bounded order interval. -/
private lemma exists_uniform_perturbation_bound {r d M : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hrd : r + d < π ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d 1,
      ‖perturbation (m : ℂ) z‖ ≤ C / (1 + ‖z‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_perturbation_zero_le hr hd hrd
  exact ⟨(1 + 4 * M ^ 2) * C, mul_nonneg (by positivity) hC, fun _ hm _ hz =>
    norm_perturbation_le_of_zero hm (h _ hz)⟩

/-- Uniform power decay on every inner wedge, with a constant allowed to depend on its aperture. -/
private def UniformWedgeBound {ι : Type*} (r d p : ℝ) (F : ι → ℂ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ i z, z ∈ wedge r d t → ‖F i z‖ ≤ C / (1 + ‖z‖) ^ p

/-- The norm is comparable on a disc with radius at most half the norm scale. -/
private lemma dist_ball_norm_le {z w : ℂ} {η : ℝ} (hη : η ≤ 1 / 2)
    (hw : w ∈ Metric.closedBall z (η * (1 + ‖z‖))) : (1 + ‖z‖) / 2 ≤ 1 + ‖w‖ := by
  have hdist : ‖w - z‖ ≤ η * (1 + ‖z‖) := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
  have hn := norm_sub_norm_le z w
  rw [norm_sub_rev] at hn
  linarith only [hn, hdist, mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ 1 + ‖z‖)]

/-- Cauchy estimates gain one inverse power per derivative on the inner wedges. -/
private lemma uniformWedgeBound_iteratedDeriv {ι : Type*} {r d p : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hp : 0 ≤ p) {F : ι → ℂ → ℂ} 
    (hF : ∀ i, DifferentiableOn ℂ (F i) (wedge r d 1))
    (h : UniformWedgeBound r d p F) (k : ℕ) :
    UniformWedgeBound r d (p + k) (fun i => iteratedDeriv k (F i)) := by
  intro t ht
  let v := (t + 1) / 2
  have htv : t < v := by dsimp only [v]; linarith only [ht.2]
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans htv, by dsimp only [v]; linarith only [ht.2]⟩
  obtain ⟨η, hη, hη', hcv⟩ := exists_wedge_clearance hr hd ht.1 htv hv.2.le
  obtain ⟨C, hC, hb⟩ := h v hv
  let D := (k.factorial : ℝ) * (C / (1 / 2 : ℝ) ^ p) / η ^ k
  refine ⟨D, by dsimp only [D]; positivity, fun i z hz => ?_⟩
  let R := η * (1 + ‖z‖)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hc : Metric.closedBall z R ⊆ wedge r d v := hcv z hz
  have hm := wedge_mono (r := r) hd.le hv.1.le hv.2.le
  have hfin : DifferentiableOn ℂ (F i) (Metric.closedBall z R) :=
    (hF i).mono (hc.trans hm)
  have hSphere (w : ℂ) (hw : w ∈ Metric.sphere z R) :
      ‖F i w‖ ≤ (C / (1 / 2 : ℝ) ^ p) / (1 + ‖z‖) ^ p := by
    have hW := Metric.sphere_subset_closedBall hw
    have hnorm := dist_ball_norm_le hη' hW
    refine (hb i w (hc hW)).trans ?_
    rw [div_div, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity),
      show (1 / 2 : ℝ) * (1 + ‖z‖) = (1 + ‖z‖) / 2 by ring]
    exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hnorm hp)
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    ((hfin.mono Metric.closure_ball_subset_closedBall).diffContOnCl) hSphere
  refine H.trans_eq ?_
  rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  simp only [D, R, mul_pow, div_eq_mul_inv, mul_inv]
  ring

/-- The weight with a square-root singularity is integrable on each bounded positive interval. -/
private lemma intervalIntegrable_inverseLinearWeight {R b : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ) / (1 + t * R)) volume 0 b := by
  rw [show (fun t : ℝ => t ^ (-1 / 2 : ℝ) / (1 + t * R)) =
    (fun t : ℝ => t ^ (-1 / 2 : ℝ) * (1 + t * R)⁻¹) by ext; rw [div_eq_mul_inv]]
  apply (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : -1 < (-1 / 2 : ℝ))).mul_continuousOn
  refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
  rw [uIcc_of_le hb] at ht
  have := ht.1
  positivity

/-- Split the weighted integral at the inverse-linear scale to bound it by an inverse square root.
-/
private lemma integral_inverseLinearWeight_le {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) / (1 + t * R)) ≤
      4 / (1 + R) ^ (1 / 2 : ℝ) := by
  let q := (1 + R)⁻¹
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hR])
  have hqI : q ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hq.le, hq₁⟩
  have hi := intervalIntegrable_inverseLinearWeight hR zero_le_one
  have hJ : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he₁ : (∫ t in (0 : ℝ)..q, t ^ (-1 / 2 : ℝ)) = 2 * q ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have h₁ : (∫ t in (0 : ℝ)..q, t ^ (-1 / 2 : ℝ) / (1 + t * R)) ≤ 2 * q ^ (1 / 2 : ℝ) := by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hq.le
      (hi.mono_set (uIcc_subset_uIcc_left hqI)) hJ fun t ht => ?_).trans_eq he₁
    exact div_le_self (Real.rpow_nonneg ht.1.le _) (by nlinarith only [mul_nonneg ht.1.le hR])
  have hzero : (0 : ℝ) ∉ uIcc q 1 := by
    rw [uIcc_of_le hq₁]
    exact fun h => (not_le_of_gt hq) h.1
  have hK : IntervalIntegrable (fun t : ℝ => q * t ^ (-3 / 2 : ℝ)) volume q 1 :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
  have he₂ : (∫ t in q..1, q * t ^ (-3 / 2 : ℝ)) ≤ 2 * q ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, Real.one_rpow,
      show (1 / 2 : ℝ) = 1 + (-1 / 2 : ℝ) by norm_num,
      Real.rpow_add hq, Real.rpow_one]
    nlinarith only [hq.le]
  have h₂ : (∫ t in q..1, t ^ (-1 / 2 : ℝ) / (1 + t * R)) ≤ 2 * q ^ (1 / 2 : ℝ) := by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hq₁
      (hi.mono_set (uIcc_subset_uIcc_right hqI)) hK fun t ht => ?_).trans he₂
    have ht0 : 0 < t := hq.trans ht.1
    calc
      _ ≤ t ^ (-1 / 2 : ℝ) / (t * (1 + R)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _) (by positivity)
          (by linarith only [ht.2])
      _ = _ := by
        have hpow := Real.rpow_add ht0 (-1 / 2) (-1)
        rw [show (-1 / 2 : ℝ) + -1 = -3 / 2 by norm_num, Real.rpow_neg_one] at hpow
        rw [hpow, div_eq_mul_inv, mul_inv]
        dsimp only [q]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hqI))
    (hi.mono_set (uIcc_subset_uIcc_right hqI))]
  have hpow : q ^ (1 / 2 : ℝ) = ((1 + R) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.inv_rpow (by positivity) _
  rw [show 4 / (1 + R) ^ (1 / 2 : ℝ) = 4 * q ^ (1 / 2 : ℝ) by
    rw [hpow, div_eq_mul_inv]]
  linarith only [h₁, h₂]

/-- The weighted primitive of inverse-linear data decays at the inverse square-root rate. -/
private lemma norm_weightedRayPrimitive_le {D : Set ℂ} (hD : StarConvex ℝ 0 D)
    {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z ∈ D, ‖f z‖ ≤ C / (1 + ‖z‖))
    {z : ℂ} (hz : z ∈ D) :
    ‖weightedRayPrimitive (-1 / 2) f z‖ ≤ 4 * C / (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
  have hseg := hD.segment_subset hz
  rw [weightedRayPrimitive_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht => ?_)
    ((intervalIntegrable_inverseLinearWeight (norm_nonneg z) zero_le_one).const_mul C)).trans ?_
  · have htz : t • z ∈ D := hseg (by
      refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1.le, sub_add_cancel _ _, ?_⟩
      simp)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left (hf _ htz) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    ring
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_inverseLinearWeight_le (norm_nonneg _)) hC).trans_eq
      (by ring)

/-- An inverse-three-halves bound has a uniformly bounded primitive on the whole ray. -/
private lemma mul_integral_inverseLinearTail_le {R : ℝ} (hR : 0 ≤ R) :
    R * (∫ t in (0 : ℝ)..1, 1 / (1 + t * R) ^ (3 / 2 : ℝ)) ≤ 2 := by
  let g (t : ℝ) := 2 - 2 * (1 + t * R) ^ (-1 / 2 : ℝ)
  have hg (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt g (R * (1 / (1 + t * R) ^ (3 / 2 : ℝ))) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 : 0 < 1 + t * R := by have := ht.1; positivity
    have ht' := ((hasDerivAt_id t).mul_const R).const_add (1 : ℝ)
    have H := (ht'.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl ht0.ne')).const_mul 2 |>.const_sub 2
    convert H using 1
    · rfl
    simp only [id_eq]
    rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, Real.rpow_neg ht0.le]
    ring
  have hcont : ContinuousOn (fun t : ℝ => (1 + t * R) ^ (3 / 2 : ℝ)) (uIcc 0 1) := by
    exact ((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      (fun _ => Or.inr (by norm_num))).continuousOn
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg]
  · have h := Real.rpow_nonneg (x := 1 + R) (by positivity) (-1 / 2)
    dsimp only [g]
    rw [zero_mul, add_zero, Real.one_rpow, one_mul]
    linarith only [h]
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.const_mul
    refine continuousOn_const.div hcont fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have := ht.1
    positivity

/-- Integrating a function with inverse-three-halves derivative bounds controls its change from
zero. -/
private lemma norm_radialPrimitive_le {D : Set ℂ} (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) {f : ℂ → ℂ}
    (hf : ContDiffOn ℂ ω f D) {C : ℝ} (hC : 0 ≤ C)
    (hder : ∀ z ∈ D, ‖deriv f z‖ ≤ C / (1 + ‖z‖) ^ (3 / 2 : ℝ)) {z : ℂ} (hz : z ∈ D) :
    ‖f z - f 0‖ ≤ 2 * C := by
  let G (t : ℝ) := z * deriv f (t • z)
  have htD (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : t • z ∈ D := by
    rw [uIcc_of_le zero_le_one] at ht
    apply hstar.segment_subset hz
    exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, by simp⟩
  have hcont : ContinuousOn G (uIcc 0 1) := continuousOn_const.mul
    (((hf.deriv_of_isOpen (m := ω) hD (by simp)).continuousOn).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => t • z) (uIcc 0 1)) htD)
  have hfd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => f (t • z)) (G t) t := by
    have H := ((hf (t • z) (htD t ht)).contDiffAt (hD.mem_nhds (htD t ht))).differentiableAt
      (by simp : (ω : ℕ∞ω) ≠ 0)
    have h₁ := (hasDerivAt_id t).smul_const z
    have h₂ := H.hasDerivAt.scomp t h₁
    simpa only [one_smul, G, smul_eq_mul, Function.comp_def, id_eq] using h₂
  let H (t : ℝ) := ‖z‖ * C * (1 / (1 + t * ‖z‖) ^ (3 / 2 : ℝ))
  have hH : ContinuousOn H (uIcc 0 1) := by
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun t ht => ?_)
    · exact (continuous_const.add (continuous_id.mul continuous_const)).rpow_const
        (fun _ => Or.inr (by norm_num)) |>.continuousOn
    · rw [uIcc_of_le zero_le_one] at ht
      have := ht.1
      positivity
  have hle : ‖∫ t in (0 : ℝ)..1, G t‖ ≤ ∫ t in (0 : ℝ)..1, H t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht => ?_) hH.intervalIntegrable
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2⟩
    have h := hder _ (htD t ht')
    rw [norm_smul, Real.norm_of_nonneg ht.1.le] at h
    exact ((by simpa only [G, norm_mul] using mul_le_mul_of_nonneg_left h (norm_nonneg z)) :
      ‖G t‖ ≤ ‖z‖ * (C / (1 + t * ‖z‖) ^ (3 / 2 : ℝ))).trans_eq (by dsimp only [H]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfd hcont.intervalIntegrable,
    one_smul, zero_smul] at hle
  refine hle.trans ?_
  rw [show (∫ t in (0 : ℝ)..1, H t) =
      C * (‖z‖ * ∫ t in (0 : ℝ)..1, (1 / (1 + t * ‖z‖) ^ (3 / 2 : ℝ))) by
    simp only [H, intervalIntegral.integral_const_mul]; ring]
  exact (mul_le_mul_of_nonneg_left (mul_integral_inverseLinearTail_le (norm_nonneg _)) hC).trans_eq
    (mul_comm _ _)

/-- The two derivative bounds used in the coefficient recurrences. -/
private lemma bound_deriv_pair {ι : Type*} {r d p : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hp : 0 ≤ p) {F : ι → ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) (wedge r d 1))
    (h : UniformWedgeBound r d p F) :
    UniformWedgeBound r d (p + 1) (fun i => deriv (F i)) ∧
      UniformWedgeBound r d (p + 2) (fun i => deriv (deriv (F i))) := by
  constructor
  · simpa only [iteratedDeriv_one, Nat.cast_one] using
      uniformWedgeBound_iteratedDeriv hr hd hp hF h 1
  · simpa only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero,
      Nat.cast_add, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      uniformWedgeBound_iteratedDeriv hr hd hp hF h 2

/-- A real shift gives a uniform norm bound over the bounded order interval. -/
private lemma norm_ofReal_shift_le (M c m : ℝ) (hm : m ∈ Icc (-M) M) :
    ‖(m : ℂ) + (c : ℂ)‖ ≤ M + |c| := by
  rw [← ofReal_add, norm_real, Real.norm_eq_abs]
  exact (abs_add_le ..).trans (add_le_add_left (abs_le.mpr hm) _)

/-- The weighted first recurrence transfers boundedness of the first family to decay of the second.
-/
private lemma uniformWedgeBound_B {r d M : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hrd : r + d < π ^ 2)
    {A B : ℝ → ℕ → ℂ → ℂ}
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(π ^ 2) < ζ.re})
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d 1,
      ‖perturbation (m : ℂ) z‖ ≤ C / (1 + ‖z‖))
    (s : ℕ)
    (hA : UniformWedgeBound r d 0 (fun m : Icc (-M) M => A m s))
    (hA' : UniformWedgeBound r d 1 (fun m : Icc (-M) M => deriv (A m s))) :
    UniformWedgeBound r d (1 / 2) (fun m : Icc (-M) M => B m s) := by
  intro t ht
  obtain ⟨a, _, hA⟩ := hA t ht
  obtain ⟨a', ha', hA'⟩ := hA' t ht
  let K := C * a + (M + 1 / 2) * a'
  refine ⟨a' + 4 * max 0 K, by positivity, fun m z hz => ?_⟩
  have hm := (abs_nonneg (m : ℝ)).trans (abs_le.mpr m.prop)
  have hstar := (convex_wedge r d t).starConvex (zero_mem_wedge hr hd ht.1)
  have hseq := coeffSeq_mono (hcoeff m m.prop).1 (wedge_subset hd.le ht.2.le hrd)
  have hEq := hseq.coeffB_eq_weightedRayPrimitive (isOpen_wedge r d t) hstar s hz
  have hMajor (w : ℂ) (hw : w ∈ wedge r d t) :
      ‖perturbation (m : ℂ) w * A m s w - ((m : ℂ) + 1 / 2) * deriv (A m s) w‖ ≤
        max 0 K / (1 + ‖w‖) := by
    have hM : ‖((m : ℝ) : ℂ) + 1 / 2‖ ≤ M + 1 / 2 := by
      simpa only [ofReal_div, ofReal_one, ofReal_ofNat,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        norm_ofReal_shift_le M (1 / 2) m m.prop
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    have h₁ := hA m w hw
    have h₂ := hA' m w hw
    rw [Real.rpow_zero, div_one] at h₁
    rw [Real.rpow_one] at h₂
    have hψw := hψ m m.prop w (wedge_mono hd.le ht.1.le ht.2.le hw)
    refine (add_le_add (mul_le_mul hψw h₁ (norm_nonneg _) (div_nonneg hC (by positivity)))
      (mul_le_mul hM h₂ (norm_nonneg _) (by linarith only [hm]))).trans ?_
    have he : C / (1 + ‖w‖) * a + (M + 1 / 2) * (a' / (1 + ‖w‖)) = K / (1 + ‖w‖) := by
      dsimp only [K]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hp := norm_weightedRayPrimitive_le hstar (le_max_left 0 K) hMajor hz
  have hd' := hA' m z hz
  rw [Real.rpow_one] at hd'
  have he : (1 + ‖z‖) ^ (1 / 2 : ℝ) ≤ 1 + ‖z‖ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z))
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
  change ‖B m s z‖ ≤ _
  rw [hEq]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_neg _).trans_le (hd'.trans (div_le_div_of_nonneg_left ha' (by positivity) he)))
    hp)).trans_eq (by ring)

/-- The second recurrence gives inverse-three-halves decay for the next derivative. -/
private lemma norm_deriv_A_succ_le {M a b c e : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    {m : ℝ} (hm : m ∈ Icc (-M) M) {z ψ B B' B'' A' : ℂ}
    (hψ : ‖ψ‖ ≤ a / (1 + ‖z‖))
    (hB : ‖B‖ ≤ b / (1 + ‖z‖) ^ (1 / 2 : ℝ))
    (hB' : ‖B'‖ ≤ c / (1 + ‖z‖) ^ (3 / 2 : ℝ))
    (hB'' : ‖B''‖ ≤ e / (1 + ‖z‖) ^ (5 / 2 : ℝ))
    (h : A' + z * B'' + (1 - (m : ℂ)) * B' - ψ * B = 0) :
    ‖A'‖ ≤ (a * b + (1 + M) * c + e) / (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
  let R := 1 + ‖z‖
  have hR : 0 < R := by dsimp only [R]; positivity
  have hN : ‖z‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have hF : ‖(1 : ℂ) - (m : ℂ)‖ ≤ 1 + M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_real, Real.norm_eq_abs]
    exact add_le_add_right (abs_le.mpr hm) 1
  have hE : A' = ψ * B - (1 - (m : ℂ)) * B' - z * B'' := by linear_combination h
  have he : R ^ (5 / 2 : ℝ) = R * R ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one]
  have hb : R ^ (3 / 2 : ℝ) = R * R ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one]
  have H₁ := mul_le_mul hψ hB (norm_nonneg _) (div_nonneg ha hR.le)
  have H₂ := mul_le_mul hF hB' (norm_nonneg _) (add_nonneg zero_le_one hM)
  have H₃ := mul_le_mul_of_nonneg_left hB'' (norm_nonneg z)
  have he0 : 0 ≤ e / R ^ (5 / 2 : ℝ) := (norm_nonneg _).trans hB''
  rw [hE]
  refine ((norm_sub_le (ψ * B - (1 - (m : ℂ)) * B') (z * B'')).trans
    (add_le_add_left (norm_sub_le (ψ * B) ((1 - (m : ℂ)) * B')) _)).trans ?_
  simp only [norm_mul]
  refine (add_le_add (add_le_add H₁ H₂) (H₃.trans
    (mul_le_mul_of_nonneg_right hN he0))).trans_eq ?_
  change a / R * (b / R ^ (1 / 2 : ℝ)) + (1 + M) * (c / R ^ (3 / 2 : ℝ)) +
    R * (e / R ^ (5 / 2 : ℝ)) = _
  rw [he, hb]
  have _hbpos := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  field_simp

/-- Integrate the second recurrence from the prescribed value at zero. -/
private lemma uniformWedgeBound_A_succ {r d M : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hrd : r + d < π ^ 2)
    {A B : ℝ → ℕ → ℂ → ℂ}
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(π ^ 2) < ζ.re})
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d 1,
      ‖perturbation (m : ℂ) z‖ ≤ C / (1 + ‖z‖))
    (s : ℕ)
    (hB : UniformWedgeBound r d (1 / 2) (fun m : Icc (-M) M => B m s))
    (hB' : UniformWedgeBound r d (3 / 2) (fun m : Icc (-M) M => deriv (B m s)))
    (hB'' : UniformWedgeBound r d (5 / 2) (fun m : Icc (-M) M => deriv (deriv (B m s)))) :
    UniformWedgeBound r d 0 (fun m : Icc (-M) M => A m (s + 1)) := by
  intro t ht
  obtain ⟨b, hb, hB⟩ := hB t ht
  obtain ⟨c, _, hB'⟩ := hB' t ht
  obtain ⟨e, _, hB''⟩ := hB'' t ht
  let K := C * b + (1 + M) * c + e
  refine ⟨2 * max 0 K + 2 * max 0 M * b, by positivity, fun m z hz => ?_⟩
  have hM := (abs_nonneg (m : ℝ)).trans (abs_le.mpr m.prop)
  have hm := hcoeff m m.prop
  have h0 := zero_mem_wedge hr hd ht.1
  have hW := wedge_subset hd.le ht.2.le hrd
  have hD (w : ℂ) (hw : w ∈ wedge r d t) :
      ‖deriv (A m (s + 1)) w‖ ≤ max 0 K / (1 + ‖w‖) ^ (3 / 2 : ℝ) := by
    have H := hm.1.2.2.2.2.2 s w (hW hw)
    change deriv (A m (s + 1)) w + w * deriv (deriv (B m s)) w +
      (1 - ((m : ℝ) : ℂ)) * deriv (B m s) w - perturbation m w * B m s w = 0 at H
    exact (norm_deriv_A_succ_le hM hC (m := m) m.prop
      (hψ m m.prop w (wedge_mono hd.le ht.1.le ht.2.le hw))
      (hB m w hw) (hB' m w hw) (hB'' m w hw) H).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdif := norm_radialPrimitive_le (isOpen_wedge r d t)
    ((convex_wedge r d t).starConvex h0) ((hm.1.2.1 (s + 1)).mono hW) (le_max_left 0 K) hD hz
  have hnorm := hB m 0 h0
  simp only [norm_zero, add_zero, Real.one_rpow, div_one] at hnorm
  have hbase : ‖A m (s + 1) 0‖ ≤ 2 * max 0 M * b := by
    rw [hm.2 s, norm_mul, norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs]
    gcongr
    exact (abs_le.mpr m.prop).trans (le_max_right _ _)
  rw [Real.rpow_zero, div_one]
  change ‖A m (s + 1) z‖ ≤ _
  rw [show A m (s + 1) z = (A m (s + 1) z - A m (s + 1) 0) + A m (s + 1) 0 by ring]
  exact (norm_add_le _ _).trans (add_le_add hdif hbase)

/-- Induction alternates the bounds for the two coefficient families. -/
private lemma uniformWedgeBound_coefficients {r d M : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hrd : r + d < π ^ 2) {A B : ℝ → ℕ → ℂ → ℂ}
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(π ^ 2) < ζ.re}) (s : ℕ) :
    (UniformWedgeBound r d 0 (fun m : Icc (-M) M => A m s)) ∧
      (UniformWedgeBound r d 1 (fun m : Icc (-M) M => deriv (A m s))) ∧
      (UniformWedgeBound r d 2 (fun m : Icc (-M) M => deriv (deriv (A m s)))) ∧
      (UniformWedgeBound r d (1 / 2) (fun m : Icc (-M) M => B m s)) ∧
      (UniformWedgeBound r d (3 / 2) (fun m : Icc (-M) M => deriv (B m s))) := by
  obtain ⟨C, hC, hψ⟩ := exists_uniform_perturbation_bound (M := M) hr hd hrd
  have hA (n : ℕ) :
      UniformWedgeBound r d 0 (fun m : Icc (-M) M => A m n) := by
    induction n with
    | zero =>
      intro t ht
      refine ⟨1, zero_le_one, fun m z hz => ?_⟩
      change ‖A m 0 z‖ ≤ _
      rw [(hcoeff m m.prop).1.2.2.2.1 z (wedge_subset hd.le ht.2.le hrd hz),
        norm_one, Real.rpow_zero, div_one]
    | succ n ih =>
      have hA' := (bound_deriv_pair hr hd (le_refl (0 : ℝ)) (fun m : Icc (-M) M =>
        (((hcoeff m m.prop).1.2.1 n).mono (wedge_subset hd.le le_rfl hrd)).differentiableOn
          (by simp)) ih).1
      rw [zero_add] at hA'
      have hB := uniformWedgeBound_B hr hd hrd hcoeff hC hψ n ih hA'
      have ⟨hB', hB''⟩ := bound_deriv_pair hr hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun m : Icc (-M) M => (((hcoeff m m.prop).1.2.2.1 n).mono
          (wedge_subset hd.le le_rfl hrd)).differentiableOn (by simp)) hB
      exact uniformWedgeBound_A_succ hr hd hrd hcoeff hC hψ n hB
        (by simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using hB')
        (by simpa only [show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num] using hB'')
  have ⟨hA', hA''⟩ := bound_deriv_pair hr hd (le_refl (0 : ℝ)) (fun m : Icc (-M) M =>
    (((hcoeff m m.prop).1.2.1 s).mono (wedge_subset hd.le le_rfl hrd)).differentiableOn
      (by simp)) (hA s)
  rw [zero_add] at hA' hA''
  have hB := uniformWedgeBound_B hr hd hrd hcoeff hC hψ s (hA s) hA'
  have hB' := (bound_deriv_pair hr hd (by norm_num : (0 : ℝ) ≤ 1 / 2) (fun m : Icc (-M) M =>
    (((hcoeff m m.prop).1.2.2.1 s).mono (wedge_subset hd.le le_rfl hrd)).differentiableOn
      (by simp)) hB).1
  exact ⟨hA s, hA', hA'', hB, by simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using hB'⟩

/-- The common variation majorant is integrable both at the origin and at infinity. -/
private def variationWeight (x : ℝ) : ℝ :=
  |x| ^ (-1 / 2 : ℝ) / (1 + |x|)

/-- The real variation majorant is nonnegative. -/
private lemma variationWeight_nonneg (x : ℝ) : 0 ≤ variationWeight x :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)

/-- The majorant is integrable on each half-line starting to the left of zero. -/
private lemma integrableOn_variationWeight {a : ℝ} (ha : a ≤ 0) :
    IntegrableOn variationWeight (Ici a) := by
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : variationWeight x = x ^ (-1 / 2 : ℝ) / (1 + x) := by
    rw [variationWeight, abs_of_nonneg hx]
  have hneg (x : ℝ) (hx : x ≤ 0) : variationWeight x = (-x) ^ (-1 / 2 : ℝ) / (1 + -x) := by
    rw [variationWeight, abs_of_nonpos hx]
  have h₁ : IntegrableOn variationWeight (Icc 0 1) := by
    have H := intervalIntegrable_inverseLinearWeight (R := 1) zero_le_one zero_le_one
    simp only [mul_one] at H
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp H).congr_fun
      (fun x hx => (hnonneg x hx.1).symm) measurableSet_Icc
  have h₂ : IntegrableOn variationWeight (Icc a 0) := by
    have H : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ) / (1 + x)) volume 0 (-a) := by
      simpa only [mul_one] using intervalIntegrable_inverseLinearWeight (R := 1)
        zero_le_one (neg_nonneg.mpr ha)
    have H' := (IntervalIntegrable.iff_comp_neg (by finiteness)).mp H
    simp only [neg_zero, neg_neg] at H'
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp H'.symm).congr_fun
      (fun x hx => (hneg x hx.2).symm) measurableSet_Icc
  have h₃ : IntegrableOn variationWeight (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).mono'
    · have H : variationWeight = fun x => (Real.sqrt |x|)⁻¹ / (1 + |x|) := by
        ext x
        rw [variationWeight, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
          Real.rpow_neg (abs_nonneg x), Real.sqrt_eq_rpow]
      rw [H]
      exact ((Real.continuous_sqrt.comp continuous_abs).measurable.inv.div
        (continuous_const.add continuous_abs).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (variationWeight_nonneg x), hnonneg x hx0.le]
      refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hx0 (by linarith)).trans_eq ?_
      rw [show (-3 / 2 : ℝ) = -1 / 2 + -1 by norm_num, Real.rpow_add hx0, Real.rpow_neg_one,
        div_eq_mul_inv]
  rw [← Icc_union_Ioi_eq_Ici (ha.trans zero_le_one), ← Icc_union_Icc_eq_Icc ha zero_le_one]
  exact (h₂.union h₁).union h₃

/-- The inverse-linear decay of the right-hand side of the Euler recurrence. -/
private lemma norm_eulerAmplitude_le {M a b c e : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    {m x : ℝ} (hm : m ∈ Icc (-M) M) {ψ A A' A'' : ℂ}
    (hψ : ‖ψ‖ ≤ a / (1 + |x|)) (hA : ‖A‖ ≤ b)
    (hA' : ‖A'‖ ≤ c / (1 + |x|))
    (hA'' : ‖A''‖ ≤ e / (1 + |x|) ^ (2 : ℕ)) :
    ‖ψ * A - ((m : ℂ) + 1) * A' - (x : ℂ) * A''‖ ≤
      (a * b + (M + 1) * c + e) / (1 + |x|) := by
  let R := 1 + |x|
  have hR : 0 < R := by dsimp only [R]; positivity
  have hF : ‖(m : ℂ) + 1‖ ≤ M + 1 := by
    simpa only [ofReal_one, abs_one] using norm_ofReal_shift_le M 1 m hm
  have H₁ := mul_le_mul hψ hA (norm_nonneg _) (div_nonneg ha hR.le)
  have H₂ := mul_le_mul hF hA' (norm_nonneg _) (add_nonneg hM zero_le_one)
  have H₃ : ‖(x : ℂ)‖ * ‖A''‖ ≤ R * (e / R ^ 2) := by
    apply mul_le_mul (by rw [norm_real, Real.norm_eq_abs]; exact le_add_of_nonneg_left zero_le_one)
      hA'' (norm_nonneg _)
    positivity
  refine ((norm_sub_le (ψ * A - ((m : ℂ) + 1) * A') ((x : ℂ) * A'')).trans
    (add_le_add_left (norm_sub_le (ψ * A) (((m : ℂ) + 1) * A')) _)).trans ?_
  simp only [norm_mul]
  refine (add_le_add (add_le_add H₁ H₂) H₃).trans_eq ?_
  change a / R * b + (M + 1) * (c / R) + R * (e / R ^ 2) = _
  field_simp
  exact mul_comm _ _

/-- The first recurrence bounds the scaled Euler derivative by the common integrable weight. -/
private lemma norm_eulerDerivative_B_le {M a b c e : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a)
    {m x : ℝ} (hm : m ∈ Icc (-M) M)
    {ψ A A' A'' B B' : ℂ}
    (hψ : ‖ψ‖ ≤ a / (1 + |x|)) (hA : ‖A‖ ≤ b)
    (hA' : ‖A'‖ ≤ c / (1 + |x|)) (hA'' : ‖A''‖ ≤ e / (1 + |x|) ^ (2 : ℕ))
    (hfirst : (x : ℂ) * A'' + ((m : ℂ) + 1) * A' - ψ * A + (x : ℂ) * B' + B / 2 = 0) :
    ‖(B + 2 * (x : ℂ) * B') / (2 * (Real.sqrt |x| : ℂ))‖ ≤
      (a * b + (M + 1) * c + e) * variationWeight x := by
  let H := ψ * A - ((m : ℂ) + 1) * A' - (x : ℂ) * A''
  have he : B + 2 * (x : ℂ) * B' = 2 * H := by dsimp only [H]; linear_combination 2 * hfirst
  rw [he, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), norm_div,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_div_of_nonneg_right (norm_eulerAmplitude_le hM ha hm hψ hA hA' hA'')
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [variationWeight, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (abs_nonneg x),
    ← Real.sqrt_eq_rpow]
  ring

/-- The pointwise Euler derivative estimate bounds variation by the integral of the majorant. -/
private lemma coefficient_variation_le_of_bounds {r d M ε : ℝ} (hd : 0 < d)
    (hrd : r + d < π ^ 2) (ha : (π - ε) ^ 2 < r) (hM : 0 ≤ M)
    {A B : ℝ → ℕ → ℂ → ℂ}
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(π ^ 2) < ζ.re}) (n : ℕ) {a b c e : ℝ} (hca : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hψ : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d 1, ‖perturbation (m : ℂ) z‖ ≤ a / (1 + ‖z‖))
    (hA : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d (1 / 2), ‖A m n z‖ ≤ b / (1 + ‖z‖) ^ (0 : ℝ))
    (hA' : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d (1 / 2),
      ‖deriv (A m n) z‖ ≤ c / (1 + ‖z‖) ^ (1 : ℝ))
    (hA'' : ∀ m ∈ Icc (-M) M, ∀ z ∈ wedge r d (1 / 2),
      ‖deriv (deriv (A m n)) z‖ ≤ e / (1 + ‖z‖) ^ (2 : ℝ))
    {m : ℝ} (hm : m ∈ Icc (-M) M) :
    eVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B m n x) (Ici (-((π - ε) ^ 2))) ≤
      ENNReal.ofReal (∫ x in Ici (-((π - ε) ^ 2)), (a * b + (M + 1) * c + e) *
        variationWeight x) := by
  let U := Ioi (-(π ^ 2))
  let s := Ici (-((π - ε) ^ 2))
  let g (x : ℝ) := B m n (x : ℂ)
  have hsub : s ⊆ U :=
    fun _ hx => (by linarith only [ha, hrd, hd] : -(π ^ 2) < -((π - ε) ^ 2)).trans_le hx
  have hcast (x : ℝ) (hx : x ∈ U) : (x : ℂ) ∈ {z : ℂ | -(π ^ 2) < z.re} := by
    simpa only [mem_ofPred_eq, ofReal_re, U, mem_Ioi] using hx
  have hdiff : ContDiffOn ℝ 1 g U := by
    intro x hx
    have H : ContDiffAt ℂ 1 (B m n) (x : ℂ) := ((hcoeff m hm).1.2.2.1 n).contDiffAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (hcast x hx))
      |>.of_le (by simp)
    exact ((H.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
  have hbound (x : ℝ) (hx : x ∈ s) :
      ‖(g x + 2 * (x : ℂ) * deriv g x) / (2 * (Real.sqrt |x| : ℂ))‖ ≤
        (a * b + (M + 1) * c + e) * variationWeight x := by
    have hU := hcast x (hsub hx)
    have hz : (x : ℂ) ∈ wedge r d (1 / 2) := mem_wedge_of_real hd.le (by norm_num)
      ((neg_lt_neg ha).trans_le hx)
    have hB := ((hcoeff m hm).1.2.2.1 n).differentiableOn (by simp) _ hU
    have hB' := hB.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hU)
    have hg' := hB'.hasDerivAt.comp_ofReal.deriv
    have hry := (hcoeff m hm).1.2.2.2.2.1 n (x : ℂ) hU
    change (x : ℂ) * deriv (deriv (A m n)) x + ((m : ℂ) + 1) * deriv (A m n) x -
      perturbation m x * A m n x + (x : ℂ) * deriv (B m n) x + B m n x / 2 = 0 at hry
    have hψ := hψ m hm (x : ℂ) (wedge_mono hd.le (by norm_num) (by norm_num) hz)
    specialize hA m hm (x : ℂ) hz
    specialize hA' m hm (x : ℂ) hz
    specialize hA'' m hm (x : ℂ) hz
    simp only [norm_real, Real.norm_eq_abs, Real.rpow_zero, div_one, Real.rpow_one,
      Real.rpow_two] at hψ hA hA' hA''
    rw [show deriv g x = deriv (B m n) x from hg']
    exact norm_eulerDerivative_B_le hM hca hm hψ hA hA' hA'' hry
  have K : 0 ≤ a * b + (M + 1) * c + e :=
    add_nonneg (add_nonneg (mul_nonneg hca hb) (mul_nonneg (by positivity) hc)) he
  rw [eVariationOn_sqrt_abs_mul_eq_lintegral_eNorm_eulerDerivative
    isOpen_Ioi hdiff measurableSet_Ici ordConnected_Ici hsub]
  have hI : IntegrableOn (fun x => (a * b + (M + 1) * c + e) * variationWeight x) s :=
    (integrableOn_variationWeight (neg_nonpos.mpr (sq_nonneg _))).const_mul _
  calc
    _ ≤ ∫⁻ x in s, ‖(a * b + (M + 1) * c + e) * variationWeight x‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ici (a := -((π - ε) ^ 2)))] with x hx
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg K (variationWeight_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ = _ := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hI]
      simp only [s, Real.norm_of_nonneg (mul_nonneg K (variationWeight_nonneg _))]

/-- Uniform variation bounds follow from the coefficient recurrences on nested wedges. -/
theorem exists_uniform_coefficient_variation_bound
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hεpi : ε < Real.pi)
    (A B : ℝ → ℕ → ℂ → ℂ)
    (hcoeff : ∀ m ∈ Icc (-M) M, IsCoefficientSequence m (A m) (B m)
      {ζ : ℂ | -(Real.pi ^ 2) < ζ.re}) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ∈ Icc (-M) M,
      BoundedVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B m n x)
        (Ici (-((Real.pi - ε) ^ 2))) ∧
      (eVariationOn (fun x : ℝ => (Real.sqrt |x| : ℂ) * B m n x)
        (Ici (-((Real.pi - ε) ^ 2)))).toReal ≤ C := by
  let r := ((π - ε) ^ 2 + π ^ 2) / 2
  let d := (π ^ 2 - r) / 2
  have hsq : (π - ε) ^ 2 < π ^ 2 :=
    pow_lt_pow_left₀ (by linarith only [hε]) (by linarith only [hεpi]) (by decide)
  have ha : (π - ε) ^ 2 < r := by dsimp only [r]; linarith only [hsq]
  have hr : 0 < r := by dsimp only [r]; positivity
  have hd : 0 < d := by dsimp only [d, r]; linarith only [hsq]
  have hrd : r + d < π ^ 2 := by dsimp only [d, r]; linarith only [hsq]
  obtain ⟨a, ha₀, hψ⟩ := exists_uniform_perturbation_bound (M := M) hr hd hrd
  obtain ⟨hA, hA', hA'', _, _⟩ := uniformWedgeBound_coefficients hr hd hrd hcoeff n
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨b, hb, hA⟩ := hA _ ht
  obtain ⟨c, hc, hA'⟩ := hA' _ ht
  obtain ⟨e, he, hA''⟩ := hA'' _ ht
  let C := ∫ x in Ici (-((π - ε) ^ 2)), (a * b + (M + 1) * c + e) * variationWeight x
  have hC : 0 ≤ C := integral_nonneg (fun x => mul_nonneg
    (add_nonneg (add_nonneg (mul_nonneg ha₀ hb) (mul_nonneg (by positivity) hc)) he)
    (variationWeight_nonneg x))
  refine ⟨C, hC, fun m hm => ?_⟩
  have h := coefficient_variation_le_of_bounds hd hrd ha hM hcoeff n ha₀ hb hc he hψ
    (fun m hm => hA ⟨m, hm⟩) (fun m hm => hA' ⟨m, hm⟩) (fun m hm => hA'' ⟨m, hm⟩) hm
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hC)⟩

end DLMF.Legendre.SimplePole.Variation
