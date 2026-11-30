/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The logarithmic map of the Lambert W construction

The logarithmic map, the level profile and the real inverses of `y e^y`. Injectivity and
surjectivity of `w ↦ w + log w` are proved through the level-curve profile
`F_b(θ) = (b - θ) cot θ + log ((b - θ)/sin θ)` of `Im (w + log w) = b` with `θ = arg w`, which
is strictly decreasing.

## Main definitions

* `lambertLogMap`: the map `w ↦ w + log w`.
* `lambertLevelProfile`: the level-curve profile `F_b`.
* `lambertOmegaDomain`, `lambertLogMapInv`: its image domain and inverse.
* `lambertRealUpper`, `lambertRealLower`: the real inverses of `y e^y`.

## Main results

* `lambertLogMap_injOn`, `exists_lambertLogMap_eq`: bijectivity of `w + log w`.
* `differentiableAt_lambertLogMapInv`: holomorphy of the inverse.

-/

public section

open Complex Filter Set

open scoped Topology Real ComplexConjugate

noncomputable section

namespace DLMF.Elementary

/-- The map `w ↦ w + log w`, the logarithm of `w e^w` on the slit plane. -/
@[expose]
def lambertLogMap (w : ℂ) : ℂ := w + Complex.log w

/-- The defining equation of `lambertLogMap`. -/
theorem lambertLogMap_def (w : ℂ) :
    lambertLogMap w = w + Complex.log w := rfl

/-- The real profile `F_b(θ)` of the level curve `Im (w + log w) = b`, with `θ = arg w`. -/
@[expose]
def lambertLevelProfile (b θ : ℝ) : ℝ :=
  (b - θ) * Real.cos θ / Real.sin θ + Real.log ((b - θ) / Real.sin θ)

/-- The defining equation of `lambertLevelProfile`. -/
theorem lambertLevelProfile_def (b θ : ℝ) :
    lambertLevelProfile b θ = (b - θ) * Real.cos θ / Real.sin θ + Real.log ((b - θ) / Real.sin θ)
        := rfl

/-- The real part of `w + log w`. -/
lemma lambertLogMap_re (w : ℂ) : (lambertLogMap w).re = w.re + Real.log ‖w‖ := by
  simp [lambertLogMap, Complex.log_re]

/-- The imaginary part of `w + log w`. -/
lemma lambertLogMap_im (w : ℂ) : (lambertLogMap w).im = w.im + arg w := by
  simp [lambertLogMap, Complex.log_im]

/-- Parametrization of the upper half-plane by `θ = arg w` and `b = Im (w + log w)`. -/
lemma lambertLogMap_param {w : ℂ} (hw : 0 < w.im) :
    0 < arg w ∧ arg w < π ∧ arg w < (lambertLogMap w).im ∧
      ‖w‖ = ((lambertLogMap w).im - arg w) / Real.sin (arg w) ∧
      (lambertLogMap w).re = lambertLevelProfile (lambertLogMap w).im (arg w) := by
  have h0 : 0 < arg w := lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le) (by
    intro h; have := arg_eq_zero_iff.mp h.symm; linarith [this.2])
  have hpi : arg w < π := arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have hs : 0 < Real.sin (arg w) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have him := norm_mul_sin_arg w
  have hre := norm_mul_cos_arg w
  have hb : (lambertLogMap w).im - arg w = w.im := by rw [lambertLogMap_im]; ring
  have hn : ‖w‖ = w.im / Real.sin (arg w) := by field_simp; linarith
  refine ⟨h0, hpi, by linarith, by rw [hb]; exact hn, ?_⟩
  rw [lambertLogMap_re, lambertLevelProfile, hb, ← hn, ← hre, ← him]
  field_simp

/-- The derivative of the level profile, `-((u + cos θ sin θ)² + sin⁴ θ)/(u sin² θ)`. -/
lemma hasDerivAt_lambertLevelProfile {b θ : ℝ} (hu : 0 < b - θ) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (lambertLevelProfile b)
      (-(((b - θ) + Real.cos θ * Real.sin θ) ^ 2 + Real.sin θ ^ 4) /
        ((b - θ) * Real.sin θ ^ 2)) θ := by
  have h1 : HasDerivAt (fun θ => (b - θ) * Real.cos θ / Real.sin θ)
      ((((-1) * Real.cos θ + (b - θ) * -Real.sin θ) * Real.sin θ -
        (b - θ) * Real.cos θ * Real.cos θ) / Real.sin θ ^ 2) θ :=
    ((((hasDerivAt_id θ).const_sub b).congr_deriv (by simp)).mul
      (Real.hasDerivAt_cos θ)).div (Real.hasDerivAt_sin θ) hs
  have h2 : HasDerivAt (fun θ => (b - θ) / Real.sin θ)
      (((-1) * Real.sin θ - (b - θ) * Real.cos θ) / Real.sin θ ^ 2) θ :=
    (((hasDerivAt_id θ).const_sub b).congr_deriv (by simp)).div (Real.hasDerivAt_sin θ) hs
  have hne : (b - θ) / Real.sin θ ≠ 0 := div_ne_zero hu.ne' hs
  refine (h1.add (h2.log hne)).congr_deriv ?_
  have hc := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination (2 * b * θ - b ^ 2 - θ ^ 2 + Real.sin θ ^ 2) * hc

/-- The level profile is strictly decreasing on `(0, min b π)`. -/
lemma strictAntiOn_lambertLevelProfile (b : ℝ) :
    StrictAntiOn (lambertLevelProfile b) (Ioo 0 (min b π)) := by
  have hprop : ∀ θ ∈ Ioo 0 (min b π), 0 < b - θ ∧ 0 < Real.sin θ := fun θ hθ =>
    ⟨by linarith [hθ.2, min_le_left b π],
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_lt_of_le hθ.2 (min_le_right _ _))⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro θ hθ
    obtain ⟨hu, hs⟩ := hprop θ hθ
    exact (hasDerivAt_lambertLevelProfile hu hs.ne').continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    obtain ⟨hu, hs⟩ := hprop θ hθ
    rw [(hasDerivAt_lambertLevelProfile hu hs.ne').deriv]
    apply div_neg_of_neg_of_pos
    · have : 0 < Real.sin θ ^ 4 := by positivity
      nlinarith [sq_nonneg ((b - θ) + Real.cos θ * Real.sin θ)]
    · positivity

/-- Conjugation symmetry of `w + log w` on the slit plane. -/
lemma lambertLogMap_conj {w : ℂ} (hw : w ∈ slitPlane) :
    lambertLogMap (conj w) = conj (lambertLogMap w) := by
  simp [lambertLogMap, Complex.log_conj w (Complex.slitPlane_arg_ne_pi hw)]

/-- Complex conjugation preserves the principal slit plane. -/
private lemma conj_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : conj w ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  simpa using hw

/-- The sign of `Im (w + log w)` is the sign of `Im w` on the slit plane. -/
lemma lambertLogMap_im_sign {w : ℂ} (hw : w ∈ slitPlane) :
    (0 < w.im → 0 < (lambertLogMap w).im) ∧ (w.im < 0 → (lambertLogMap w).im < 0) ∧
      (w.im = 0 → (lambertLogMap w).im = 0 ∧ 0 < w.re) := by
  rw [lambertLogMap_im]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · linarith [arg_nonneg_iff.mpr h.le]
  · linarith [arg_neg_iff.mpr h]
  · have hre : 0 < w.re := by
      rcases mem_slitPlane_iff.mp hw with h' | h'
      · exact h'
      · exact absurd h h'
    rw [h, arg_eq_zero_iff.mpr ⟨hre.le, h⟩]
    exact ⟨by simp, hre⟩

/-- Injectivity of `w + log w` on the upper half-plane. -/
lemma lambertLogMap_injOn_upper {w₁ w₂ : ℂ} (h₁ : 0 < w₁.im) (h₂ : 0 < w₂.im)
    (h : lambertLogMap w₁ = lambertLogMap w₂) : w₁ = w₂ := by
  obtain ⟨a1, b1, c1, n1, f1⟩ := lambertLogMap_param h₁
  obtain ⟨a2, b2, c2, n2, f2⟩ := lambertLogMap_param h₂
  set b := (lambertLogMap w₁).im
  have hb : (lambertLogMap w₂).im = b := by rw [← h]
  rw [hb] at c2 n2 f2
  have m1 : arg w₁ ∈ Ioo 0 (min b π) := ⟨a1, lt_min c1 b1⟩
  have m2 : arg w₂ ∈ Ioo 0 (min b π) := ⟨a2, lt_min c2 b2⟩
  have harg : arg w₁ = arg w₂ :=
    (strictAntiOn_lambertLevelProfile b).injOn m1 m2 (by rw [← f1, ← f2, h])
  exact ext_norm_arg (by rw [n1, n2, harg]) harg

/-- `x + log x` is injective on the positive reals. -/
private lemma add_log_injOn {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x + Real.log x = y + Real.log y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := Real.log_lt_log hx hxy; linarith
  · exact hxy
  · have := Real.log_lt_log hy hxy; linarith

/-- Injectivity of `w + log w` on the slit plane. -/
lemma lambertLogMap_injOn : InjOn lambertLogMap slitPlane := by
  intro w₁ h₁ w₂ h₂ h
  obtain ⟨p1, n1, z1⟩ := lambertLogMap_im_sign h₁
  obtain ⟨p2, n2, z2⟩ := lambertLogMap_im_sign h₂
  rcases lt_trichotomy w₁.im 0 with hi | hi | hi
  · have hi2 : w₂.im < 0 := by
      rcases lt_trichotomy w₂.im 0 with h' | h' | h'
      · exact h'
      · have := (z2 h').1; have := n1 hi; rw [h] at *; linarith
      · have := p2 h'; have := n1 hi; rw [h] at *; linarith
    have := lambertLogMap_injOn_upper (w₁ := conj w₁) (w₂ := conj w₂) (by simpa using hi)
      (by simpa using hi2) (by rw [lambertLogMap_conj h₁, lambertLogMap_conj h₂, h])
    exact (RingHom.injective _ this)
  · obtain ⟨hz, hr⟩ := z1 hi
    have hi2 : w₂.im = 0 := by
      rcases lt_trichotomy w₂.im 0 with h' | h' | h'
      · have := n2 h'; rw [h] at hz; linarith
      · exact h'
      · have := p2 h'; rw [h] at hz; linarith
    obtain ⟨_, hr2⟩ := z2 hi2
    have hre := congrArg Complex.re h
    rw [lambertLogMap_re, lambertLogMap_re] at hre
    have e1 : ‖w₁‖ = w₁.re := by
      rw [← norm_mul_cos_arg w₁, arg_eq_zero_iff.mpr ⟨hr.le, hi⟩]; simp
    have e2 : ‖w₂‖ = w₂.re := by
      rw [← norm_mul_cos_arg w₂, arg_eq_zero_iff.mpr ⟨hr2.le, hi2⟩]; simp
    rw [e1, e2] at hre
    exact Complex.ext (add_log_injOn hr hr2 hre) (by rw [hi, hi2])
  · have hi2 : 0 < w₂.im := by
      rcases lt_trichotomy w₂.im 0 with h' | h' | h'
      · have := n2 h'; have := p1 hi; rw [h] at *; linarith
      · have := (z2 h').1; have := p1 hi; rw [h] at *; linarith
      · exact h'
    exact lambertLogMap_injOn_upper hi hi2 h

/-- `u cos u ≤ sin u` on `(0, π)`. -/
private lemma mul_cos_le_sin {u : ℝ} (h0 : 0 < u) (hπ : u < π) : u * Real.cos u ≤ Real.sin u := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rcases le_or_gt (Real.cos u) 0 with hc | hc
  · nlinarith
  · have hu2 : u < π / 2 := by
      by_contra hh
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hh) (by linarith)
      linarith
    have := Real.le_tan h0.le hu2
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    exact this

/-- On the slit plane, `Im (w + log w) = ±π` forces `Re (w + log w) > -1`. -/
lemma neg_one_lt_lambertLogMap_re {w : ℂ} (hw : w ∈ slitPlane)
    (h : |(lambertLogMap w).im| = π) : -1 < (lambertLogMap w).re := by
  have key : ∀ v : ℂ, 0 < v.im → (lambertLogMap v).im = π → -1 < (lambertLogMap v).re := by
    intro v hv hb
    obtain ⟨a1, b1, -, -, f1⟩ := lambertLogMap_param hv
    rw [f1, hb, lambertLevelProfile]
    set θ := arg v
    have hu0 : 0 < π - θ := by linarith
    have hs : Real.sin θ = Real.sin (π - θ) := (Real.sin_pi_sub θ).symm
    have hc : Real.cos θ = -Real.cos (π - θ) := by rw [Real.cos_pi_sub]; ring
    have hsp : 0 < Real.sin (π - θ) := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
    have hmc := mul_cos_le_sin hu0 (by linarith : π - θ < π)
    have hlt := Real.sin_lt hu0
    have hlog : 0 < Real.log ((π - θ) / Real.sin θ) := by
      apply Real.log_pos; rw [hs, one_lt_div hsp]; exact hlt
    have h1 : -1 ≤ (π - θ) * Real.cos θ / Real.sin θ := by
      rw [hs, hc, le_div_iff₀ hsp]; nlinarith
    linarith
  obtain ⟨p1, n1, z1⟩ := lambertLogMap_im_sign hw
  rcases lt_trichotomy w.im 0 with hi | hi | hi
  · have hc := lambertLogMap_conj hw
    have := key (conj w) (by simpa using hi) (by
      rw [hc, conj_im, abs_of_neg (n1 hi)] at *; linarith)
    rwa [hc, conj_re] at this
  · rw [(z1 hi).1] at h; simp at h; linarith [Real.pi_pos]
  · exact key w hi (by rw [abs_of_pos (p1 hi)] at h; exact h)

/-- On the slit plane, `|Im (w + log w)| ≤ π` forces `Re w > -1`. -/
lemma neg_one_lt_re_of_abs_lambertLogMap_im_le {w : ℂ} (hw : w ∈ slitPlane)
    (h : |(lambertLogMap w).im| ≤ π) : -1 < w.re := by
  have key : ∀ v : ℂ, 0 < v.im → (lambertLogMap v).im ≤ π → -1 < v.re := by
    intro v hv hb
    obtain ⟨a1, b1, -, -, -⟩ := lambertLogMap_param hv
    have him := norm_mul_sin_arg v
    have hre := norm_mul_cos_arg v
    have himv : v.im = (lambertLogMap v).im - arg v := by rw [lambertLogMap_im]; ring
    set θ := arg v
    rcases le_or_gt 0 (Real.cos θ) with hc | hc
    · rw [← hre]; nlinarith [norm_nonneg v]
    · have hθ : π / 2 < θ := by
        by_contra hh
        have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (not_lt.mp hh)
        linarith
      have hu0 : 0 < π - θ := by linarith
      have ht := Real.lt_tan hu0 (by linarith : π - θ < π / 2)
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub] at ht
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi a1 b1
      have hlt : ‖v‖ * Real.sin θ < Real.sin θ / -Real.cos θ := by linarith
      rw [lt_div_iff₀ (by linarith)] at hlt
      rw [← hre]; nlinarith
  obtain ⟨p1, n1, z1⟩ := lambertLogMap_im_sign hw
  rcases lt_trichotomy w.im 0 with hi | hi | hi
  · have hc := lambertLogMap_conj hw
    have := key (conj w) (by simpa using hi) (by
      rw [hc, conj_im]; rw [abs_le] at h; linarith)
    simpa using this
  · linarith [(z1 hi).2]
  · exact key w hi (le_trans (le_abs_self _) h)

/-- On the slit plane, `|Im (w + log w)| ≥ π` forces `‖w‖ ≥ 1`. -/
lemma one_le_norm_of_pi_le_abs_lambertLogMap_im {w : ℂ} (hw : w ∈ slitPlane)
    (h : π ≤ |(lambertLogMap w).im|) : 1 ≤ ‖w‖ := by
  have key : ∀ v : ℂ, 0 < v.im → π ≤ (lambertLogMap v).im → 1 ≤ ‖v‖ := by
    intro v hv hb
    obtain ⟨a1, b1, -, -, -⟩ := lambertLogMap_param hv
    have him := norm_mul_sin_arg v
    have himv : v.im = (lambertLogMap v).im - arg v := by rw [lambertLogMap_im]; ring
    set θ := arg v
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi a1 b1
    have hle := Real.sin_le (by linarith : (0 : ℝ) ≤ π - θ)
    rw [Real.sin_pi_sub] at hle
    by_contra hh
    have : ‖v‖ * Real.sin θ < Real.sin θ := by nlinarith
    linarith
  obtain ⟨p1, n1, z1⟩ := lambertLogMap_im_sign hw
  rcases lt_trichotomy w.im 0 with hi | hi | hi
  · have hc := lambertLogMap_conj hw
    have := key (conj w) (by simpa using hi) (by
      rw [hc, conj_im, abs_of_neg (n1 hi)] at *; linarith)
    simpa using this
  · rw [(z1 hi).1] at h; simp at h; linarith [Real.pi_pos]
  · exact key w hi (by rw [abs_of_pos (p1 hi)] at h; exact h)

/-- A bound on `w` in terms of `w + log w`. -/
lemma norm_le_of_lambertLogMap (w : ℂ) : ‖w‖ ≤ 2 * (‖lambertLogMap w‖ + π) := by
  have hlog : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    gcongr
    exact abs_arg_le_pi w
  have htri : ‖w‖ ≤ ‖lambertLogMap w‖ + ‖Complex.log w‖ := by
    have : w = lambertLogMap w - Complex.log w := by simp [lambertLogMap]
    calc ‖w‖ = ‖lambertLogMap w - Complex.log w‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  have hn := norm_nonneg (lambertLogMap w)
  rcases le_or_gt ‖w‖ 1 with h1 | h1
  · nlinarith [Real.two_le_pi]
  · have hl : Real.log ‖w‖ ≤ ‖w‖ / 2 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ / 2)
      nlinarith [sq_nonneg (‖w‖ / 2 - 1)]
    rw [abs_of_pos (Real.log_pos h1)] at hlog
    linarith

/-- `sin` tends to `0⁺` at `0⁺`. -/
private lemma tendsto_sin_nhdsGT_zero :
    Tendsto Real.sin (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have := Real.continuous_sin.tendsto 0; rw [Real.sin_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

/-- `sin` tends to `0⁺` at `π⁻`. -/
private lemma tendsto_sin_nhdsLT_pi :
    Tendsto Real.sin (𝓝[<] π) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have := Real.continuous_sin.tendsto π; rw [Real.sin_pi] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

/-- The level profile tends to `+∞` at `0⁺`. -/
private lemma tendsto_lambertLevelProfile_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (lambertLevelProfile b) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun θ => (Real.sin θ)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsGT_zero
  have hc1 : Tendsto (fun θ : ℝ => (b - θ) * Real.cos θ) (𝓝[>] 0) (𝓝 b) := by
    have : Continuous (fun θ : ℝ => (b - θ) * Real.cos θ) := by fun_prop
    have h := this.tendsto 0
    simp only [sub_zero, Real.cos_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun θ : ℝ => b - θ) (𝓝[>] 0) (𝓝 b) := by
    have h : Tendsto (fun θ : ℝ => b - θ) (𝓝 0) (𝓝 (b - 0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hA := hc1.pos_mul_atTop hb hinv
  have hB := Real.tendsto_log_atTop.comp (hc2.pos_mul_atTop hb hinv)
  refine (hA.atTop_add_atTop hB).congr fun θ => ?_
  simp [lambertLevelProfile, div_eq_mul_inv]

/-- The level profile tends to `-∞` at `b⁻` when `b < π`. -/
private lemma tendsto_lambertLevelProfile_lt_pi {b : ℝ} (hb : 0 < b) (hbπ : b < π) :
    Tendsto (lambertLevelProfile b) (𝓝[<] b) atBot := by
  have hsb : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb hbπ).ne'
  have hA : Tendsto (fun θ => (b - θ) * Real.cos θ / Real.sin θ) (𝓝[<] b) (𝓝 0) := by
    have hcont : ContinuousAt (fun θ => (b - θ) * Real.cos θ / Real.sin θ) b :=
      ((continuousAt_const.sub continuousAt_id).mul Real.continuous_cos.continuousAt).div
        Real.continuous_sin.continuousAt hsb
    have h := hcont.tendsto
    simp only [sub_self, zero_mul, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun θ => (b - θ) / Real.sin θ) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt (fun θ => (b - θ) / Real.sin θ) b :=
        (continuousAt_const.sub continuousAt_id).div Real.continuous_sin.continuousAt hsb
      have h := hcont.tendsto
      simp only [sub_self, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hb] with θ hθ
      exact div_pos (by linarith [hθ.2])
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]))
  exact hA.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hq)

/-- The level profile tends to `-∞` at `π⁻` when `b > π`. -/
private lemma tendsto_lambertLevelProfile_gt_pi {b : ℝ} (hbπ : π < b) :
    Tendsto (lambertLevelProfile b) (𝓝[<] π) atBot := by
  set N : ℝ → ℝ := fun θ => (b - θ) * Real.cos θ - Real.sin θ * Real.log (Real.sin θ)
  have hN : Tendsto N (𝓝[<] π) (𝓝 (-(b - π))) := by
    have hcont : Continuous N := by
      simp only [N]
      exact ((continuous_const.sub continuous_id).mul Real.continuous_cos).sub
        (Real.continuous_mul_log.comp Real.continuous_sin :)
    have h := hcont.tendsto π
    simp only [N, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, mul_neg, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun θ => (Real.sin θ)⁻¹) (𝓝[<] π) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsLT_pi
  have hL : Tendsto (fun θ : ℝ => Real.log (b - θ)) (𝓝[<] π) (𝓝 (Real.log (b - π))) := by
    have hcont : ContinuousAt (fun θ : ℝ => Real.log (b - θ)) π :=
      (continuousAt_const.sub continuousAt_id).log (by simpa using (sub_pos.mpr hbπ).ne')
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := (hN.neg_mul_atTop (by linarith) hinv).atBot_add hL
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  simp only [N, lambertLevelProfile]
  rw [Real.log_div (by linarith [hθ.2]) hs.ne']
  field_simp
  ring

/-- The level profile tends to `-1` at `π⁻` when `b = π`. -/
private lemma tendsto_lambertLevelProfile_pi :
    Tendsto (lambertLevelProfile π) (𝓝[<] π) (𝓝 (-1)) := by
  set G : ℝ → ℝ := fun θ => Real.cos θ / Real.sinc (π - θ) - Real.log (Real.sinc (π - θ))
  have hG : Tendsto G (𝓝[<] π) (𝓝 (-1)) := by
    have hs : Continuous fun θ : ℝ => Real.sinc (π - θ) :=
      Real.continuous_sinc.comp (continuous_const.sub continuous_id)
    have hcont : ContinuousAt G π := by
      apply ContinuousAt.sub
      · exact Real.continuous_cos.continuousAt.div hs.continuousAt (by simp)
      · exact hs.continuousAt.log (by simp)
    have h := hcont.tendsto
    simp only [G, sub_self, Real.sinc_zero, Real.cos_pi, div_one, Real.log_one,
      sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hG.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
  have hu : π - θ ≠ 0 := by linarith [hθ.2]
  have hs : 0 < Real.sin (π - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2])
    (by linarith [hθ.1])
  simp only [G, lambertLevelProfile, Real.sinc_of_ne_zero hu, Real.sin_pi_sub] at hs ⊢
  rw [Real.log_div hs.ne' hu, Real.log_div hu hs.ne']
  field_simp
  ring

/-- Surjectivity of `w + log w` from the upper half-plane onto the admissible upper values. -/
lemma exists_lambertLogMap_eq_upper {a b : ℝ} (hb : 0 < b) (hπ : b ≠ π ∨ -1 < a) :
    ∃ w : ℂ, 0 < w.im ∧ lambertLogMap w = ⟨a, b⟩ := by
  set m := min b π
  have hm : 0 < m := lt_min hb Real.pi_pos
  -- a point near `0` above level `a`
  obtain ⟨θ₁, h₁a, h₁m⟩ := (((tendsto_lambertLevelProfile_zero hb).eventually
    (eventually_gt_atTop a)).and (Ioo_mem_nhdsGT (half_pos hm))).exists
  -- a point near `m` below level `a`
  have hlow : ∃ θ₂ ∈ Ioo (m / 2) m, lambertLevelProfile b θ₂ < a := by
    rcases lt_trichotomy b π with hbπ | hbπ | hbπ
    · have hmb : m = b := min_eq_left hbπ.le
      obtain ⟨θ, h1, h2⟩ := (((tendsto_lambertLevelProfile_lt_pi hb hbπ).eventually
        (eventually_lt_atBot a)).and (Ioo_mem_nhdsLT (by rw [← hmb]; exact half_lt_self hm))).exists
      exact ⟨θ, ⟨h2.1, by rw [hmb]; exact h2.2⟩, h1⟩
    · have hmb : m = π := by simp [m, hbπ]
      have ha : -1 < a := hπ.resolve_left (not_not.mpr hbπ)
      subst hbπ
      obtain ⟨θ, h1, h2⟩ := ((tendsto_lambertLevelProfile_pi.eventually
        (eventually_lt_nhds ha)).and (Ioo_mem_nhdsLT (by rw [← hmb]; exact half_lt_self hm))).exists
      exact ⟨θ, ⟨h2.1, by rw [hmb]; exact h2.2⟩, h1⟩
    · have hmb : m = π := min_eq_right hbπ.le
      obtain ⟨θ, h1, h2⟩ := (((tendsto_lambertLevelProfile_gt_pi hbπ).eventually
        (eventually_lt_atBot a)).and (Ioo_mem_nhdsLT (by rw [← hmb]; exact half_lt_self hm))).exists
      exact ⟨θ, ⟨h2.1, by rw [hmb]; exact h2.2⟩, h1⟩
  obtain ⟨θ₂, h₂m, h₂a⟩ := hlow
  have hprop : ∀ θ ∈ Icc θ₁ θ₂, 0 < b - θ ∧ 0 < Real.sin θ ∧ 0 < θ ∧ θ < π := fun θ hθ =>
    ⟨by linarith [hθ.2, h₂m.2, min_le_left b π],
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, h₁m.1])
        (by linarith [hθ.2, h₂m.2, min_le_right b π]),
      by linarith [hθ.1, h₁m.1], by linarith [hθ.2, h₂m.2, min_le_right b π]⟩
  have hcont : ContinuousOn (lambertLevelProfile b) (Icc θ₁ θ₂) := fun θ hθ =>
    (hasDerivAt_lambertLevelProfile (hprop θ hθ).1
      (hprop θ hθ).2.1.ne').continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, hFθ⟩ := intermediate_value_Icc' (by linarith [h₁m.2, h₂m.1]) hcont
    ⟨h₂a.le, h₁a.le⟩
  obtain ⟨hu, hs, h0, hπ'⟩ := hprop θ hθ
  set r := (b - θ) / Real.sin θ
  have hr : 0 < r := div_pos hu hs
  set w : ℂ := (r : ℂ) * (Complex.cos θ + Complex.sin θ * I)
  have hwim : w.im = b - θ := by
    have : w.im = r * Real.sin θ := by
      simp only [w, mul_im, ofReal_re, ofReal_im, add_im, add_re, mul_re, I_re, I_im,
        ← ofReal_cos, ← ofReal_sin]
      simp
    rw [this]; simp only [r]; field_simp
  have hwre : w.re = r * Real.cos θ := by
    simp only [w, mul_im, ofReal_re, ofReal_im, add_im, add_re, mul_re, I_re, I_im,
      ← ofReal_cos, ← ofReal_sin]
    simp
  have hwarg : arg w = θ := arg_mul_cos_add_sin_mul_I hr ⟨by linarith, hπ'.le⟩
  have hwnorm : ‖w‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_cos_add_sin_mul_I, mul_one]
  refine ⟨w, by rw [hwim]; exact hu, Complex.ext ?_ ?_⟩
  · rw [lambertLogMap_re, hwre, hwnorm, ← hFθ, lambertLevelProfile]
    simp only [r]; ring
  · rw [lambertLogMap_im, hwim, hwarg]; simp

/-- The image domain of `w + log w` on the slit plane: the plane minus the half-lines
`Im ζ = ±π`, `Re ζ ≤ -1`. -/
@[expose]
def lambertOmegaDomain : Set ℂ := {ζ | -1 < ζ.re ∨ |ζ.im| ≠ π}

/-- Membership in `lambertOmegaDomain`. -/
theorem mem_lambertOmegaDomain {ζ} :
    ζ ∈ lambertOmegaDomain ↔ -1 < ζ.re ∨ |ζ.im| ≠ π := Iff.rfl

/-- The image domain is open. -/
lemma isOpen_lambertOmegaDomain : IsOpen lambertOmegaDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).union
    (isOpen_ne_fun (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- `w + log w` maps the slit plane into `lambertOmegaDomain`. -/
lemma lambertLogMap_mem_lambertOmegaDomain {w : ℂ} (hw : w ∈ slitPlane) :
    lambertLogMap w ∈ lambertOmegaDomain := by
  by_cases h : |(lambertLogMap w).im| = π
  · exact Or.inl (neg_one_lt_lambertLogMap_re hw h)
  · exact Or.inr h

/-- `x + log x` attains every real value on the positive reals. -/
private lemma exists_add_log_eq (a : ℝ) : ∃ r : ℝ, 0 < r ∧ r + Real.log r = a := by
  set r₁ := Real.exp (-|a| - 1)
  set r₂ := |a| + 1
  have h1 : r₁ < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]; apply Real.exp_lt_exp.mpr; linarith [abs_nonneg a]
  have hr₁ : 0 < r₁ := Real.exp_pos _
  have hr₂ : 1 ≤ r₂ := by linarith [abs_nonneg a]
  have hcont : ContinuousOn (fun r => r + Real.log r) (Icc r₁ r₂) := by
    apply ContinuousOn.add continuousOn_id
    exact Real.continuousOn_log.mono fun r hr => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [hr.1]
  have hv1 : r₁ + Real.log r₁ ≤ a := by
    simp only [r₁, Real.log_exp]; linarith [neg_abs_le a]
  have hv2 : a ≤ r₂ + Real.log r₂ := by
    have := Real.log_nonneg hr₂; simp only [r₂] at *; linarith [le_abs_self a]
  obtain ⟨r, hr, hra⟩ := intermediate_value_Icc (by linarith) hcont ⟨hv1, hv2⟩
  exact ⟨r, by linarith [hr.1], hra⟩

/-- Surjectivity of `w + log w` from the slit plane onto `lambertOmegaDomain`. -/
lemma exists_lambertLogMap_eq {ζ : ℂ} (hζ : ζ ∈ lambertOmegaDomain) :
    ∃ w ∈ slitPlane, lambertLogMap w = ζ := by
  rcases lt_trichotomy ζ.im 0 with h | h | h
  · obtain ⟨v, hv, hgv⟩ := exists_lambertLogMap_eq_upper (a := ζ.re) (b := -ζ.im)
      (by linarith) (by
        rcases hζ with h' | h'
        · exact Or.inr h'
        · left; rw [abs_of_neg h] at h'; exact h')
    have hvS : v ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hv.ne')
    refine ⟨conj v, conj_mem_slitPlane hvS, ?_⟩
    rw [lambertLogMap_conj hvS, hgv]
    apply Complex.ext <;> simp
  · obtain ⟨r, hr, hra⟩ := exists_add_log_eq ζ.re
    refine ⟨r, mem_slitPlane_iff.mpr (Or.inl (by simpa using hr)), Complex.ext ?_ ?_⟩
    · rw [lambertLogMap_re]; simp [abs_of_pos hr, hra]
    · rw [lambertLogMap_im, h]; simp [arg_ofReal_of_nonneg hr.le]
  · obtain ⟨v, hv, hgv⟩ := exists_lambertLogMap_eq_upper (a := ζ.re) (b := ζ.im) h (by
        rcases hζ with h' | h'
        · exact Or.inr h'
        · left; rw [abs_of_pos h] at h'; exact h')
    exact ⟨v, mem_slitPlane_iff.mpr (Or.inr hv.ne'), by rw [hgv]⟩

/-- The inverse of `w ↦ w + log w` on `lambertOmegaDomain` (Wright's omega function off its
cuts), totalized by `0` elsewhere. -/
@[irreducible] def lambertLogMapInv (ζ : ℂ) : ℂ :=
  open Classical in if h : ∃ w ∈ slitPlane, lambertLogMap w = ζ then h.choose else 0

/-- The inverse lands in the slit plane and inverts `w + log w`. -/
lemma lambertLogMapInv_spec {ζ : ℂ} (hζ : ζ ∈ lambertOmegaDomain) :
    lambertLogMapInv ζ ∈ slitPlane ∧ lambertLogMap (lambertLogMapInv ζ) = ζ := by
  have h := exists_lambertLogMap_eq hζ
  unfold lambertLogMapInv
  split_ifs
  exact h.choose_spec

/-- The inverse is a left inverse on the slit plane. -/
lemma lambertLogMapInv_lambertLogMap {w : ℂ} (hw : w ∈ slitPlane) :
    lambertLogMapInv (lambertLogMap w) = w := by
  obtain ⟨h1, h2⟩ := lambertLogMapInv_spec (lambertLogMap_mem_lambertOmegaDomain hw)
  exact lambertLogMap_injOn h1 hw h2

/-- The inverse of `w + log w` is complex differentiable on `lambertOmegaDomain`. -/
lemma differentiableAt_lambertLogMapInv {ζ : ℂ} (hζ : ζ ∈ lambertOmegaDomain) :
    DifferentiableAt ℂ lambertLogMapInv ζ := by
  obtain ⟨hw0, hgw0⟩ := lambertLogMapInv_spec hζ
  set w0 := lambertLogMapInv ζ
  have hg : HasStrictDerivAt lambertLogMap (1 + w0⁻¹) w0 :=
    (hasStrictDerivAt_id w0).add (hasStrictDerivAt_log hw0)
  have hne : 1 + w0⁻¹ ≠ 0 := by
    intro h
    have hw0' : w0 ≠ 0 := slitPlane_ne_zero hw0
    have : w0 = -1 := by field_simp at h; linear_combination h
    rw [this] at hw0; norm_num [mem_slitPlane_iff] at hw0
  set φ := hg.localInverse lambertLogMap (1 + w0⁻¹) w0 hne
  have hφd : HasStrictDerivAt φ (1 + w0⁻¹)⁻¹ (lambertLogMap w0) := hg.to_localInverse hne
  have hφ0 : φ (lambertLogMap w0) = w0 := (hg.eventually_left_inverse hne).self_of_nhds
  have hφc : ContinuousAt φ (lambertLogMap w0) := hφd.hasDerivAt.continuousAt
  have hev : lambertLogMapInv =ᶠ[𝓝 (lambertLogMap w0)] φ := by
    have hS : φ ⁻¹' slitPlane ∈ 𝓝 (lambertLogMap w0) :=
      hφc.preimage_mem_nhds (by rw [hφ0]; exact isOpen_slitPlane.mem_nhds hw0)
    filter_upwards [hS, hg.eventually_right_inverse hne] with y hy1 hy2
    rw [← hy2, lambertLogMapInv_lambertLogMap hy1, hy2]
  rw [← hgw0]
  exact (hφd.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt

/-- Continuity of the inverse on its domain. -/
lemma continuousAt_lambertLogMapInv {ζ : ℂ} (hζ : ζ ∈ lambertOmegaDomain) :
    ContinuousAt lambertLogMapInv ζ :=
  (differentiableAt_lambertLogMapInv hζ).continuousAt

/-- `exp (w + log w) = w e^w` for `w ≠ 0`. -/
lemma exp_lambertLogMap {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (lambertLogMap w) = w * Complex.exp w := by
  rw [lambertLogMap, Complex.exp_add, Complex.exp_log hw, mul_comm]

/-! ### Real inverses of `y e^y` -/

/-- `y ↦ y e^y` is strictly increasing on `[-1, ∞)`. -/
lemma strictMonoOn_mul_exp_Ici :
    StrictMonoOn (fun y : ℝ => y * Real.exp y) (Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    have : deriv (fun y : ℝ => y * Real.exp y) y = (y + 1) * Real.exp y := by
      have := (hasDerivAt_id y).fun_mul (Real.hasDerivAt_exp y)
      simp only [id] at this; rw [this.deriv]; ring
    rw [this]; exact mul_pos (by simp at hy; linarith) (Real.exp_pos _)

/-- `y ↦ y e^y` is strictly decreasing on `(-∞, -1]`. -/
lemma strictAntiOn_mul_exp_Iic :
    StrictAntiOn (fun y : ℝ => y * Real.exp y) (Iic (-1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro y hy
    rw [interior_Iic] at hy
    have : deriv (fun y : ℝ => y * Real.exp y) y = (y + 1) * Real.exp y := by
      have := (hasDerivAt_id y).fun_mul (Real.hasDerivAt_exp y)
      simp only [id] at this; rw [this.deriv]; ring
    rw [this]; exact mul_neg_of_neg_of_pos (by simp at hy; linarith) (Real.exp_pos _)

/-- The real solution `y ≥ -1` of `y e^y = x`, totalized by `0`. -/
@[irreducible] def lambertRealUpper (x : ℝ) : ℝ :=
  open Classical in if h : ∃ y : ℝ, -1 ≤ y ∧ y * Real.exp y = x then h.choose else 0

/-- The real solution `y ≤ -1` of `y e^y = x`, totalized by `0`. -/
@[irreducible] def lambertRealLower (x : ℝ) : ℝ :=
  open Classical in if h : ∃ y : ℝ, y ≤ -1 ∧ y * Real.exp y = x then h.choose else 0

/-- The upper real inverse on `[-1/e, 0]`. -/
lemma lambertRealUpper_spec {x : ℝ} (hx : -Real.exp (-1) ≤ x) (hx0 : x ≤ 0) :
    -1 ≤ lambertRealUpper x ∧ lambertRealUpper x * Real.exp (lambertRealUpper x) = x := by
  have h : ∃ y : ℝ, -1 ≤ y ∧ y * Real.exp y = x := by
    have hcont : ContinuousOn (fun y : ℝ => y * Real.exp y) (Icc (-1) 0) :=
      (continuous_id.mul Real.continuous_exp).continuousOn
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc (by norm_num) hcont
      ⟨by simpa using hx, by simpa using hx0⟩
    exact ⟨y, hy.1, hyx⟩
  unfold lambertRealUpper
  split_ifs
  exact h.choose_spec

/-- The lower real inverse on `[-1/e, 0)`. -/
lemma lambertRealLower_spec {x : ℝ} (hx : -Real.exp (-1) ≤ x) (hx0 : x < 0) :
    lambertRealLower x ≤ -1 ∧ lambertRealLower x * Real.exp (lambertRealLower x) = x := by
  have h : ∃ y : ℝ, y ≤ -1 ∧ y * Real.exp y = x := by
    set t := max 1 (2 / -x)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht2 : 2 / -x ≤ t := le_max_right _ _
    have hval : x ≤ -t * Real.exp (-t) := by
      have he := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t)
      have hpos : 0 < Real.exp t := Real.exp_pos t
      rw [Real.exp_neg, neg_mul, ← div_eq_mul_inv, le_neg, div_le_iff₀ hpos]
      rw [div_le_iff₀ (by linarith)] at ht2
      nlinarith
    have hcont : ContinuousOn (fun y : ℝ => y * Real.exp y) (Icc (-t) (-1)) :=
      (continuous_id.mul Real.continuous_exp).continuousOn
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc' (by linarith) hcont
      ⟨by simpa using hx, hval⟩
    exact ⟨y, hy.2, hyx⟩
  unfold lambertRealLower
  split_ifs
  exact h.choose_spec

end DLMF.Elementary
