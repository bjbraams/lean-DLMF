/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.Hyperbolic
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Complex.Sqrt
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMFMathlib.Analysis.Complex.Sqrt
import DLMF.Elementary.Hyperbolic.Products
import DLMF.Elementary.Basic.InverseHyperbolic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Principal inverse hyperbolic branches and cut values

The principal inverse hyperbolic functions have logarithmic formulas and
one-sided cut values with the branch conventions of DLMF 4.37.11–4.37.25.
Square-root and logarithm arguments retain their explicit half-plane hypotheses.

## Main results

* `arccosh_neg`.
* `arcsinh_log`.
* `arccosh_log_half`.
* `arccosh_inner_cut`.
* `arctanh_cut`.

## Upstream results

* `Complex.sqrt_im_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.
* `Complex.sqrt_re_nonneg` from `TauCeti.Analysis.Complex.Sqrt`.
* `Complex.sqrt_re_pos_iff` from `TauCeti.Analysis.Complex.Sqrt`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace DLMF.Elementary

/-- The principal square root of `-w` for `w` in the upper half-plane. -/
private lemma complexSqrt_neg_of_im_pos {w : ℂ} (h : 0 < w.im) :
    Complex.sqrt (-w) = -I*Complex.sqrt w := by
  apply Complex.sqrt_eq_of_sq_eq_of_re_pos
  · rw [mul_pow, Complex.sq_sqrt]; simp
  · have him : (Complex.sqrt w).im = Real.sqrt ((‖w‖ - w.re)/2) := by
      rw [Complex.sqrt]; exact Complex.cpow_inv_two_im_eq_sqrt h.le
    have hlt : w.re < ‖w‖ := lt_of_le_of_lt (le_abs_self _) (Complex.abs_re_lt_norm.mpr h.ne')
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, neg_neg, him]
    exact Real.sqrt_pos.mpr (by linarith)

/-- The principal square root of `-w` for `w` in the lower half-plane. -/
private lemma complexSqrt_neg_of_im_neg {w : ℂ} (h : w.im < 0) :
    Complex.sqrt (-w) = I*Complex.sqrt w := by
  apply Complex.sqrt_eq_of_sq_eq_of_re_pos
  · rw [mul_pow, Complex.sq_sqrt]; simp
  · have him : (Complex.sqrt w).im = -Real.sqrt ((‖w‖ - w.re)/2) := by
      rw [Complex.sqrt]; exact Complex.cpow_inv_two_im_eq_neg_sqrt h
    have hlt : w.re < ‖w‖ := lt_of_le_of_lt (le_abs_self _) (Complex.abs_re_lt_norm.mpr h.ne)
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, him, neg_neg]
    exact Real.sqrt_pos.mpr (by linarith)

/-- The principal logarithm of `-u` for `u` in the upper half-plane. -/
private lemma complexLog_neg_of_im_pos {u : ℂ} (h : 0 < u.im) :
    Complex.log (-u) = Complex.log u - π*I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

/-- The principal logarithm of `-u` for `u` in the lower half-plane. -/
private lemma complexLog_neg_of_im_neg {u : ℂ} (h : u.im < 0) :
    Complex.log (-u) = Complex.log u + π*I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]



/-- Corrected principal-branch sign: E20 at z=±i contradicts the printed E11 sign pairing. -/
@[dlmf 4.37.E11]
theorem arccosh_neg {z : ℂ} (hz : z.im≠0) :
    arccosh (-z)=arccosh z-(if 0<z.im then 1 else -1)*π*I := by
  have hI : (I:ℂ)^2 = -1 := by simp
  have e1 : -z-1 = -(z+1) := by ring
  have e2 : -z+1 = -(z-1) := by ring
  unfold arccosh
  rw [e1, e2]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have h1 : (z+1).im < 0 := by simpa using hn
    have h2 : (z-1).im < 0 := by simpa using hn
    rw [complexSqrt_neg_of_im_neg h1, complexSqrt_neg_of_im_neg h2]
    simp only [not_lt.mpr hn.le, ↓reduceIte]
    have hu : (z + Complex.sqrt (z-1)*Complex.sqrt (z+1)).im < 0 := by
      have a1 := Complex.sqrt_re_nonneg (z-1)
      have a2 := Complex.sqrt_re_nonneg (z+1)
      have b1 := Complex.sqrt_im_nonpos_of_im_neg h2
      have b2 := Complex.sqrt_im_nonpos_of_im_neg h1
      simp only [Complex.add_im, Complex.mul_im]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos a1 b2, mul_nonpos_of_nonneg_of_nonpos a2 b1]
    have hx : -z + I*Complex.sqrt (z+1)*(I*Complex.sqrt (z-1)) =
        -(z + Complex.sqrt (z-1)*Complex.sqrt (z+1)) := by
      linear_combination Complex.sqrt (z+1)*Complex.sqrt (z-1)*hI
    rw [hx, complexLog_neg_of_im_neg hu]
    ring
  · have h1 : 0 < (z+1).im := by simpa using hp
    have h2 : 0 < (z-1).im := by simpa using hp
    rw [complexSqrt_neg_of_im_pos h1, complexSqrt_neg_of_im_pos h2]
    simp only [hp, ↓reduceIte]
    have hu : 0 < (z + Complex.sqrt (z-1)*Complex.sqrt (z+1)).im := by
      have a1 := Complex.sqrt_re_nonneg (z-1)
      have a2 := Complex.sqrt_re_nonneg (z+1)
      have b1 := Complex.sqrt_im_nonneg h2.le
      have b2 := Complex.sqrt_im_nonneg h1.le
      simp only [Complex.add_im, Complex.mul_im]
      nlinarith [mul_nonneg a1 b2, mul_nonneg a2 b1]
    have hx : -z + -I*Complex.sqrt (z+1)*(-I*Complex.sqrt (z-1)) =
        -(z + Complex.sqrt (z-1)*Complex.sqrt (z+1)) := by
      linear_combination Complex.sqrt (z+1)*Complex.sqrt (z-1)*hI
    rw [hx, complexLog_neg_of_im_pos hu]
    ring

/-- The reciprocal version of the corrected principal arccosh sign relation. -/
@[dlmf 4.37.E14]
theorem arcsech_neg {z : ℂ} (hz : z.im≠0) :
    arcsech (-z)=arcsech z+(if 0<z.im then 1 else -1)*π*I := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have him : (z⁻¹).im = -z.im / Complex.normSq z := by rw [Complex.inv_im]
  have hi : (z⁻¹).im ≠ 0 := by rw [him]; exact div_ne_zero (neg_ne_zero.mpr hz) hn.ne'
  rw [arcsech, arcsech, inv_neg, arccosh_neg hi]
  rcases lt_or_gt_of_ne hz with h | h
  · have : 0 < (z⁻¹).im := by rw [him]; exact div_pos (by linarith) hn
    simp only [this, not_lt.mpr h.le, ↓reduceIte]; ring
  · have : ¬ 0 < (z⁻¹).im := by rw [him];
                                exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
                                  (by linarith) hn.le)
    simp only [this, h, ↓reduceIte]; ring

/-- DLMF 4.37.16: the principal value `arcsinh z = log (√(z² + 1) + z)`, with the principal
logarithm and square root; this is the definition of `arcsinh`. -/
@[dlmf 4.37.E16]
theorem arcsinh_log {z : ℂ} : arcsinh z=Complex.log (Complex.sqrt (z^2+1)+z) := by
  rfl

/-- The principal square root is continuous off the open negative real axis. -/
private lemma continuousAt_complexSqrt {w : ℂ} (h : 0 ≤ w.re ∨ w.im ≠ 0) :
    ContinuousAt Complex.sqrt w := by
  have := Complex.continuousAt_cpow_const_of_re_pos (w := (2⁻¹:ℂ)) h (by norm_num)
  exact this

/-- One-sided limit of the principal square root at the cut, from the upper half-plane. -/
private lemma tendsto_complexSqrt_cut_upper {f : ℝ → ℂ} {l : Filter ℝ} {w₀ : ℂ}
    (hf : Tendsto f l (𝓝 w₀)) (hre : w₀.re ≤ 0) (him : ∀ᶠ ε in l, 0 < (f ε).im) :
    Tendsto (fun ε => Complex.sqrt (f ε)) l (𝓝 (I*Complex.sqrt (-w₀))) := by
  have hc := ((continuousAt_complexSqrt (w := -w₀) (Or.inl (by simp; linarith))).tendsto.comp
    hf.neg).const_mul I
  refine hc.congr' (him.mono fun ε hε => ?_)
  simp only [Function.comp_apply]
  rw [complexSqrt_neg_of_im_pos hε]
  linear_combination (-(Complex.sqrt (f ε))) * (by simp : (I:ℂ)^2 = -1)

/-- One-sided limit of the principal square root at the cut, from the lower half-plane. -/
private lemma tendsto_complexSqrt_cut_lower {f : ℝ → ℂ} {l : Filter ℝ} {w₀ : ℂ}
    (hf : Tendsto f l (𝓝 w₀)) (hre : w₀.re ≤ 0) (him : ∀ᶠ ε in l, (f ε).im < 0) :
    Tendsto (fun ε => Complex.sqrt (f ε)) l (𝓝 (-I*Complex.sqrt (-w₀))) := by
  have hc := ((continuousAt_complexSqrt (w := -w₀) (Or.inl (by simp; linarith))).tendsto.comp
    hf.neg).const_mul (-I)
  refine hc.congr' (him.mono fun ε hε => ?_)
  simp only [Function.comp_apply]
  rw [complexSqrt_neg_of_im_neg hε]
  linear_combination (-(Complex.sqrt (f ε))) * (by simp : (I:ℂ)^2 = -1)

/-- Limits of the principal logarithm at a point `i t` of the positive imaginary axis. -/
private lemma tendsto_complexLog_I_mul {g : ℝ → ℂ} {l : Filter ℝ} {t : ℝ} (ht : 0 < t)
    (hg : Tendsto g l (𝓝 (I*t))) :
    Tendsto (fun ε => Complex.log (g ε)) l (𝓝 (Real.log t + π/2*I)) := by
  have hs : I*(t:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp [ht.ne']
  have h := (continuousAt_clog hs).tendsto.comp hg
  rw [Complex.log_mul_ofReal _ ht _ Complex.I_ne_zero, Complex.log_I] at h
  exact h

/-- Limits of the principal logarithm at a point `-i t` of the negative imaginary axis. -/
private lemma tendsto_complexLog_neg_I_mul {g : ℝ → ℂ} {l : Filter ℝ} {t : ℝ} (ht : 0 < t)
    (hg : Tendsto g l (𝓝 (-I*t))) :
    Tendsto (fun ε => Complex.log (g ε)) l (𝓝 (Real.log t - π/2*I)) := by
  have hs : -I*(t:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp [ht.ne']
  have h := (continuousAt_clog hs).tendsto.comp hg
  rw [Complex.log_mul_ofReal _ ht _ (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I] at h
  have e : (Real.log t:ℂ) - π/2*I = Real.log t + -(π/2)*I := by ring
  rw [e]; exact h

/-- The quantity `ε + i y` tends to `i y` along any filter tending to zero. -/
private lemma tendsto_ofReal_add_const {l : Filter ℝ} (hl : l ≤ 𝓝 0) (c : ℂ) :
    Tendsto (fun ε : ℝ => (ε:ℂ)+c) l (𝓝 c) := by
  have : Tendsto (fun ε : ℝ => (ε:ℂ)+c) (𝓝 0) (𝓝 (((0:ℝ):ℂ)+c)) :=
    ((Complex.continuous_ofReal.add continuous_const).tendsto 0)
  simpa using this.mono_left hl

/-- DLMF 4.37.17: for `y ≥ 1`, the boundary values of `arcsinh` on the upper cut `iy` are
`πi/2 ± log (√(y² - 1) + y)`, the sign `+` from the right ( `ε → 0+`) and `-` from the left. -/
@[dlmf 4.37.E17]
theorem arcsinh_upper_cut {y : ℝ} (hy : 1≤y) :
    Tendsto (fun ε : ℝ => arcsinh ((ε:ℂ)+I*y)) (𝓝[>] 0)
      (𝓝 (π*I/2+(Real.log (Real.sqrt (y^2-1)+y):ℂ))) ∧
    Tendsto (fun ε : ℝ => arcsinh ((ε:ℂ)+I*y)) (𝓝[<] 0)
      (𝓝 (π*I/2-(Real.log (Real.sqrt (y^2-1)+y):ℂ))) := by
  set r := Real.sqrt (y^2-1) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = y^2-1 := Real.sq_sqrt (by nlinarith)
  have hry : r < y := by nlinarith
  have hw : -((I*(y:ℂ))^2+1) = ((y^2-1:ℝ):ℂ) := by
    push_cast; linear_combination -(y:ℂ)^2*(by simp : (I:ℂ)^2 = -1)
  have hsq : Complex.sqrt (-((I*(y:ℂ))^2+1)) = r := by
      rw [hw, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by nlinarith)), Complex.ofReal_re]
  have hinv : y - r = (r+y)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hr2)
  have hz : ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
      Tendsto (fun ε : ℝ => ((ε:ℂ)+I*y)^2+1) l (𝓝 ((I*(y:ℂ))^2+1)) := fun hl =>
    ((tendsto_ofReal_add_const hl (I*y)).pow 2).add_const 1
  have hw0 : ((I*(y:ℂ))^2+1).re ≤ 0 := by simp [pow_two]; nlinarith
  constructor
  · have him : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < (((ε:ℂ)+I*y)^2+1).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by
        simp [pow_two]; nlinarith
    have hs := tendsto_complexSqrt_cut_upper (hz nhdsWithin_le_nhds) hw0 him
    rw [hsq] at hs
    have hg := hs.add (tendsto_ofReal_add_const nhdsWithin_le_nhds (I*y))
    have := tendsto_complexLog_I_mul (t := r+y) (by linarith)
        (by convert hg using 2; push_cast; ring)
    have e : (π*I/2+((Real.log (Real.sqrt (y^2-1)+y)):ℂ)) = (Real.log (r+y) + π/2*I) := by
      rw [← hr]; ring
    rw [e]; exact this
  · have him : ∀ᶠ ε in 𝓝[<] (0:ℝ), (((ε:ℂ)+I*y)^2+1).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by
        simp [pow_two]; nlinarith
    have hs := tendsto_complexSqrt_cut_lower (hz nhdsWithin_le_nhds) hw0 him
    rw [hsq] at hs
    have hg := hs.add (tendsto_ofReal_add_const nhdsWithin_le_nhds (I*y))
    have := tendsto_complexLog_I_mul (t := y-r) (by linarith)
        (by convert hg using 2; push_cast; ring)
    have e : (π*I/2-((Real.log (Real.sqrt (y^2-1)+y)):ℂ)) = (Real.log (y-r) + π/2*I) := by
      rw [← hr, hinv, Real.log_inv]; push_cast; ring
    rw [e]; exact this

/-- DLMF 4.37.18: for `y ≤ -1`, the boundary values of `arcsinh` on the lower cut `iy` are
`-πi/2 ± log (√(y² - 1) - y)`, the sign `+` from the right ( `ε → 0+`) and `-` from the left. -/
@[dlmf 4.37.E18]
theorem arcsinh_lower_cut {y : ℝ} (hy : y≤ -1) :
    Tendsto (fun ε : ℝ => arcsinh ((ε:ℂ)+I*y)) (𝓝[>] 0)
      (𝓝 (-π*I/2+(Real.log (Real.sqrt (y^2-1)-y):ℂ))) ∧
    Tendsto (fun ε : ℝ => arcsinh ((ε:ℂ)+I*y)) (𝓝[<] 0)
      (𝓝 (-π*I/2-(Real.log (Real.sqrt (y^2-1)-y):ℂ))) := by
  set r := Real.sqrt (y^2-1) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = y^2-1 := Real.sq_sqrt (by nlinarith)
  have hry : r < -y := by nlinarith
  have hw : -((I*(y:ℂ))^2+1) = ((y^2-1:ℝ):ℂ) := by
    push_cast; linear_combination -(y:ℂ)^2*(by simp : (I:ℂ)^2 = -1)
  have hsq : Complex.sqrt (-((I*(y:ℂ))^2+1)) = r := by
      rw [hw, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by nlinarith)), Complex.ofReal_re]
  have hinv : -y - r = (r-y)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hr2)
  have hz : ∀ {l : Filter ℝ}, l ≤ 𝓝 0 →
      Tendsto (fun ε : ℝ => ((ε:ℂ)+I*y)^2+1) l (𝓝 ((I*(y:ℂ))^2+1)) := fun hl =>
    ((tendsto_ofReal_add_const hl (I*y)).pow 2).add_const 1
  have hw0 : ((I*(y:ℂ))^2+1).re ≤ 0 := by simp [pow_two]; nlinarith
  constructor
  · have him : ∀ᶠ ε in 𝓝[>] (0:ℝ), (((ε:ℂ)+I*y)^2+1).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by
        simp [pow_two]; nlinarith
    have hs := tendsto_complexSqrt_cut_lower (hz nhdsWithin_le_nhds) hw0 him
    rw [hsq] at hs
    have hg := hs.add (tendsto_ofReal_add_const nhdsWithin_le_nhds (I*y))
    have := tendsto_complexLog_neg_I_mul (t := r-y) (by linarith)
        (by convert hg using 2; push_cast; ring)
    have e : (-π*I/2+((Real.log (Real.sqrt (y^2-1)-y)):ℂ)) = (Real.log (r-y) - π/2*I) := by
      rw [← hr]; ring
    rw [e]; exact this
  · have him : ∀ᶠ ε in 𝓝[<] (0:ℝ), 0 < (((ε:ℂ)+I*y)^2+1).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by
        simp [pow_two]; nlinarith
    have hs := tendsto_complexSqrt_cut_upper (hz nhdsWithin_le_nhds) hw0 him
    rw [hsq] at hs
    have hg := hs.add (tendsto_ofReal_add_const nhdsWithin_le_nhds (I*y))
    have := tendsto_complexLog_neg_I_mul (t := -y-r) (by linarith)
        (by convert hg using 2; push_cast; ring)
    have e : (-π*I/2-((Real.log (Real.sqrt (y^2-1)-y)):ℂ)) = (Real.log (-y-r) - π/2*I) := by
      rw [← hr, hinv, Real.log_inv]; push_cast; ring
    rw [e]; exact this

/-- The right half of the inverse-cosh domain is star-convex about `2`. -/
private lemma arccoshDomain_right_starConvex :
    StarConvex ℝ (2:ℂ) {z : ℂ | z ∈ arccoshDomain ∧ 0 < z.re} := by
  intro y hy a b ha hb hab
  obtain ⟨hyd, hyr⟩ := hy
  have hre : (a • (2:ℂ) + b • y).re = 2*a + b*y.re := by simp; ring
  have him : (a • (2:ℂ) + b • y).im = b*y.im := by simp
  have hpos : 0 < 2*a + b*y.re := by
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]; linarith
    · nlinarith
  refine ⟨?_, by rw [hre]; exact hpos⟩
  rcases hyd with hi | hr
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · right; rw [hre, ← hb0]; linarith
    · left; rw [him]; exact mul_ne_zero hb0.ne' hi
  · right; rw [hre]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0]; linarith
    · nlinarith [mul_pos hb0 (sub_pos.mpr hr)]

/-- On the right half of its domain the factored inverse-cosh root is the principal `√(z²-1)`. -/
private lemma sqrt_sub_one_mul_sqrt_add_one_of_re_pos {z : ℂ} (hz : z ∈ arccoshDomain)
    (hre : 0 < z.re) :
    Complex.sqrt (z-1)*Complex.sqrt (z+1) = Complex.sqrt (z^2-1) := by
  set V := {z : ℂ | z ∈ arccoshDomain ∧ 0 < z.re}
  have hVo : IsOpen V := by
    have : IsOpen arccoshDomain := by
      change IsOpen ({z:ℂ | z.im≠0}∪{z:ℂ | 1<z.re})
      exact (isOpen_ne.preimage Complex.continuous_im).union
        (isOpen_lt continuous_const Complex.continuous_re)
    exact this.inter (isOpen_lt continuous_const Complex.continuous_re)
  have h2V : (2:ℂ) ∈ V := ⟨Or.inr (by norm_num), by norm_num⟩
  have hVc : IsPreconnected V :=
    (arccoshDomain_right_starConvex.isPathConnected h2V).isConnected.isPreconnected
  have hslit : ∀ w ∈ V, w^2-1 ∈ Complex.slitPlane := by
    rintro w ⟨hw, hwr⟩
    rw [Complex.mem_slitPlane_iff]
    by_cases hy : w.im = 0
    · left
      have : 1 < w.re := hw.resolve_left (not_not.mpr hy)
      simp [pow_two, Complex.mul_re, hy]; nlinarith
    · right; simp [pow_two, Complex.mul_im]
      intro h; apply mul_ne_zero (mul_ne_zero two_ne_zero hwr.ne') hy; linear_combination h
  have hr : AnalyticOnNhd ℂ (fun w => Complex.sqrt (w-1)*Complex.sqrt (w+1)) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro w hw
    obtain ⟨h1, h2⟩ := sub_one_add_one_mem_slitPlane_of_mem_arccoshDomain hw.1
    exact (((Complex.differentiableAt_sqrt h1).comp w (differentiableAt_id.sub_const 1)).mul
      ((Complex.differentiableAt_sqrt h2).comp w
          (differentiableAt_id.add_const 1))).differentiableWithinAt
  have hs : AnalyticOnNhd ℂ (fun w => Complex.sqrt (w^2-1)) V := by
    apply DifferentiableOn.analyticOnNhd _ hVo
    intro w hw
    exact ((Complex.differentiableAt_sqrt (hslit w hw)).comp w
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w^2-1) w)).differentiableWithinAt
  have h1 : Complex.sqrt 1 = 1 := by simp [Complex.sqrt]
  refine eqOn_of_sq_eq_of_analyticOnNhd hVo hVc hr hs ?_ h2V ?_ ?_ z ⟨hz, hre⟩
  · intro w _; rw [mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
        Complex.sq_sqrt]; ring
  · norm_num [h1]
  · intro h
    have := Complex.sq_sqrt ((2:ℂ)^2-1)
    rw [h] at this; norm_num at this

/-- The factored inverse-cosh root is `±√(z²-1)` according to the sign of `Re z`. -/
lemma sqrt_sub_one_mul_sqrt_add_one_eq_sign_mul_sqrt {z : ℂ} (hz : z ∈ arccoshDomain)
    (hre : z.re ≠ 0) :
    Complex.sqrt (z-1)*Complex.sqrt (z+1) = (if 0<z.re then 1 else -1)*Complex.sqrt (z^2-1) := by
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · simp only [show ¬ (0 < z.re) from not_lt.mpr hneg.le, ↓reduceIte]
    have him : z.im ≠ 0 := by
      rcases hz with h | h
      · exact h
      · linarith
    have hz' : -z ∈ arccoshDomain := Or.inl (by simpa using him)
    have h := sqrt_sub_one_mul_sqrt_add_one_of_re_pos hz' (by simpa using hneg)
    rw [show (-z)^2-1 = z^2-1 by ring, show -z-1 = -(z+1) by ring,
      show -z+1 = -(z-1) by ring] at h
    rcases lt_or_gt_of_ne him with hi | hi
    · rw [complexSqrt_neg_of_im_neg (by simpa using hi),
          complexSqrt_neg_of_im_neg (by simpa using hi)] at h
      rw [← h]; linear_combination (Complex.sqrt (z-1)*Complex.sqrt (z+1))*Complex.I_sq
    · rw [complexSqrt_neg_of_im_pos (by simpa using hi),
          complexSqrt_neg_of_im_pos (by simpa using hi)] at h
      rw [← h]; linear_combination (Complex.sqrt (z-1)*Complex.sqrt (z+1))*Complex.I_sq
  · simp only [hpos, ↓reduceIte, one_mul]; exact sqrt_sub_one_mul_sqrt_add_one_of_re_pos hz hpos

/-- DLMF 4.37.19: on the domain of `arccosh` and off the imaginary axis,
`arccosh z = log (±√(z² - 1) + z)`, with the sign of `Re z`. -/
@[dlmf 4.37.E19]
theorem arccosh_log {z : ℂ} (hz : z ∈ arccoshDomain) (hre : z.re≠0) :
    arccosh z=Complex.log ((if 0<z.re then 1 else -1)*Complex.sqrt (z^2-1)+z) := by
  rw [arccosh, sqrt_sub_one_mul_sqrt_add_one_eq_sign_mul_sqrt hz hre, add_comm]

/-- DLMF 4.37.20: for real `y ≠ 0`, `arccosh (iy) = ±πi/2 + log (√(y² + 1) + |y|)`, with the sign of
`y`. -/
@[dlmf 4.37.E20]
theorem arccosh_imaginary {y : ℝ} (hy : y≠0) :
    arccosh (I*y)=(if 0<y then 1 else -1)*π*I/2+
      (Real.log (Real.sqrt (y^2+1)+(if 0<y then y else -y)):ℂ) := by
  have hI : (I:ℂ)^2 = -1 := by simp
  set r := Real.sqrt (y^2+1) with hr
  have hr2 : r^2 = y^2+1 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hry : |y| < r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  set S := Complex.sqrt (I*y-1)*Complex.sqrt (I*y+1) with hSdef
  have hS2 : S^2 = -((r:ℂ)^2) := by
    rw [hSdef, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    have : ((r:ℂ))^2 = ((y^2+1:ℝ):ℂ) := by rw [← Complex.ofReal_pow, hr2]
    rw [this]; push_cast; linear_combination (y:ℂ)^2*hI
  have hfac : (S - I*r)*(S + I*r) = 0 := by linear_combination hS2 - (r:ℂ)^2*hI
  unfold arccosh
  rw [← hSdef]
  have a1 := Complex.sqrt_re_nonneg (I*y-1)
  have a2 := Complex.sqrt_re_nonneg (I*y+1)
  rcases lt_or_gt_of_ne hy with hn | hp
  · have h1 : (I*y+1).im < 0 := by simpa using hn
    have h2 : (I*y-1).im < 0 := by simpa using hn
    have b1 := Complex.sqrt_im_nonpos_of_im_neg h2
    have b2 := Complex.sqrt_im_nonpos_of_im_neg h1
    have hSim : S.im ≤ 0 := by
      rw [hSdef, Complex.mul_im]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos a1 b2, mul_nonpos_of_nonneg_of_nonpos a2 b1]
    have hS : S = -(I*r) := by
      rcases mul_eq_zero.mp hfac with h | h
      · have : S = I*r := by linear_combination h
        rw [this] at hSim; simp at hSim; linarith
      · linear_combination h
    simp only [not_lt.mpr hn.le, ↓reduceIte]
    rw [hS, show I*(y:ℂ) + -(I*r) = -I*((r-y:ℝ):ℂ) by push_cast; ring,
      Complex.log_mul_ofReal _ (by linarith [neg_abs_le y, le_abs_self y]) _ (by simp)]
    rw [Complex.log_neg_I]; ring
  · have h1 : 0 < (I*y+1).im := by simpa using hp
    have h2 : 0 < (I*y-1).im := by simpa using hp
    have b1 := Complex.sqrt_im_nonneg h2.le
    have b2 := Complex.sqrt_im_nonneg h1.le
    have hSim : 0 ≤ S.im := by
      rw [hSdef, Complex.mul_im]
      nlinarith [mul_nonneg a1 b2, mul_nonneg a2 b1]
    have hS : S = I*r := by
      rcases mul_eq_zero.mp hfac with h | h
      · linear_combination h
      · have : S = -(I*r) := by linear_combination h
        rw [this] at hSim; simp at hSim; linarith
    simp only [hp, ↓reduceIte]
    rw [hS, show I*(y:ℂ) + I*r = I*((r+y:ℝ):ℂ) by push_cast; ring,
      Complex.log_mul_ofReal _ (by linarith [neg_abs_le y]) _ (by simp)]
    rw [Complex.log_I]; ring


/-- Halving under the principal square root. -/
private lemma complexSqrt_div_two {w : ℂ} :
    Complex.sqrt (w/2) = Complex.sqrt w*((Real.sqrt 2)⁻¹:ℝ) := by
  have hs := Complex.sqrt_ofReal_mul (by norm_num : (0:ℝ)≤1/2) w
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Real.sqrt_div, Real.sqrt_one, Real.sqrt_inv, one_div, one_mul, Complex.ofReal_inv, mul_comm,
    div_eq_mul_inv] using hs


/-- DLMF 4.37.21: `arccosh z = 2 log (√((z + 1)/2) + √((z - 1)/2))` on the domain of `arccosh`. -/
@[dlmf 4.37.E21]
theorem arccosh_log_half {z : ℂ} (hz : z ∈ arccoshDomain) :
    arccosh z=2*Complex.log (Complex.sqrt ((z+1)/2)+Complex.sqrt ((z-1)/2)) := by
  have hp : (z+1).im ≠ 0 ∨ 0 < (z+1).re := by
    rcases hz with h | h
    · left; simpa using h
    · right; simp; linarith
  have hm : (z-1).im ≠ 0 ∨ 0 < (z-1).re := by
    rcases hz with h | h
    · left; simpa using h
    · right; simp; linarith
  have h2 : ((Real.sqrt 2)⁻¹:ℝ)^2 = (1/2:ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hsum : Complex.sqrt ((z+1)/2)+Complex.sqrt ((z-1)/2) =
      (Complex.sqrt (z+1)+Complex.sqrt (z-1))*((Real.sqrt 2)⁻¹:ℝ) := by
    rw [complexSqrt_div_two, complexSqrt_div_two]; ring
  have hre : 0 < (Complex.sqrt ((z+1)/2)+Complex.sqrt ((z-1)/2)).re := by
    rw [Complex.add_re]
    have := (Complex.sqrt_re_pos_iff _).mpr (Or.symm (show
        ((z+1)/2).im ≠ 0 ∨ 0 < ((z+1)/2).re by
      rcases hp with h | h
      · left; simpa using h
      · right; simp; linarith [show 0 < (z+1).re from h, show (z+1).re = z.re+1 by simp]))
    linarith [Complex.sqrt_re_nonneg ((z-1)/2)]
  rw [← Complex.log_sq_of_re_pos hre, hsum, mul_pow, h2, add_sq, Complex.sq_sqrt,
      Complex.sq_sqrt]
  unfold arccosh
  congr 1
  ring

/-- DLMF 4.37.22: for `-1 < x ≤ 1`, the boundary values of `arccosh` on the cut at `x` are
`± log (x + i√(1 - x²))`, the sign `+` from above ( `ε → 0+`) and `-` from below. -/
@[dlmf 4.37.E22]
theorem arccosh_inner_cut {x : ℝ} (hx : -1<x ∧ x≤1) :
    Tendsto (fun ε : ℝ => arccosh ((x:ℂ)+I*ε)) (𝓝[>] 0)
      (𝓝 (Complex.log (I*Real.sqrt (1-x^2)+x))) ∧
    Tendsto (fun ε : ℝ => arccosh ((x:ℂ)+I*ε)) (𝓝[<] 0)
      (𝓝 (-Complex.log (I*Real.sqrt (1-x^2)+x))) := by
  obtain ⟨hx1, hx2⟩ := hx
  set s := Real.sqrt (1-x^2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
  have hprod : Real.sqrt (1-x)*Real.sqrt (x+1) = s := by
    rw [← Real.sqrt_mul (by linarith), hs]; congr 1; ring
  have hp : Tendsto (fun ε : ℝ => Complex.sqrt ((x:ℂ)+I*ε+1)) (𝓝 0) (𝓝 (Real.sqrt (x+1):ℂ)) := by
    have hc : Tendsto (fun ε : ℝ => (x:ℂ)+I*ε+1) (𝓝 0) (𝓝 ((x+1:ℝ):ℂ)) := by
      have : Continuous (fun ε : ℝ => (x:ℂ)+I*ε+1) := by fun_prop
      simpa using this.tendsto 0
    have := (continuousAt_complexSqrt (w := ((x+1:ℝ):ℂ))
        (Or.inl (by simp; linarith))).tendsto.comp hc
    rwa [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by linarith)),
      Complex.ofReal_re] at this
  have hm : Tendsto (fun ε : ℝ => (x:ℂ)+I*ε-1) (𝓝 0) (𝓝 ((x:ℂ)-1)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+I*ε-1) := by fun_prop
    simpa using this.tendsto 0
  have hlin : Tendsto (fun ε : ℝ => (x:ℂ)+I*ε) (𝓝 0) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+I*ε) := by fun_prop
    simpa using this.tendsto 0
  have hmre : ((x:ℂ)-1).re ≤ 0 := by simp; linarith
  have hneg : Complex.sqrt (-((x:ℂ)-1)) = (Real.sqrt (1-x):ℂ) := by
    rw [show -((x:ℂ)-1) = ((1-x:ℝ):ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by linarith)), Complex.ofReal_re]
  have hslit : I*(s:ℂ)+x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h0 : s = 0
    · left
      have : x^2 = 1 := by nlinarith
      have : x = 1 := by nlinarith
      simp [h0, this]
    · right; simp; exact h0
  constructor
  · have him : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ((x:ℂ)+I*(ε:ℂ)-1).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by simpa using hε
    have h1 := tendsto_complexSqrt_cut_upper (hm.mono_left nhdsWithin_le_nhds) hmre him
    rw [hneg] at h1
    have hg := (hlin.mono_left nhdsWithin_le_nhds).add (h1.mul (hp.mono_left nhdsWithin_le_nhds))
    have := (continuousAt_clog hslit).tendsto.comp
      (show Tendsto _ _ (𝓝 (I*(s:ℂ)+x)) by
        convert hg using 2; rw [← hprod]; push_cast; ring)
    exact this
  · have him : ∀ᶠ ε : ℝ in 𝓝[<] (0:ℝ), ((x:ℂ)+I*(ε:ℂ)-1).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by simpa using hε
    have h1 := tendsto_complexSqrt_cut_lower (hm.mono_left nhdsWithin_le_nhds) hmre him
    rw [hneg] at h1
    have hg := (hlin.mono_left nhdsWithin_le_nhds).add (h1.mul (hp.mono_left nhdsWithin_le_nhds))
    have hconj : -I*(s:ℂ)+x = (I*(s:ℂ)+x)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have : ((s:ℂ))^2 = 1-(x:ℂ)^2 := by rw [← Complex.ofReal_pow, hs2]; push_cast; ring
      linear_combination this - (s:ℂ)^2*(by simp : (I:ℂ)^2 = -1)
    have harg : Complex.arg (I*(s:ℂ)+x) ≠ π := by
      intro h
      rw [Complex.arg_eq_pi_iff] at h
      simp at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at hs2; nlinarith
    have hslit' : -I*(s:ℂ)+x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases h0 : s = 0
      · left
        have : x^2 = 1 := by nlinarith
        have : x = 1 := by nlinarith
        simp [h0, this]
      · right; simp; exact h0
    have := (continuousAt_clog hslit').tendsto.comp
      (show Tendsto _ _ (𝓝 (-I*(s:ℂ)+x)) by
        convert hg using 2; rw [← hprod]; push_cast; ring)
    rw [hconj, Complex.log_inv _ harg] at this
    exact this

/-- One-sided limit of the principal logarithm at the negative real axis, from above. -/
private lemma tendsto_complexLog_cut_upper {g : ℝ → ℂ} {l : Filter ℝ} {t : ℝ} (ht : t < 0)
    (hg : Tendsto g l (𝓝 (t:ℂ))) (him : ∀ᶠ ε in l, 0 ≤ (g ε).im) :
    Tendsto (fun ε => Complex.log (g ε)) l (𝓝 (Real.log (-t) + π*I)) := by
  have h := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (t:ℂ)) (by simpa using ht) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨hg, him⟩)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht] at h
  exact h

/-- One-sided limit of the principal logarithm at the negative real axis, from below. -/
private lemma tendsto_complexLog_cut_lower {g : ℝ → ℂ} {l : Filter ℝ} {t : ℝ} (ht : t < 0)
    (hg : Tendsto g l (𝓝 (t:ℂ))) (him : ∀ᶠ ε in l, (g ε).im < 0) :
    Tendsto (fun ε => Complex.log (g ε)) l (𝓝 (Real.log (-t) - π*I)) := by
  have h := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (t:ℂ)) (by simpa using ht) (by simp)).comp (tendsto_nhdsWithin_iff.mpr ⟨hg, him⟩)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht] at h
  exact h

/-- DLMF 4.37.23: for `x ≤ -1`, the boundary values of `arccosh` on the cut at `x` are
`±(πi + log (√(x² - 1) - x))`, the sign `+` from above ( `ε → 0+`) and `-` from below. -/
@[dlmf 4.37.E23]
theorem arccosh_outer_cut {x : ℝ} (hx : x≤ -1) :
    Tendsto (fun ε : ℝ => arccosh ((x:ℂ)+I*ε)) (𝓝[>] 0)
      (𝓝 (π*I+(Real.log (Real.sqrt (x^2-1)-x):ℂ))) ∧
    Tendsto (fun ε : ℝ => arccosh ((x:ℂ)+I*ε)) (𝓝[<] 0)
      (𝓝 (-π*I+(Real.log (Real.sqrt (x^2-1)-x):ℂ))) := by
  set r := Real.sqrt (x^2-1) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x^2-1 := Real.sq_sqrt (by nlinarith)
  have hprod : Real.sqrt (1-x)*Real.sqrt (-1-x) = r := by
    rw [← Real.sqrt_mul (by linarith), hr]; congr 1; ring
  have hcont : ∀ c : ℂ, Tendsto (fun ε : ℝ => (x:ℂ)+I*ε+c) (𝓝 0) (𝓝 ((x:ℂ)+c)) := fun c => by
    have : Continuous (fun ε : ℝ => (x:ℂ)+I*ε+c) := by fun_prop
    simpa using this.tendsto 0
  have hm := hcont (-1)
  have hp := hcont 1
  simp only [← sub_eq_add_neg] at hm
  have hlin : Tendsto (fun ε : ℝ => (x:ℂ)+I*ε) (𝓝 0) (𝓝 (x:ℂ)) := by
    have : Continuous (fun ε : ℝ => (x:ℂ)+I*ε) := by fun_prop
    simpa using this.tendsto 0
  have hmre : ((x:ℂ)-1).re ≤ 0 := by simp; linarith
  have hpre : ((x:ℂ)+1).re ≤ 0 := by simp; linarith
  have hneg1 : Complex.sqrt (-((x:ℂ)-1)) = (Real.sqrt (1-x):ℂ) := by
    rw [show -((x:ℂ)-1) = ((1-x:ℝ):ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by linarith)), Complex.ofReal_re]
  have hneg2 : Complex.sqrt (-((x:ℂ)+1)) = (Real.sqrt (-1-x):ℂ) := by
    rw [show -((x:ℂ)+1) = ((-1-x:ℝ):ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by linarith)), Complex.ofReal_re]
  have hxr : x - r < 0 := by linarith
  have hI : (I:ℂ)^2 = -1 := by simp
  constructor
  · have him1 : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ((x:ℂ)+I*(ε:ℂ)-1).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by simpa using hε
    have him2 : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ((x:ℂ)+I*(ε:ℂ)+1).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by simpa using hε
    have h1 := tendsto_complexSqrt_cut_upper (hm.mono_left nhdsWithin_le_nhds) hmre him1
    have h2 := tendsto_complexSqrt_cut_upper (hp.mono_left nhdsWithin_le_nhds) hpre him2
    rw [hneg1] at h1; rw [hneg2] at h2
    have hg := (hlin.mono_left nhdsWithin_le_nhds).add (h1.mul h2)
    have hgim : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 ≤ ((x:ℂ)+I*(ε:ℂ) +
        Complex.sqrt ((x:ℂ)+I*(ε:ℂ)-1)*Complex.sqrt ((x:ℂ)+I*(ε:ℂ)+1)).im :=
      (him1.and him2).mono fun ε ⟨e1, e2⟩ => by
        have a1 := Complex.sqrt_re_nonneg ((x:ℂ)+I*(ε:ℂ)-1)
        have a2 := Complex.sqrt_re_nonneg ((x:ℂ)+I*(ε:ℂ)+1)
        have b1 := Complex.sqrt_im_nonneg e1.le
        have b2 := Complex.sqrt_im_nonneg e2.le
        have hε : 0 < ε := by
          simpa using e1
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        nlinarith [mul_nonneg a1 b2, mul_nonneg a2 b1]
    have hg' : Tendsto (fun ε : ℝ => (x:ℂ)+I*(ε:ℂ) +
        Complex.sqrt ((x:ℂ)+I*(ε:ℂ)-1)*Complex.sqrt ((x:ℂ)+I*(ε:ℂ)+1)) (𝓝[>] (0:ℝ))
        (𝓝 ((x-r:ℝ):ℂ)) := by
      convert hg using 2
      rw [← hprod]; push_cast
      linear_combination (-(Real.sqrt (1-x):ℂ)*(Real.sqrt (-1-x):ℂ))*hI
    have := tendsto_complexLog_cut_upper hxr hg' hgim
    have e : (π*I+(Real.log (Real.sqrt (x^2-1)-x):ℂ)) = Real.log (-(x-r)) + π*I := by
      rw [← hr]; ring_nf
    rw [e]; exact this
  · have him1 : ∀ᶠ ε : ℝ in 𝓝[<] (0:ℝ), ((x:ℂ)+I*(ε:ℂ)-1).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by simpa using hε
    have him2 : ∀ᶠ ε : ℝ in 𝓝[<] (0:ℝ), ((x:ℂ)+I*(ε:ℂ)+1).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by simpa using hε
    have h1 := tendsto_complexSqrt_cut_lower (hm.mono_left nhdsWithin_le_nhds) hmre him1
    have h2 := tendsto_complexSqrt_cut_lower (hp.mono_left nhdsWithin_le_nhds) hpre him2
    rw [hneg1] at h1; rw [hneg2] at h2
    have hg := (hlin.mono_left nhdsWithin_le_nhds).add (h1.mul h2)
    have hgim : ∀ᶠ ε : ℝ in 𝓝[<] (0:ℝ), ((x:ℂ)+I*(ε:ℂ) +
        Complex.sqrt ((x:ℂ)+I*(ε:ℂ)-1)*Complex.sqrt ((x:ℂ)+I*(ε:ℂ)+1)).im < 0 :=
      (him1.and him2).mono fun ε ⟨e1, e2⟩ => by
        have a1 := Complex.sqrt_re_nonneg ((x:ℂ)+I*(ε:ℂ)-1)
        have a2 := Complex.sqrt_re_nonneg ((x:ℂ)+I*(ε:ℂ)+1)
        have b1 := Complex.sqrt_im_nonpos_of_im_neg e1
        have b2 := Complex.sqrt_im_nonpos_of_im_neg e2
        have hε : ε < 0 := by
          simpa using e1
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos a1 b2, mul_nonpos_of_nonneg_of_nonpos a2 b1]
    have hg' : Tendsto (fun ε : ℝ => (x:ℂ)+I*(ε:ℂ) +
        Complex.sqrt ((x:ℂ)+I*(ε:ℂ)-1)*Complex.sqrt ((x:ℂ)+I*(ε:ℂ)+1)) (𝓝[<] (0:ℝ))
        (𝓝 ((x-r:ℝ):ℂ)) := by
      convert hg using 2
      rw [← hprod]; push_cast
      linear_combination (-(Real.sqrt (1-x):ℂ)*(Real.sqrt (-1-x):ℂ))*hI
    have := tendsto_complexLog_cut_lower hxr hg' hgim
    have e : (-π*I+(Real.log (Real.sqrt (x^2-1)-x):ℂ)) = Real.log (-(x-r)) - π*I := by
      rw [← hr]; ring_nf
    rw [e]; exact this

/-- DLMF 4.37.24: the principal value `arctanh z = (1/2) log ((1 + z)/(1 - z))`; this is the
definition of `arctanh` (with Lean's `x / 0 = 0` at `z = 1`). -/
@[dlmf 4.37.E24]
theorem arctanh_log {z : ℂ} : arctanh z=Complex.log ((1+z)/(1-z))/2 := by
  rfl

/-- DLMF 4.37.25: for real `|x| > 1`, the boundary values of `arctanh` on the cut at `x` are
`±πi/2 + (1/2) log ((x + 1)/(x - 1))`, the sign `+` from above ( `ε → 0+`) and `-` from below. -/
@[dlmf 4.37.E25]
theorem arctanh_cut {x : ℝ} (hx : 1< |x|) :
    Tendsto (fun ε : ℝ => arctanh ((x:ℂ)+I*ε)) (𝓝[>] 0)
      (𝓝 (π*I/2+(Real.log ((x+1)/(x-1)):ℂ)/2)) ∧
    Tendsto (fun ε : ℝ => arctanh ((x:ℂ)+I*ε)) (𝓝[<] 0)
      (𝓝 (-π*I/2+(Real.log ((x+1)/(x-1)):ℂ)/2)) := by
  have hx1 : 1-x ≠ 0 := by
    intro h; have : x = 1 := by linarith
    rw [this] at hx; norm_num at hx
  have hx2 : x+1 ≠ 0 := by
    intro h; have : x = -1 := by linarith
    rw [this] at hx; norm_num at hx
  have ht : (1+x)/(1-x) < 0 := by
    rcases lt_abs.mp hx with h | h
    · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hcont : Tendsto (fun ε : ℝ => (1+((x:ℂ)+I*ε))/(1-((x:ℂ)+I*ε))) (𝓝 0)
      (𝓝 (((1+x)/(1-x):ℝ):ℂ)) := by
    have hn : Tendsto (fun ε : ℝ => 1+((x:ℂ)+I*ε)) (𝓝 0) (𝓝 (1+(x:ℂ))) := by
      have : Continuous (fun ε : ℝ => 1+((x:ℂ)+I*ε)) := by fun_prop
      simpa using this.tendsto 0
    have hd : Tendsto (fun ε : ℝ => 1-((x:ℂ)+I*ε)) (𝓝 0) (𝓝 (1-(x:ℂ))) := by
      have : Continuous (fun ε : ℝ => 1-((x:ℂ)+I*ε)) := by fun_prop
      simpa using this.tendsto 0
    have := hn.div hd (by exact_mod_cast hx1)
    rw [show (((1+x)/(1-x):ℝ):ℂ) = (1+(x:ℂ))/(1-(x:ℂ)) by push_cast; ring]
    exact this
  have him : ∀ ε : ℝ, ((1+((x:ℂ)+I*ε))/(1-((x:ℂ)+I*ε))).im =
      2*ε/Complex.normSq (1-((x:ℂ)+I*ε)) := by
    intro ε
    rw [Complex.div_im]
    simp only [Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hnsq : ∀ ε : ℝ, 0 < Complex.normSq (1-((x:ℂ)+I*ε)) := fun ε =>
    Complex.normSq_pos.mpr fun h => hx1 (by
      have := congrArg Complex.re h; simpa using this)
  have e : Real.log (-((1+x)/(1-x))) = Real.log ((x+1)/(x-1)) := by
    have hx1' : x-1 ≠ 0 := fun h => hx1 (by linarith)
    congr 1; rw [← neg_div, div_eq_div_iff hx1 hx1']; ring
  constructor
  · have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 ≤ ((1+((x:ℂ)+I*ε))/(1-((x:ℂ)+I*ε))).im :=
      eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => by
        rw [him]; exact (div_pos (by linarith) (hnsq ε)).le
    have h := tendsto_complexLog_cut_upper ht (hcont.mono_left nhdsWithin_le_nhds) hev
    have := h.div_const 2
    rw [e] at this
    have e2 : (π*I/2+(Real.log ((x+1)/(x-1)):ℂ)/2) = ((Real.log ((x+1)/(x-1)):ℂ) + π*I)/2 := by
      ring
    rw [e2]; exact this
  · have hev : ∀ᶠ ε : ℝ in 𝓝[<] (0:ℝ), ((1+((x:ℂ)+I*ε))/(1-((x:ℂ)+I*ε))).im < 0 :=
      eventually_mem_nhdsWithin.mono fun ε (hε : ε < 0) => by
        rw [him]; exact div_neg_of_neg_of_pos (by linarith) (hnsq ε)
    have h := tendsto_complexLog_cut_lower ht (hcont.mono_left nhdsWithin_le_nhds) hev
    have := h.div_const 2
    rw [e] at this
    have e2 : (-π*I/2+(Real.log ((x+1)/(x-1)):ℂ)/2) = ((Real.log ((x+1)/(x-1)):ℂ) - π*I)/2 := by
      ring
    rw [e2]; exact this

end DLMF.Elementary
