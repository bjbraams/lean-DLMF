/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMF.Legendre.Basic.Associated
import DLMFMathlib.Analysis.ODE.SturmCount
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMF.Legendre.Associated.Wronskians
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import Mathlib.Topology.Algebra.Polynomial
import DLMFMathlib.Analysis.Calculus.Deriv.Sign

/-!
# Sturm comparison for Legendre-type equations

Sturm comparison for the self-adjoint equations `((1-x²) y')' + q y = 0` on `(-1, 1)`, the tools
for the real zero counts of Ferrers functions in `DLMF.Legendre.ZeroTools`. For two solutions
`y`, `u` with coefficients `qy < qu`, the weighted Wronskian `W = (1-x²)(u'y - uy')` is strictly
monotone wherever `u y > 0`.

## Main definitions

* `IsLegendreTypeSolution`: `y` with derivative `y'` solves `((1-x²) y')' + q y = 0` on `(-1, 1)`.
* `LegendreSturm.weightedWronskian`: the weighted Wronskian `(1-x²)(u'y - uy')`.

## Main results

* `LegendreSturm.between`: the classical Sturm comparison between consecutive zeros.
* `LegendreSturm.upper_right`, `LegendreSturm.lower_right`, `LegendreSturm.lower_left`,
  `LegendreSturm.lower_whole`: comparisons at the ends `x = ±1`, where a sign of `W` forces
  `y/u` to diverge like `log(1∓x)` as soon as `(1-x²)u² = O(1∓x)`.
* `LegendreSturm.lower_count`, `LegendreSturm.upper_count`: lower and upper zero counts from an
  exactly known comparison function.

## Implementation notes

The end comparisons use `ODE.sturmCount_exists_pos_of_deriv_ge`.

-/

public noncomputable section

open Set Filter Topology

namespace DLMF.Legendre

/-- `y` (with derivative `y'`) solves `((1-x²) y')' + q y = 0` on `(-1, 1)`. -/
@[expose]
def IsLegendreTypeSolution (q y y' : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt y (y' x) x ∧
    HasDerivAt (fun t => (1 - t ^ 2) * y' t) (-(q x * y x)) x

/-- The defining property of `IsLegendreTypeSolution`. -/
theorem isLegendreTypeSolution_iff (q y y' : ℝ → ℝ) :
    IsLegendreTypeSolution q y y' ↔
      ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt y (y' x) x ∧
        HasDerivAt (fun t => (1 - t ^ 2) * y' t) (-(q x * y x)) x := Iff.rfl

/-- The negative of a solution is a solution. -/
theorem IsLegendreTypeSolution.neg {q y y' : ℝ → ℝ} (h : IsLegendreTypeSolution q y y') :
    IsLegendreTypeSolution q (fun x => -y x) (fun x => -y' x) := fun x hx => by
  refine ⟨(h x hx).1.neg, ?_⟩
  have := (h x hx).2.neg
  convert this using 1
  · funext t; simp only [Pi.neg_apply]; ring
  · ring

/-- The weighted Wronskian `(1-x²)(u'y - uy')` of two solutions. -/
@[expose]
def LegendreSturm.weightedWronskian (u u' y y' : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x ^ 2) *
    (u' x * y x - u x * y' x)

/-- The defining equation of `weightedWronskian`. -/
theorem LegendreSturm.weightedWronskian_def (u u' y y' : ℝ → ℝ) (x : ℝ) :
    weightedWronskian u u' y y' x =
      (1 - x ^ 2) *
        (u' x * y x - u x * y' x) := rfl

/-- Derivative of the weighted Wronskian: `W' = (qy - qu) u y`. -/
theorem LegendreSturm.hasDerivAt_weightedWronskian {qy qu y y' u u' : ℝ → ℝ}
    (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (LegendreSturm.weightedWronskian u u' y y') ((qy x - qu x) * u x * y x) x := by
  have h1 := (hu x hx).2.mul (hy x hx).1
  have h2 := (hu x hx).1.mul (hy x hx).2
  have := h1.sub h2
  convert this using 1
  · funext t; simp only [LegendreSturm.weightedWronskian, Pi.mul_apply, Pi.sub_apply]; ring
  · ring

/-- The weighted Wronskian is continuous on subsets of `(-1, 1)`. -/
theorem LegendreSturm.weightedWronskian_continuousOn {qy qu y y' u u' : ℝ → ℝ}
    (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u') {s : Set ℝ} (hs : s ⊆ Ioo (-1:ℝ) 1) :
    ContinuousOn (LegendreSturm.weightedWronskian u u' y y') s := fun _x hx =>
  (LegendreSturm.hasDerivAt_weightedWronskian hy hu (hs hx)).continuousAt.continuousWithinAt

/-- At a zero `a` followed by positive values, the derivative is nonnegative. -/
theorem LegendreSturm.deriv_nonneg_right {y : ℝ → ℝ} {d a b : ℝ}
    (hd : HasDerivAt y d a) (h0 : y a = 0)
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < y x) : 0 ≤ d := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE a)
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_pos (hpos x hx) (sub_pos.mpr hx.1)).le

/-- At a zero `b` preceded by positive values, the derivative is nonpositive. -/
theorem LegendreSturm.deriv_nonpos_left {y : ℝ → ℝ} {d a b : ℝ}
    (hd : HasDerivAt y d b) (h0 : y b = 0)
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < y x) : d ≤ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE b)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_neg_of_pos_of_neg (hpos x hx) (sub_neg.mpr hx.2)).le

/-- Nonnegativity at the left end by continuity. -/
theorem LegendreSturm.nonneg_left {u : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt u a) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < u x) : 0 ≤ u a := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hpos x hx).le

/-- Nonnegativity at the right end by continuity. -/
theorem LegendreSturm.nonneg_right {u : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt u b) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < u x) : 0 ≤ u b := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hpos x hx).le

/-- A continuous function without zeros on an interval has constant sign there. -/
theorem LegendreSturm.sign {f : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (hne : ∀ x ∈ s, f x ≠ 0) : (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) :=
  ContinuousOn.pos_or_neg_of_ne_zero hs hc hne

/-- **Divergence of a ratio at the right end.** If `u > 0`, `(1-x²)u² ≤ K(1-x)` and the
weighted Wronskian satisfies `W ≤ -c₀ < 0` on `[s, 1)`, then `y/u` is unbounded above there. -/
theorem LegendreSturm.ratio_right {y y' u u' : ℝ → ℝ} {s K c₀ : ℝ} (hs : s < 1)
    (hK : 0 < K) (hc₀ : 0 < c₀)
    (hyd : ∀ x ∈ Ico s 1, HasDerivAt y (y' x) x) (hud : ∀ x ∈ Ico s 1, HasDerivAt u (u' x) x)
    (hup : ∀ x ∈ Ico s 1, 0 < u x) (hp : ∀ x ∈ Ico s 1, 0 < 1 - x ^ 2)
    (hb : ∀ x ∈ Ico s 1, (1 - x ^ 2) * u x ^ 2 ≤ K * (1 - x))
    (hW : ∀ x ∈ Ico s 1, LegendreSturm.weightedWronskian u u' y y' x ≤ -c₀) (C : ℝ) :
    ∃ x ∈ Ioo s 1, C < y x / u x := by
  have hge : ∀ x ∈ Ico s 1, c₀ / K / (1 - x) ≤ (y' x * u x - y x * u' x) / u x ^ 2 := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hu2 : 0 < u x ^ 2 := pow_pos (hup x hx) 2
    have hWx := hW x hx
    simp only [LegendreSturm.weightedWronskian] at hWx
    set D := y' x * u x - y x * u' x
    have hD : c₀ ≤ (1 - x ^ 2) * D := by simp only [D]; linarith
    have hDp : 0 < D := by
      by_contra h; push Not at h; nlinarith [hp x hx]
    rw [div_div, div_le_div_iff₀ (mul_pos hK h1x) hu2]
    have := hb x hx
    nlinarith [mul_le_mul_of_nonneg_right hD hu2.le, mul_le_mul_of_nonneg_left this hDp.le]
  obtain ⟨x, hx, hpos⟩ := ODE.sturmCount_exists_pos_of_deriv_ge (r := fun x => y x / u x - C)
    (r' := fun x => (y' x * u x - y x * u' x) / u x ^ 2) (c := c₀ / K) hs (div_pos hc₀ hK)
    (fun x hx => ((hyd x hx).div (hud x hx) (hup x hx).ne').sub_const C) hge
  exact ⟨x, hx, by linarith⟩

/-- **Divergence of a ratio at the left end.** If `u > 0`, `(1-x²)u² ≤ K(1+x)` and `W ≤ -c₀ < 0`
on `(-1, s]`, then `y/u` takes negative values there. -/
theorem LegendreSturm.ratio_left {y y' u u' : ℝ → ℝ} {s K c₀ : ℝ} (hs : -1 < s)
    (hK : 0 < K) (hc₀ : 0 < c₀)
    (hyd : ∀ x ∈ Ioc (-1) s, HasDerivAt y (y' x) x) (hud : ∀ x ∈ Ioc (-1) s, HasDerivAt u (u' x) x)
    (hup : ∀ x ∈ Ioc (-1) s, 0 < u x) (hp : ∀ x ∈ Ioc (-1) s, 0 < 1 - x ^ 2)
    (hb : ∀ x ∈ Ioc (-1) s, (1 - x ^ 2) * u x ^ 2 ≤ K * (1 + x))
    (hW : ∀ x ∈ Ioc (-1) s, LegendreSturm.weightedWronskian u u' y y' x ≤ -c₀) :
    ∃ x ∈ Ioo (-1) s, y x / u x < 0 := by
  refine ODE.sturmCount_exists_neg_of_deriv_ge (r := fun x => y x / u x)
    (r' := fun x => (y' x * u x - y x * u' x) / u x ^ 2) (c := c₀ / K) hs (div_pos hc₀ hK)
    (fun x hx => (hyd x hx).div (hud x hx) (hup x hx).ne') (fun x hx => ?_)
  have h1x : 0 < x - -1 := by linarith [hx.1]
  have hu2 : 0 < u x ^ 2 := pow_pos (hup x hx) 2
  have hWx := hW x hx
  simp only [LegendreSturm.weightedWronskian] at hWx
  set D := y' x * u x - y x * u' x
  have hD : c₀ ≤ (1 - x ^ 2) * D := by simp only [D]; linarith
  have hDp : 0 < D := by
    by_contra h; push Not at h; nlinarith [hp x hx]
  rw [div_div, div_le_div_iff₀ (mul_pos hK h1x) hu2, show x - -1 = 1 + x by ring]
  have := hb x hx
  nlinarith [mul_le_mul_of_nonneg_right hD hu2.le, mul_le_mul_of_nonneg_left this hDp.le]

section Comparison

variable {qy qu y y' u u' : ℝ → ℝ}

/-- `1 - x² > 0` on `(-1, 1)`. -/
theorem LegendreSturm.one_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

/-- Solutions are continuous on subsets of `(-1, 1)`. -/
theorem IsLegendreTypeSolution.continuousOn {q y y' : ℝ → ℝ}
    (h : IsLegendreTypeSolution q y y') {s : Set ℝ}
    (hs : s ⊆ Ioo (-1:ℝ) 1) : ContinuousOn y s := fun _x hx =>
  (h _ (hs hx)).1.continuousAt.continuousWithinAt

/-- `W = (1-x²)(u'y-uy')` is strictly decreasing where `u, y > 0` and `qy < qu`. -/
theorem LegendreSturm.weightedWronskian_strictAntiOn (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {s : Set ℝ} (hs : s ⊆ Ioo (-1:ℝ) 1) (hcv : Convex ℝ s)
    (hpos : ∀ x ∈ interior s, 0 < u x ∧ 0 < y x) : StrictAntiOn
        (LegendreSturm.weightedWronskian u u' y y') s := by
  refine strictAntiOn_of_deriv_neg hcv
      (LegendreSturm.weightedWronskian_continuousOn hy hu hs) fun x hx => ?_
  have hx' := hs (interior_subset hx)
  rw [(LegendreSturm.hasDerivAt_weightedWronskian hy hu hx').deriv]
  have := hq x hx'
  have h2 := mul_pos (hpos x hx).1 (hpos x hx).2
  nlinarith

/-- `W = (1-x²)(u'y-uy')` is strictly increasing where `u, y > 0` and `qu < qy`. -/
theorem LegendreSturm.weightedWronskian_strictMonoOn (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qu x < qy x) {s : Set ℝ} (hs : s ⊆ Ioo (-1:ℝ) 1) (hcv : Convex ℝ s)
    (hpos : ∀ x ∈ interior s, 0 < u x ∧ 0 < y x) : StrictMonoOn
        (LegendreSturm.weightedWronskian u u' y y') s := by
  refine strictMonoOn_of_deriv_pos hcv
      (LegendreSturm.weightedWronskian_continuousOn hy hu hs) fun x hx => ?_
  have hx' := hs (interior_subset hx)
  rw [(LegendreSturm.hasDerivAt_weightedWronskian hy hu hx').deriv]
  have := hq x hx'
  have h2 := mul_pos (hpos x hx).1 (hpos x hx).2
  nlinarith

/-- Sign-normalized core of `LegendreSturm.between`. -/
theorem LegendreSturm.between_core (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a < b)
    (ya : y a = 0) (yb : y b = 0) (ypos : ∀ x ∈ Ioo a b, 0 < y x)
    (upos : ∀ x ∈ Ioo a b, 0 < u x) : False := by
  have hsub : Icc a b ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo ha hb
  have hanti := LegendreSturm.weightedWronskian_strictAntiOn hy hu hq hsub
      (convex_Icc a b) fun x hx => by
    rw [interior_Icc] at hx; exact ⟨upos x hx, ypos x hx⟩
  have hWab := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have ha' := hsub (left_mem_Icc.2 hab.le)
  have hb' := hsub (right_mem_Icc.2 hab.le)
  have hua := LegendreSturm.nonneg_left (hu a ha').1.continuousAt hab upos
  have hub := LegendreSturm.nonneg_right (hu b hb').1.continuousAt hab upos
  have hya := LegendreSturm.deriv_nonneg_right (hy a ha').1 ya hab ypos
  have hyb := LegendreSturm.deriv_nonpos_left (hy b hb').1 yb hab ypos
  have pa := LegendreSturm.one_sub_sq_pos ha'
  have pb := LegendreSturm.one_sub_sq_pos hb'
  simp only [LegendreSturm.weightedWronskian, ya, yb, mul_zero, zero_sub] at hWab
  have h1 : 0 ≤ (1 - b ^ 2) * -(u b * y' b) := mul_nonneg pb.le (by nlinarith)
  have h2 : (1 - a ^ 2) * -(u a * y' a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos pa.le (by nlinarith [mul_nonneg hua hya])
  linarith

/-- **Sturm comparison.** If `qy < qu`, then between two consecutive zeros of `y` the function
`u` has a zero. -/
theorem LegendreSturm.between (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a < b)
    (ya : y a = 0) (yb : y b = 0) (hyne : ∀ x ∈ Ioo a b, y x ≠ 0) :
    ∃ c ∈ Ioo a b, u c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo a b ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo ha.le hb.le
  rcases (hy.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hyne with hy1 | hy1 <;>
  rcases (hu.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hcon with hu1 | hu1
  · exact LegendreSturm.between_core hy hu hq ha hb hab ya yb hy1 hu1
  · exact LegendreSturm.between_core hy hu.neg hq ha hb hab ya yb hy1 fun x hx =>
        neg_pos.mpr (hu1 x hx)
  · exact LegendreSturm.between_core hy.neg hu hq ha hb hab (by simp [ya]) (by simp [yb])
      (fun x hx => neg_pos.mpr (hy1 x hx)) hu1
  · exact LegendreSturm.between_core hy.neg hu.neg hq ha hb hab (by simp [ya]) (by simp [yb])
      (fun x hx => neg_pos.mpr (hy1 x hx)) fun x hx => neg_pos.mpr (hu1 x hx)

/-- Sign-normalized core of `LegendreSturm.upper_right`. -/
theorem LegendreSturm.upper_right_core (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {z s₀ C K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : s₀ < 1)
    (hK : 0 < K) (yz : y z = 0) (ypos : ∀ x ∈ Ioo z 1, 0 < y x) (upos : ∀ x ∈ Ioo z 1, 0 < u x)
    (hC : ∀ x ∈ Ioo s₀ 1, y x ≤ C * u x)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * u x ^ 2 ≤ K * (1 - x)) : False := by
  have hsub : Ico z 1 ⊆ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hz.1, hx.1], hx.2⟩
  have hanti := LegendreSturm.weightedWronskian_strictAntiOn hy hu hq hsub
      (convex_Ico z 1) fun x hx => by
    rw [interior_Ico] at hx; exact ⟨upos x hx, ypos x hx⟩
  have hWz : LegendreSturm.weightedWronskian u u' y y' z ≤ 0 := by
    have hua := LegendreSturm.nonneg_left (hu z hz).1.continuousAt hz.2 upos
    have hya := LegendreSturm.deriv_nonneg_right (hy z hz).1 yz hz.2 ypos
    simp only [LegendreSturm.weightedWronskian, yz, mul_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (LegendreSturm.one_sub_sq_pos hz).le
        (by nlinarith [mul_nonneg hua hya])
  set s₁ := (max z s₀ + 1) / 2 with hs₁
  have hm : max z s₀ < 1 := max_lt hz.2 hs₀
  have hzs : z < s₁ := by have := le_max_left z s₀; linarith
  have hs0s : s₀ < s₁ := by have := le_max_right z s₀; linarith
  have hs1 : s₁ < 1 := by linarith
  have hW1 : LegendreSturm.weightedWronskian u u' y y' s₁ <
      LegendreSturm.weightedWronskian u u' y y' z :=
    hanti ⟨le_rfl, hz.2⟩ ⟨hzs.le, hs1⟩ hzs
  have hIco : ∀ x ∈ Ico s₁ 1, x ∈ Ioo z 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨x, hx, hxC⟩ :=
      LegendreSturm.ratio_right (y := y) (u := u)
      (c₀ := -LegendreSturm.weightedWronskian u u' y y' s₁) hs1 hK
    (by linarith) (fun x hx => (hy x (hsub (Ico_subset_Ico_left hzs.le hx))).1)
    (fun x hx => (hu x (hsub (Ico_subset_Ico_left hzs.le hx))).1)
    (fun x hx => upos x (hIco x hx))
        (fun x hx => LegendreSturm.one_sub_sq_pos (hsub (Ico_subset_Ico_left hzs.le hx)))
    (fun x hx => hb x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => by
      have := hanti.antitoneOn ⟨hzs.le, hs1⟩ (Ico_subset_Ico_left hzs.le hx) hx.1
      linarith) C
  have hx' : x ∈ Ioo z 1 := ⟨by linarith [hx.1], hx.2⟩
  have := hC x ⟨by linarith [hx.1], hx.2⟩
  rw [lt_div_iff₀ (upos x hx')] at hxC
  linarith

/-- **Comparison at the right end.** Let `qy < qu`, let `z` be the last zero of `y`, and let
`y/u` stay bounded and `(1-x²)u² = O(1-x)` near `1`. Then `u` has a zero in `(z, 1)`. -/
theorem LegendreSturm.upper_right (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {z s₀ C K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : s₀ < 1)
    (hK : 0 < K) (yz : y z = 0) (hyne : ∀ x ∈ Ioo z 1, y x ≠ 0)
    (hC : ∀ x ∈ Ioo s₀ 1, |y x| ≤ C * |u x|)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * u x ^ 2 ≤ K * (1 - x)) : ∃ c ∈ Ioo z 1, u c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo z 1 ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo hz.1.le le_rfl
  have hb' : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * (-u x) ^ 2 ≤ K * (1 - x) := fun x hx => by
    rw [neg_sq]; exact hb x hx
  have key : ∀ (y₁ y₁' u₁ u₁' : ℝ → ℝ), IsLegendreTypeSolution qy y₁ y₁' →
      IsLegendreTypeSolution qu u₁ u₁' → y₁ z = 0 →
      (∀ x ∈ Ioo z 1, 0 < y₁ x) → (∀ x ∈ Ioo z 1, 0 < u₁ x) →
      (∀ x ∈ Ioo s₀ 1, |y₁ x| ≤ C * |u₁ x|) →
      (∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * u₁ x ^ 2 ≤ K * (1 - x)) → False := by
    intro y₁ y₁' u₁ u₁' h1 h2 h3 h4 h5 h6 h7
    refine LegendreSturm.upper_right_core (C := C) h1 h2 hq hz (max_lt hz.2 hs₀) hK h3 h4 h5
        (fun x hx => ?_)
      (fun x hx => h7 x ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩)
    have hxz : x ∈ Ioo z 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩
    have := h6 x ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩
    rwa [abs_of_pos (h4 x hxz), abs_of_pos (h5 x hxz)] at this
  have hCn1 : ∀ x ∈ Ioo s₀ 1, |-y x| ≤ C * |u x| := fun x hx => by
    rw [abs_neg]; exact hC x hx
  have hCn2 : ∀ x ∈ Ioo s₀ 1, |y x| ≤ C * |-u x| := fun x hx => by
    rw [abs_neg]; exact hC x hx
  have hCn3 : ∀ x ∈ Ioo s₀ 1, |-y x| ≤ C * |-u x| := fun x hx => by
    rw [abs_neg, abs_neg]; exact hC x hx
  rcases (hy.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hyne with hy1 | hy1 <;>
  rcases (hu.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hcon with hu1 | hu1
  · exact key _ _ _ _ hy hu yz hy1 hu1 hC hb
  · exact key _ _ _ _ hy hu.neg yz hy1 (fun x hx => neg_pos.mpr (hu1 x hx)) hCn2 hb'
  · exact key _ _ _ _ hy.neg hu (by simp [yz]) (fun x hx => neg_pos.mpr (hy1 x hx)) hu1 hCn1 hb
  · exact key _ _ _ _ hy.neg hu.neg (by simp [yz]) (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) hCn3 hb'

/-- The weighted Wronskian is odd in `y`. -/
theorem LegendreSturm.weightedWronskian_neg (u u' y y' : ℝ → ℝ) (x : ℝ) :
    LegendreSturm.weightedWronskian u u' (fun x => -y x) (fun x => -y' x) x =
        -LegendreSturm.weightedWronskian u u' y y' x := by
  simp only [LegendreSturm.weightedWronskian]; ring

variable {qw w w' : ℝ → ℝ}

/-- Sign-normalized core of `LegendreSturm.lower_right`. -/
theorem LegendreSturm.lower_right_core (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {z s₀ K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : s₀ < 1)
    (hK : 0 < K) (wz : w z = 0) (ypos : ∀ x ∈ Ioo z 1, 0 < y x) (wpos : ∀ x ∈ Ioo z 1, 0 < w x)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 - x)) : False := by
  have hsub : Ico z 1 ⊆ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hz.1, hx.1], hx.2⟩
  have hmono := LegendreSturm.weightedWronskian_strictMonoOn hy hw hq hsub
      (convex_Ico z 1) fun x hx => by
    rw [interior_Ico] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have hWz : 0 ≤ LegendreSturm.weightedWronskian w w' y y' z := by
    have hya := LegendreSturm.nonneg_left (hy z hz).1.continuousAt hz.2 ypos
    have hwa := LegendreSturm.deriv_nonneg_right (hw z hz).1 wz hz.2 wpos
    simp only [LegendreSturm.weightedWronskian, wz, zero_mul, sub_zero]
    exact mul_nonneg (LegendreSturm.one_sub_sq_pos hz).le (mul_nonneg hwa hya)
  set s₁ := (max z s₀ + 1) / 2 with hs₁
  have hm : max z s₀ < 1 := max_lt hz.2 hs₀
  have hzs : z < s₁ := by have := le_max_left z s₀; linarith
  have hs0s : s₀ < s₁ := by have := le_max_right z s₀; linarith
  have hs1 : s₁ < 1 := by linarith
  have hW1 : LegendreSturm.weightedWronskian w w' y y' z <
      LegendreSturm.weightedWronskian w w' y y' s₁ := hmono ⟨le_rfl, hz.2⟩ ⟨hzs.le, hs1⟩ hzs
  have hIco : ∀ x ∈ Ico s₁ 1, x ∈ Ioo z 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨x, hx, hxC⟩ :=
      LegendreSturm.ratio_right (y := fun x => -y x) (y' := fun x => -y' x) (u := w)
    (c₀ := LegendreSturm.weightedWronskian w w' y y' s₁) hs1 hK (by linarith)
    (fun x hx => (hy x (hsub (Ico_subset_Ico_left hzs.le hx))).1.neg)
    (fun x hx => (hw x (hsub (Ico_subset_Ico_left hzs.le hx))).1)
    (fun x hx => wpos x (hIco x hx))
        (fun x hx => LegendreSturm.one_sub_sq_pos (hsub (Ico_subset_Ico_left hzs.le hx)))
    (fun x hx => hb x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => by
      rw [LegendreSturm.weightedWronskian_neg]
      have := hmono.monotoneOn ⟨hzs.le, hs1⟩ (Ico_subset_Ico_left hzs.le hx) hx.1
      linarith) 0
  have hx' : x ∈ Ioo z 1 := ⟨by linarith [hx.1], hx.2⟩
  rw [neg_div, lt_neg, neg_zero] at hxC
  exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)

/-- Sign-normalized core of `LegendreSturm.lower_left`. -/
theorem LegendreSturm.lower_left_core (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {z s₀ K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : -1 < s₀)
    (hK : 0 < K) (wz : w z = 0) (ypos : ∀ x ∈ Ioo (-1) z, 0 < y x)
    (wpos : ∀ x ∈ Ioo (-1) z, 0 < w x)
    (hb : ∀ x ∈ Ioo (-1) s₀, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 + x)) : False := by
  have hsub : Ioc (-1) z ⊆ Ioo (-1:ℝ) 1 := fun x hx => ⟨hx.1, by linarith [hz.2, hx.2]⟩
  have hmono := LegendreSturm.weightedWronskian_strictMonoOn hy hw hq hsub
      (convex_Ioc (-1) z) fun x hx => by
    rw [interior_Ioc] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have hWz : LegendreSturm.weightedWronskian w w' y y' z ≤ 0 := by
    have hya := LegendreSturm.nonneg_right (hy z hz).1.continuousAt hz.1 ypos
    have hwa := LegendreSturm.deriv_nonpos_left (hw z hz).1 wz hz.1 wpos
    simp only [LegendreSturm.weightedWronskian, wz, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (LegendreSturm.one_sub_sq_pos hz).le
        (by nlinarith [mul_nonneg hya (neg_nonneg.mpr hwa)])
  set s₁ := (-1 + min z s₀) / 2 with hs₁
  have hm : -1 < min z s₀ := lt_min hz.1 hs₀
  have hzs : s₁ < z := by have := min_le_left z s₀; linarith
  have hs0s : s₁ < s₀ := by have := min_le_right z s₀; linarith
  have hs1 : -1 < s₁ := by linarith
  have hW1 : LegendreSturm.weightedWronskian w w' y y' s₁ <
      LegendreSturm.weightedWronskian w w' y y' z := hmono ⟨hs1, hzs.le⟩ ⟨hz.1, le_rfl⟩ hzs
  have hIoc : ∀ x ∈ Ioc (-1) s₁, x ∈ Ioc (-1) z := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨x, hx, hxC⟩ := LegendreSturm.ratio_left (y := y) (u := w)
    (c₀ := -LegendreSturm.weightedWronskian w w' y y' s₁) hs1 hK (by linarith)
    (fun x hx => (hy x (hsub (hIoc x hx))).1) (fun x hx => (hw x (hsub (hIoc x hx))).1)
    (fun x hx => wpos x ⟨hx.1, by linarith [hx.2]⟩)
        (fun x hx => LegendreSturm.one_sub_sq_pos (hsub (hIoc x hx)))
    (fun x hx => hb x ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx => by
      have := hmono.monotoneOn (hIoc x hx) ⟨hs1, hzs.le⟩ hx.2
      linarith)
  have hx' : x ∈ Ioo (-1) z := ⟨hx.1, by linarith [hx.2]⟩
  exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)

/-- Sign-normalized core of `LegendreSturm.lower_whole`. -/
theorem LegendreSturm.lower_whole_core (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {s₀ s₀' K : ℝ} (hs₀ : s₀ < 1) (hs₀' : -1 < s₀')
    (hK : 0 < K) (ypos : ∀ x ∈ Ioo (-1) 1, 0 < y x) (wpos : ∀ x ∈ Ioo (-1) 1, 0 < w x)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 - x))
    (hb' : ∀ x ∈ Ioo (-1) s₀', (1 - x ^ 2) * w x ^ 2 ≤ K * (1 + x)) : False := by
  have hmono := LegendreSturm.weightedWronskian_strictMonoOn hy hw hq subset_rfl
      (convex_Ioo (-1) 1) fun x hx => by
    rw [interior_Ioo] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hW0 : 0 ≤ LegendreSturm.weightedWronskian w w' y y' 0
  · set s₁ := (max 0 s₀ + 1) / 2 with hs₁
    have hm : max 0 s₀ < 1 := max_lt (by norm_num) hs₀
    have hzs : 0 < s₁ := by have := le_max_left 0 s₀; linarith
    have hs0s : s₀ < s₁ := by have := le_max_right 0 s₀; linarith
    have hs1 : s₁ < 1 := by linarith
    have hS : ∀ x ∈ Ico s₁ 1, x ∈ Ioo (-1:ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hW1 : LegendreSturm.weightedWronskian w w' y y' 0 <
        LegendreSturm.weightedWronskian w w' y y' s₁ := hmono h0 (hS s₁ ⟨le_rfl, hs1⟩) hzs
    obtain ⟨x, hx, hxC⟩ :=
        LegendreSturm.ratio_right (y := fun x => -y x) (y' := fun x => -y' x) (u := w)
      (c₀ := LegendreSturm.weightedWronskian w w' y y' s₁) hs1 hK (by linarith)
          (fun x hx => (hy x (hS x hx)).1.neg)
      (fun x hx => (hw x (hS x hx)).1) (fun x hx => wpos x (hS x hx))
      (fun x hx => LegendreSturm.one_sub_sq_pos (hS x hx))
          (fun x hx => hb x ⟨by linarith [hx.1], hx.2⟩)
      (fun x hx => by
        rw [LegendreSturm.weightedWronskian_neg]
        have := hmono.monotoneOn (hS s₁ ⟨le_rfl, hs1⟩) (hS x hx) hx.1
        linarith) 0
    have hx' := hS x (Ioo_subset_Ico_self hx)
    rw [neg_div, lt_neg, neg_zero] at hxC
    exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)
  · push Not at hW0
    set s₁ := (-1 + min 0 s₀') / 2 with hs₁
    have hm : -1 < min 0 s₀' := lt_min (by norm_num) hs₀'
    have hzs : s₁ < 0 := by have := min_le_left 0 s₀'; linarith
    have hs0s : s₁ < s₀' := by have := min_le_right 0 s₀'; linarith
    have hs1 : -1 < s₁ := by linarith
    have hS : ∀ x ∈ Ioc (-1) s₁, x ∈ Ioo (-1:ℝ) 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hW1 : LegendreSturm.weightedWronskian w w' y y' s₁ <
        LegendreSturm.weightedWronskian w w' y y' 0 := hmono (hS s₁ ⟨hs1, le_rfl⟩) h0 hzs
    obtain ⟨x, hx, hxC⟩ := LegendreSturm.ratio_left (y := y) (u := w)
      (c₀ := -LegendreSturm.weightedWronskian w w' y y' s₁) hs1 hK (by linarith)
      (fun x hx => (hy x (hS x hx)).1) (fun x hx => (hw x (hS x hx)).1)
      (fun x hx => wpos x (hS x hx)) (fun x hx => LegendreSturm.one_sub_sq_pos (hS x hx))
      (fun x hx => hb' x ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx => by
        have := hmono.monotoneOn (hS x hx) (hS s₁ ⟨hs1, le_rfl⟩) hx.2
        linarith)
    have hx' := hS x (Ioo_subset_Ioc_self hx)
    exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)

/-- Bounds on `(1-x²)w²` are unchanged by `w ↦ -w`. -/
theorem LegendreSturm.neg_sq_bound {w : ℝ → ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    (hb : ∀ x ∈ S, (1 - x ^ 2) * w x ^ 2 ≤ g x) : ∀ x ∈ S, (1 - x ^ 2) * (-w x) ^ 2 ≤ g x :=
  fun x hx => by rw [neg_sq]; exact hb x hx

/-- **Comparison at the right end (lower function).** Let `qw < qy`, let `z` be the last zero of
`w`, and let `(1-x²)w² = O(1-x)` near `1`. Then `y` has a zero in `(z, 1)`. -/
theorem LegendreSturm.lower_right (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {z s₀ K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : s₀ < 1)
    (hK : 0 < K) (wz : w z = 0) (hwne : ∀ x ∈ Ioo z 1, w x ≠ 0)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 - x)) : ∃ c ∈ Ioo z 1, y c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo z 1 ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo hz.1.le le_rfl
  have wz' : (fun x => -w x) z = 0 := by simp [wz]
  rcases (hy.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hcon with hy1 | hy1 <;>
  rcases (hw.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hwne with hu1 | hu1
  · exact LegendreSturm.lower_right_core hy hw hq hz hs₀ hK wz hy1 hu1 hb
  · exact LegendreSturm.lower_right_core hy hw.neg hq hz hs₀ hK wz' hy1
        (fun x hx => neg_pos.mpr (hu1 x hx))
      (LegendreSturm.neg_sq_bound hb)
  · exact LegendreSturm.lower_right_core hy.neg hw hq hz hs₀ hK wz
        (fun x hx => neg_pos.mpr (hy1 x hx)) hu1 hb
  · exact LegendreSturm.lower_right_core hy.neg hw.neg hq hz hs₀ hK wz'
        (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) (LegendreSturm.neg_sq_bound hb)

/-- **Comparison at the left end (lower function).** Let `qw < qy`, let `z` be the first zero of
`w`, and let `(1-x²)w² = O(1+x)` near `-1`. Then `y` has a zero in `(-1, z)`. -/
theorem LegendreSturm.lower_left (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {z s₀ K : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) (hs₀ : -1 < s₀)
    (hK : 0 < K) (wz : w z = 0) (hwne : ∀ x ∈ Ioo (-1) z, w x ≠ 0)
    (hb : ∀ x ∈ Ioo (-1) s₀, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 + x)) :
    ∃ c ∈ Ioo (-1) z, y c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo (-1) z ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo le_rfl hz.2.le
  have wz' : (fun x => -w x) z = 0 := by simp [wz]
  rcases (hy.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hcon with hy1 | hy1 <;>
  rcases (hw.continuousOn hsub).pos_or_neg_of_ne_zero ordConnected_Ioo hwne with hu1 | hu1
  · exact LegendreSturm.lower_left_core hy hw hq hz hs₀ hK wz hy1 hu1 hb
  · exact LegendreSturm.lower_left_core hy hw.neg hq hz hs₀ hK wz' hy1
        (fun x hx => neg_pos.mpr (hu1 x hx))
      (LegendreSturm.neg_sq_bound hb)
  · exact LegendreSturm.lower_left_core hy.neg hw hq hz hs₀ hK wz
        (fun x hx => neg_pos.mpr (hy1 x hx)) hu1 hb
  · exact LegendreSturm.lower_left_core hy.neg hw.neg hq hz hs₀ hK wz'
        (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) (LegendreSturm.neg_sq_bound hb)

/-- **Comparison on the whole interval.** Let `qw < qy`, let `w` have no zeros in `(-1, 1)` and
`(1-x²)w² = O(1∓x)` near `±1`. Then `y` has a zero in `(-1, 1)`. -/
theorem LegendreSturm.lower_whole (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {s₀ s₀' K : ℝ} (hs₀ : s₀ < 1) (hs₀' : -1 < s₀')
    (hK : 0 < K) (hwne : ∀ x ∈ Ioo (-1) 1, w x ≠ 0)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 - x))
    (hb' : ∀ x ∈ Ioo (-1) s₀', (1 - x ^ 2) * w x ^ 2 ≤ K * (1 + x)) :
    ∃ c ∈ Ioo (-1) 1, y c = 0 := by
  by_contra hcon
  push Not at hcon
  rcases (hy.continuousOn subset_rfl).pos_or_neg_of_ne_zero ordConnected_Ioo hcon with hy1 | hy1 <;>
  rcases (hw.continuousOn subset_rfl).pos_or_neg_of_ne_zero ordConnected_Ioo hwne with hu1 | hu1
  · exact LegendreSturm.lower_whole_core hy hw hq hs₀ hs₀' hK hy1 hu1 hb hb'
  · exact LegendreSturm.lower_whole_core hy hw.neg hq hs₀ hs₀' hK hy1
        (fun x hx => neg_pos.mpr (hu1 x hx))
      (LegendreSturm.neg_sq_bound hb) (LegendreSturm.neg_sq_bound hb')
  · exact LegendreSturm.lower_whole_core hy.neg hw hq hs₀ hs₀' hK
        (fun x hx => neg_pos.mpr (hy1 x hx)) hu1
      hb hb'
  · exact LegendreSturm.lower_whole_core hy.neg hw.neg hq hs₀ hs₀' hK
        (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) (LegendreSturm.neg_sq_bound hb)
          (LegendreSturm.neg_sq_bound hb')

/-- **Lower zero count by comparison.** If `qw < qy` and the zeros of `w` in `(-1, 1)` are
exactly `e₀ < ⋯ < e_{j-1}`, with `(1-x²)w² = O(1∓x)` at `±1`, then `y` has `j+1` distinct zeros,
one in each gap. -/
theorem LegendreSturm.lower_count (hy : IsLegendreTypeSolution qy y y')
    (hw : IsLegendreTypeSolution qw w w')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qw x < qy x) {j : ℕ} {e : Fin j → ℝ} (he : StrictMono e)
    (heI : ∀ i, e i ∈ Ioo (-1:ℝ) 1) (hwz : ∀ x ∈ Ioo (-1:ℝ) 1, w x = 0 ↔ ∃ i, x = e i)
    {s₀ s₀' K : ℝ} (hs₀ : s₀ < 1) (hs₀' : -1 < s₀') (hK : 0 < K)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * w x ^ 2 ≤ K * (1 - x))
    (hb' : ∀ x ∈ Ioo (-1) s₀', (1 - x ^ 2) * w x ^ 2 ≤ K * (1 + x)) :
    ∃ c : Fin (j + 1) → ℝ, StrictMono c ∧ ∀ i, c i ∈ Ioo (-1:ℝ) 1 ∧ y (c i) = 0 := by
  let lo : Fin (j + 1) → ℝ := fun i => if h : i.val = 0 then -1 else e ⟨i.val - 1, by omega⟩
  let hi : Fin (j + 1) → ℝ := fun i => if h : i.val = j then 1 else e ⟨i.val, by omega⟩
  have hgap : ∀ i : Fin (j + 1), ∃ c ∈ Ioo (lo i) (hi i), y c = 0 := by
    intro i
    have hne : ∀ x ∈ Ioo (lo i) (hi i), x ∈ Ioo (-1:ℝ) 1 → w x ≠ 0 := by
      intro x hx hxI h0
      obtain ⟨k, rfl⟩ := (hwz x hxI).1 h0
      have h1 : i.val ≠ 0 → i.val - 1 < k.val := fun h => by
        have := hx.1; simp only [lo, h, ↓reduceDIte] at this
        exact he.lt_iff_lt.1 this
      have h2 : i.val ≠ j → k.val < i.val := fun h => by
        have := hx.2; simp only [hi, h, ↓reduceDIte] at this
        exact he.lt_iff_lt.1 this
      have := k.isLt
      have := i.isLt
      by_cases a : i.val = 0 <;> by_cases b : i.val = j
      · omega
      · have := h2 b; omega
      · have := h1 a; omega
      · have := h1 a; have := h2 b; omega
    by_cases a : i.val = 0 <;> by_cases b : i.val = j
    · have hl : lo i = -1 := dite_eq_left a
      have hh : hi i = 1 := dite_eq_left b
      rw [hl, hh] at hne ⊢
      exact LegendreSturm.lower_whole hy hw hq hs₀ hs₀' hK (fun x hx => hne x hx hx) hb hb'
    · have hl : lo i = -1 := dite_eq_left a
      have hh : hi i = e ⟨i.val, by omega⟩ := dite_eq_right b
      have hz := heI ⟨i.val, by omega⟩
      rw [hl, hh] at hne ⊢
      exact LegendreSturm.lower_left hy hw hq hz hs₀' hK ((hwz _ hz).2 ⟨_, rfl⟩)
        (fun x hx => hne x hx ⟨hx.1, hx.2.trans hz.2⟩) hb'
    · have hl : lo i = e ⟨i.val - 1, by omega⟩ := dite_eq_right a
      have hh : hi i = 1 := dite_eq_left b
      have hz := heI ⟨i.val - 1, by omega⟩
      rw [hl, hh] at hne ⊢
      exact LegendreSturm.lower_right hy hw hq hz hs₀ hK ((hwz _ hz).2 ⟨_, rfl⟩)
        (fun x hx => hne x hx ⟨hz.1.trans hx.1, hx.2⟩) hb
    · have hl : lo i = e ⟨i.val - 1, by omega⟩ := dite_eq_right a
      have hh : hi i = e ⟨i.val, by omega⟩ := dite_eq_right b
      have hz1 := heI ⟨i.val - 1, by omega⟩
      have hz2 := heI ⟨i.val, by omega⟩
      have hlt : e ⟨i.val - 1, by omega⟩ < e ⟨i.val, by omega⟩ :=
        he (Fin.mk_lt_mk.2 (by omega))
      rw [hl, hh] at hne ⊢
      exact LegendreSturm.between hw hy hq hz1.1 hz2.2 hlt ((hwz _ hz1).2 ⟨_, rfl⟩)
        ((hwz _ hz2).2 ⟨_, rfl⟩) fun x hx => hne x hx ⟨hz1.1.trans hx.1, hx.2.trans hz2.2⟩
  choose c hc hc0 using hgap
  have hlo : ∀ i, -1 ≤ lo i := fun i => by
    simp only [lo]; split_ifs
    · exact le_rfl
    · exact (heI _).1.le
  have hhi : ∀ i, hi i ≤ 1 := fun i => by
    simp only [hi]; split_ifs
    · exact le_rfl
    · exact (heI _).2.le
  refine ⟨c, fun i₁ i₂ h12 => ?_, fun i => ⟨⟨(hlo i).trans_lt (hc i).1, (hc i).2.trans_le (hhi i)⟩,
    hc0 i⟩⟩
  have h12' : i₁.val < i₂.val := h12
  have : hi i₁ ≤ lo i₂ := by
    have a : i₁.val ≠ j := by have := i₂.isLt; omega
    have b : i₂.val ≠ 0 := by omega
    rw [show hi i₁ = e ⟨i₁.val, by omega⟩ from dite_eq_right a,
      show lo i₂ = e ⟨i₂.val - 1, by omega⟩ from dite_eq_right b]
    exact he.monotone (Fin.mk_le_mk.2 (by omega))
  linarith [(hc i₁).2, (hc i₂).1]

/-- **Upper zero count by comparison.** If `qy < qu`, the zeros of `u` in `(-1, 1)` are among
`e₀, …, e_{k-1}`, the zeros of `y` are simple and stay away from `1`, `y/u` is bounded and
`(1-x²)u² = O(1-x)` near `1`, then `y` has at most `k` zeros in `(-1, 1)`. -/
theorem LegendreSturm.upper_count (hy : IsLegendreTypeSolution qy y y')
    (hu : IsLegendreTypeSolution qu u u')
    (hq : ∀ x ∈ Ioo (-1:ℝ) 1, qy x < qu x) {k : ℕ} {e : Fin k → ℝ}
    (huz : ∀ x ∈ Ioo (-1:ℝ) 1, u x = 0 → ∃ i, x = e i)
    (hsimple : ∀ x ∈ Ioo (-1:ℝ) 1, y x = 0 → y' x ≠ 0) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ x ∈ Ioo δ 1, y x ≠ 0) {s₀ C K : ℝ} (hs₀ : s₀ < 1) (hK : 0 < K)
    (hC : ∀ x ∈ Ioo s₀ 1, |y x| ≤ C * |u x|)
    (hb : ∀ x ∈ Ioo s₀ 1, (1 - x ^ 2) * u x ^ 2 ≤ K * (1 - x)) :
    {x | x ∈ Ioo (-1:ℝ) 1 ∧ y x = 0}.Finite ∧ {x | x ∈ Ioo (-1:ℝ) 1 ∧ y x = 0}.ncard ≤ k := by
  set Z := {x | x ∈ Ioo (-1:ℝ) 1 ∧ y x = 0} with hZ
  have claim : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Z → T.card ≤ k := by
    intro T hT
    by_contra hlt
    push Not at hlt
    set n := T.card with hn
    let f := T.orderEmbOfFin hn.symm
    have hfZ : ∀ i, f i ∈ Z := fun i => hT (T.orderEmbOfFin_mem hn.symm i)
    let hi : Fin n → ℝ := fun i => if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 1
    have hgap : ∀ i, ∃ c ∈ Ioo (f i) (hi i), u c = 0 := by
      intro i
      have ha := hfZ i
      by_cases h : i.val + 1 < n
      · rw [show hi i = f ⟨i.val + 1, h⟩ from dite_eq_left h]
        have hb' := hfZ ⟨i.val + 1, h⟩
        have hab : f i < f ⟨i.val + 1, h⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hsub : Icc (f i) (f ⟨i.val + 1, h⟩) ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo ha.1.1 hb'.1.2
        have hfin := ODE.SturmDeformation.finite (f' := y') (fun x hx => (hy x (hsub hx)).1)
          (fun x hx h0 => hsimple x (hsub hx) h0)
        set S := {x | x ∈ Ioc (f i) (f ⟨i.val + 1, h⟩) ∧ y x = 0} with hS
        have hSfin : S.Finite := hfin.subset fun x hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
        have hSne : hSfin.toFinset.Nonempty :=
          (Set.Finite.toFinset_nonempty hSfin).2 ⟨_, ⟨⟨hab, le_rfl⟩, hb'.2⟩⟩
        have hzS : hSfin.toFinset.min' hSne ∈ S := hSfin.mem_toFinset.1 (Finset.min'_mem _ _)
        have hmin : ∀ x ∈ S, hSfin.toFinset.min' hSne ≤ x := fun x hx =>
          Finset.min'_le _ _ (hSfin.mem_toFinset.2 hx)
        obtain ⟨c, hc, hc0⟩ :=
            LegendreSturm.between hy hu hq ha.1.1 (hzS.1.2.trans_lt hb'.1.2) hzS.1.1
          ha.2 hzS.2 fun x hx h0 => by
            have := hmin x ⟨⟨hx.1, hx.2.le.trans hzS.1.2⟩, h0⟩
            linarith [hx.2]
        exact ⟨c, ⟨hc.1, hc.2.trans_le hzS.1.2⟩, hc0⟩
      · rw [show hi i = 1 from dite_eq_right h]
        set d := max δ (f i) with hd
        have hd1 : d < 1 := max_lt hδ ha.1.2
        have hsub : Icc (f i) d ⊆ Ioo (-1:ℝ) 1 := Icc_subset_Ioo ha.1.1 hd1
        have hfin := ODE.SturmDeformation.finite (f' := y') (fun x hx => (hy x (hsub hx)).1)
          (fun x hx h0 => hsimple x (hsub hx) h0)
        have hSne : hfin.toFinset.Nonempty :=
          (Set.Finite.toFinset_nonempty hfin).2 ⟨_, ⟨⟨le_rfl, le_max_right _ _⟩, ha.2⟩⟩
        have hzS := hfin.mem_toFinset.1 (Finset.max'_mem _ hSne)
        have hmax : ∀ x ∈ {x | x ∈ Icc (f i) d ∧ y x = 0}, x ≤ hfin.toFinset.max' hSne :=
          fun x hx => Finset.le_max' _ _ (hfin.mem_toFinset.2 hx)
        obtain ⟨c, hc, hc0⟩ := LegendreSturm.upper_right hy hu hq (hsub hzS.1) hs₀ hK hzS.2
          (fun x hx h0 => by
            by_cases hxd : x ≤ d
            · have := hmax x ⟨⟨hzS.1.1.trans hx.1.le, hxd⟩, h0⟩
              linarith [hx.1]
            · exact hnear x ⟨lt_of_le_of_lt (le_max_left _ _) (not_le.mp hxd), hx.2⟩ h0) hC hb
        exact ⟨c, ⟨hzS.1.1.trans_lt hc.1, hc.2⟩, hc0⟩
    choose g hg hg0 using hgap
    have hhi : ∀ i, hi i ≤ 1 := fun i => by
      simp only [hi]; split_ifs
      · exact (hfZ _).1.2.le
      · exact le_rfl
    have hgI : ∀ i, g i ∈ Ioo (-1:ℝ) 1 := fun i =>
      ⟨(hfZ i).1.1.trans (hg i).1, (hg i).2.trans_le (hhi i)⟩
    have hgm : StrictMono g := fun i₁ i₂ h12 => by
      have h12' : i₁.val < i₂.val := h12
      have a : i₁.val + 1 < n := by have := i₂.isLt; omega
      have : hi i₁ ≤ f i₂ := by
        rw [show hi i₁ = f ⟨i₁.val + 1, a⟩ from dite_eq_left a]
        exact f.monotone (Fin.mk_le_mk.2 (by omega))
      linarith [(hg i₁).2, (hg i₂).1]
    choose σ hσ using fun i => huz (g i) (hgI i) (hg0 i)
    have hinj : Function.Injective σ := fun i₁ i₂ h => hgm.injective (by rw [hσ, hσ, h])
    have := Fintype.card_le_of_injective σ hinj
    simp only [Fintype.card_fin] at this
    omega
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have := claim T hT
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact claim _ (by simp)

end Comparison

end DLMF.Legendre

end
