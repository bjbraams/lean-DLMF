/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.AsymptoticConsequences
public import DLMF.Confluent.CoulombIrregular
public import DLMF.OrthogonalPolynomials.ClassicalInstances
public import DLMFMathlib.Analysis.ODE.SturmComparison
public import DLMFMathlib.Analysis.ODE.SturmCount
public import DLMFMathlib.Analysis.ODE.SturmDeformation

/-!
# Sturm comparisons for Tricomi zero counts

Self-adjoint real equations `(p y')' + q y = 0` on the positive half-line
support the comparison and endpoint estimates used for DLMF §13.9(ii).

## Main results

* `IsSturmTypeSolutionIoi`.
* `KummerUZeroCount.between`.
* `KummerUZeroCount.lower_count`.
* `KummerUZeroCount.upper_count`.
-/

public noncomputable section

open Set Filter Topology

namespace DLMF.Confluent

/-! ### Sturm comparison on `(0, ∞)` -/

/-- `y` (with derivative `y'`) solves `(p y')' + q y = 0` on `(0, ∞)`. -/
@[expose]
def IsSturmTypeSolutionIoi (p q y y' : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioi (0:ℝ), HasDerivAt y (y' x) x ∧
    HasDerivAt (fun t => p t * y' t) (-(q x * y x)) x

/-- The negative of a solution is a solution. -/
theorem IsSturmTypeSolutionIoi.neg {p q y y' : ℝ → ℝ} (h : IsSturmTypeSolutionIoi p q y y') :
    IsSturmTypeSolutionIoi p q (fun x => -y x) (fun x => -y' x) := fun x hx => by
  refine ⟨(h x hx).1.neg, ?_⟩
  have := (h x hx).2.neg
  convert this using 1
  · funext t; simp only [Pi.neg_apply]; ring
  · ring

/-- Solutions are continuous on subsets of `(0, ∞)`. -/
theorem IsSturmTypeSolutionIoi.continuousOn {p q y y' : ℝ → ℝ}
    (h : IsSturmTypeSolutionIoi p q y y') {s : Set ℝ}
    (hs : s ⊆ Ioi (0:ℝ)) : ContinuousOn y s := fun _x hx =>
  (h _ (hs hx)).1.continuousAt.continuousWithinAt

/-- The weighted Wronskian is odd in `y`. -/
theorem KummerUZeroCount.weightedWronskian_neg (p u u' y y' : ℝ → ℝ) (x : ℝ) :
    ODE.sturmWronskian p u u' (fun x => -y x) (fun x => -y' x) x =
        -ODE.sturmWronskian p u u' y y' x := by
  simp only [ODE.sturmWronskian]; ring

section Comparison

variable {p qy qu qw y y' u u' w w' : ℝ → ℝ}

/-- Derivative of the weighted Wronskian: `W' = (qy - qu) u y`. -/
theorem KummerUZeroCount.hasDerivAt_weightedWronskian (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) :
    HasDerivAt (ODE.sturmWronskian p u u' y y') ((qy x - qu x) * u x * y x) x := by
  have h1 := (hu x hx).2.mul (hy x hx).1
  have h2 := (hu x hx).1.mul (hy x hx).2
  have := h1.sub h2
  convert this using 1
  · funext t; simp only [ODE.sturmWronskian, Pi.mul_apply, Pi.sub_apply]; ring
  · ring

/-- The weighted Wronskian is continuous on subsets of `(0, ∞)`. -/
theorem KummerUZeroCount.weightedWronskian_continuousOn (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u') {s : Set ℝ}
    (hs : s ⊆ Ioi (0:ℝ)) : ContinuousOn (ODE.sturmWronskian p u u' y y') s := fun _x hx =>
  (KummerUZeroCount.hasDerivAt_weightedWronskian hy hu (hs hx)).continuousAt.continuousWithinAt

/-- At a zero `a` followed by positive values, the derivative is nonnegative. -/
theorem KummerUZeroCount.deriv_nonneg_right {f : ℝ → ℝ} {d a b : ℝ}
    (hd : HasDerivAt f d a) (h0 : f a = 0)
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ d := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE a)
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_pos (hpos x hx) (sub_pos.mpr hx.1)).le

/-- At a zero `b` preceded by positive values, the derivative is nonpositive. -/
theorem KummerUZeroCount.deriv_nonpos_left {f : ℝ → ℝ} {d a b : ℝ}
    (hd : HasDerivAt f d b) (h0 : f b = 0)
    (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : d ≤ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE b)
  refine le_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact (div_neg_of_pos_of_neg (hpos x hx) (sub_neg.mpr hx.2)).le

/-- Nonnegativity at the left end by continuity. -/
theorem KummerUZeroCount.nonneg_left {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt f a) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f a := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hpos x hx).le

/-- Nonnegativity at the right end by continuity. -/
theorem KummerUZeroCount.nonneg_right {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousAt f b) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ f b := by
  refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hpos x hx).le

/-- A continuous function without zeros on an order-connected set has constant sign there. -/
theorem KummerUZeroCount.constant_sign {f : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hc : ContinuousOn f s)
    (hne : ∀ x ∈ s, f x ≠ 0) : (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := h
  have h₁' : f x₁ < 0 := lt_of_le_of_ne h₁ (hne x₁ hx₁)
  have h₂' : 0 < f x₂ := lt_of_le_of_ne h₂ (hne x₂ hx₂).symm
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨c, hc', hc0⟩ := intermediate_value_Icc hle (hc.mono (hs.out hx₁ hx₂))
      ⟨h₁'.le, h₂'.le⟩
    exact hne c (hs.out hx₁ hx₂ hc') hc0
  · obtain ⟨c, hc', hc0⟩ := intermediate_value_Icc' hle (hc.mono (hs.out hx₂ hx₁))
      ⟨h₁'.le, h₂'.le⟩
    exact hne c (hs.out hx₂ hx₁ hc') hc0

/-- **Divergence of a ratio at `∞`.** If `u > 0`, `p u² ≤ K` and the weighted Wronskian
satisfies `W ≤ -c₀ < 0` on `[s, ∞)`, then `y/u` is unbounded above there. -/
theorem KummerUZeroCount.ratio_top {s K c₀ : ℝ} (hK : 0 < K) (hc₀ : 0 < c₀)
    (hyd : ∀ x ∈ Ici s, HasDerivAt y (y' x) x) (hud : ∀ x ∈ Ici s, HasDerivAt u (u' x) x)
    (hup : ∀ x ∈ Ici s, 0 < u x) (hp : ∀ x ∈ Ici s, 0 < p x)
    (hb : ∀ x ∈ Ici s, p x * u x ^ 2 ≤ K)
    (hW : ∀ x ∈ Ici s, ODE.sturmWronskian p u u' y y' x ≤ -c₀) (C : ℝ) :
    ∃ x ∈ Ioi s, C < y x / u x := by
  have hge : ∀ x ∈ Ici s, c₀ / K ≤ (y' x * u x - y x * u' x) / u x ^ 2 := by
    intro x hx
    have hu2 : 0 < u x ^ 2 := pow_pos (hup x hx) 2
    have hWx := hW x hx
    simp only [ODE.sturmWronskian] at hWx
    set D := y' x * u x - y x * u' x
    have hD : c₀ ≤ p x * D := by simp only [D]; linarith
    have hDp : 0 < D := by
      by_contra h; push Not at h; nlinarith [hp x hx]
    rw [div_le_div_iff₀ hK hu2]
    have := hb x hx
    nlinarith [mul_le_mul_of_nonneg_right hD hu2.le, mul_le_mul_of_nonneg_left this hDp.le]
  set r : ℝ → ℝ := fun x => y x / u x - c₀ / K * x with hr
  have hrd : ∀ x ∈ Ici s, HasDerivAt r ((y' x * u x - y x * u' x) / u x ^ 2 - c₀ / K) x :=
    fun x hx => ((hyd x hx).div (hud x hx) (hup x hx).ne').sub (by
      simpa using (hasDerivAt_id x).const_mul (c₀ / K))
  have hmono : MonotoneOn r (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun x hx => (hrd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hrd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [(hrd x (interior_subset hx)).deriv]
    linarith [hge x (interior_subset hx)]
  set x := s + (|C - y s / u s| + 1) * (K / c₀) with hx
  have hKc : 0 < K / c₀ := div_pos hK hc₀
  have hsx : s < x := by
    have : 0 < (|C - y s / u s| + 1) * (K / c₀) := by positivity
    linarith
  refine ⟨x, hsx, ?_⟩
  have h := hmono (mem_Ici.2 le_rfl) (le_of_lt hsx) hsx.le
  simp only [hr] at h
  have hmul : c₀ / K * (x - s) = |C - y s / u s| + 1 := by
    rw [hx]; field_simp; ring
  have := le_abs_self (C - y s / u s)
  nlinarith

/-- **Divergence of a ratio at `0`.** If `u > 0`, `p u² ≤ K x` and `W ≤ -c₀ < 0` on `(0, s]`,
then `y/u` takes negative values there. -/
theorem KummerUZeroCount.ratio_zero {s K c₀ : ℝ} (hs : 0 < s) (hK : 0 < K) (hc₀ : 0 < c₀)
    (hyd : ∀ x ∈ Ioc 0 s, HasDerivAt y (y' x) x) (hud : ∀ x ∈ Ioc 0 s, HasDerivAt u (u' x) x)
    (hup : ∀ x ∈ Ioc 0 s, 0 < u x) (hp : ∀ x ∈ Ioc 0 s, 0 < p x)
    (hb : ∀ x ∈ Ioc 0 s, p x * u x ^ 2 ≤ K * x)
    (hW : ∀ x ∈ Ioc 0 s, ODE.sturmWronskian p u u' y y' x ≤ -c₀) :
    ∃ x ∈ Ioo 0 s, y x / u x < 0 := by
  refine ODE.sturmCount_exists_neg_of_deriv_ge (r := fun x => y x / u x)
    (r' := fun x => (y' x * u x - y x * u' x) / u x ^ 2) (c := c₀ / K) hs (div_pos hc₀ hK)
    (fun x hx => (hyd x hx).div (hud x hx) (hup x hx).ne') (fun x hx => ?_)
  have h1x : 0 < x - 0 := by linarith [hx.1]
  have hu2 : 0 < u x ^ 2 := pow_pos (hup x hx) 2
  have hWx := hW x hx
  simp only [ODE.sturmWronskian] at hWx
  set D := y' x * u x - y x * u' x
  have hD : c₀ ≤ p x * D := by simp only [D]; linarith
  have hDp : 0 < D := by
    by_contra h; push Not at h; nlinarith [hp x hx]
  rw [div_div, div_le_div_iff₀ (mul_pos hK h1x) hu2, sub_zero]
  have := hb x hx
  nlinarith [mul_le_mul_of_nonneg_right hD hu2.le, mul_le_mul_of_nonneg_left this hDp.le]

variable (hp : ∀ x ∈ Ioi (0:ℝ), 0 < p x)
include hp

omit hp in
/-- `W = p (u'y - uy')` is strictly decreasing where `u, y > 0` and `qy < qu`. -/
theorem KummerUZeroCount.weightedWronskian_strictAntiOn (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {s : Set ℝ} (hs : s ⊆ Ioi (0:ℝ)) (hcv : Convex ℝ s)
    (hpos : ∀ x ∈ interior s, 0 < u x ∧ 0 < y x) : StrictAntiOn
        (ODE.sturmWronskian p u u' y y') s := by
  refine strictAntiOn_of_deriv_neg hcv
      (KummerUZeroCount.weightedWronskian_continuousOn hy hu hs) fun x hx => ?_
  have hx' := hs (interior_subset hx)
  rw [(KummerUZeroCount.hasDerivAt_weightedWronskian hy hu hx').deriv]
  have := hq x hx'
  have h2 := mul_pos (hpos x hx).1 (hpos x hx).2
  nlinarith

omit hp in
/-- `W = p (u'y - uy')` is strictly increasing where `u, y > 0` and `qu < qy`. -/
theorem KummerUZeroCount.weightedWronskian_strictMonoOn (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qu x < qy x) {s : Set ℝ} (hs : s ⊆ Ioi (0:ℝ)) (hcv : Convex ℝ s)
    (hpos : ∀ x ∈ interior s, 0 < u x ∧ 0 < y x) : StrictMonoOn
        (ODE.sturmWronskian p u u' y y') s := by
  refine strictMonoOn_of_deriv_pos hcv
      (KummerUZeroCount.weightedWronskian_continuousOn hy hu hs) fun x hx => ?_
  have hx' := hs (interior_subset hx)
  rw [(KummerUZeroCount.hasDerivAt_weightedWronskian hy hu hx').deriv]
  have := hq x hx'
  have h2 := mul_pos (hpos x hx).1 (hpos x hx).2
  nlinarith

/-- Sign-normalized core of `KummerUZeroCount.between`. -/
theorem KummerUZeroCount.between_core (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ya : y a = 0) (yb : y b = 0) (ypos : ∀ x ∈ Ioo a b, 0 < y x)
    (upos : ∀ x ∈ Ioo a b, 0 < u x) : False := by
  have hsub : Icc a b ⊆ Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le ha hx.1
  have hanti := KummerUZeroCount.weightedWronskian_strictAntiOn hy hu hq hsub
      (convex_Icc a b) fun x hx => by
    rw [interior_Icc] at hx; exact ⟨upos x hx, ypos x hx⟩
  have hWab := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have ha' := hsub (left_mem_Icc.2 hab.le)
  have hb' := hsub (right_mem_Icc.2 hab.le)
  have hua := KummerUZeroCount.nonneg_left (hu a ha').1.continuousAt hab upos
  have hub := KummerUZeroCount.nonneg_right (hu b hb').1.continuousAt hab upos
  have hya := KummerUZeroCount.deriv_nonneg_right (hy a ha').1 ya hab ypos
  have hyb := KummerUZeroCount.deriv_nonpos_left (hy b hb').1 yb hab ypos
  have pa := hp a ha'
  have pb := hp b hb'
  simp only [ODE.sturmWronskian, ya, yb, mul_zero, zero_sub] at hWab
  have h1 : 0 ≤ p b * -(u b * y' b) := mul_nonneg pb.le (by nlinarith)
  have h2 : p a * -(u a * y' a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos pa.le (by nlinarith [mul_nonneg hua hya])
  linarith

/-- **Sturm comparison.** If `qy < qu`, then between two consecutive zeros of `y` the function
`u` has a zero. -/
theorem KummerUZeroCount.between (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ya : y a = 0) (yb : y b = 0) (hyne : ∀ x ∈ Ioo a b, y x ≠ 0) :
    ∃ c ∈ Ioo a b, u c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := fun x hx => ha.trans hx.1
  rcases KummerUZeroCount.constant_sign ordConnected_Ioo (hy.continuousOn hsub) hyne
      with hy1 | hy1 <;>
  rcases KummerUZeroCount.constant_sign ordConnected_Ioo (hu.continuousOn hsub) hcon with hu1 | hu1
  · exact KummerUZeroCount.between_core hp hy hu hq ha hab ya yb hy1 hu1
  · exact KummerUZeroCount.between_core hp hy hu.neg hq ha hab ya yb hy1 fun x hx =>
        neg_pos.mpr (hu1 x hx)
  · exact KummerUZeroCount.between_core hp hy.neg hu hq ha hab (by simp [ya]) (by simp [yb])
      (fun x hx => neg_pos.mpr (hy1 x hx)) hu1
  · exact KummerUZeroCount.between_core hp hy.neg hu.neg hq ha hab (by simp [ya]) (by simp [yb])
      (fun x hx => neg_pos.mpr (hy1 x hx)) fun x hx => neg_pos.mpr (hu1 x hx)

/-- Sign-normalized core of `KummerUZeroCount.upper_right`. -/
theorem KummerUZeroCount.upper_right_core (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {z s₀ C K : ℝ} (hz : 0 < z)
    (hK : 0 < K) (yz : y z = 0) (ypos : ∀ x ∈ Ioi z, 0 < y x) (upos : ∀ x ∈ Ioi z, 0 < u x)
    (hC : ∀ x ∈ Ioi s₀, y x ≤ C * u x)
    (hb : ∀ x ∈ Ioi s₀, p x * u x ^ 2 ≤ K) : False := by
  have hsub : Ici z ⊆ Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le hz hx
  have hanti := KummerUZeroCount.weightedWronskian_strictAntiOn hy hu hq hsub
      (convex_Ici z) fun x hx => by
    rw [interior_Ici] at hx; exact ⟨upos x hx, ypos x hx⟩
  have hz1 : z < z + 1 := by linarith
  have hWz : ODE.sturmWronskian p u u' y y' z ≤ 0 := by
    have hpz : ∀ x ∈ Ioo z (z + 1), 0 < u x := fun x hx => upos x hx.1
    have hpy : ∀ x ∈ Ioo z (z + 1), 0 < y x := fun x hx => ypos x hx.1
    have hua := KummerUZeroCount.nonneg_left (hu z hz).1.continuousAt hz1 hpz
    have hya := KummerUZeroCount.deriv_nonneg_right (hy z hz).1 yz hz1 hpy
    simp only [ODE.sturmWronskian, yz, mul_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (hp z hz).le (by nlinarith [mul_nonneg hua hya])
  set s₁ := max z s₀ + 1 with hs₁
  have hzs : z < s₁ := by have := le_max_left z s₀; linarith
  have hs0s : s₀ < s₁ := by have := le_max_right z s₀; linarith
  have hW1 : ODE.sturmWronskian p u u' y y' s₁ < ODE.sturmWronskian p u u' y y' z :=
    hanti ((mem_Ici.2 le_rfl)) (mem_Ici.2 hzs.le) hzs
  have hIci : ∀ x ∈ Ici s₁, x ∈ Ioi z := fun x hx => lt_of_lt_of_le hzs hx
  have hIci0 : ∀ x ∈ Ici s₁, x ∈ Ioi s₀ := fun x hx => lt_of_lt_of_le hs0s hx
  obtain ⟨x, hx, hxC⟩ :=
      KummerUZeroCount.ratio_top (p := p) (y := y) (u := u)
          (c₀ := -ODE.sturmWronskian p u u' y y' s₁)
    hK (by linarith)
    (fun x hx => (hy x (hsub (le_of_lt (hIci x hx)))).1)
    (fun x hx => (hu x (hsub (le_of_lt (hIci x hx)))).1)
    (fun x hx => upos x (hIci x hx)) (fun x hx => hp x (hsub (le_of_lt (hIci x hx))))
    (fun x hx => hb x (hIci0 x hx))
    (fun x hx => by
      have := hanti.antitoneOn (mem_Ici.2 hzs.le) (mem_Ici.2 (le_of_lt (hIci x hx))) hx
      linarith) C
  have hx' : x ∈ Ioi z := hIci x (le_of_lt hx)
  have := hC x (hIci0 x (le_of_lt hx))
  rw [lt_div_iff₀ (upos x hx')] at hxC
  linarith

/-- **Comparison at `∞`.** Let `qy < qu`, let `z` be the last zero of `y`, and let `y/u` stay
bounded and `p u² = O(1)` near `∞`. Then `u` has a zero in `(z, ∞)`. -/
theorem KummerUZeroCount.upper_right (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {z s₀ C K : ℝ} (hz : 0 < z)
    (hK : 0 < K) (yz : y z = 0) (hyne : ∀ x ∈ Ioi z, y x ≠ 0)
    (hC : ∀ x ∈ Ioi s₀, |y x| ≤ C * |u x|)
    (hb : ∀ x ∈ Ioi s₀, p x * u x ^ 2 ≤ K) : ∃ c ∈ Ioi z, u c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioi z ⊆ Ioi (0:ℝ) := fun x hx => hz.trans hx
  have hb' : ∀ x ∈ Ioi s₀, p x * (-u x) ^ 2 ≤ K := fun x hx => by
    rw [neg_sq]; exact hb x hx
  have key : ∀ (y₁ y₁' u₁ u₁' : ℝ → ℝ), IsSturmTypeSolutionIoi p qy y₁ y₁' →
      IsSturmTypeSolutionIoi p qu u₁ u₁' →
      y₁ z = 0 → (∀ x ∈ Ioi z, 0 < y₁ x) → (∀ x ∈ Ioi z, 0 < u₁ x) →
      (∀ x ∈ Ioi s₀, |y₁ x| ≤ C * |u₁ x|) →
      (∀ x ∈ Ioi s₀, p x * u₁ x ^ 2 ≤ K) → False := by
    intro y₁ y₁' u₁ u₁' h1 h2 h3 h4 h5 h6 h7
    refine KummerUZeroCount.upper_right_core (s₀ := max z s₀) (C := C) hp h1 h2 hq hz hK h3 h4 h5
      (fun x hx => ?_) (fun x hx => h7 x (lt_of_le_of_lt (le_max_right _ _) hx))
    have hxz : x ∈ Ioi z := lt_of_le_of_lt (le_max_left _ _) hx
    have := h6 x (lt_of_le_of_lt (le_max_right _ _) hx)
    rwa [abs_of_pos (h4 x hxz), abs_of_pos (h5 x hxz)] at this
  have hCn1 : ∀ x ∈ Ioi s₀, |-y x| ≤ C * |u x| := fun x hx => by
    rw [abs_neg]; exact hC x hx
  have hCn2 : ∀ x ∈ Ioi s₀, |y x| ≤ C * |-u x| := fun x hx => by
    rw [abs_neg]; exact hC x hx
  have hCn3 : ∀ x ∈ Ioi s₀, |-y x| ≤ C * |-u x| := fun x hx => by
    rw [abs_neg, abs_neg]; exact hC x hx
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hy.continuousOn hsub) hyne
      with hy1 | hy1 <;>
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hu.continuousOn hsub) hcon with hu1 | hu1
  · exact key _ _ _ _ hy hu yz hy1 hu1 hC hb
  · exact key _ _ _ _ hy hu.neg yz hy1 (fun x hx => neg_pos.mpr (hu1 x hx)) hCn2 hb'
  · exact key _ _ _ _ hy.neg hu (by simp [yz]) (fun x hx => neg_pos.mpr (hy1 x hx)) hu1 hCn1 hb
  · exact key _ _ _ _ hy.neg hu.neg (by simp [yz]) (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) hCn3 hb'

/-- Sign-normalized core of `KummerUZeroCount.lower_right`. -/
theorem KummerUZeroCount.lower_right_core (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {z s₀ K : ℝ} (hz : 0 < z)
    (hK : 0 < K) (wz : w z = 0) (ypos : ∀ x ∈ Ioi z, 0 < y x) (wpos : ∀ x ∈ Ioi z, 0 < w x)
    (hb : ∀ x ∈ Ioi s₀, p x * w x ^ 2 ≤ K) : False := by
  have hsub : Ici z ⊆ Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le hz hx
  have hmono := KummerUZeroCount.weightedWronskian_strictMonoOn hy hw hq hsub
      (convex_Ici z) fun x hx => by
    rw [interior_Ici] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have hz1 : z < z + 1 := by linarith
  have hWz : 0 ≤ ODE.sturmWronskian p w w' y y' z := by
    have hya := KummerUZeroCount.nonneg_left (hy z hz).1.continuousAt hz1 fun x hx => ypos x hx.1
    have hwa := KummerUZeroCount.deriv_nonneg_right (hw z hz).1 wz hz1 fun x hx => wpos x hx.1
    simp only [ODE.sturmWronskian, wz, zero_mul, sub_zero]
    exact mul_nonneg (hp z hz).le (mul_nonneg hwa hya)
  set s₁ := max z s₀ + 1 with hs₁
  have hzs : z < s₁ := by have := le_max_left z s₀; linarith
  have hs0s : s₀ < s₁ := by have := le_max_right z s₀; linarith
  have hW1 : ODE.sturmWronskian p w w' y y' z < ODE.sturmWronskian p w w' y y' s₁ :=
    hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hzs.le) hzs
  have hIci : ∀ x ∈ Ici s₁, x ∈ Ioi z := fun x hx => lt_of_lt_of_le hzs hx
  have hIci0 : ∀ x ∈ Ici s₁, x ∈ Ioi s₀ := fun x hx => lt_of_lt_of_le hs0s hx
  obtain ⟨x, hx, hxC⟩ :=
      KummerUZeroCount.ratio_top (p := p) (y := fun x => -y x) (y' := fun x => -y' x)
    (u := w) (c₀ := ODE.sturmWronskian p w w' y y' s₁) hK (by linarith)
    (fun x hx => (hy x (hsub (le_of_lt (hIci x hx)))).1.neg)
    (fun x hx => (hw x (hsub (le_of_lt (hIci x hx)))).1)
    (fun x hx => wpos x (hIci x hx)) (fun x hx => hp x (hsub (le_of_lt (hIci x hx))))
    (fun x hx => hb x (hIci0 x hx))
    (fun x hx => by
      rw [KummerUZeroCount.weightedWronskian_neg]
      have := hmono.monotoneOn (mem_Ici.2 hzs.le) (mem_Ici.2 (le_of_lt (hIci x hx))) hx
      linarith) 0
  have hx' : x ∈ Ioi z := hIci x (le_of_lt hx)
  rw [neg_div, lt_neg, neg_zero] at hxC
  exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)

/-- Sign-normalized core of `KummerUZeroCount.lower_left`. -/
theorem KummerUZeroCount.lower_left_core (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {z s₀ K : ℝ} (hz : 0 < z) (hs₀ : 0 < s₀)
    (hK : 0 < K) (wz : w z = 0) (ypos : ∀ x ∈ Ioo 0 z, 0 < y x)
    (wpos : ∀ x ∈ Ioo 0 z, 0 < w x)
    (hb : ∀ x ∈ Ioo 0 s₀, p x * w x ^ 2 ≤ K * x) : False := by
  have hsub : Ioc 0 z ⊆ Ioi (0:ℝ) := fun x hx => hx.1
  have hmono := KummerUZeroCount.weightedWronskian_strictMonoOn hy hw hq hsub
      (convex_Ioc 0 z) fun x hx => by
    rw [interior_Ioc] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have hWz : ODE.sturmWronskian p w w' y y' z ≤ 0 := by
    have hya := KummerUZeroCount.nonneg_right (hy z hz).1.continuousAt hz ypos
    have hwa := KummerUZeroCount.deriv_nonpos_left (hw z hz).1 wz hz wpos
    simp only [ODE.sturmWronskian, wz, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hp z hz).le
      (by nlinarith [mul_nonneg hya (neg_nonneg.mpr hwa)])
  set s₁ := min z s₀ / 2 with hs₁
  have hm : 0 < min z s₀ := lt_min hz hs₀
  have hzs : s₁ < z := by have := min_le_left z s₀; linarith
  have hs0s : s₁ < s₀ := by have := min_le_right z s₀; linarith
  have hs1 : 0 < s₁ := by linarith
  have hW1 : ODE.sturmWronskian p w w' y y' s₁ < ODE.sturmWronskian p w w' y y' z :=
    hmono ⟨hs1, hzs.le⟩ ⟨hz, le_rfl⟩ hzs
  have hIoc : ∀ x ∈ Ioc 0 s₁, x ∈ Ioc 0 z := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨x, hx, hxC⟩ := KummerUZeroCount.ratio_zero (p := p) (y := y) (u := w)
    (c₀ := -ODE.sturmWronskian p w w' y y' s₁) hs1 hK (by linarith)
    (fun x hx => (hy x (hsub (hIoc x hx))).1) (fun x hx => (hw x (hsub (hIoc x hx))).1)
    (fun x hx => wpos x ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => hp x (hsub (hIoc x hx)))
    (fun x hx => hb x ⟨hx.1, by linarith [hx.2]⟩)
    (fun x hx => by
      have := hmono.monotoneOn (hIoc x hx) ⟨hs1, hzs.le⟩ hx.2
      linarith)
  have hx' : x ∈ Ioo 0 z := ⟨hx.1, by linarith [hx.2]⟩
  exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)

/-- Sign-normalized core of `KummerUZeroCount.lower_whole`. -/
theorem KummerUZeroCount.lower_whole_core (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {s₀ s₀' K : ℝ} (hs₀' : 0 < s₀')
    (hK : 0 < K) (ypos : ∀ x ∈ Ioi 0, 0 < y x) (wpos : ∀ x ∈ Ioi 0, 0 < w x)
    (hb : ∀ x ∈ Ioi s₀, p x * w x ^ 2 ≤ K)
    (hb' : ∀ x ∈ Ioo 0 s₀', p x * w x ^ 2 ≤ K * x) : False := by
  have hmono := KummerUZeroCount.weightedWronskian_strictMonoOn hy hw hq subset_rfl
      (convex_Ioi 0) fun x hx => by
    rw [interior_Ioi] at hx; exact ⟨wpos x hx, ypos x hx⟩
  have h1 : (1:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  by_cases hW0 : 0 ≤ ODE.sturmWronskian p w w' y y' 1
  · set s₁ := max 1 s₀ + 1 with hs₁
    have hzs : 1 < s₁ := by have := le_max_left 1 s₀; linarith
    have hs0s : s₀ < s₁ := by have := le_max_right 1 s₀; linarith
    have hS : ∀ x ∈ Ici s₁, x ∈ Ioi (0:ℝ) := fun x hx => by
      have : (0:ℝ) < s₁ := by linarith
      exact lt_of_lt_of_le this hx
    have hW1 : ODE.sturmWronskian p w w' y y' 1 < ODE.sturmWronskian p w w' y y' s₁ :=
        hmono h1 (hS s₁ (mem_Ici.2 le_rfl)) hzs
    obtain ⟨x, hx, hxC⟩ :=
        KummerUZeroCount.ratio_top (p := p) (y := fun x => -y x) (y' := fun x => -y' x)
      (u := w) (c₀ := ODE.sturmWronskian p w w' y y' s₁) hK (by linarith)
      (fun x hx => (hy x (hS x hx)).1.neg)
      (fun x hx => (hw x (hS x hx)).1) (fun x hx => wpos x (hS x hx))
      (fun x hx => hp x (hS x hx)) (fun x hx => hb x (lt_of_lt_of_le hs0s hx))
      (fun x hx => by
        rw [KummerUZeroCount.weightedWronskian_neg]
        have := hmono.monotoneOn (hS s₁ (mem_Ici.2 le_rfl)) (hS x hx) hx
        linarith) 0
    have hx' := hS x (le_of_lt hx)
    rw [neg_div, lt_neg, neg_zero] at hxC
    exact absurd hxC (not_lt.mpr (div_pos (ypos x hx') (wpos x hx')).le)
  · push Not at hW0
    set s₁ := min 1 s₀' / 2 with hs₁
    have hm : 0 < min 1 s₀' := lt_min (by norm_num) hs₀'
    have hzs : s₁ < 1 := by have := min_le_left 1 s₀'; linarith
    have hs0s : s₁ < s₀' := by have := min_le_right 1 s₀'; linarith
    have hs1 : 0 < s₁ := by linarith
    have hS : ∀ x ∈ Ioc 0 s₁, x ∈ Ioi (0:ℝ) := fun x hx => hx.1
    have hW1 : ODE.sturmWronskian p w w' y y' s₁ < ODE.sturmWronskian p w w' y y' 1 :=
        hmono hs1 h1 hzs
    obtain ⟨x, hx, hxC⟩ := KummerUZeroCount.ratio_zero (p := p) (y := y) (u := w)
      (c₀ := -ODE.sturmWronskian p w w' y y' s₁) hs1 hK (by linarith)
      (fun x hx => (hy x (hS x hx)).1) (fun x hx => (hw x (hS x hx)).1)
      (fun x hx => wpos x (hS x hx)) (fun x hx => hp x (hS x hx))
      (fun x hx => hb' x ⟨hx.1, by linarith [hx.2]⟩)
      (fun x hx => by
        have := hmono.monotoneOn (hS x hx) hs1 hx.2
        linarith)
    exact absurd hxC (not_lt.mpr (div_pos (ypos x hx.1) (wpos x hx.1)).le)

omit hp in
/-- Bounds on `p w²` are unchanged by `w ↦ -w`. -/
theorem KummerUZeroCount.neg_sq_bound {S : Set ℝ} {g : ℝ → ℝ}
    (hb : ∀ x ∈ S, p x * w x ^ 2 ≤ g x) : ∀ x ∈ S, p x * (-w x) ^ 2 ≤ g x :=
  fun x hx => by rw [neg_sq]; exact hb x hx

/-- **Comparison at `∞` (lower function).** Let `qw < qy`, let `z` be the last zero of `w`, and
let `p w² = O(1)` near `∞`. Then `y` has a zero in `(z, ∞)`. -/
theorem KummerUZeroCount.lower_right (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {z s₀ K : ℝ} (hz : 0 < z)
    (hK : 0 < K) (wz : w z = 0) (hwne : ∀ x ∈ Ioi z, w x ≠ 0)
    (hb : ∀ x ∈ Ioi s₀, p x * w x ^ 2 ≤ K) : ∃ c ∈ Ioi z, y c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioi z ⊆ Ioi (0:ℝ) := fun x hx => hz.trans hx
  have wz' : (fun x => -w x) z = 0 := by simp [wz]
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hy.continuousOn hsub) hcon
      with hy1 | hy1 <;>
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hw.continuousOn hsub) hwne with hu1 | hu1
  · exact KummerUZeroCount.lower_right_core hp hy hw hq hz hK wz hy1 hu1 hb
  · exact KummerUZeroCount.lower_right_core hp hy hw.neg hq hz hK wz' hy1
        (fun x hx => neg_pos.mpr (hu1 x hx))
      (KummerUZeroCount.neg_sq_bound hb)
  · exact KummerUZeroCount.lower_right_core hp hy.neg hw hq hz hK wz
        (fun x hx => neg_pos.mpr (hy1 x hx))
      hu1 hb
  · exact KummerUZeroCount.lower_right_core hp hy.neg hw.neg hq hz hK wz'
      (fun x hx => neg_pos.mpr (hy1 x hx)) (fun x hx => neg_pos.mpr (hu1 x hx))
      (KummerUZeroCount.neg_sq_bound hb)

/-- **Comparison at `0` (lower function).** Let `qw < qy`, let `z` be the first zero of `w`, and
let `p w² = O(x)` near `0`. Then `y` has a zero in `(0, z)`. -/
theorem KummerUZeroCount.lower_left (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {z s₀ K : ℝ} (hz : 0 < z) (hs₀ : 0 < s₀)
    (hK : 0 < K) (wz : w z = 0) (hwne : ∀ x ∈ Ioo 0 z, w x ≠ 0)
    (hb : ∀ x ∈ Ioo 0 s₀, p x * w x ^ 2 ≤ K * x) :
    ∃ c ∈ Ioo 0 z, y c = 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo 0 z ⊆ Ioi (0:ℝ) := fun x hx => hx.1
  have wz' : (fun x => -w x) z = 0 := by simp [wz]
  rcases KummerUZeroCount.constant_sign ordConnected_Ioo (hy.continuousOn hsub) hcon
      with hy1 | hy1 <;>
  rcases KummerUZeroCount.constant_sign ordConnected_Ioo (hw.continuousOn hsub) hwne with hu1 | hu1
  · exact KummerUZeroCount.lower_left_core hp hy hw hq hz hs₀ hK wz hy1 hu1 hb
  · exact KummerUZeroCount.lower_left_core hp hy hw.neg hq hz hs₀ hK wz' hy1
      (fun x hx => neg_pos.mpr (hu1 x hx)) (KummerUZeroCount.neg_sq_bound hb)
  · exact KummerUZeroCount.lower_left_core hp hy.neg hw hq hz hs₀ hK wz
        (fun x hx => neg_pos.mpr (hy1 x hx))
      hu1 hb
  · exact KummerUZeroCount.lower_left_core hp hy.neg hw.neg hq hz hs₀ hK wz'
      (fun x hx => neg_pos.mpr (hy1 x hx)) (fun x hx => neg_pos.mpr (hu1 x hx))
      (KummerUZeroCount.neg_sq_bound hb)

/-- **Comparison on the whole half-line.** Let `qw < qy`, let `w` have no zeros in `(0, ∞)`,
`p w² = O(x)` near `0` and `p w² = O(1)` near `∞`. Then `y` has a zero in `(0, ∞)`. -/
theorem KummerUZeroCount.lower_whole (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {s₀ s₀' K : ℝ} (hs₀' : 0 < s₀')
    (hK : 0 < K) (hwne : ∀ x ∈ Ioi 0, w x ≠ 0)
    (hb : ∀ x ∈ Ioi s₀, p x * w x ^ 2 ≤ K)
    (hb' : ∀ x ∈ Ioo 0 s₀', p x * w x ^ 2 ≤ K * x) :
    ∃ c ∈ Ioi 0, y c = 0 := by
  by_contra hcon
  push Not at hcon
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hy.continuousOn subset_rfl) hcon
      with hy1 | hy1 <;>
  rcases KummerUZeroCount.constant_sign ordConnected_Ioi (hw.continuousOn subset_rfl)
      hwne with hu1 | hu1
  · exact KummerUZeroCount.lower_whole_core hp hy hw hq hs₀' hK hy1 hu1 hb hb'
  · exact KummerUZeroCount.lower_whole_core hp hy hw.neg hq hs₀' hK hy1
        (fun x hx => neg_pos.mpr (hu1 x hx))
      (KummerUZeroCount.neg_sq_bound hb) (KummerUZeroCount.neg_sq_bound hb')
  · exact KummerUZeroCount.lower_whole_core hp hy.neg hw hq hs₀' hK
        (fun x hx => neg_pos.mpr (hy1 x hx)) hu1
      hb hb'
  · exact KummerUZeroCount.lower_whole_core hp hy.neg hw.neg hq hs₀' hK
        (fun x hx => neg_pos.mpr (hy1 x hx))
      (fun x hx => neg_pos.mpr (hu1 x hx)) (KummerUZeroCount.neg_sq_bound hb)
          (KummerUZeroCount.neg_sq_bound hb')

/-- **Lower zero count by comparison.** If `qw < qy` and the zeros of `w` in `(0, ∞)` are
exactly `e₀ < ⋯ < e_{j-1}`, with `p w² = O(x)` at `0` and `p w² = O(1)` at `∞`, then `y` has
`j+1` distinct zeros, one in each gap. -/
theorem KummerUZeroCount.lower_count (hy : IsSturmTypeSolutionIoi p qy y y')
    (hw : IsSturmTypeSolutionIoi p qw w w')
    (hq : ∀ x ∈ Ioi (0:ℝ), qw x < qy x) {j : ℕ} {e : Fin j → ℝ} (he : StrictMono e)
    (heI : ∀ i, 0 < e i) (hwz : ∀ x ∈ Ioi (0:ℝ), w x = 0 ↔ ∃ i, x = e i)
    {s₀ s₀' K : ℝ} (hs₀' : 0 < s₀') (hK : 0 < K)
    (hb : ∀ x ∈ Ioi s₀, p x * w x ^ 2 ≤ K)
    (hb' : ∀ x ∈ Ioo 0 s₀', p x * w x ^ 2 ≤ K * x) :
    ∃ c : Fin (j + 1) → ℝ, StrictMono c ∧ ∀ i, 0 < c i ∧ y (c i) = 0 := by
  have hgap : ∀ i : Fin (j + 1), ∃ c, 0 < c ∧
      (∀ h : i.val ≠ 0, e ⟨i.val - 1, by omega⟩ < c) ∧
      (∀ h : i.val ≠ j, c < e ⟨i.val, by omega⟩) ∧ y c = 0 := by
    intro i
    by_cases a : i.val = 0 <;> by_cases b : i.val = j
    · have hwne : ∀ x ∈ Ioi (0:ℝ), w x ≠ 0 := fun x hx h0 => by
        obtain ⟨k, -⟩ := (hwz x hx).1 h0
        exact absurd k.isLt (by omega)
      obtain ⟨c, hc, hc0⟩ := KummerUZeroCount.lower_whole hp hy hw hq hs₀' hK hwne hb hb'
      exact ⟨c, hc, fun h => absurd a h, fun h => absurd b h, hc0⟩
    · have hz := heI ⟨i.val, by omega⟩
      have hwne : ∀ x ∈ Ioo 0 (e ⟨i.val, by omega⟩), w x ≠ 0 := fun x hx h0 => by
        obtain ⟨k, rfl⟩ := (hwz x hx.1).1 h0
        have := he.lt_iff_lt.1 hx.2
        have : k.val < i.val := this
        omega
      obtain ⟨c, hc, hc0⟩ :=
          KummerUZeroCount.lower_left hp hy hw hq hz hs₀' hK ((hwz _ hz).2 ⟨_, rfl⟩)
        hwne hb'
      exact ⟨c, hc.1, fun h => absurd a h, fun _ => hc.2, hc0⟩
    · have hz := heI ⟨i.val - 1, by omega⟩
      have hwne : ∀ x ∈ Ioi (e ⟨i.val - 1, by omega⟩), w x ≠ 0 := fun x hx h0 => by
        obtain ⟨k, rfl⟩ := (hwz x (hz.trans hx)).1 h0
        have := he.lt_iff_lt.1 hx
        have : i.val - 1 < k.val := this
        have := k.isLt
        omega
      obtain ⟨c, hc, hc0⟩ :=
          KummerUZeroCount.lower_right hp hy hw hq hz hK ((hwz _ hz).2 ⟨_, rfl⟩) hwne hb
      exact ⟨c, hz.trans hc, fun _ => hc, fun h => absurd b h, hc0⟩
    · have hz1 := heI ⟨i.val - 1, by omega⟩
      have hz2 := heI ⟨i.val, by omega⟩
      have hlt : e ⟨i.val - 1, by omega⟩ < e ⟨i.val, by omega⟩ :=
        he (Fin.mk_lt_mk.2 (by omega))
      obtain ⟨c, hc, hc0⟩ := KummerUZeroCount.between hp hw hy hq hz1 hlt ((hwz _ hz1).2 ⟨_, rfl⟩)
        ((hwz _ hz2).2 ⟨_, rfl⟩) fun x hx h0 => by
          obtain ⟨k, rfl⟩ := (hwz x (hz1.trans hx.1)).1 h0
          have h1 : i.val - 1 < k.val := he.lt_iff_lt.1 hx.1
          have h2 : k.val < i.val := he.lt_iff_lt.1 hx.2
          omega
      exact ⟨c, hz1.trans hc.1, fun _ => hc.1, fun _ => hc.2, hc0⟩
  choose c hc0 hclo hchi hcz using hgap
  refine ⟨c, fun i₁ i₂ h12 => ?_, fun i => ⟨hc0 i, hcz i⟩⟩
  have h12' : i₁.val < i₂.val := h12
  have a : i₁.val ≠ j := by have := i₂.isLt; omega
  have b : i₂.val ≠ 0 := by omega
  have h1 := hchi i₁ a
  have h2 := hclo i₂ b
  have h3 : e ⟨i₁.val, by omega⟩ ≤ e ⟨i₂.val - 1, by omega⟩ :=
    he.monotone (Fin.mk_le_mk.2 (by omega))
  linarith

/-- **Upper zero count by comparison.** If `qy < qu`, the zeros of `u` in `(0, ∞)` are among
`e₀, …, e_{k-1}`, the zeros of `y` are simple and stay away from `∞`, `y/u` is bounded and
`p u² = O(1)` near `∞`, then `y` has at most `k` zeros in `(0, ∞)`. -/
theorem KummerUZeroCount.upper_count (hy : IsSturmTypeSolutionIoi p qy y y')
    (hu : IsSturmTypeSolutionIoi p qu u u')
    (hq : ∀ x ∈ Ioi (0:ℝ), qy x < qu x) {k : ℕ} {e : Fin k → ℝ}
    (huz : ∀ x ∈ Ioi (0:ℝ), u x = 0 → ∃ i, x = e i)
    (hsimple : ∀ x ∈ Ioi (0:ℝ), y x = 0 → y' x ≠ 0) {δ : ℝ}
    (hnear : ∀ x ∈ Ioi δ, y x ≠ 0) {s₀ C K : ℝ} (hK : 0 < K)
    (hC : ∀ x ∈ Ioi s₀, |y x| ≤ C * |u x|)
    (hb : ∀ x ∈ Ioi s₀, p x * u x ^ 2 ≤ K) :
    {x | 0 < x ∧ y x = 0}.Finite ∧ {x | 0 < x ∧ y x = 0}.ncard ≤ k := by
  set Z := {x | 0 < x ∧ y x = 0} with hZ
  have claim : ∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Z → T.card ≤ k := by
    intro T hT
    by_contra hlt
    push Not at hlt
    set n := T.card with hn
    let f := T.orderEmbOfFin hn.symm
    have hfZ : ∀ i, f i ∈ Z := fun i => hT (T.orderEmbOfFin_mem hn.symm i)
    have hgap : ∀ i : Fin n, ∃ c, f i < c ∧ (∀ h : i.val + 1 < n, c < f ⟨i.val + 1, h⟩) ∧
        u c = 0 := by
      intro i
      have ha := hfZ i
      by_cases h : i.val + 1 < n
      · have hb' := hfZ ⟨i.val + 1, h⟩
        have hab : f i < f ⟨i.val + 1, h⟩ := f.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hsub : Icc (f i) (f ⟨i.val + 1, h⟩) ⊆ Ioi (0:ℝ) := fun x hx =>
          lt_of_lt_of_le ha.1 hx.1
        have hfin := ODE.SturmDeformation.finite (f' := y') (fun x hx => (hy x (hsub hx)).1)
          (fun x hx h0 => hsimple x (hsub hx) h0)
        set S := {x | x ∈ Ioc (f i) (f ⟨i.val + 1, h⟩) ∧ y x = 0} with hS
        have hSfin : S.Finite := hfin.subset fun x hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
        have hSne : hSfin.toFinset.Nonempty :=
          (Set.Finite.toFinset_nonempty hSfin).2 ⟨_, ⟨⟨hab, le_rfl⟩, hb'.2⟩⟩
        have hzS : hSfin.toFinset.min' hSne ∈ S := hSfin.mem_toFinset.1 (Finset.min'_mem _ _)
        have hmin : ∀ x ∈ S, hSfin.toFinset.min' hSne ≤ x := fun x hx =>
          Finset.min'_le _ _ (hSfin.mem_toFinset.2 hx)
        obtain ⟨c, hc, hc0⟩ := KummerUZeroCount.between hp hy hu hq ha.1 hzS.1.1
          ha.2 hzS.2 fun x hx h0 => by
            have := hmin x ⟨⟨hx.1, hx.2.le.trans hzS.1.2⟩, h0⟩
            linarith [hx.2]
        exact ⟨c, hc.1, fun _ => hc.2.trans_le hzS.1.2, hc0⟩
      · set d := max δ (f i) with hd
        have hsub : Icc (f i) d ⊆ Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le ha.1 hx.1
        have hfin := ODE.SturmDeformation.finite (f' := y') (fun x hx => (hy x (hsub hx)).1)
          (fun x hx h0 => hsimple x (hsub hx) h0)
        have hSne : hfin.toFinset.Nonempty :=
          (Set.Finite.toFinset_nonempty hfin).2 ⟨_, ⟨⟨le_rfl, le_max_right _ _⟩, ha.2⟩⟩
        have hzS := hfin.mem_toFinset.1 (Finset.max'_mem _ hSne)
        have hmax : ∀ x ∈ {x | x ∈ Icc (f i) d ∧ y x = 0}, x ≤ hfin.toFinset.max' hSne :=
          fun x hx => Finset.le_max' _ _ (hfin.mem_toFinset.2 hx)
        obtain ⟨c, hc, hc0⟩ := KummerUZeroCount.upper_right hp hy hu hq (hsub hzS.1) hK hzS.2
          (fun x hx h0 => by
            by_cases hxd : x ≤ d
            · have := hmax x ⟨⟨hzS.1.1.trans (le_of_lt hx), hxd⟩, h0⟩
              linarith [mem_Ioi.1 hx]
            · exact hnear x (lt_of_le_of_lt (le_max_left _ _) (not_le.mp hxd)) h0) hC hb
        exact ⟨c, lt_of_le_of_lt hzS.1.1 hc, fun h' => absurd h' h, hc0⟩
    choose g hg hg' hg0 using hgap
    have hgI : ∀ i, g i ∈ Ioi (0:ℝ) := fun i => (hfZ i).1.trans (hg i)
    have hgm : StrictMono g := fun i₁ i₂ h12 => by
      have h12' : i₁.val < i₂.val := h12
      have a : i₁.val + 1 < n := by have := i₂.isLt; omega
      have : f ⟨i₁.val + 1, a⟩ ≤ f i₂ := f.monotone (Fin.mk_le_mk.2 (by omega))
      linarith [hg' i₁ a, hg i₂]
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

/-! ### Tricomi's `U` on the positive real axis -/

end DLMF.Confluent
