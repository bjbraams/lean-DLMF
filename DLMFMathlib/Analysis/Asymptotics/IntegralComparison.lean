/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Asymptotics
import DLMFMathlib.Analysis.Asymptotics.IntegralMajorants

/-!
# Integral comparisons for asymptotics

A continuous function dominated at infinity by an integrable complex power is
integrable on a positive half-line. Asymptotic equivalence to such a power passes
to the tail integral, by integrating the uniform tail bound on the error.
For nonintegrable powers, asymptotic equivalence instead passes to growing
primitives; the fixed initial segment becomes negligible. The borderline
comparison with `1/x` gives a logarithmic primitive. Asymptotic equivalence of
real densities also passes to large power moments against a positive comparison density.

## Main results

* `ContinuousOn.integrableOn_Ici_of_isBigO_cpow`: integrability from an integrable power-law
  bound at infinity.
* `Asymptotics.IsEquivalent.integral_Ioi_cpow`: tail integrals of functions asymptotic to a
  complex power with real part below `-1`.
* `Asymptotics.IsLittleO.intervalIntegral_of_nonneg`,
  `Asymptotics.IsEquivalent.intervalIntegral_of_integral_norm`: little-o bounds and asymptotic
  equivalence pass to primitives when the comparison integral diverges.
* `Asymptotics.IsLittleO.of_hasDerivAt_rpow`: a derivative with smaller growth than the
  derivative of a positive power gives a primitive with smaller growth than that power.
* `Asymptotics.IsEquivalent.intervalIntegral_cpow`: growing power-law primitives, for real part
  above `-1`.
* `Asymptotics.IsEquivalent.intervalIntegral_inv`: a function asymptotic to `1/x` has a primitive
  asymptotic to `log x`.
* `isBigO_integral_Ioi_bdd_mul_rpow`: tail integrals of a bounded function times an integrable
  real power.
* `Asymptotics.IsEquivalent.integral_Ioi_mul_pow` transfers equivalence to power moments.
-/

@[expose] public noncomputable section

open Filter Set Asymptotics MeasureTheory Complex
open scoped Topology

/-- A continuous function with an integrable power-law bound at infinity is integrable
on the whole closed positive half-line on which it is continuous. -/
theorem ContinuousOn.integrableOn_Ici_of_isBigO_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (ha : 0 < a) (hν : ν.re < -1)
    (hO : f =O[atTop] fun x => (x : ℂ) ^ ν) : IntegrableOn f (Ici a) := by
  have hg : IntegrableAtFilter (fun t : ℝ => (t : ℂ) ^ ν) atTop volume :=
    ⟨Ioi a, Ioi_mem_atTop a, integrableOn_Ioi_cpow_of_lt hν ha⟩
  exact (hf.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop hO hg

/-- Integrating an asymptotic complex power with real part below `-1` from `x` to
infinity preserves its leading term, including its complex phase. -/
theorem Asymptotics.IsEquivalent.integral_Ioi_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x => (x : ℂ) ^ ν) (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hν : ν.re < -1) :
    (fun x => ∫ t in Ioi x, f t) ~[atTop] fun x => -(x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hi := hf.integrableOn_Ici_of_isBigO_cpow ha hν h.isBigO
  have hn : ν + 1 ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [add_re, one_re, zero_re] at hr
    linarith
  have hnn : ‖ν + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  refine IsLittleO.of_bound fun ε hε => ?_
  let c := ε * (-(ν.re + 1)) / ‖ν + 1‖
  have hc : 0 < c := div_pos (mul_pos hε (by linarith)) (norm_pos_iff.mpr hn)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h.isLittleO.bound hc)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop a] with x hxA hxa
  have hx : 0 < x := ha.trans hxa
  have hfi : IntegrableOn f (Ioi x) := hi.mono_set fun t ht => le_of_lt (hxa.trans ht)
  have hgi := integrableOn_Ioi_cpow_of_lt hν hx
  have hbound : ‖∫ t in Ioi x, f t - (t : ℂ) ^ ν‖ ≤
      c * (-(x ^ (ν.re + 1)) / (ν.re + 1)) := by
    have hb := norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt hν hx).const_mul c)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        have he := hA t (hxA.trans ht.le)
        simpa only [Pi.sub_apply, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans ht)] using he)
    simpa only [integral_const_mul, integral_Ioi_rpow_of_lt hν hx] using hb
  change ‖(∫ t in Ioi x, f t) - (-(x : ℂ) ^ (ν + 1) / (ν + 1))‖ ≤ _
  rw [← integral_Ioi_cpow_of_lt hν hx, ← integral_sub hfi hgi]
  refine hbound.trans_eq ?_
  rw [integral_Ioi_cpow_of_lt hν hx, norm_div, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
  dsimp [c]
  field_simp [hnn, show ν.re + 1 ≠ 0 by linarith, show 1 + ν.re ≠ 0 by linarith]

/-- A little-o bound can be integrated from a fixed endpoint when the nonnegative
comparison integral tends to infinity. The fixed initial segment becomes negligible. -/
theorem Asymptotics.IsLittleO.intervalIntegral_of_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {a : ℝ} (h : f =o[atTop] g)
    (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hg0 : ∀ x ∈ Ici a, 0 ≤ g x)
    (hG : Tendsto (fun x => ∫ t in a..x, g t) atTop atTop) :
    (fun x => ∫ t in a..x, f t) =o[atTop] fun x => ∫ t in a..x, g t := by
  exact h.intervalIntegral_of_nonneg_of_intervalIntegrable
    (fun b hb => (hf.mono (by
      rw [uIcc_of_le hb]
      exact Icc_subset_Ici_self)).intervalIntegrable)
    (fun b hb => (hg.mono (by
      rw [uIcc_of_le hb]
      exact Icc_subset_Ici_self)).intervalIntegrable) hg0 hG

/-- A derivative of order little-o of the derivative of a positive power gives
a primitive of order little-o of that power. -/
theorem Asymptotics.IsLittleO.of_hasDerivAt_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f d : ℝ → E} {p : ℝ} (hp : 0 < p)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (d t) t)
    (hc : ContinuousOn d (Ici 0))
    (ho : d =o[atTop] fun t : ℝ => t ^ (p - 1)) :
    f =o[atTop] fun t : ℝ => t ^ p := by
  let g : ℝ → ℝ := fun x => x ^ (p - 1)
  let G : ℝ → ℝ := fun x => ∫ t in 1..x, g t
  have hg : ContinuousOn g (Ici 1) := by
    intro t ht
    exact (Real.continuousAt_rpow_const _ _
      (Or.inl (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  have hG (x : ℝ) : G x = (x ^ p - 1) / p := by
    dsimp [G, g]
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
  have ht : Tendsto (fun x : ℝ => x ^ p) atTop atTop := tendsto_rpow_atTop hp
  have hGt : Tendsto G atTop atTop := by
    refine ((ht.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const hp).congr' ?_
    exact Eventually.of_forall fun x => by simpa only [← sub_eq_add_neg] using (hG x).symm
  have hb : G =O[atTop] (fun x : ℝ => x ^ p) := by
    refine IsBigO.of_bound (1 / p) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx1 := Real.one_le_rpow hx hp.le
    rw [hG x, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hx1) hp.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _),
      show 1 / p * x ^ p = x ^ p / p by ring,
      div_le_div_iff_of_pos_right hp]
    linarith
  have hdc : ContinuousOn d (Ici 1) := hc.mono fun x hx => zero_le_one.trans hx
  have h := (ho.intervalIntegral_of_nonneg hdc hg
    (fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _) hGt).trans_isBigO hb
  have h' : (fun x => f x - f 1) =o[atTop] (fun x : ℝ => x ^ p) := by
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hi : IntervalIntegrable d volume 1 x :=
      (hdc.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (zero_lt_one.trans_le (by rw [uIcc_of_le hx] at ht; exact ht.1))) hi
  have hc' : (fun _ : ℝ => f 1) =o[atTop] (fun x : ℝ => x ^ p) := by
    refine isLittleO_const_left.mpr (Or.inr ?_)
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  exact (h'.add hc').congr (fun x => sub_add_cancel _ _) (fun _ => rfl)

/-- Smaller real powers are little-o at positive infinity. -/
theorem Asymptotics.isLittleO_rpow_rpow_atTop {p q : ℝ} (hpq : p < q) :
    (fun x : ℝ => x ^ p) =o[atTop] (fun x : ℝ => x ^ q) := by
  refine isLittleO_of_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx h =>
    ((Real.rpow_pos_of_pos hx q).ne' h).elim) ?_
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hpq)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx]
  congr 1
  ring

/-- Asymptotic equivalence passes to primitives if the integral of the reference
norm diverges and is bounded by the proposed leading primitive. -/
theorem Asymptotics.IsEquivalent.intervalIntegral_of_integral_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g F : ℝ → E} {a : ℝ} (h : f ~[atTop] g)
    (hf : ContinuousOn f (Ici a)) (hg : ContinuousOn g (Ici a))
    (hF : (fun x => ∫ t in a..x, g t) ~[atTop] F)
    (hO : (fun x => ∫ t in a..x, ‖g t‖) =O[atTop] F)
    (hG : Tendsto (fun x => ∫ t in a..x, ‖g t‖) atTop atTop) :
    (fun x => ∫ t in a..x, f t) ~[atTop] F := by
  have he : (f - g) =o[atTop] fun x => ‖g x‖ := isLittleO_norm_right.mpr h.isLittleO
  have hi := he.intervalIntegral_of_nonneg (hf.sub hg) hg.norm (fun x _ => norm_nonneg _) hG
  refine (hF.add_isLittleO (hi.trans_isBigO hO)).congr_left ?_
  filter_upwards [eventually_ge_atTop a] with x hx
  have hfi : IntervalIntegrable f volume a x :=
    (hf.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hgi : IntervalIntegrable g volume a x :=
    (hg.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)).intervalIntegrable
  simp only [Pi.add_apply, Pi.sub_apply, intervalIntegral.integral_sub hfi hgi]
  abel

/-- Integrating a continuous function asymptotic to a complex power with real part
above `-1` gives the corresponding growing power-law primitive. -/
theorem Asymptotics.IsEquivalent.intervalIntegral_cpow {f : ℝ → ℂ} {ν : ℂ} {a : ℝ}
    (h : f ~[atTop] fun x => (x : ℂ) ^ ν) (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) (hν : -1 < ν.re) :
    (fun x => ∫ t in a..x, f t) ~[atTop] fun x => (x : ℂ) ^ (ν + 1) / (ν + 1) := by
  have hp : 0 < ν.re + 1 := by linarith
  have hn : ν + 1 ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [add_re, one_re, zero_re] at hr
    linarith
  have hnn : ‖ν + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hg : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ν) (Ici a) := by
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (ha.trans_le hx).ne')).continuousWithinAt
  have hnormInt (x : ℝ) (hx : a ≤ x) :
      (∫ t in a..x, ‖(t : ℂ) ^ ν‖) =
        (x ^ (ν.re + 1) - a ^ (ν.re + 1)) / (ν.re + 1) := by
    have he : (∫ t in a..x, ‖(t : ℂ) ^ ν‖) = ∫ t in a..x, t ^ ν.re := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le ht.1) ν
    rw [he, integral_rpow (Or.inl hν)]
  have hG : Tendsto (fun x => ∫ t in a..x, ‖(t : ℂ) ^ ν‖) atTop atTop := by
    have hsub : Tendsto (fun x : ℝ => x ^ (ν.re + 1) - a ^ (ν.re + 1)) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-(a ^ (ν.re + 1))) (tendsto_rpow_atTop hp)
    have ht := (tendsto_div_const_atTop_of_pos hp).mpr hsub
    exact ht.congr' ((eventually_ge_atTop a).mono fun x hx => (hnormInt x hx).symm)
  have hFnorm : Tendsto (fun x : ℝ => ‖(x : ℂ) ^ (ν + 1) / (ν + 1)‖) atTop atTop := by
    have ht := (tendsto_div_const_atTop_of_pos (norm_pos_iff.mpr hn)).mpr
      (tendsto_rpow_atTop hp)
    refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
    dsimp only
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
  have hF : (fun x : ℝ => ∫ t in a..x, (t : ℂ) ^ ν) ~[atTop]
      fun x => (x : ℂ) ^ (ν + 1) / (ν + 1) := by
    have hb := Asymptotics.IsEquivalent.add_const_of_norm_tendsto_atTop
      (u := fun x : ℝ => (x : ℂ) ^ (ν + 1) / (ν + 1))
      (c := -(a : ℂ) ^ (ν + 1) / (ν + 1)) IsEquivalent.refl hFnorm
    refine hb.congr_left (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_cpow (Or.inl hν)]
    ring
  have hO : (fun x : ℝ => ∫ t in a..x, ‖(t : ℂ) ^ ν‖) =O[atTop]
      fun x => (x : ℂ) ^ (ν + 1) / (ν + 1) := by
    refine IsBigO.of_bound (‖ν + 1‖ / (ν.re + 1)) ?_
    filter_upwards [eventually_ge_atTop a] with x hx
    have hpos : 0 ≤ ∫ t in a..x, ‖(t : ℂ) ^ ν‖ :=
      intervalIntegral.integral_nonneg_of_forall hx fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hpos, hnormInt x hx, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx), add_re, one_re]
    calc (x ^ (ν.re + 1) - a ^ (ν.re + 1)) / (ν.re + 1) ≤
        x ^ (ν.re + 1) / (ν.re + 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.le _)) hp.le
      _ = ‖ν + 1‖ / (ν.re + 1) * (x ^ (ν.re + 1) / ‖ν + 1‖) := by
        field_simp
  exact h.intervalIntegral_of_integral_norm hf hg hF hO hG

/-- The tail integral of a bounded function times an integrable real power has
the order of the tail integral of that power. No regularity of the bounded
representative is needed for the bound on the totalized integral. -/
theorem isBigO_integral_Ioi_bdd_mul_rpow {f : ℝ → ℂ} {C r : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ C) (hr : r < -1) :
    (fun x : ℝ => ∫ t in Ioi x, f t * ((t ^ r : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (r + 1)) := by
  refine IsBigO.of_bound (C / (-(r + 1))) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    ‖∫ t in Ioi x, f t * ((t ^ r : ℝ) : ℂ)‖ ≤ (∫ t in Ioi x, C * t ^ r) := by
      refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hr hx).const_mul C) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hx.trans ht).le _)]
      exact mul_le_mul_of_nonneg_right (hf t) (Real.rpow_nonneg (hx.trans ht).le _)
    _ = C / (-(r + 1)) * x ^ (r + 1) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hr hx]
      rw [div_neg]
      ring

/-- A continuous function asymptotic to `1/x` has a primitive asymptotic to
`log x`; complex-valued errors are allowed. -/
theorem Asymptotics.IsEquivalent.intervalIntegral_inv {f : ℝ → ℂ} {a : ℝ}
    (h : f ~[atTop] fun x => (x : ℂ)⁻¹) (ha : 0 < a)
    (hf : ContinuousOn f (Ici a)) :
    (fun x => ∫ t in a..x, f t) ~[atTop] fun x => (Real.log x : ℂ) := by
  have hg : ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹) (Ici a) := by
    intro x hx
    exact (Complex.continuous_ofReal.continuousAt.inv₀
      (Complex.ofReal_ne_zero.mpr (ha.trans_le hx).ne')).continuousWithinAt
  have hnormInt (x : ℝ) (hx : a ≤ x) :
      (∫ t in a..x, ‖(t : ℂ)⁻¹‖) = Real.log x - Real.log a := by
    have he : (∫ t in a..x, ‖(t : ℂ)⁻¹‖) = ∫ t in a..x, t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le ht.1)]
    rw [he, integral_inv_of_pos ha (ha.trans_le hx),
      Real.log_div (ha.trans_le hx).ne' ha.ne']
  have hInt (x : ℝ) (hx : a ≤ x) :
      (∫ t in a..x, (t : ℂ)⁻¹) = ((Real.log x - Real.log a : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_inv]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos ha (ha.trans_le hx),
      Real.log_div (ha.trans_le hx).ne' ha.ne']
  have hG : Tendsto (fun x => ∫ t in a..x, ‖(t : ℂ)⁻¹‖) atTop atTop := by
    have ht : Tendsto (fun x : ℝ => Real.log x - Real.log a) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-Real.log a) Real.tendsto_log_atTop
    exact ht.congr' ((eventually_ge_atTop a).mono fun x hx => (hnormInt x hx).symm)
  have hFnorm : Tendsto (fun x : ℝ => ‖(Real.log x : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_real, Function.comp_def] using
      tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop
  have hF : (fun x : ℝ => ∫ t in a..x, (t : ℂ)⁻¹) ~[atTop] fun x => (Real.log x : ℂ) := by
    have hb := Asymptotics.IsEquivalent.add_const_of_norm_tendsto_atTop
      (u := fun x : ℝ => (Real.log x : ℂ)) (c := -(Real.log a : ℂ))
      IsEquivalent.refl hFnorm
    refine hb.congr_left ((eventually_ge_atTop a).mono fun x hx => ?_)
    dsimp only
    rw [hInt x hx, Complex.ofReal_sub]
    ring
  have he : (fun x : ℝ => ∫ t in a..x, ‖(t : ℂ)⁻¹‖) =ᶠ[atTop]
      fun x => ‖∫ t in a..x, (t : ℂ)⁻¹‖ := by
    filter_upwards [eventually_ge_atTop a] with x hx
    have hp : 0 ≤ Real.log x - Real.log a := by
      rw [← hnormInt x hx]
      exact intervalIntegral.integral_nonneg_of_forall hx fun _ => norm_nonneg _
    rw [hnormInt x hx, hInt x hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  have hO := hF.isBigO.norm_left.congr' he.symm EventuallyEq.rfl
  exact h.intervalIntegral_of_integral_norm hf hg hF hO hG

/-- Asymptotic equivalence of real densities at infinity passes to their power moments
on the positive half-line. The positive comparison density supplies a lower bound on
every tail, while the contribution of a fixed bounded interval is geometrically small. -/
theorem Asymptotics.IsEquivalent.integral_Ioi_mul_pow {f g : ℝ → ℝ} (h : f ~[atTop] g)
    (hgpos : ∀ t > 0, 0 < g t)
    (hf : ∀ n : ℕ, IntegrableOn (fun t => f t * t ^ n) (Ioi 0))
    (hg : ∀ n : ℕ, IntegrableOn (fun t => g t * t ^ n) (Ioi 0)) :
    (fun n : ℕ => ∫ t in Ioi 0, f t * t ^ n) ~[atTop]
      (fun n : ℕ => ∫ t in Ioi 0, g t * t ^ n) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨R, hR⟩ := eventually_atTop.mp (h.isLittleO.def (half_pos hε))
  let r := max 1 R
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left 1 R)
  have hhead : Ioc 0 r ⊆ Ioi 0 := fun _ ht => ht.1
  have htail : Ioi r ⊆ Ioi 0 := fun _ ht => hr.trans ht
  have hfar : Ioi (r + 1) ⊆ Ioi 0 := fun t ht =>
    (show 0 < r + 1 by positivity).trans (show r + 1 < t from ht)
  have hg₀ : IntegrableOn g (Ioi 0) := by simpa only [pow_zero, mul_one] using hg 0
  have hf₀ : IntegrableOn f (Ioi 0) := by simpa only [pow_zero, mul_one] using hf 0
  let A := ∫ t in Ioc 0 r, ‖f t - g t‖
  let B := ∫ t in Ioi (r + 1), g t
  have hB : 0 < B := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg₀.mono_set hfar)).2
    · have hsub : Ioi (r + 1) ⊆ Function.support g := fun t ht =>
        (hgpos t (hfar ht)).ne'
      simp [inter_eq_right.mpr hsub, Real.volume_Ioi]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hgpos t (hfar ht)).le
  have hdy : ∀ n : ℕ, B * (r + 1) ^ n ≤ ∫ t in Ioi 0, g t * t ^ n := by
    intro n
    calc
      _ = ∫ t in Ioi (r + 1), g t * (r + 1) ^ n := (integral_mul_const _ _).symm
      _ ≤ ∫ t in Ioi (r + 1), g t * t ^ n := by
        refine setIntegral_mono_on ((hg₀.mono_set hfar).mul_const _) ((hg n).mono_set hfar)
          measurableSet_Ioi fun t ht => ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ht.le _) (hgpos t (hfar ht)).le
      _ ≤ _ := setIntegral_mono_set (hg n) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (hgpos t ht).le (pow_nonneg ht.le _)) (Eventually.of_forall hfar)
  have hsmall : Tendsto (fun n : ℕ => A * (r / (r + 1)) ^ n) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r / (r + 1))
      ((div_lt_one (by positivity)).2 (by linarith))
    simpa only [mul_zero] using hh.const_mul A
  filter_upwards [hsmall.eventually_lt_const (mul_pos (half_pos hε) hB)] with n hn
  let H (t : ℝ) := (f t - g t) * t ^ n
  have hi : IntegrableOn H (Ioi 0) := by
    refine IntegrableOn.congr_fun ((hf n).sub (hg n)) (fun t _ => ?_) measurableSet_Ioi
    exact (sub_mul _ _ _).symm
  have hsplit : Ioc 0 r ∪ Ioi r = Ioi 0 := Ioc_union_Ioi_eq_Ioi hr.le
  have hpos : 0 ≤ ∫ t in Ioi 0, g t * t ^ n :=
    (by positivity : 0 ≤ B * (r + 1) ^ n).trans (hdy n)
  have hheadBound : ‖∫ t in Ioc 0 r, H t‖ ≤ A * r ^ n := by
    rw [← integral_mul_const]
    have hAi : IntegrableOn (fun t => ‖f t - g t‖ * r ^ n) (Ioc 0 r) :=
      ((hf₀.sub hg₀).mono_set hhead).norm.mul_const _
    refine norm_integral_le_of_norm_le hAi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [H, norm_mul, Real.norm_eq_abs (t ^ n), abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (norm_nonneg _)
  have htailBound : ‖∫ t in Ioi r, H t‖ ≤ ε / 2 * (∫ t in Ioi 0, g t * t ^ n) := by
    calc
      _ ≤ ε / 2 * (∫ t in Ioi r, g t * t ^ n) := by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (((hg n).mono_set htail).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht₀ := htail ht
        have hh := hR t ((le_max_right 1 R).trans ht.le)
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hh
        rw [abs_of_nonneg (hgpos t ht₀).le] at hh
        simp only [H, norm_mul, Real.norm_eq_abs (t ^ n), abs_of_nonneg (pow_nonneg ht₀.le _),
          ← mul_assoc, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hh (pow_nonneg ht₀.le _)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (hg n) ?_
          (Eventually.of_forall htail)) (half_pos hε).le
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (hgpos t ht).le (pow_nonneg ht.le _)
  have hA : A * r ^ n ≤ ε / 2 * (∫ t in Ioi 0, g t * t ^ n) := by
    calc
      _ = (A * (r / (r + 1)) ^ n) * (r + 1) ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))]
      _ ≤ (ε / 2 * B) * (r + 1) ^ n := mul_le_mul_of_nonneg_right hn.le (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hdy n) (half_pos hε).le
  simp only [Pi.sub_apply]
  rw [← integral_sub (hf n) (hg n), show (fun t => f t * t ^ n - g t * t ^ n) = H from
    funext fun t => (sub_mul _ _ _).symm, ← hsplit,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set hhead)
      (hi.mono_set htail)]
  rw [hsplit]
  simp only [Real.norm_eq_abs (∫ t in Ioi 0, g t * t ^ n), abs_of_nonneg hpos]
  calc
    _ ≤ ‖∫ t in Ioc 0 r, H t‖ + ‖∫ t in Ioi r, H t‖ := norm_add_le _ _
    _ ≤ ε / 2 * (∫ t in Ioi 0, g t * t ^ n) + ε / 2 * (∫ t in Ioi 0, g t * t ^ n) :=
      add_le_add (hheadBound.trans hA) htailBound
    _ = _ := by ring
