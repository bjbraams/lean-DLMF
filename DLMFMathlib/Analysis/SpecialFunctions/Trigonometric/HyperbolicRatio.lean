/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import DLMFMathlib.Analysis.Integral.HyperbolicComparison

/-!
# Bounds for hyperbolic-function ratios

The ratio `cosh (a x) / cosh x` strictly decreases on the nonnegative axis when
`|a| < 1` and strictly increases there when `1 < |a|`. The unit-frequency cases
are constant. The derivative signs follow directly from the subtraction formula
for the hyperbolic sine.

On the positive axis the logarithm of `sinh t / t` has derivative in `[0,1]`. Factoring a
hyperbolic-cosine difference through this logarithm bounds its deviation from the quadratic
kernel.
-/

public noncomputable section
open Set

namespace Real
/-- Below unit frequency the hyperbolic-cosine ratio strictly decreases on the nonnegative axis. -/
theorem strictAntiOn_cosh_mul_div_cosh {a : ℝ} (ha : |a| < 1) :
    StrictAntiOn (fun x : ℝ => cosh (a * x) / cosh x) (Ici 0) := by
  have habs (x : ℝ) : cosh (a * x) = cosh (|a| * x) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, cosh_neg]
  simp_rw [habs]
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      continuous_cosh (fun x => (cosh_pos x).ne')).continuousOn
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    have hd := ((hasDerivAt_cosh (|a| * x)).comp x
      ((hasDerivAt_id x).const_mul |a|)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    have hd' : HasDerivAt (fun y : ℝ => cosh (|a| * y) / cosh y)
        ((sinh (|a| * x) * |a| * cosh x - cosh (|a| * x) * sinh x) / cosh x ^ 2)
        x := by
      convert hd using 1
      · rfl
      · simp only [Function.comp_apply, mul_one]
    rw [hd'.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (cosh_pos x))
    have hs : 0 ≤ sinh (|a| * x) * cosh x :=
      mul_nonneg (sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg a) hx'.le))
        (cosh_pos x).le
    have hdif : 0 < sinh (x - |a| * x) :=
      sinh_pos_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) hx'])
    rw [sinh_sub] at hdif
    nlinarith [mul_le_of_le_one_left hs ha.le]
/-- Above unit frequency the hyperbolic-cosine ratio strictly increases on the nonnegative axis. -/
theorem strictMonoOn_cosh_mul_div_cosh {a : ℝ} (ha : 1 < |a|) :
    StrictMonoOn (fun x : ℝ => cosh (a * x) / cosh x) (Ici 0) := by
  have habs (x : ℝ) : cosh (a * x) = cosh (|a| * x) := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, cosh_neg]
  simp_rw [habs]
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact ((continuous_cosh.comp (continuous_const.mul continuous_id)).div
      continuous_cosh (fun x => (cosh_pos x).ne')).continuousOn
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    have hd := ((hasDerivAt_cosh (|a| * x)).comp x
      ((hasDerivAt_id x).const_mul |a|)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    have hd' : HasDerivAt (fun y : ℝ => cosh (|a| * y) / cosh y)
        ((sinh (|a| * x) * |a| * cosh x - cosh (|a| * x) * sinh x) / cosh x ^ 2)
        x := by
      convert hd using 1
      · rfl
      · simp only [Function.comp_apply, mul_one]
    rw [hd'.deriv]
    apply div_pos _ (sq_pos_of_pos (cosh_pos x))
    have hs : 0 < sinh (|a| * x) * cosh x :=
      mul_pos (sinh_pos_iff.mpr (mul_pos (lt_trans zero_lt_one ha) hx')) (cosh_pos x)
    have hdif : 0 < sinh (|a| * x - x) :=
      sinh_pos_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr ha) hx'])
    rw [sinh_sub] at hdif
    nlinarith [mul_lt_mul_of_pos_right ha hs]

/-- The logarithm of the hyperbolic-sine ratio `sinh t / t`, used on the positive axis. -/
@[expose] def logSinhRatio (t : ℝ) : ℝ := Real.log (Real.sinh t / t)

/-- The defining formula for the logarithmic hyperbolic-sine ratio. -/
theorem logSinhRatio_def (t : ℝ) : logSinhRatio t = Real.log (Real.sinh t / t) := rfl

/-- The logarithm of `sinh t / t` lies in `[0,t]` when `t` is positive. -/
theorem logSinhRatio_nonneg_and_le {t : ℝ} (ht : 0 < t) :
    0 ≤ logSinhRatio t ∧ logSinhRatio t ≤ t := by
  have hsh := Real.sinh_pos_iff.mpr ht
  have hsd : 0 < Real.sinh t / t := div_pos hsh ht
  have h₀ : 1 ≤ Real.sinh t / t := (le_div_iff₀ ht).mpr (by
    simpa only [one_mul] using Real.self_le_sinh_iff.mpr ht.le)
  have he : Real.exp t * Real.exp (-(2 * t)) = Real.exp (-t) := by
    rw [← Real.exp_add, show t + -(2 * t) = -t by ring]
  have h₁ : Real.sinh t / t ≤ Real.exp t := by
    apply (div_le_iff₀ ht).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * t))) (Real.exp_pos t).le
    rw [he] at h
    rw [Real.sinh_eq]
    linarith only [h, show Real.exp t * (-(2 * t) + 1) =
      Real.exp t - 2 * (Real.exp t * t) by ring]
  constructor
  · simpa only [logSinhRatio, Real.log_one] using Real.log_le_log zero_lt_one h₀
  · simpa only [logSinhRatio, Real.log_exp] using Real.log_le_log hsd h₁

/-- The derivative of the logarithmic hyperbolic-sine ratio at a positive point. -/
theorem hasDerivAt_logSinhRatio {t : ℝ} (ht : 0 < t) :
    HasDerivAt logSinhRatio (Real.cosh t / Real.sinh t - 1 / t) t := by
  have hs := (Real.sinh_pos_iff.mpr ht).ne'
  unfold logSinhRatio
  refine (((Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne').log
    (div_ne_zero hs ht.ne')).congr_deriv ?_
  dsimp
  field_simp [hs, ht.ne']

/-- The derivative of the logarithmic hyperbolic-sine ratio belongs to `[0,1]`. -/
theorem deriv_logSinhRatio_mem_Icc {t : ℝ} (ht : 0 < t) :
    deriv logSinhRatio t ∈ Icc 0 1 := by
  have hs := Real.sinh_pos_iff.mpr ht
  rw [(hasDerivAt_logSinhRatio ht).deriv]
  constructor
  · simpa only [one_div] using (cosh_div_sinh_sub_inv_bounds ht).1
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t)) (Real.exp_pos (-t)).le
    rw [← Real.exp_add, show 2 * t + -t = t by ring] at h
    have hsep : Real.cosh t - Real.sinh t = Real.exp (-t) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    have hx : t * (Real.cosh t - Real.sinh t) ≤ Real.sinh t := by
      rw [hsep, Real.sinh_eq]
      linarith only [h, show (2 * t + 1) * Real.exp (-t) =
        2 * (t * Real.exp (-t)) + Real.exp (-t) by ring]
    apply (sub_le_iff_le_add).mpr
    rw [show (1 : ℝ) + 1 / t = (t + 1) / t by field_simp]
    apply (div_le_div_iff₀ hs ht).mpr
    linarith only [hx, show (t + 1) * Real.sinh t - Real.cosh t * t =
      Real.sinh t - t * (Real.cosh t - Real.sinh t) by ring]

/-- On the positive axis, the logarithmic hyperbolic-sine ratio increases by at most the
increment of its argument. -/
theorem logSinhRatio_sub_bound {p u : ℝ} (hp : 0 < p) (hpu : p < u) :
    0 ≤ logSinhRatio u - logSinhRatio p ∧ logSinhRatio u - logSinhRatio p ≤ u - p := by
  have hC : ContinuousOn logSinhRatio (Icc p u) := fun t ht =>
    (hasDerivAt_logSinhRatio (hp.trans_le ht.1)).continuousAt.continuousWithinAt
  have hD : DifferentiableOn ℝ logSinhRatio (Ioo p u) := fun t ht =>
    (hasDerivAt_logSinhRatio (hp.trans ht.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope logSinhRatio hpu hC hD
  have HB := deriv_logSinhRatio_mem_Icc (hp.trans hc.1)
  rw [he] at HB
  have h := (le_div_iff₀ (sub_pos.mpr hpu)).mp HB.1
  exact ⟨by simpa only [zero_mul] using h, (div_le_one (sub_pos.mpr hpu)).mp HB.2⟩

/-- With `0 < v < u`, the logarithmic correction to the quadratic hyperbolic-cosine kernel
has absolute value at most `u-v`. -/
theorem abs_logSinhRatio_add_sub_le {u v : ℝ} (hu : 0 < u) (hv : v ∈ Ioo 0 u) :
    |logSinhRatio ((u + v) / 2) + logSinhRatio ((u - v) / 2) - logSinhRatio u| ≤ u - v := by
  have hp : 0 < (u + v) / 2 := by linarith [hv.1]
  have hp' : (u + v) / 2 < u := by linarith [hv.2]
  have hq : 0 < (u - v) / 2 := by linarith [hv.2]
  obtain ⟨ha, hb⟩ := logSinhRatio_sub_bound hp hp'
  obtain ⟨hc, hd⟩ := logSinhRatio_nonneg_and_le hq
  rw [abs_le]
  constructor <;> linarith only [ha, hb, hc, hd, hv.2]

/-- The hyperbolic-cosine difference divided by `sinh u` factors into a quadratic kernel
and the exponential of a logarithmic hyperbolic-sine correction. -/
theorem cosh_sub_cosh_div_sinh_eq_mul_exp {u v : ℝ} (hu : 0 < u) (hv : v ∈ Ioo 0 u) :
    (Real.cosh u - Real.cosh v) / Real.sinh u = ((u ^ 2 - v ^ 2) / (2 * u)) *
      Real.exp (logSinhRatio ((u + v) / 2) + logSinhRatio ((u - v) / 2) - logSinhRatio u) := by
  let p := (u + v) / 2
  let q := (u - v) / 2
  have hp : 0 < p := by unfold p; linarith [hv.1]
  have hq : 0 < q := by unfold q; linarith [hv.2]
  have hs := Real.sinh_pos_iff.mpr hu
  have hsum : u = p + q := by unfold p q; ring
  have hdiff : v = p - q := by unfold p q; ring
  have he : Real.cosh u - Real.cosh v = 2 * Real.sinh p * Real.sinh q := by
    rw [hsum, hdiff, Real.cosh_add, Real.cosh_sub]
    ring
  rw [he]
  change _ = _ * Real.exp (logSinhRatio p + logSinhRatio q - logSinhRatio u)
  rw [Real.exp_sub, Real.exp_add, logSinhRatio, logSinhRatio, logSinhRatio,
    Real.exp_log (div_pos (Real.sinh_pos_iff.mpr hp) hp),
    Real.exp_log (div_pos (Real.sinh_pos_iff.mpr hq) hq), Real.exp_log (div_pos hs hu)]
  field_simp [hu.ne', hp.ne', hq.ne', hs.ne']
  unfold p q
  ring

end Real
