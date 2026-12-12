/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Statistical.MarcumQ
import DLMF.Statistical.MarcumProbability
import DLMF.Bessel.Basic.SecondKind
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Derivatives of the Marcum functions

The derivative in the first argument of `Q_μ` shifts the index of its Poisson series;
Temme's recurrence then expresses it in terms of `I_μ`. The derivative in the second
argument is the negative of the `I_{μ−1}` density in Temme (11.63). These continuous
partial derivatives give the derivative of `Q_μ` along a positive ray.

## Main results

* `hasDerivAt_marcumQ_left`, `hasDerivAt_marcumQ_right`: the two partial derivatives.
* `hasDerivAt_marcumQ_mul_mul`: the derivative along a ray in the positive quadrant.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology Nat

namespace DLMF.Statistical

open DLMF.Bessel

/-- The exponentially weighted Bessel function of order `ν` occurring in the Marcum density. -/
@[expose]
def marcumBesselDensity (ν x y : ℝ) : ℂ :=
  (marcumCoeff ν x y : ℂ) * besselI ν ((2 * Real.sqrt (x * y) : ℝ) : ℂ)

/-- For nonnegative real arguments the Bessel density has real values. -/
theorem ofReal_re_marcumBesselDensity (ν : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((marcumBesselDensity ν x y).re : ℂ) = marcumBesselDensity ν x y := by
  rw [marcumBesselDensity, besselI_two_sqrt_mul ν hx hy, ← ofReal_mul, ofReal_re]

/-- Joint continuity of the Marcum density in its two arguments at interior points. -/
private theorem continuousAt_marcumBesselDensity (ν : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (fun p : ℝ × ℝ => marcumBesselDensity ν p.1 p.2) (x, y) := by
  have hC : ContinuousAt (fun p : ℝ × ℝ => marcumCoeff ν p.1 p.2) (x, y) := by
    unfold marcumCoeff
    apply ContinuousAt.mul
    · exact (continuous_snd.continuousAt.div continuous_fst.continuousAt hx.ne').rpow_const
        (Or.inl (div_pos hy hx).ne')
    · fun_prop
  have hS : Continuous (fun p : ℝ × ℝ => ((2 * Real.sqrt (p.1 * p.2) : ℝ) : ℂ)) := by
    fun_prop
  have hslit : ((2 * Real.sqrt (x * y) : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by positivity)
  have hB : ContinuousAt (fun p : ℝ × ℝ => besselI ν ((2 * Real.sqrt (p.1 * p.2) : ℝ) : ℂ))
      (x, y) := (hasDerivAt_besselI (ν := (ν : ℂ)) hslit).continuousAt.comp_of_eq
        hS.continuousAt rfl
  exact (continuous_ofReal.continuousAt.comp hC).mul hB

/-- Shifting the Poisson index differentiates `Q_μ` in its first argument. -/
private theorem hasDerivAt_marcumQ_poisson {μ x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun z => marcumQ μ z y) (marcumQ (μ + 1) x y - marcumQ μ x y) x := by
  let c (n : ℕ) := 1 - TauCeti.regularizedGamma (μ + n) y
  let g (n : ℕ) (z : ℝ) := z ^ n / n.factorial * c n
  let gp (n : ℕ) (z : ℝ) := match n with
    | 0 => 0
    | n + 1 => z ^ n / n.factorial * c (n + 1)
  let r := x + 1
  let b (n : ℕ) : ℝ := match n with
    | 0 => 0
    | n + 1 => r ^ n / n.factorial
  have hc (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 :=
    ⟨sub_nonneg.mpr (TauCeti.regularizedGamma_le_one _ _),
      sub_le_self _ (TauCeti.regularizedGamma_nonneg _ _)⟩
  have hs : Summable b := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial r
  have hd (n : ℕ) (z : ℝ) (_hz : z ∈ Ioo (0 : ℝ) r) : HasDerivAt (g n) (gp n z) z := by
    cases n with
    | zero =>
      simpa only [g, gp, pow_zero] using hasDerivAt_const z (1 / (Nat.factorial 0 : ℝ) * c 0)
    | succ n =>
      have h := ((((hasDerivAt_id z).fun_pow (n + 1)).div_const ((n + 1).factorial : ℝ)).mul_const
        (c (n + 1)))
      refine (show HasDerivAt (g (n + 1)) _ z from h).congr_deriv ?_
      simp only [gp, Nat.add_sub_cancel, id_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        mul_one]
      field_simp
  have hb (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) r) : ‖gp n z‖ ≤ b n := by
    cases n with
    | zero => simp only [gp, norm_zero, b, le_refl]
    | succ n =>
      have hz₀ : 0 < z := hz.1
      have hp : 0 ≤ z ^ n / (n.factorial : ℝ) := by positivity
      simp only [gp, b]
      rw [Real.norm_of_nonneg (mul_nonneg hp (hc (n + 1)).1)]
      exact (mul_le_of_le_one_right hp (hc (n + 1)).2).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz.1.le hz.2.le n) (by positivity))
  have hsum : Summable fun n => g n x := by
    refine .of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hc n).1) ?_
      (Real.summable_pow_div_factorial x)
    exact fun n => mul_le_of_le_one_right (by positivity) (hc n).2
  have hxr : x ∈ Ioo (0 : ℝ) r := ⟨hx, by dsimp only [r]; linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo hd hb hxr hsum hxr
  have hg (z : ℝ) : Real.exp (-z) * (∑' n, g n z) = marcumQ μ z y := by
    rw [marcumQ_def, ← tsum_mul_left]
    exact tsum_congr fun n => by unfold g c poissonWeight; ring
  have hgsum : Summable (fun n => gp n x) := .of_norm_bounded hs fun n => hb n x hxr
  have hgp : Real.exp (-x) * (∑' n, gp n x) = marcumQ (μ + 1) x y := by
    rw [← hgsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, show gp 0 x = 0 from rfl, zero_add,
      marcumQ_def, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [gp, c, poissonWeight, Nat.cast_add, Nat.cast_one]
    rw [show μ + ((n : ℝ) + 1) = μ + 1 + n by ring]
    ring
  have he := ((hasDerivAt_id x).neg.exp).fun_mul h
  simp only [Pi.neg_apply, id_eq] at he
  have heq : (fun z => Real.exp (-z) * ∑' n, g n z) = (fun z => marcumQ μ z y) := funext hg
  rw [heq] at he
  refine he.congr_deriv ?_
  rw [show Real.exp (-x) * -1 * (∑' n, g n x) = -(Real.exp (-x) * ∑' n, g n x) by ring, hg, hgp]
  ring

/-- The first partial derivative of `Q_μ` at positive arguments is the `I_μ` density. -/
theorem hasDerivAt_marcumQ_left {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z => marcumQ μ z y) (marcumBesselDensity μ x y).re x := by
  refine (hasDerivAt_marcumQ_poisson hx y).congr_deriv ?_
  have h := congrArg Complex.re (marcumQ_add_one hμ hx hy)
  simp only [ofReal_re, add_re] at h
  unfold marcumBesselDensity marcumCoeff
  linarith

/-- The second partial derivative of `Q_μ` is the negative of the `I_{μ−1}` density. -/
theorem hasDerivAt_marcumQ_right {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (marcumQ μ x) (-(marcumBesselDensity (μ - 1) x y).re) y := by
  let f := marcumBesselDensity (μ - 1) x
  have hf (v : ℝ) (hv : 0 < v) : ContinuousAt f v :=
    (continuousAt_marcumBesselDensity _ hx hv).comp
      (by fun_prop : ContinuousAt (fun u : ℝ => (x, u)) v)
  have hMeas : StronglyMeasurableAtFilter f (𝓝 y) :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hf y hy
  have hI : IntegrableOn f (Ioi 0) := by
    convert integrableOn_marcumBesselDensity hμ hx using 1
    funext v
    simp only [f, marcumBesselDensity, marcumCoeff, ofReal_mul, ofReal_ofNat]
    rw [show -x - v = -v - x by ring]
  have hII : IntervalIntegrable f volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mpr (hI.mono_set Ioc_subset_Ioi_self)
  have hF := intervalIntegral.integral_hasDerivAt_right hII hMeas (hf y hy)
  have hP : HasDerivAt (fun t => (marcumP μ x t : ℂ)) (f y) y := by
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with v hv
    rw [marcumP_eq_integral hμ hx hv.le]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, marcumBesselDensity, marcumCoeff, ofReal_mul, ofReal_ofNat]
    rw [show -x - t = -t - x by ring]
  have hPr := reCLM.hasFDerivAt.comp_hasDerivAt y hP
  have hR : HasDerivAt (fun t => marcumP μ x t) (f y).re y := by
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using hPr
  refine (hR.const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  have h := marcumP_add_marcumQ μ hx.le v
  dsimp only
  linarith

/-- Along `(x,y) = (c t,d t)` with `c,d,t > 0`, the derivative is the difference of the
weighted adjacent Bessel densities. -/
theorem hasDerivAt_marcumQ_mul_mul {μ c d t : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hd : 0 < d)
    (ht : 0 < t) :
    HasDerivAt (fun z => marcumQ μ (c * z) (d * z))
      (c * (marcumBesselDensity μ (c * t) (d * t)).re -
        d * (marcumBesselDensity (μ - 1) (c * t) (d * t)).re) t := by
  let U := (c * t, d * t)
  let f₁ (x y : ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (marcumBesselDensity μ x y).re
  let f₂ (x y : ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (-(marcumBesselDensity (μ - 1) x y).re)
  have hx : 0 < U.1 := mul_pos hc ht
  have hy : 0 < U.2 := mul_pos hd ht
  have hdom : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 U := prod_mem_nhds (Ioi_mem_nhds hx) (Ioi_mem_nhds hy)
  have H₁ : ∀ᶠ p in 𝓝 U, HasFDerivAt (fun x => marcumQ μ x p.2) (f₁ p.1 p.2) p.1 := by
    filter_upwards [hdom] with p hp
    exact (hasDerivAt_marcumQ_left hμ hp.1 hp.2).hasFDerivAt
  have H₂ : ∀ᶠ p in 𝓝 U, HasFDerivAt (marcumQ μ p.1) (f₂ p.1 p.2) p.2 := by
    filter_upwards [hdom] with p hp
    exact (hasDerivAt_marcumQ_right hμ hp.1 hp.2).hasFDerivAt
  have hc₁ : ContinuousAt (Function.uncurry f₁) U :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.comp
      (continuous_re.continuousAt.comp (continuousAt_marcumBesselDensity μ hx hy))
  have hc₂ : ContinuousAt (Function.uncurry f₂) U :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.comp
      (continuous_re.continuousAt.comp (continuousAt_marcumBesselDensity (μ - 1) hx hy)).neg
  have hf := (hasStrictFDerivAt_uncurry_coprod (f := marcumQ μ) (u := U)
    (f₁ := f₁) (f₂ := f₂) H₁ H₂ hc₁ hc₂).hasFDerivAt
  have hpair := ((hasDerivAt_id t).const_mul c).prodMk ((hasDerivAt_id t).const_mul d)
  have h := hf.comp_hasDerivAt t hpair
  have hh : HasDerivAt (fun z => marcumQ μ (c * z) (d * z)) _ t := h
  refine hh.congr_deriv ?_
  change ((f₁ (c * t) (d * t)).coprod (f₂ (c * t) (d * t))) (c * 1, d * 1) = _
  simp only [mul_one, ContinuousLinearMap.coprod_apply, f₁, f₂,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

end DLMF.Statistical
