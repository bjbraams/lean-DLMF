/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import DLMF.IncompleteGamma.RealIntegrals
import DLMFMathlib.Analysis.Asymptotics.AnalyticPairComposition
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The centered mass for incomplete-Gamma median inversion

The density, scaled to value one at the center, extends analytically in the inverse shape.
An explicit local integral expansion checks the printed median coefficients of DLMF 8.12.22.
-/

public noncomputable section

open Asymptotics Filter Set Finset MeasureTheory Complex
open scoped Real Topology

namespace DLMF.Confluent.IncompleteGammaUniform

/-- Divided difference of the logarithm of one plus the argument at zero. -/
private def medianLogDiv (w : ℂ) : ℂ := dslope (fun w : ℂ => Complex.log (1 + w)) 0 w

/-- Analyticity of the logarithmic divided difference at zero. -/
private theorem analyticAt_medianLogDiv : AnalyticAt ℂ medianLogDiv 0 := by
  have h : AnalyticAt ℂ (fun w : ℂ => Complex.log (1 + w)) 0 :=
    (analyticAt_const.fun_add analyticAt_id).clog (by simp)
  exact h.dslope 0

/-- The logarithmic divided difference equals one at zero. -/
private theorem medianLogDiv_zero : medianLogDiv 0 = 1 := by
  rw [medianLogDiv, dslope_same]
  have he : HasDerivAt (fun w : ℂ => Complex.log (1 + w)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add 1).clog (by simp)
  exact he.deriv

/-- Complex local density kernel for the gamma median. -/
private def medianKernel (p : ℂ × ℂ) : ℂ :=
  Complex.exp (p.2 * (medianLogDiv (p.1 * p.2) - 1) - Complex.log (1 + p.1 * p.2))

/-- Joint analyticity of the median kernel. -/
private theorem analyticAt_medianKernel (r : ℂ) : AnalyticAt ℂ medianKernel (0, r) := by
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 * p.2) (0, r) := by fun_prop
  have hL := analyticAt_medianLogDiv.comp_of_eq h (by simp)
  have hc : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.log (1 + p.1 * p.2)) (0, r) :=
    ((analyticAt_const (v := (1 : ℂ))).fun_add h).clog (by simp)
  exact ((analyticAt_snd.fun_mul (hL.fun_sub analyticAt_const)).fun_sub hc).cexp

/-- Value of the median kernel at zero. -/
private theorem medianKernel_zero (r : ℂ) : medianKernel (0, r) = 1 := by
  simp [medianKernel, medianLogDiv_zero]

/-- Local gamma mass given by a complex segment integral. -/
private def medianLocalMassComplex (p : ℂ × ℂ) : ℂ :=
  p.2 * ∫ t : ℝ in 0..1, medianKernel (p.1, p.2 * (t : ℂ))

set_option maxHeartbeats 600000 in
/-- Analyticity of the complex local mass. -/
private theorem analyticAt_medianLocalMassComplex (d : ℂ) :
    AnalyticAt ℂ medianLocalMassComplex (0, d) := by
  let c (t : ℝ) := min 1 (max 0 t)
  let S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc 0 1
  have hS : IsCompact S := isCompact_Icc.image continuous_ofReal
  have hcont : Continuous fun t : ℝ => ((c t : ℝ) : ℂ) := continuous_ofReal.comp (by fun_prop)
  have hmem (t : ℝ) : ((c t : ℝ) : ℂ) ∈ S := by
    refine ⟨c t, ⟨?_, ?_⟩, rfl⟩ <;> simp [c]
  have h := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (p := ((0 : ℂ), d)) (f := fun q : (ℂ × ℂ) × ℂ => medianKernel (q.1.1, q.1.2 * q.2))
    (g := fun _ => (1 : ℝ)) hS hcont hmem (fun z _ => ?_) (integrable_const 1)
  · have hA := analyticAt_snd.fun_mul h
    apply hA.congr
    refine .of_forall fun p => ?_
    unfold medianLocalMassComplex
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply congrArg (fun z : ℂ => p.2 * z)
    refine setIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ Ioc (0 : ℝ) 1) => ?_
    simp [c, max_eq_right ht.1.le, min_eq_right ht.2]
  · have h1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((0, d), z) :=
      analyticAt_fst.comp analyticAt_fst
    have h2 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) ((0, d), z) :=
      analyticAt_snd.comp analyticAt_fst
    have hprod : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.1.2 * q.2)) ((0, d), z) :=
      h1.prod (h2.fun_mul analyticAt_snd)
    exact (analyticAt_medianKernel (d * z)).comp_of_eq hprod rfl

/-- The centered incomplete-Gamma mass, with a removable singularity in the inverse shape. -/
def medianLocalMass (p : ℝ × ℝ) : ℝ :=
  (medianLocalMassComplex ((p.1 : ℂ), (p.2 : ℂ))).re

/-- The centered mass extends jointly analytically across zero inverse shape. -/
theorem analyticAt_medianLocalMass (d : ℝ) : AnalyticAt ℝ medianLocalMass (0, d) := by
  have hh := (analyticAt_medianLocalMassComplex (d : ℂ)).restrictScalars (𝕜 := ℝ)
  have ho (x : ℝ) : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) x := ofRealCLM.analyticAt _
  have hfst : AnalyticAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (0, d) := analyticAt_fst
  have hsnd : AnalyticAt ℝ (Prod.snd : ℝ × ℝ → ℝ) (0, d) := analyticAt_snd
  have hOf : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (0, d) :=
    ((ho 0).comp_of_eq hfst rfl).prod ((ho d).comp_of_eq hsnd rfl)
  unfold medianLocalMass
  simpa only [Function.comp_def, reCLM_apply] using
    (reCLM.analyticAt _).comp (hh.comp_of_eq hOf (by norm_num))

/-- At zero inverse shape the centered mass equals the endpoint displacement. -/
theorem medianLocalMass_zero (d : ℝ) : medianLocalMass (0, d) = d := by
  simp [medianLocalMass, medianLocalMassComplex, medianKernel_zero]

/-- Restriction of the median kernel to real arguments. -/
private theorem medianKernel_ofReal {a r : ℝ} (ha : 0 < a) (hr : 0 < a + r) :
    medianKernel ((a⁻¹ : ℝ), r) = ((Real.exp (a - (a - 1) * Real.log a) *
      (a + r) ^ (a - 1) * Real.exp (-(a + r)) : ℝ) : ℂ) := by
  have hq : 0 < (a + r) / a := div_pos hr ha
  have h : (1 + ((a⁻¹ : ℝ) : ℂ) * (r : ℂ)) = (((a + r) / a : ℝ) : ℂ) := by
    have hne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp
  have hl := Real.log_div (ne_of_gt hr) (ne_of_gt ha)
  have hL : (r : ℂ) * medianLogDiv (((a⁻¹ : ℝ) : ℂ) * r) =
      (a : ℂ) * Complex.log (1 + ((a⁻¹ : ℝ) : ℂ) * r) := by
    by_cases hz : r = 0
    · simp [hz]
    · have hne : ((a⁻¹ : ℝ) : ℂ) * (r : ℂ) ≠ 0 := mul_ne_zero
        (ofReal_ne_zero.mpr (inv_ne_zero ha.ne')) (ofReal_ne_zero.mpr hz)
      rw [medianLogDiv, dslope_of_ne _ hne, slope_def_field, add_zero, Complex.log_one,
        sub_zero, sub_zero, ofReal_inv]
      field_simp [ofReal_ne_zero.mpr hz]
  simp only [medianKernel]
  rw [mul_sub, hL, h, ← Complex.ofReal_log hq.le, hl, mul_one,
    ← ofReal_mul, ← ofReal_sub, ← ofReal_sub, ← ofReal_exp, ofReal_inj]
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The centered mass agrees with the normalized incomplete-Gamma difference. -/
theorem medianLocalMass_eq_lowerGamma {a d : ℝ} (ha : 0 < a) (hd : 0 < a + d) :
    medianLocalMass (a⁻¹, d) = Real.exp (a - (a - 1) * Real.log a) *
      (TauCeti.lowerIncompleteGamma a (a + d) - TauCeti.lowerIncompleteGamma a a) := by
  let F (t : ℝ) := medianKernel ((a⁻¹ : ℝ), t)
  have he := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := 0) (b := 1) d
  simp only [mul_zero, mul_one, Complex.real_smul] at he
  have hc : medianLocalMass (a⁻¹, d) = (∫ t in 0..d, F t).re := by
    simp only [medianLocalMass, medianLocalMassComplex]
    simpa only [F, ofReal_mul] using congrArg Complex.re he
  rw [hc]
  let f (t : ℝ) := t ^ (a - 1) * Real.exp (-t)
  have hE : (∫ t in 0..d, F t) =
      (Real.exp (a - (a - 1) * Real.log a) : ℂ) * (∫ t in a..a + d, ((f t : ℝ) : ℂ)) := by
    have heq := intervalIntegral.integral_comp_add_right
      (a := 0) (b := d) (fun t => (f t : ℂ)) a
    rw [zero_add, add_comm d a] at heq
    rw [← heq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hp : 0 < a + t := by
      rcases mem_uIcc.mp ht with h | h <;> linarith [h.1]
    change medianKernel ((a⁻¹ : ℝ), t) = _
    rw [medianKernel_ofReal ha hp, ← ofReal_mul, add_comm t a]
    simp only [f]
    push_cast
    ring
  rw [hE, intervalIntegral.integral_ofReal, ← ofReal_mul, ofReal_re]
  have hcont : ContinuousOn f (Ioi 0) := by
    intro t (ht : 0 < t)
    exact ((Real.continuousAt_rpow_const t _ (Or.inl ht.ne')).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hseg : uIcc a (a + d) ⊆ Ioi 0 := by
    intro t ht
    exact (lt_min ha hd).trans_le ht.1
  have hi : IntervalIntegrable f volume a (a + d) := (hcont.mono hseg).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => TauCeti.hasDerivAt_lowerIncompleteGamma ha (hseg ht)) hi]



/-- Linear coefficient in the expansion of the median exponent. -/
private def exponent₁ (r : ℝ) : ℝ := -r - r ^ 2 / 2
/-- Quadratic coefficient in the expansion of the median exponent. -/
private def exponent₂ (r : ℝ) : ℝ := r ^ 2 / 2 + r ^ 3 / 3
/-- Cubic coefficient in the expansion of the median exponent. -/
private def exponent₃ (r : ℝ) : ℝ := -r ^ 3 / 3 - r ^ 4 / 4

/-- Polynomial approximation to the local median kernel. -/
private def kernelPoly (v r : ℝ) : ℝ := 1 + v * exponent₁ r +
  v ^ 2 * (r ^ 2 + 5 * r ^ 3 / 6 + r ^ 4 / 8) +
  v ^ 3 * (-r ^ 3 - 13 * r ^ 4 / 12 - 7 * r ^ 5 / 24 - r ^ 6 / 48)

/-- Bound the Taylor remainder of the logarithm at small arguments. -/
private theorem log_small_remainder :
    (fun z : ℝ => Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4))
      =O[𝓝 0] fun z => z ^ 5 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  have h := Real.abs_log_sub_add_sum_range_le (x := -z) (by simpa using hz.trans one_half_lt_one) 4
  rw [abs_neg] at h
  norm_num [Finset.sum_range_succ, sub_neg_eq_add] at h
  have he : -(z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4) + Real.log (1 + z) =
      -z + z ^ 2 / 2 + -(z ^ 3 / 3) + z ^ 4 / 4 + Real.log (1 + z) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sub_eq_neg_add, he]
  have hE : -z + z ^ 2 / 2 + -(z ^ 3 / 3) + z ^ 4 / 4 + Real.log (1 + z) =
      -z + z ^ 2 / 2 + (-z) ^ 3 / 3 + (-z) ^ 4 / 4 + Real.log (1 + z) := by ring
  rw [hE]
  refine h.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * |z| by linarith) (pow_nonneg (abs_nonneg z) 5)]

set_option maxHeartbeats 800000 in
/-- Real remainder estimate for the local kernel expansion. -/
private theorem medianKernel_real_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ r ∈ Icc (-1 : ℝ) 1,
      |Real.exp ((v⁻¹ - 1) * Real.log (1 + v * r) - r) - kernelPoly v r| ≤ C * v ^ 4 := by
  let L : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ 𝓟 (Icc (-1 : ℝ) 1)
  let u : ℝ × ℝ → ℝ := Prod.fst
  let r : ℝ × ℝ → ℝ := Prod.snd
  let z : ℝ × ℝ → ℝ := fun q => u q * r q
  let A : ℝ × ℝ → ℝ := fun q => exponent₁ (r q)
  let B : ℝ × ℝ → ℝ := fun q => exponent₂ (r q)
  let C : ℝ × ℝ → ℝ := fun q => exponent₃ (r q)
  let E : ℝ × ℝ → ℝ := fun q => ((u q)⁻¹ - 1) * Real.log (1 + z q) - r q
  let P : ℝ × ℝ → ℝ := fun q => u q * A q + u q ^ 2 * B q + u q ^ 3 * C q
  have hu : Tendsto u L (𝓝 0) := (tendsto_fst : Tendsto u L (𝓝[>] 0)).mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ q in L, 0 < u q :=
    (tendsto_fst : Tendsto u L (𝓝[>] 0)).eventually self_mem_nhdsWithin
  have hr : r =O[L] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    have hb : ∀ᶠ q in L, r q ∈ Icc (-1 : ℝ) 1 :=
      (tendsto_snd : Tendsto r L (𝓟 (Icc (-1 : ℝ) 1))).eventually (mem_principal_self _)
    filter_upwards [hb] with q hq
    simpa only [Real.norm_eq_abs, norm_one, mul_one, abs_le] using mem_Icc.mp hq
  have hu1 : u =O[L] (fun _ => (1 : ℝ)) := (hu.sub_const 0).isBigO_one ℝ |>.congr_left (by simp)
  have hz : z =O[L] u := by
    simpa only [z, mul_one] using (isBigO_refl u L).mul hr
  have hz0 := hz.trans_tendsto hu
  have boundPow (f : ℝ × ℝ → ℝ) (h : f =O[L] (fun _ => (1 : ℝ))) (k : ℕ) :
      (fun q => f q ^ k) =O[L] (fun _ => (1 : ℝ)) := by simpa only [one_pow] using h.pow k
  have boundMul {f g : ℝ × ℝ → ℝ} (hf : f =O[L] (fun _ => (1 : ℝ)))
      (hg : g =O[L] (fun _ => (1 : ℝ))) : (fun q => f q * g q) =O[L] (fun _ => (1 : ℝ)) := by
    simpa only [mul_one] using hf.mul hg
  have ha : A =O[L] (fun _ => (1 : ℝ)) := by
    refine (hr.neg_left.sub ((boundPow r hr 2).const_mul_left (1 / 2 : ℝ))).congr_left ?_
    intro q; dsimp only [A, exponent₁]; ring
  have hb : B =O[L] (fun _ => (1 : ℝ)) := by
    refine (((boundPow r hr 2).const_mul_left (1 / 2 : ℝ)).add
      ((boundPow r hr 3).const_mul_left (1 / 3 : ℝ))).congr_left ?_
    intro q; dsimp only [B, exponent₂]; ring
  have hc : C =O[L] (fun _ => (1 : ℝ)) := by
    refine (((boundPow r hr 3).const_mul_left (-(1 / 3) : ℝ)).sub
      ((boundPow r hr 4).const_mul_left (1 / 4 : ℝ))).congr_left ?_
    intro q; dsimp only [C, exponent₃]; ring
  have hp0 : P =O[L] u := by
    have hh := (ha.add (boundMul hu1 hb)).add (boundMul (boundPow u hu1 2) hc)
    refine ((isBigO_refl u L).mul hh).congr ?_ (fun _ => mul_one _)
    intro q; dsimp only [P]; ring
  have hInv : (fun q => (u q)⁻¹ - 1) =O[L] (fun q => (u q)⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    have hsmall := hu.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hp, hsmall] with q hq hv
    have h1 := one_lt_inv₀ hq |>.2 hv
    rw [one_mul, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    linarith
  have hLog := (log_small_remainder.comp_tendsto hz0).trans (hz.pow 5)
  have hr4 : (fun q => u q ^ 4 * (r q ^ 4 / 4)) =O[L] fun q => u q ^ 4 := by
    simpa only [one_pow, mul_one] using
      (isBigO_refl (fun q => u q ^ 4) L).mul (((hr.pow 4).const_mul_left (1 / 4 : ℝ)).congr_left
        (fun q => by ring))
  have hExp : (fun q => E q - P q) =O[L] fun q => u q ^ 4 := by
    have hh := (hInv.mul hLog).congr' EventuallyEq.rfl (hp.mono fun q hq => by
      change (u q)⁻¹ * u q ^ 5 = u q ^ 4
      field_simp [hq.ne'])
    refine (hh.add hr4).congr' (hp.mono fun q hq => ?_) EventuallyEq.rfl
    dsimp only [E, P, z, A, B, C, exponent₁, exponent₂, exponent₃, Function.comp_apply]
    field_simp [hq.ne']
    ring
  have hE0 : E =O[L] u := by
    have hpow := ((isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 4)).comp_tendsto hu).isBigO
    simp only [pow_one] at hpow
    exact ((hExp.trans hpow).add hp0).congr_left (fun q => by ring)
  have hE1 : E =O[L] (fun _ => (1 : ℝ)) := hE0.trans hu1
  have hP1 : P =O[L] (fun _ => (1 : ℝ)) := hp0.trans hu1
  let T (t : ℝ) := 1 + t + t ^ 2 / 2 + t ^ 3 / 6
  have hTaylor : (fun q => Real.exp (E q) - T (E q)) =O[L] fun q => u q ^ 4 := by
    refine (IsBigO.of_bound 1 (f := fun q => Real.exp (E q) - T (E q))
      (g := fun q => E q ^ 4) ?_).trans (hE0.pow 4)
    filter_upwards [(hE0.trans_tendsto hu).eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1))] with q hq
    rw [Real.dist_eq, sub_zero] at hq
    have hh := Real.exp_bound hq.le (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    simp only [T, Real.norm_eq_abs, one_mul, abs_pow]
    exact hh.trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  have hDiff : (fun q => T (E q) - T (P q)) =O[L] fun q => u q ^ 4 := by
    have he2 := boundPow E hE1 2
    have hp2 := boundPow P hP1 2
    have hp3 := boundMul hE1 hP1
    have he2' : (fun q => E q ^ 2 + E q * P q + P q ^ 2) =O[L] (fun _ => (1 : ℝ)) := by
      simpa only [one_pow, one_mul] using (he2.add hp3).add hp2
    have hSum := (hE1.add hP1).const_mul_left (1 / 2 : ℝ)
    have hCoeff : (fun q => 1 + (E q + P q) / 2 + (E q ^ 2 + E q * P q + P q ^ 2) / 6) =O[L]
        (fun _ => (1 : ℝ)) := by
      exact (((isBigO_refl (fun _ => (1 : ℝ)) L).add hSum).add
        (he2'.const_mul_left (1 / 6 : ℝ))).congr_left (fun q => by ring)
    simpa only [mul_one] using (hExp.mul hCoeff).congr_left (fun q => by dsimp only [T]; ring)
  have hPoly : (fun q => T (P q) - kernelPoly (u q) (r q)) =O[L] fun q => u q ^ 4 := by
    let q₂ (q : ℝ × ℝ) := B q ^ 2 + 2 * A q * C q + 2 * u q * B q * C q + u q ^ 2 * C q ^ 2
    let W (q : ℝ × ℝ) := A q + u q * B q + u q ^ 2 * C q
    have hW : W =O[L] (fun _ => (1 : ℝ)) := by
      exact (ha.add (boundMul hu1 hb)).add (boundMul (boundPow u hu1 2) hc)
    let q₃ (q : ℝ × ℝ) := (B q + u q * C q) * (W q ^ 2 + W q * A q + A q ^ 2)
    have hq₂ : q₂ =O[L] (fun _ => (1 : ℝ)) := by
      simp only [q₂]
      have h := (((boundPow B hb 2).add ((boundMul ha hc).const_mul_left (2 : ℝ))).add
        ((boundMul (boundMul hu1 hb) hc).const_mul_left (2 : ℝ))).add
        (boundMul (boundPow u hu1 2) (boundPow C hc 2))
      simpa only [one_pow, one_mul, mul_assoc] using h
    have hq₃ : q₃ =O[L] (fun _ => (1 : ℝ)) := by
      simp only [q₃]
      have h := boundMul (hb.add (boundMul hu1 hc))
        (((boundPow W hW 2).add (boundMul hW ha)).add (boundPow A ha 2))
      simpa only [one_pow, one_mul] using h
    have hR : (fun q => q₂ q / 2 + q₃ q / 6) =O[L] (fun _ => (1 : ℝ)) :=
      ((hq₂.const_mul_left (1 / 2 : ℝ)).add (hq₃.const_mul_left (1 / 6 : ℝ))).congr_left
        (fun _ => by ring)
    refine ((isBigO_refl (fun q => u q ^ 4) L).mul hR).congr ?_ (fun _ => mul_one _)
    intro q
    dsimp only [q₂, q₃, W, T, P, A, B, C, kernelPoly, exponent₁, exponent₂, exponent₃]
    ring
  have hh : (fun q => Real.exp (E q) - kernelPoly (u q) (r q)) =O[L] fun q => u q ^ 4 :=
    ((hTaylor.add hDiff).add hPoly).congr_left (fun _ => by ring)
  obtain ⟨K, hK, h⟩ := hh.exists_pos
  refine ⟨K, hK, ?_⟩
  have hv := Filter.eventually_prod_principal_iff.mp h.bound
  filter_upwards [hv, (show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin)] with v h hpos
  intro r hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos.le _), E, u, z] using h r hr


/-- Exponential expression for the median kernel. -/
private theorem medianKernel_eq_exp {v r : ℝ} (hv : 0 < v) (hr : 0 < 1 + v * r) :
    medianKernel (v, r) = (Real.exp ((v⁻¹ - 1) * Real.log (1 + v * r) - r) : ℂ) := by
  have hL : (r : ℂ) * medianLogDiv ((v : ℂ) * r) = (v : ℂ)⁻¹ * Complex.log (1 + (v : ℂ) * r) := by
    by_cases hz : r = 0
    · simp [hz]
    · have hne : (v : ℂ) * (r : ℂ) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.mpr hv.ne') (ofReal_ne_zero.mpr hz)
      rw [medianLogDiv, dslope_of_ne _ hne, slope_def_field, add_zero, Complex.log_one,
        sub_zero, sub_zero]
      field_simp [ofReal_ne_zero.mpr hz, ofReal_ne_zero.mpr hv.ne']
  simp only [medianKernel]
  rw [mul_sub, hL, mul_one, ← ofReal_mul, ← ofReal_one, ← ofReal_add,
    ← Complex.ofReal_log hr.le, ← ofReal_inv, ← ofReal_mul, ← ofReal_sub, ← ofReal_sub, ofReal_exp]
  congr 1
  ring

/-- Integral representation of the local mass by the exponential kernel. -/
private theorem medianLocalMass_eq_integral_exp {v d : ℝ} (hv : 0 < v)
    (h : ∀ t ∈ uIcc 0 d, 0 < 1 + v * t) :
    medianLocalMass (v, d) = ∫ t : ℝ in 0..d, Real.exp ((v⁻¹ - 1) * Real.log (1 + v * t) - t) := by
  let F (t : ℝ) := medianKernel (v, (t : ℂ))
  have he := intervalIntegral.smul_integral_comp_mul_left (f := F) (a := 0) (b := 1) d
  simp only [mul_zero, mul_one, Complex.real_smul] at he
  have hc : medianLocalMass (v, d) = (∫ t in 0..d, F t).re := by
    simp only [medianLocalMass, medianLocalMassComplex]
    simpa only [F, ofReal_mul] using congrArg Complex.re he
  rw [hc]
  have hF : (∫ t in 0..d, F t) = ∫ t in 0..d,
      (Real.exp ((v⁻¹ - 1) * Real.log (1 + v * t) - t) : ℂ) :=
    intervalIntegral.integral_congr fun t ht => medianKernel_eq_exp hv (h t ht)
  rw [hF, intervalIntegral.integral_ofReal, ofReal_re]

/-- Primitive of the kernel polynomial vanishing at zero. -/
private def primitivePoly (v d : ℝ) : ℝ := d + v * (-d ^ 2 / 2 - d ^ 3 / 6) +
  v ^ 2 * (d ^ 3 / 3 + 5 * d ^ 4 / 24 + d ^ 5 / 40) +
  v ^ 3 * (-d ^ 4 / 4 - 13 * d ^ 5 / 60 - 7 * d ^ 6 / 144 - d ^ 7 / 336)

/-- Integrate the polynomial approximation to the kernel. -/
private theorem integral_kernelPoly (v d : ℝ) :
    ∫ t : ℝ in 0..d, kernelPoly v t = primitivePoly v d := by
  have hd (t : ℝ) : HasDerivAt (fun t => primitivePoly v t) (kernelPoly v t) t := by
    simp only [primitivePoly, kernelPoly, exponent₁]
    convert (((hasDerivAt_id t).add
      ((((hasDerivAt_pow 2 t).neg.div_const 2).sub
        ((hasDerivAt_pow 3 t).div_const 6)).const_mul v)).add
      (((((hasDerivAt_pow 3 t).div_const 3).add
        (((hasDerivAt_pow 4 t).const_mul 5).div_const 24)).add
        ((hasDerivAt_pow 5 t).div_const 40)).const_mul (v ^ 2))).add
      ((((((hasDerivAt_pow 4 t).neg.div_const 4).sub
        (((hasDerivAt_pow 5 t).const_mul 13).div_const 60)).sub
        (((hasDerivAt_pow 6 t).const_mul 7).div_const 144)).sub
        ((hasDerivAt_pow 7 t).div_const 336)).const_mul (v ^ 3)) using 1
    · rfl
    · push_cast
      ring
  have hi : IntervalIntegrable (kernelPoly v) volume 0 d := by
    apply Continuous.intervalIntegrable
    unfold kernelPoly exponent₁
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp [primitivePoly]

/-- The four printed offset terms of the incomplete-Gamma median expansion. -/
@[expose]
def printedOffset (v : ℝ) : ℝ := -1 / 3 + 8 / 405 * v + 184 / 25515 * v ^ 2 +
  2248 / 3444525 * v ^ 3

/-- The first four terms of the centered diagonal saddle expansion. -/
@[expose]
def printedCenter (v : ℝ) : ℝ := -1 / 3 - 4 / 135 * v + 8 / 2835 * v ^ 2 + 16 / 8505 * v ^ 3

/-- Evaluate the primitive at the stated median offset. -/
private theorem primitivePoly_printedOffset :
    (fun v => primitivePoly v (printedOffset v) - printedCenter v) =O[𝓝 (0 : ℝ)]
      (fun v => v ^ 4) := by
  let s (v : ℝ) := 184 / 25515 + (2248 / 3444525) * v
  let h (v : ℝ) := 8 / 405 + v * s v
  let t (v : ℝ) := v * h v
  let R (v : ℝ) := (5 / 18) * (2248 / 3444525) - (1 / 3) * s v * (h v + 8 / 405) -
    h v ^ 3 / 6 + (53 / 648) * s v +
    h v ^ 2 * (-11 / 54 + t v / 12 + t v ^ 2 / 6 + t v ^ 3 / 40) +
    h v * (869 / 34992 - 185 * t v / 1944 + 55 * t v ^ 2 / 432 + 11 * t v ^ 3 / 324 -
      91 * t v ^ 4 / 720 - t v ^ 5 / 24 - t v ^ 6 / 336)
  have he (v : ℝ) : primitivePoly v (printedOffset v) - printedCenter v = v ^ 4 * R v := by
    simp only [primitivePoly, printedOffset, printedCenter, R, s, h, t]
    ring
  have hc : Continuous R := by dsimp only [R, h, s, t]; fun_prop
  have ht : Tendsto R (𝓝 0) (𝓝 (R 0)) := hc.continuousAt
  exact (((isBigO_refl (fun v : ℝ => v ^ 4) (𝓝 0)).mul (ht.isBigO_one ℝ)).congr_left
    (fun v => (he v).symm)).congr_right (fun _ => mul_one _)

/-- The printed offset is continuous. -/
theorem continuous_printedOffset : Continuous printedOffset := by
  unfold printedOffset; fun_prop

/-- The first printed median offset. -/
theorem printedOffset_zero : printedOffset 0 = -1 / 3 := by norm_num [printedOffset]

/-- The printed offset matches the centered mass through cubic order. -/
theorem medianLocalMass_printedOffset :
    (fun v => medianLocalMass (v, printedOffset v) - printedCenter v) =O[𝓝[>] (0 : ℝ)]
      (fun v => v ^ 4) := by
  obtain ⟨C, hC, h⟩ := medianKernel_real_remainder
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, v < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ v : ℝ in 𝓝[>] 0, |printedOffset v| < 1 := by
    have hl := continuous_printedOffset.continuousAt.tendsto (x := 0)
    rw [printedOffset_zero] at hl
    exact (hl.eventually (Ioo_mem_nhds (show (-1 : ℝ) < -1 / 3 by norm_num)
      (show (-1 / 3 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds |>.mono
        fun v hv => abs_lt.mpr hv
  have hE : (fun v => medianLocalMass (v, printedOffset v) - primitivePoly v (printedOffset v))
      =O[𝓝[>] (0 : ℝ)] (fun v => v ^ 4) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [h, hp, hsmall, (show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin)]
      with v hv hD hs hvpos
    let d := printedOffset v
    have hseg : uIcc 0 d ⊆ Icc (-1 : ℝ) 1 := by
      intro t ht
      rcases mem_uIcc.mp ht with h | h <;>
        exact mem_Icc.mpr ⟨by linarith [(abs_lt.mp hD).1, h.1], by linarith [(abs_lt.mp hD).2, h.2]⟩
    have hpos (t : ℝ) (ht : t ∈ uIcc 0 d) : 0 < 1 + v * t := by
      have hb : -1 ≤ t := (mem_Icc.mp (hseg ht)).1
      nlinarith [mul_le_mul_of_nonneg_left hb hvpos.le]
    let F (t : ℝ) := Real.exp ((v⁻¹ - 1) * Real.log (1 + v * t) - t)
    have hf : ContinuousOn F (uIcc 0 d) := fun t ht => by
      have hc : ContinuousAt (fun t : ℝ => 1 + v * t) t := by fun_prop
      have hl : ContinuousAt (fun t : ℝ => Real.log (1 + v * t)) t :=
            ContinuousAt.comp_of_eq (Real.continuousAt_log (ne_of_gt (hpos t ht))) hc rfl
      exact (Real.continuous_exp.continuousAt.comp
        ((hl.const_mul (v⁻¹ - 1)).sub continuousAt_id)).continuousWithinAt
    have hg : Continuous (kernelPoly v) := by unfold kernelPoly exponent₁; fun_prop
    change ‖medianLocalMass (v, d) - primitivePoly v d‖ ≤ C * ‖v ^ 4‖
    rw [medianLocalMass_eq_integral_exp hvpos hpos, ← integral_kernelPoly,
      ← intervalIntegral.integral_sub hf.intervalIntegrable (hg.intervalIntegrable _ _),
      Real.norm_of_nonneg (pow_nonneg hvpos.le _)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => by
        simpa only [F, Real.norm_eq_abs] using hv t (hseg (uIoc_subset_uIcc ht)))).trans
      (by rw [sub_zero]; exact mul_le_of_le_one_right (by positivity) hD.le)
  exact (hE.add (primitivePoly_printedOffset.mono nhdsWithin_le_nhds)).congr_left (fun _ => by ring)

end DLMF.Confluent.IncompleteGammaUniform
