/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import DLMFMathlib.Analysis.Asymptotics.FractionalLogWatson

/-!
# Ordinary logarithmically weighted Watson expansions

Olver, *Asymptotics and Special Functions*, Chapter 9, Theorem 1.1,
pp. 323–324. The natural improper limit is retained;
absolute convergence is not substituted for the source's convergence hypothesis.
-/

public noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace Complex

/-- The indefinite integral of a complex interval-integrable function is absolutely
continuous. -/
private theorem absolutelyContinuousOnInterval_integral {g : ℝ → ℂ} {a b c : ℝ}
    (hg : IntervalIntegrable g volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, g v) a b := by
  have hre : IntervalIntegrable (fun v => (g v).re) volume a b := ⟨hg.1.re, hg.2.re⟩
  have him : IntervalIntegrable (fun v => (g v).im) volume a b := ⟨hg.1.im, hg.2.im⟩
  have h1 := isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval
    (hre.absolutelyContinuousOnInterval_intervalIntegral hc)
  have hI : LipschitzWith 1 (fun r : ℝ => (r : ℂ) * I) := by
    refine LipschitzWith.of_dist_le_mul fun r s => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub,
      norm_real, NNReal.coe_one, one_mul]
  have h2 := hI.comp_absolutelyContinuousOnInterval
    (him.absolutelyContinuousOnInterval_intervalIntegral hc)
  refine (h1.add h2).congr fun x hx => ?_
  have hgx : IntervalIntegrable g volume c x :=
    hg.mono_set (uIcc_subset_uIcc hc hx)
  simp only [Function.comp_apply, Pi.add_apply]
  rw [show (∫ v in c..x, (g v).re) = (∫ v in c..x, g v).re from
      intervalIntegral.intervalIntegral_re hgx,
    show (∫ v in c..x, (g v).im) = (∫ v in c..x, g v).im from intervalIntegral.intervalIntegral_im hgx]
  exact re_add_im _

/-- Integration by parts against `e^{-y v}` for a merely interval-integrable `ψ`. -/
theorem integral_exp_mul_eq {ψ : ℝ → ℂ} {k T : ℝ} (y : ℝ) (hkT : k ≤ T)
    (hψ : IntervalIntegrable ψ volume k T) :
    ∫ v in k..T, (Real.exp (-(y * v)) : ℂ) * ψ v =
      (Real.exp (-(y * T)) : ℂ) * (∫ u in k..T, ψ u) +
        y * ∫ v in k..T, (Real.exp (-(y * v)) : ℂ) * ∫ u in k..v, ψ u := by
  set e : ℝ → ℂ := fun v => (Real.exp (-(y * v)) : ℂ) with he
  set Φ : ℝ → ℂ := fun t => ∫ u in k..t, ψ u with hΦ
  have hk : k ∈ uIcc k T := left_mem_uIcc
  have hecont : Continuous e := continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have heψ : IntervalIntegrable (fun v => e v * ψ v) volume k T :=
    hψ.continuousOn_mul hecont.continuousOn
  have hΦac : AbsolutelyContinuousOnInterval Φ k T :=
    absolutelyContinuousOnInterval_integral hψ hk
  have heΦ : IntervalIntegrable (fun v => e v * Φ v) volume k T :=
    (hecont.continuousOn.mul hΦac.continuousOn).intervalIntegrable
  have heac : AbsolutelyContinuousOnInterval e k T := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    exact (ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).contDiffOn
  set D : ℝ → ℂ := fun t => (∫ v in k..t, e v * ψ v) - e t * Φ t -
    y * ∫ v in k..t, e v * Φ v with hD
  have hA := absolutelyContinuousOnInterval_integral heψ hk
  have hB : AbsolutelyContinuousOnInterval (fun t => e t * Φ t) k T := heac.smul hΦac
  have hC' : AbsolutelyContinuousOnInterval (fun t => (y : ℂ) * ∫ v in k..t, e v * Φ v) k T :=
    (absolutelyContinuousOnInterval_integral heΦ hk).const_smul (y : ℂ)
  have hDac : AbsolutelyContinuousOnInterval D k T := (hA.sub hB).sub hC'
  have hderiv : ∀ᵐ t, t ∈ uIcc k T → HasDerivAt D 0 t := by
    have hk' : ∀ᵐ t : ℝ, t ≠ k := by simp [ae_iff, measure_singleton]
    have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [heψ.ae_hasDerivAt_integral, hψ.ae_hasDerivAt_integral, hk', hT']
      with t h1 h2 htk htT ht
    have ht' : t ∈ Ioo k T := by
      rw [uIcc_of_le hkT] at ht
      exact ⟨lt_of_le_of_ne ht.1 htk.symm, lt_of_le_of_ne ht.2 htT⟩
    have d1 := h1 ht k hk
    have d2 : HasDerivAt Φ (ψ t) t := h2 ht k hk
    have de : HasDerivAt e (-(y : ℂ) * e t) t := by
      have h : HasDerivAt (fun v : ℝ => Real.exp (-(y * v))) (Real.exp (-(y * t)) * -(y * 1)) t :=
        (((hasDerivAt_id t).const_mul y).neg).exp
      convert h.ofReal_comp using 1
      simp only [he]; push_cast; ring
    have hcontOn : ContinuousOn (fun v => e v * Φ v) (Ioo k T) :=
      (hecont.continuousOn.mul hΦac.continuousOn).mono
        (by rw [uIcc_of_le hkT]; exact Ioo_subset_Icc_self)
    have d3 : HasDerivAt (fun u => ∫ v in k..u, e v * Φ v) (e t * Φ t) t :=
      intervalIntegral.integral_hasDerivAt_right (heΦ.mono_set (uIcc_subset_uIcc hk ht))
        (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo t ht')
        (hecont.continuousAt.mul d2.continuousAt)
    have := (d1.sub (de.mul d2)).sub (d3.const_mul (y : ℂ))
    convert this using 1
    ring
  obtain ⟨C, hC⟩ := hDac.const_of_ae_hasDerivAt_zero hderiv
  have hDk : D k = 0 := by simp [hD, hΦ]
  have hDT : D T = 0 := by rw [hC T right_mem_uIcc, ← hC k hk, hDk]
  simp only [hD] at hDT
  linear_combination hDT

/-- An Abel-type bound: if the partial integrals of `ψ` on `[k, T]` are bounded by `M`, the
integral of `e^{-y v} ψ` over `[k, T]` is at most `M e^{-y k}`. -/
theorem norm_integral_exp_mul_le {ψ : ℝ → ℂ} {k T y M : ℝ} (hy : 0 ≤ y) (hkT : k ≤ T)
    (hψ : IntervalIntegrable ψ volume k T) (hM : ∀ t ∈ Icc k T, ‖∫ u in k..t, ψ u‖ ≤ M) :
    ‖∫ v in k..T, (Real.exp (-(y * v)) : ℂ) * ψ v‖ ≤ M * Real.exp (-(y * k)) := by
  have hexp : ∫ v in k..T, y * (Real.exp (-(y * v)) * M) =
      (Real.exp (-(y * k)) - Real.exp (-(y * T))) * M := by
    have hd : ∀ v ∈ uIcc k T, HasDerivAt (fun v => -(Real.exp (-(y * v)) * M))
        (y * (Real.exp (-(y * v)) * M)) v := fun v _ => by
      have h : HasDerivAt (fun v : ℝ => Real.exp (-(y * v))) (Real.exp (-(y * v)) * -(y * 1)) v :=
        (((hasDerivAt_id v).const_mul y).neg).exp
      convert (h.mul_const M).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [integral_exp_mul_eq y hkT hψ]
  have h1 : ‖(Real.exp (-(y * T)) : ℂ) * ∫ u in k..T, ψ u‖ ≤ Real.exp (-(y * T)) * M := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hM T ⟨hkT, le_rfl⟩) (Real.exp_pos _).le
  have h2 : ‖(y : ℂ) * ∫ v in k..T, (Real.exp (-(y * v)) : ℂ) * ∫ u in k..v, ψ u‖ ≤
      y * ∫ v in k..T, Real.exp (-(y * v)) * M := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hy]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le hkT
      (Eventually.of_forall fun v hv => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)) hy
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hM v ⟨hv.1.le, hv.2⟩) (Real.exp_pos _).le
  rw [← intervalIntegral.integral_const_mul (y : ℝ), hexp] at h2
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Real.exp (-(y * T)) * M + (Real.exp (-(y * k)) - Real.exp (-(y * T))) * M :=
        add_le_add h1 h2
    _ = _ := by ring

/-- The complex Gamma function is analytic on the right half-plane. -/
theorem analyticAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gamma s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) (fun z hz => ?_)
    (hopen.mem_nhds hs)
  refine (differentiableAt_Gamma z fun m hm => ?_).differentiableWithinAt
  have : z.re = -(m : ℝ) := by rw [hm]; simp
  have hz' : 0 < z.re := hz
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- On the positive reals the iterated derivatives of the complex Gamma function are those of
the real Gamma function. -/
theorem iteratedDeriv_Gamma_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n Gamma (x : ℂ) = ((iteratedDeriv n Real.Gamma x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp [Gamma_ofReal]
  | succ n ih =>
    have han : AnalyticAt ℂ (iteratedDeriv n Gamma) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticAt_Gamma_of_re_pos (by simpa using hx)).iterated_deriv n
    have h1 := han.differentiableAt.hasDerivAt.comp_ofReal
    have heq : (fun t : ℝ => iteratedDeriv n Gamma (t : ℂ)) =ᶠ[𝓝 x]
        fun t => ((iteratedDeriv n Real.Gamma t : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hx] with t ht using ih ht
    have h2 := h1.congr_of_eventuallyEq heq.symm
    have hre : HasDerivAt (iteratedDeriv n Real.Gamma)
        (deriv (iteratedDeriv n Gamma) (x : ℂ)).re x := by
      have := reCLM.hasFDerivAt.comp_hasDerivAt x h2
      simp only [Function.comp_def, reCLM_apply, ofReal_re] at this
      exact this
    have him : (deriv (iteratedDeriv n Gamma) (x : ℂ)).im = 0 := by
      have h3 := imCLM.hasFDerivAt.comp_hasDerivAt x h2
      simp only [Function.comp_def, imCLM_apply, ofReal_im] at h3
      exact (h3.unique (hasDerivAt_const x (0 : ℝ))).trans (by simp)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hre.deriv]
    exact Complex.ext (by simp) (by simp [him])

/-- The logarithmic Laplace moment of a power in closed form. -/
theorem integral_exp_mul_rpow_mul_log_pow {e x : ℝ} (he : 0 < e) (hx : 0 < x) (m : ℕ) :
    ∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m =
      x ^ (-e) * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (-Real.log x) ^ j *
        iteratedDeriv (m - j) Real.Gamma e := by
  set H : ℝ → ℝ := fun s => Real.exp (-s) * s ^ (e - 1) * (-Real.log x + Real.log s) ^ m
    with hH
  have hcongr : ∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m =
      ∫ v in Ioi 0, x ^ (1 - e) * H (x * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
    simp only [hH]
    rw [Real.log_mul hx.ne' hv.ne', Real.mul_rpow hx.le hv.le]
    have : x ^ (1 - e) * x ^ (e - 1) = 1 := by rw [← Real.rpow_add hx]; simp
    rw [show -Real.log x + (Real.log x + Real.log v) = Real.log v by ring]
    linear_combination (-(Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m)) * this
  have hsub : ∫ v in Ioi 0, H (x * v) = x⁻¹ * ∫ s in Ioi 0, H s := by
    have := integral_comp_mul_left_Ioi H 0 hx
    rw [mul_zero, smul_eq_mul] at this
    exact this
  have hexpand : ∀ s, H s = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (-Real.log x) ^ j *
      (Real.exp (-s) * s ^ (e - 1) * Real.log s ^ (m - j)) := by
    intro s
    simp only [hH, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hint : ∀ j ∈ Finset.range (m + 1), IntegrableOn (fun s => (m.choose j : ℝ) *
      (-Real.log x) ^ j * (Real.exp (-s) * s ^ (e - 1) * Real.log s ^ (m - j))) (Ioi 0) :=
    fun j _ => (Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_log_pow he _).const_mul _
  rw [hcongr, integral_const_mul, hsub, funext hexpand, integral_finsetSum _ hint]
  simp only [integral_const_mul, ← Real.FractionalLogWatson.iteratedDeriv_Gamma_eq_integral _ he]
  rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hx]
  ring_nf
  refine congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-- `(1 + a)^m ≤ 2^m (1 + a^m)` for `a ≥ 0`. -/
theorem one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : (1 + a) ^ m ≤ 2 ^ m * (1 + a ^ m) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + a ^ m) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg ha m])
  · calc (1 + a) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * a ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + a ^ m) := by gcongr; linarith

/-- The logarithmic Laplace moment with absolute values is `O(x^{-e} (1 + log x)^m)`. -/
theorem integral_exp_mul_rpow_mul_abs_log_pow_le {e x : ℝ} (he : 0 < e) (hx : 1 ≤ x) (m : ℕ) :
    ∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e - 1) * |Real.log v| ^ m ≤
      x ^ (-e) * (1 + Real.log x) ^ m * (2 ^ m *
        ((∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e - 1) * |Real.log s| ^ ((0 : ℕ) : ℝ)) +
          ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e - 1) * |Real.log s| ^ (m : ℝ))) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  set H : ℝ → ℝ := fun s => Real.exp (-s) * s ^ (e - 1) * |Real.log s - Real.log x| ^ m with hH
  have hcongr : ∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e - 1) * |Real.log v| ^ m =
      ∫ v in Ioi 0, x ^ (1 - e) * H (x * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
    simp only [hH]
    rw [Real.log_mul hx0.ne' hv.ne', Real.mul_rpow hx0.le hv.le]
    have : x ^ (1 - e) * x ^ (e - 1) = 1 := by rw [← Real.rpow_add hx0]; simp
    rw [show Real.log x + Real.log v - Real.log x = Real.log v by ring]
    linear_combination (-(Real.exp (-(x * v)) * v ^ (e - 1) * |Real.log v| ^ m)) * this
  have hsub : ∫ v in Ioi 0, H (x * v) = x⁻¹ * ∫ s in Ioi 0, H s := by
    have := integral_comp_mul_left_Ioi H 0 hx0
    rw [mul_zero, smul_eq_mul] at this
    exact this
  have h0 := Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_abs_log he one_pos
    (Nat.cast_nonneg 0)
  have hm := Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_abs_log he one_pos
    (Nat.cast_nonneg m)
  set maj : ℝ → ℝ := fun s => (1 + Real.log x) ^ m * (2 ^ m *
      (Real.exp (-1 * s) * s ^ (e - 1) * |Real.log s| ^ ((0 : ℕ) : ℝ) +
        Real.exp (-1 * s) * s ^ (e - 1) * |Real.log s| ^ (m : ℝ))) with hmaj
  have hmajint : IntegrableOn maj (Ioi 0) := ((h0.add hm).const_mul _).const_mul _
  have hpt : ∀ s, 0 < s → ‖H s‖ ≤ maj s := by
    intro s hs
    have hpos : 0 ≤ Real.exp (-s) * s ^ (e - 1) := by positivity
    rw [Real.norm_of_nonneg (by simp only [hH]; positivity)]
    simp only [hH, hmaj, Real.rpow_natCast, pow_zero, mul_one, neg_one_mul]
    have h1 : |Real.log s - Real.log x| ≤ (1 + |Real.log s|) * (1 + Real.log x) := by
      have := abs_sub (Real.log s) (Real.log x)
      rw [abs_of_nonneg hL] at this
      nlinarith [abs_nonneg (Real.log s)]
    have h2 : |Real.log s - Real.log x| ^ m ≤ 2 ^ m * (1 + |Real.log s| ^ m) *
        (1 + Real.log x) ^ m := by
      calc |Real.log s - Real.log x| ^ m ≤ ((1 + |Real.log s|) * (1 + Real.log x)) ^ m :=
            pow_le_pow_left₀ (abs_nonneg _) h1 m
        _ = (1 + |Real.log s|) ^ m * (1 + Real.log x) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (1 + |Real.log s| ^ m) * (1 + Real.log x) ^ m := by
            gcongr; exact one_add_pow_le (abs_nonneg _) m
    calc Real.exp (-s) * s ^ (e - 1) * |Real.log s - Real.log x| ^ m
        ≤ Real.exp (-s) * s ^ (e - 1) * (2 ^ m * (1 + |Real.log s| ^ m) *
          (1 + Real.log x) ^ m) := mul_le_mul_of_nonneg_left h2 hpos
      _ = _ := by ring
  have hHle : ∫ s in Ioi 0, H s ≤ ∫ s in Ioi 0, maj s := by
    have hl : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono
      fun s (hs : s ∈ Ioi (0 : ℝ)) => (show s ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hs)
    have hHint : IntegrableOn H (Ioi 0) :=
      Integrable.mono' hmajint ((((Real.continuous_exp.comp_continuousOn
        continuousOn_id.neg).mul (continuousOn_id.rpow_const fun _ hs =>
          Or.inl (ne_of_gt hs))).mul ((hl.sub continuousOn_const).abs.pow m)).aestronglyMeasurable
          measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt))
    exact setIntegral_mono_on hHint hmajint measurableSet_Ioi fun s hs =>
      (Real.le_norm_self _).trans (hpt s hs)
  rw [hcongr, integral_const_mul, hsub]
  have hxe : x ^ (1 - e) * x⁻¹ = x ^ (-e) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; ring_nf
  calc x ^ (1 - e) * (x⁻¹ * ∫ s in Ioi 0, H s) = x ^ (-e) * ∫ s in Ioi 0, H s := by
        rw [← mul_assoc, hxe]
    _ ≤ x ^ (-e) * ∫ s in Ioi 0, maj s := by gcongr
    _ = _ := by
        rw [hmaj, integral_const_mul, integral_const_mul, integral_add h0 hm]; ring

/-- The tail beyond `k` of a logarithmic Laplace moment is exponentially small. -/
theorem abs_setIntegral_Ioi_exp_mul_le {e k x : ℝ} (he : 0 < e) (hk : 0 < k) (hx : 1 ≤ x)
    (m : ℕ) :
    |∫ v in Ioi k, Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m| ≤
      Real.exp (-(x * k / 2)) * ∫ v in Ioi 0, Real.exp (-(1 / 2) * v) * v ^ (e - 1) *
        |Real.log v| ^ (m : ℝ) := by
  have hint := Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_abs_log (k := m) he
    one_half_pos (Nat.cast_nonneg m)
  have hsub : Ioi k ⊆ Ioi 0 := Ioi_subset_Ioi hk.le
  set g : ℝ → ℝ := fun s => Real.exp (-(1 / 2) * s) * s ^ (e - 1) * |Real.log s| ^ (m : ℝ)
    with hg
  set q : ℝ → ℝ := fun s => Real.exp (-(x * k / 2)) * g s with hq
  have hqint : IntegrableOn q (Ioi 0) := hint.const_mul _
  have hpt : ∀ v ∈ Ioi k, ‖Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m‖ ≤ q v := by
    intro v (hv : k < v)
    have hv0 : 0 < v := hk.trans hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hv0.le _), hq, hg]
    simp only [Real.rpow_natCast]
    have hle : Real.exp (-(x * v)) ≤ Real.exp (-(x * k / 2)) * Real.exp (-(1 / 2) * v) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have h0 : 0 ≤ v ^ (e - 1) * |Real.log v| ^ m := by positivity
    calc Real.exp (-(x * v)) * v ^ (e - 1) * |Real.log v| ^ m
        = Real.exp (-(x * v)) * (v ^ (e - 1) * |Real.log v| ^ m) := by ring
      _ ≤ Real.exp (-(x * k / 2)) * Real.exp (-(1 / 2) * v) * (v ^ (e - 1) * |Real.log v| ^ m) :=
          mul_le_mul_of_nonneg_right hle h0
      _ = _ := by ring
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  calc _ ≤ ∫ v in Ioi k, q v := norm_integral_le_of_norm_le (hqint.mono_set hsub)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt))
    _ ≤ ∫ v in Ioi 0, q v :=
        setIntegral_mono_set hqint ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun s (hs : 0 < s) => by simp only [hq, hg]; positivity))
          (Eventually.of_forall hsub)

/-- Partial integrals of a convergent improper integral on `[k, ∞)` are bounded. -/
theorem exists_norm_integral_le_of_tendsto {ψ : ℝ → ℂ} {k : ℝ} {ℓ : ℂ} (hk : 0 < k)
    (hψ : ∀ T > 0, IntervalIntegrable ψ volume 0 T)
    (hlim : Tendsto (fun T => ∫ v in (0 : ℝ)..T, ψ v) atTop (𝓝 ℓ)) :
    ∃ M, ∀ t ≥ k, ‖∫ v in k..t, ψ v‖ ≤ M := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖ℓ‖)))
  set T₁ := max T₀ k
  have hT₁ : 0 < T₁ := hk.trans_le (le_max_right _ _)
  obtain ⟨C, hC⟩ := (absolutelyContinuousOnInterval_integral (hψ T₁ hT₁)
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 T₁)).exists_bound
  have hbound : ∀ t ≥ k, ‖∫ v in (0 : ℝ)..t, ψ v‖ ≤ max C (‖ℓ‖ + 1) := by
    intro t ht
    rcases le_total t T₁ with h | h
    · exact (hC t (by rw [uIcc_of_le hT₁.le]; exact ⟨hk.le.trans ht, h⟩)).trans
        (le_max_left _ _)
    · exact (hT₀ t ((le_max_left _ _).trans h)).le.trans (le_max_right _ _)
  refine ⟨2 * max C (‖ℓ‖ + 1), fun t ht => ?_⟩
  rw [← intervalIntegral.integral_interval_sub_left (hψ t (hk.trans_le ht)) (hψ k hk)]
  calc _ ≤ ‖∫ v in (0 : ℝ)..t, ψ v‖ + ‖∫ v in (0 : ℝ)..k, ψ v‖ := norm_sub_le _ _
    _ ≤ max C (‖ℓ‖ + 1) + max C (‖ℓ‖ + 1) := add_le_add (hbound t ht) (hbound k le_rfl)
    _ = _ := by ring

/-- The part of an improper logarithmic Laplace integral beyond `k` is exponentially small,
by convergence at one abscissa `x₀`. -/
theorem exists_norm_sub_integral_le {f : ℝ → ℂ} {m : ℕ} {x₀ k : ℝ} {ℓ : ℂ} (hk : 0 < k)
    (hfin : ∀ T > 0, IntervalIntegrable
      (fun v => exp (-(x₀ * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) volume 0 T)
    (hlim : Tendsto (fun T : ℝ => ∫ v in (0 : ℝ)..T,
      exp (-(x₀ * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) atTop (𝓝 ℓ)) :
    ∃ M, ∀ x ≥ x₀, ∀ Lx : ℂ, (∀ T > 0, IntervalIntegrable
      (fun v => exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) volume 0 T) →
      Tendsto (fun T : ℝ => ∫ v in (0 : ℝ)..T,
        exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) atTop (𝓝 Lx) →
      ‖Lx - ∫ v in (0 : ℝ)..k, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m‖ ≤
        M * Real.exp (-((x - x₀) * k)) := by
  obtain ⟨M, hM⟩ := exists_norm_integral_le_of_tendsto hk hfin hlim
  refine ⟨M, fun x hx Lx hfinx hlimx => ?_⟩
  have hfar : ∀ T ≥ k, ‖∫ v in k..T, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m‖ ≤
      M * Real.exp (-((x - x₀) * k)) := by
    intro T hT
    have hψ : IntervalIntegrable (fun v => exp (-(x₀ * v : ℝ)) * f v * (Real.log v : ℂ) ^ m)
        volume k T :=
      (hfin T (hk.trans_le hT)).mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hk.le.trans hT)]; exact ⟨hk.le, hT⟩)
        right_mem_uIcc)
    have heq : ∫ v in k..T, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m =
        ∫ v in k..T, (Real.exp (-((x - x₀) * v)) : ℂ) *
          (exp (-(x₀ * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast; ring
    rw [heq]
    exact norm_integral_exp_mul_le (sub_nonneg.2 hx) hT hψ fun t ht => hM t ht.1
  have hsplit : ∀ᶠ T in atTop, (∫ v in (0 : ℝ)..T,
      exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) -
      ∫ v in (0 : ℝ)..k, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m =
      ∫ v in k..T, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m := by
    filter_upwards [eventually_ge_atTop k] with T hT
    exact intervalIntegral.integral_interval_sub_left (hfinx T (hk.trans_le hT)) (hfinx k hk)
  have hlim' := (hlimx.sub_const (∫ v in (0 : ℝ)..k,
    exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m)).norm
  refine le_of_tendsto hlim' ?_
  filter_upwards [hsplit, eventually_ge_atTop k] with T h1 hT
  rw [h1]
  exact hfar T hT

/-- Integrability of a logarithmic Laplace integrand on `(0, ∞)`. -/
theorem integrableOn_exp_mul_rpow_mul_log_pow' {e x : ℝ} (he : 0 < e) (hx : 0 < x) (m : ℕ) :
    IntegrableOn (fun v => Real.exp (-(x * v)) * v ^ (e - 1) * Real.log v ^ m) (Ioi 0) := by
  have hl : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono
    fun s (hs : s ∈ Ioi (0 : ℝ)) => (show s ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hs)
  refine Integrable.mono' (Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_abs_log
    (k := m) he hx (Nat.cast_nonneg m)) ((((Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul continuousOn_id).neg).mul (continuousOn_id.rpow_const fun _ hs =>
        Or.inl (ne_of_gt hs))).mul (hl.pow m)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.rpow_natCast, neg_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hs.le _)]

/-- The near part of the logarithmic Watson lemma: on `(0, k]` the integrand is the expansion
plus a remainder of order `v^{e_N - 1}`. -/
theorem norm_integral_sub_sum_le {f : ℝ → ℂ} {a : ℕ → ℂ} {e : ℕ → ℝ} {m N : ℕ} {k C x : ℝ}
    (he : ∀ s, 0 < e s) (hk : 0 < k) (hx : 1 ≤ x)
    (hR : ∀ v ∈ Ioc 0 k, ‖f v - ∑ s ∈ Finset.range N,
      (v : ℂ) ^ (((e s - 1 : ℝ)) : ℂ) * a s‖ ≤ C * v ^ (e N - 1))
    (hint : IntervalIntegrable (fun v => exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m)
      volume 0 k) :
    ‖(∫ v in (0 : ℝ)..k, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) -
      ∑ s ∈ Finset.range N, a s *
        ((∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e s - 1) * Real.log v ^ m : ℝ) : ℂ)‖ ≤
      C * (x ^ (-e N) * (1 + Real.log x) ^ m * (2 ^ m *
        ((∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ ((0 : ℕ) : ℝ)) +
          ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ (m : ℝ)))) +
      ∑ s ∈ Finset.range N, ‖a s‖ * (Real.exp (-(x * k / 2)) *
        ∫ v in Ioi 0, Real.exp (-(1 / 2) * v) * v ^ (e s - 1) * |Real.log v| ^ (m : ℝ)) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  set g : ℕ → ℝ → ℝ := fun s v => Real.exp (-(x * v)) * v ^ (e s - 1) * Real.log v ^ m
    with hg
  have hgint : ∀ s, IntegrableOn (g s) (Ioi 0) := fun s =>
    integrableOn_exp_mul_rpow_mul_log_pow' (he s) hx0 m
  set F : ℝ → ℂ := fun v => exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m with hF
  set P : ℝ → ℂ := fun v => ∑ s ∈ Finset.range N, a s * ((g s v : ℝ) : ℂ) with hP
  have hPint : IntervalIntegrable P volume 0 k := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le).2 ?_
    exact integrable_finsetSum _ fun s _ =>
      (((hgint s).mono_set Ioc_subset_Ioi_self).ofReal).const_mul _
  have hdiff : ∀ v ∈ Ioc 0 k, ‖F v - P v‖ ≤
      C * (Real.exp (-(x * v)) * v ^ (e N - 1) * |Real.log v| ^ m) := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hcast : ∀ s, ((g s v : ℝ) : ℂ) = exp (-(x * v : ℝ)) *
        (v : ℂ) ^ (((e s - 1 : ℝ)) : ℂ) * (Real.log v : ℂ) ^ m := by
      intro s
      simp only [hg]
      rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_cpow hv0.le, ofReal_exp, ofReal_neg]
    have e1 : F v - P v = exp (-(x * v : ℝ)) * (f v - ∑ s ∈ Finset.range N,
        (v : ℂ) ^ (((e s - 1 : ℝ)) : ℂ) * a s) * (Real.log v : ℂ) ^ m := by
      simp only [hF, hP, hcast, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [e1, norm_mul, norm_mul, norm_pow, ← ofReal_neg, norm_exp_ofReal, norm_real,
      Real.norm_eq_abs]
    calc Real.exp (-(x * v)) * ‖f v - ∑ s ∈ Finset.range N,
          (v : ℂ) ^ (((e s - 1 : ℝ)) : ℂ) * a s‖ * |Real.log v| ^ m
        ≤ Real.exp (-(x * v)) * (C * v ^ (e N - 1)) * |Real.log v| ^ m := by
          gcongr; exact hR v hv
      _ = _ := by ring
  set B := x ^ (-e N) * (1 + Real.log x) ^ m * (2 ^ m *
        ((∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ ((0 : ℕ) : ℝ)) +
          ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ (m : ℝ)))
  have hRint : IntegrableOn (fun v => Real.exp (-(x * v)) * v ^ (e N - 1) * |Real.log v| ^ m)
      (Ioi 0) := by
    refine (Real.FractionalLogWatson.integrableOn_exp_mul_rpow_mul_abs_log (k := m) (he N) hx0
      (Nat.cast_nonneg m)).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [neg_mul, Real.rpow_natCast]
  have hrem : ‖∫ v in (0 : ℝ)..k, (F v - P v)‖ ≤ C * B := by
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hR k ⟨hk, le_rfl⟩)
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hk _)
    calc _ ≤ ∫ v in (0 : ℝ)..k, C * (Real.exp (-(x * v)) * v ^ (e N - 1) * |Real.log v| ^ m) :=
          intervalIntegral.norm_integral_le_of_norm_le hk.le
            (Eventually.of_forall fun v hv => hdiff v hv)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le).2
              ((hRint.mono_set Ioc_subset_Ioi_self).const_mul C))
      _ = C * ∫ v in Ioc 0 k, Real.exp (-(x * v)) * v ^ (e N - 1) * |Real.log v| ^ m := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hk.le]
      _ ≤ C * ∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e N - 1) * |Real.log v| ^ m := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact setIntegral_mono_set hRint ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun v (hv : 0 < v) => by positivity))
            (Eventually.of_forall Ioc_subset_Ioi_self)
      _ ≤ C * B := by gcongr; exact integral_exp_mul_rpow_mul_abs_log_pow_le (he N) hx m
  have hsplit : ∀ s, ∫ v in Ioi 0, g s v = (∫ v in (0 : ℝ)..k, g s v) + ∫ v in Ioi k, g s v := by
    intro s
    rw [intervalIntegral.integral_of_le hk.le, ← MeasureTheory.setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi ((hgint s).mono_set Ioc_subset_Ioi_self)
      ((hgint s).mono_set (Ioi_subset_Ioi hk.le)), Ioc_union_Ioi_eq_Ioi hk.le]
  have hPeq : ∫ v in (0 : ℝ)..k, P v =
      ∑ s ∈ Finset.range N, a s * (((∫ v in (0 : ℝ)..k, g s v : ℝ)) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum fun s _ => ?_]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le).2
        (((hgint s).mono_set Ioc_subset_Ioi_self).ofReal)).const_mul _
  have hmain : (∫ v in (0 : ℝ)..k, F v) - ∑ s ∈ Finset.range N, a s *
      ((∫ v in Ioi 0, g s v : ℝ) : ℂ) = (∫ v in (0 : ℝ)..k, (F v - P v)) -
      ∑ s ∈ Finset.range N, a s * ((∫ v in Ioi k, g s v : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_sub hint hPint, hPeq]
    simp only [hsplit, ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  change ‖(∫ v in (0 : ℝ)..k, F v) - ∑ s ∈ Finset.range N, a s *
      ((∫ v in Ioi 0, g s v : ℝ) : ℂ)‖ ≤ _
  rw [hmain]
  refine (norm_sub_le _ _).trans (add_le_add hrem ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_setIntegral_Ioi_exp_mul_le (he s) hk hx m)
    (norm_nonneg _)

/-- One term of the expansion, with complex Gamma derivatives, is the closed-form logarithmic
Laplace moment. -/
theorem mul_cpow_mul_sum_eq (b : ℂ) {s : ℕ} {lam mu x : ℝ} (hc : 0 < ((s : ℝ) + lam) / mu)
    (hx : 0 < x) (m : ℕ) :
    b * (x : ℂ) ^ (-(((s : ℝ) + lam) / mu : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-(Real.log x : ℂ)) ^ j *
        iteratedDeriv (m - j) Gamma (((s : ℝ) + lam) / mu) =
      b * ((∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (((s : ℝ) + lam) / mu - 1) *
        Real.log v ^ m : ℝ) : ℂ) := by
  rw [integral_exp_mul_rpow_mul_log_pow hc hx m, ofReal_mul, ofReal_cpow hx.le, mul_assoc,
    ofReal_neg]
  congr 2
  rw [ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : ((((s : ℝ) : ℂ) + (lam : ℂ)) / (mu : ℂ)) = ((((s : ℝ) + lam) / mu : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, iteratedDeriv_Gamma_ofReal _ hc]
  push_cast
  ring

/-- Watson's lemma for every nonnegative integer logarithmic power and ordinary
improper convergence. Olver, Chapter 9, Theorem 1.1, pp. 323–324. -/
theorem isBigO_laplace_log_pow_sub_sum_of_tendsto
    {f L : ℝ → ℂ} {a : ℕ → ℂ} {lam mu X : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (m : ℕ)
    (hlocal : LocallyIntegrableOn f (Ioi 0))
    (hexp : ∀ N : ℕ, (fun v => f v - ∑ s ∈ Finset.range N,
      (v : ℂ) ^ ((((s : ℝ) + lam) / mu - 1 : ℝ) : ℂ) * a s) =O[𝓝[>] 0]
        (fun v : ℝ => v ^ (((N : ℝ) + lam) / mu - 1)))
    (hfinite : ∀ x > X, ∀ T > 0, IntervalIntegrable
      (fun v => exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) volume 0 T)
    (hlim : ∀ x > X, Tendsto (fun T : ℝ => ∫ v in (0 : ℝ)..T,
      exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) atTop (𝓝 (L x))) (N : ℕ) :
    (fun x : ℝ => L x - ∑ s ∈ Finset.range N,
      a s * (x : ℂ) ^ (-(((s : ℝ) + lam) / mu : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-(Real.log x : ℂ)) ^ j *
          iteratedDeriv (m - j) Gamma (((s : ℝ) + lam) / mu)) =O[atTop]
      (fun x : ℝ => x ^ (-((N : ℝ) + lam) / mu) * (1 + Real.log x) ^ m) := by
  clear hlocal
  set e : ℕ → ℝ := fun s => ((s : ℝ) + lam) / mu
  have he : ∀ s, 0 < e s := fun s => div_pos (by positivity) hmu
  -- the remainder bound near the origin
  obtain ⟨C, hC⟩ := (hexp N).bound
  obtain ⟨k₁, hk₁, hk₁sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hC
  set k := k₁ / 2
  have hk : 0 < k := half_pos hk₁
  have hR : ∀ v ∈ Ioc 0 k, ‖f v - ∑ s ∈ Finset.range N,
      (v : ℂ) ^ (((e s - 1 : ℝ)) : ℂ) * a s‖ ≤ C * v ^ (e N - 1) := by
    intro v hv
    have h := hk₁sub ⟨hv.1, hv.2.trans_lt (half_lt_self hk₁)⟩
    simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hv.1.le _)] at h
    exact h
  -- the part beyond `k`
  set x₀ := |X| + 1
  have hx₀ : X < x₀ := by have := le_abs_self X; linarith
  obtain ⟨M, hM⟩ := exists_norm_sub_integral_le (m := m) hk (hfinite x₀ hx₀) (hlim x₀ hx₀)
  -- constants
  set B₀ := 2 ^ m *
    ((∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ ((0 : ℕ) : ℝ)) +
      ∫ s in Ioi 0, Real.exp (-1 * s) * s ^ (e N - 1) * |Real.log s| ^ (m : ℝ))
  set Tsum := ∑ s ∈ Finset.range N, ‖a s‖ *
    ∫ v in Ioi 0, Real.exp (-(1 / 2) * v) * v ^ (e s - 1) * |Real.log v| ^ (m : ℝ)
  have hexpev : ∀ᶠ x : ℝ in atTop, x ^ (e N) * Real.exp (-(k / 2) * x) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (e N) (k / 2) (half_pos hk)).eventually
      (ge_mem_nhds one_pos)
  refine IsBigO.of_bound (|M| * Real.exp (x₀ * k) + |C| * B₀ + Tsum) ?_
  filter_upwards [hexpev, eventually_ge_atTop (max x₀ 1)] with x hxe hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hxX : X < x := hx₀.trans_le hxx₀
  have hnear := norm_integral_sub_sum_le (f := f) (a := a) (e := e) (m := m) (N := N) he hk
    hx1 hR (hfinite x hxX k hk)
  have hfar := hM x hxx₀ (L x) (hfinite x hxX) (hlim x hxX)
  have htarget : ∑ s ∈ Finset.range N,
      a s * (x : ℂ) ^ (-(((s : ℝ) + lam) / mu : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-(Real.log x : ℂ)) ^ j *
          iteratedDeriv (m - j) Gamma (((s : ℝ) + lam) / mu) =
      ∑ s ∈ Finset.range N, a s *
        ((∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e s - 1) * Real.log v ^ m : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun s _ => mul_cpow_mul_sum_eq (a s) (he s) hx0 m
  set P := x ^ (-e N) * (1 + Real.log x) ^ m with hP
  set E := Real.exp (-(x * k / 2)) with hE
  have hL1 : 1 ≤ (1 + Real.log x) ^ m := one_le_pow₀ (by linarith [Real.log_nonneg hx1])
  have hxeN : 0 < x ^ (-e N) := Real.rpow_pos_of_pos hx0 _
  have hEP : E ≤ P := by
    have h1 : E ≤ x ^ (-e N) := by
      have hE' : E = Real.exp (-(k / 2) * x) := by rw [hE]; ring_nf
      rw [Real.rpow_neg hx0.le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos hx0 _), hE']
      exact hxe
    exact h1.trans (le_mul_of_one_le_right hxeN.le hL1)
  have hB₀ : 0 ≤ B₀ := by
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;>
      exact setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by positivity
  have hTsum : 0 ≤ Tsum := Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _)
    (setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) => by positivity)
  have hfar' : M * Real.exp (-((x - x₀) * k)) ≤ |M| * Real.exp (x₀ * k) * P := by
    have : Real.exp (-((x - x₀) * k)) ≤ Real.exp (x₀ * k) * E := by
      rw [hE, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    calc M * Real.exp (-((x - x₀) * k)) ≤ |M| * Real.exp (-((x - x₀) * k)) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
      _ ≤ |M| * (Real.exp (x₀ * k) * E) := by gcongr
      _ ≤ |M| * (Real.exp (x₀ * k) * P) := by gcongr
      _ = _ := by ring
  have hsumE : ∑ s ∈ Finset.range N, ‖a s‖ * (E *
      ∫ v in Ioi 0, Real.exp (-(1 / 2) * v) * v ^ (e s - 1) * |Real.log v| ^ (m : ℝ)) =
      E * Tsum := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [hsumE] at hnear
  have hnorm : ‖x ^ (-((N : ℝ) + lam) / mu) * (1 + Real.log x) ^ m‖ = P := by
    rw [hP, neg_div, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, htarget]
  calc _ ≤ ‖L x - ∫ v in (0 : ℝ)..k, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m‖ +
        ‖(∫ v in (0 : ℝ)..k, exp (-(x * v : ℝ)) * f v * (Real.log v : ℂ) ^ m) -
          ∑ s ∈ Finset.range N, a s *
            ((∫ v in Ioi 0, Real.exp (-(x * v)) * v ^ (e s - 1) * Real.log v ^ m : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |M| * Real.exp (x₀ * k) * P + (|C| * (P * B₀) + P * Tsum) := by
        refine add_le_add (hfar.trans hfar') (hnear.trans (add_le_add ?_ ?_))
        · exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        · exact mul_le_mul_of_nonneg_right hEP hTsum
    _ = _ := by ring

end Complex
