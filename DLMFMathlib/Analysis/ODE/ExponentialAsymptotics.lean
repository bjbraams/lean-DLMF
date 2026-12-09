/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DLMFMathlib.Analysis.ODE.LiouvilleGreenExpansion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential asymptotics of second-order equations

For `k ≠ 0` and an integrable perturbation `g` of a constant coefficient, the equation
`v'' = (k² + g) v` has a solution with `exp (k x) v(x) → 1` at positive infinity.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real

namespace ODE

private lemma norm_exp_neg_mul_le {k : ℂ} (hkr : 0 ≤ k.re) {x t : ℝ} (hxt : x < t) :
    ‖Complex.exp (-k * t)‖ ≤ ‖Complex.exp (-k * x)‖ := by
  simp only [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_exp]
  linarith [mul_nonneg hkr (sub_nonneg.mpr hxt.le)]

private lemma norm_exponential_kernel_le {k : ℂ} (hk : k ≠ 0) (hkr : 0 ≤ k.re)
    {x t : ℝ} (hxt : x < t) :
    let E : ℝ → ℂ := fun y => Complex.exp (-k * y)
    ‖(1 - E t ^ 2 / E x ^ 2) / (2 * k)‖ ≤ ‖k‖⁻¹ := by
  intro E
  have hex : E x ≠ 0 := Complex.exp_ne_zero _
  rw [norm_div, norm_mul, norm_ofNat]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  apply (div_le_iff₀ (mul_pos (by norm_num) hn)).2
  have hrs : ‖E t ^ 2 / E x ^ 2‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pow_ne_zero _ hex)), norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_neg_mul_le hkr hxt) _
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖E t ^ 2 / E x ^ 2‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith
    _ = _ := by field_simp

/-- The exponentially normalized recessive or oscillatory solution of the reduced equation. -/
private lemma exists_recessive {start : ℝ} {k : ℂ} (hk : k ≠ 0) (hkr : 0 ≤ k.re)
    {g : ℝ → ℂ} (hgc : ContinuousOn g (Ioi start))
    (hgi : ∀ c : ℝ, start < c → IntegrableOn (fun t => ‖g t‖) (Ioi c) volume) :
    ∃ v v' : ℝ → ℂ, (∀ x > start, HasDerivAt v (v' x) x ∧
      HasDerivAt v' ((k ^ 2 + g x) * v x) x) ∧
      Tendsto (fun x : ℝ => Complex.exp (k * x) * v x) atTop (𝓝 1) := by
  let E : ℝ → ℂ := fun x => Complex.exp (-k * x)
  have he (x : ℝ) : HasDerivAt E (-k * E x) x := by
    simpa [E, mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul (-k) :
      HasDerivAt (fun t : ℝ => -k * (t : ℂ)) (-k * 1) x).cexp)
  have hex (x : ℝ) : E x ≠ 0 := Complex.exp_ne_zero _
  have hc : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 x :=
    fun x => hasDerivAt_const x _
  have hz : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 x :=
    fun x => hasDerivAt_const x _
  obtain ⟨ε, ε', v', h⟩ := LiouvilleGreen.exists_solution_of_approx
    (a := start) (k := k) (κ := ‖k‖⁻¹) (A := fun _ => 1) (A' := fun _ => 0)
    (A'' := fun _ => 0) (P := fun _ => 1) (P' := fun _ => 0) (P'' := fun _ => 0)
    (E := E) (g := g) hk (inv_pos.mpr (norm_pos_iff.mpr hk)) (fun _ _ => one_ne_zero)
    (fun x _ => hc x) (fun x _ => hz x) continuousOn_const hgc (fun x _ => hex x)
    (fun x _ => by simpa using he x) (fun _ _ _ hxt => norm_exp_neg_mul_le hkr hxt)
    (fun _ _ _ hxt => norm_exponential_kernel_le hk hkr hxt) (fun c h => by simpa using hgi c h)
    (fun x _ => hc x) (fun x _ => hz x) continuousOn_const
    (fun c h => by simpa [LiouvilleGreen.approxResidual] using hgi c h)
  refine ⟨fun x => E x * (1 + ε x), v', fun x hx => ?_, ?_⟩
  · exact ⟨by simpa using (h x hx).2.1, by simpa using (h x hx).2.2.1⟩
  · have htail : Tendsto (fun x : ℝ => ∫ t in Ioi x, ‖g t‖) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have ht := ((tendsto_const_nhds (x := ‖k‖⁻¹)).mul htail).mul
      (Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := ‖k‖⁻¹)).mul htail))
    have hn : Tendsto (fun x => ‖ε x‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa [Function.comp_def] using ht)
      filter_upwards [eventually_gt_atTop start] with x hx
      simpa [LiouvilleGreen.approxResidual] using (h x hx).2.2.2.1
    have hr : Tendsto ε atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
    have hlim : Tendsto (fun x => 1 + ε x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hr
    refine hlim.congr fun x => ?_
    symm
    calc
      _ = (Complex.exp (k * (x : ℂ)) * E x) * (1 + ε x) := by ring
      _ = _ := by simp [E, neg_mul, ← Complex.exp_add]

/-- Translation of the weighted primitive into an integral against a fixed decaying
exponential on the positive half-line. -/
private lemma integral_weighted_indicator_eq {b x : ℝ} (hx : b < x) (k : ℂ) (v : ℝ → ℂ) :
    let a : ℝ → ℂ := fun t => ((Complex.exp (k * t) * v t) ^ 2)⁻¹
    let F : ℝ → ℂ := (Ici b).indicator a
    let E : ℝ → ℂ := fun t => Complex.exp (-(2 * k) * t)
    (∫ t in Ioi 0, E t * F (x - t)) = E x * ∫ t in b..x, (v t ^ 2)⁻¹ := by
  intro a F E
  have hi : (fun t => E t * F (x - t)) =
      (Iic (x - b)).indicator (fun t => E t * a (x - t)) := by
    funext t
    by_cases ht : t ≤ x - b
    · have hxt : x - t ∈ Ici b := by simp; linarith
      simp [F, ht, hxt]
    · have hxt : x - t ∉ Ici b := by simp; linarith
      simp [F, ht, hxt]
  rw [hi, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Iic (x - b) ∩ Ioi 0 = Ioc 0 (x - b) :=
    Set.ext fun _ => and_comm
  rw [hset, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.le)]
  calc
    _ = ∫ y in b..x, E (x - y) * a y := by
      convert intervalIntegral.integral_comp_sub_left (fun y => E (x - y) * a y)
        (a := 0) (b := x - b) x using 1 <;> simp
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      change E (x - y) * ((Complex.exp (k * y) * v y) ^ 2)⁻¹ = E x * (v y ^ 2)⁻¹
      rw [mul_pow, mul_inv_rev, ← Complex.exp_nat_mul]
      have hfactor : E (x - y) * (Complex.exp (2 * (k * y)))⁻¹ = E x := by
        simp only [← Complex.exp_neg, E, ← Complex.exp_add]
        push_cast
        ring_nf
      linear_combination ((v y ^ 2)⁻¹) * hfactor

/-- The exponentially weighted primitive of the inverse square of a recessive solution. -/
private lemma tendsto_weighted_primitive {b : ℝ} {k : ℂ} (hk : 0 < k.re)
    {v : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hvc : ContinuousOn v (Ici b)) (hv : ∀ t ≥ b, v t ≠ 0)
    (hb : ∀ t ≥ b, ‖((Complex.exp (k * t) * v t) ^ 2)⁻¹‖ ≤ M)
    (ha : Tendsto (fun t : ℝ => Complex.exp (k * t) * v t) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => Complex.exp (-(2 * k) * x) * ∫ t in b..x, (v t ^ 2)⁻¹)
      atTop (𝓝 (2 * k)⁻¹) := by
  let a : ℝ → ℂ := fun t => ((Complex.exp (k * t) * v t) ^ 2)⁻¹
  let F : ℝ → ℂ := (Ici b).indicator a
  let E : ℝ → ℂ := fun t => Complex.exp (-(2 * k) * t)
  have hc : ContinuousOn a (Ici b) := ((ContinuousOn.mul (by fun_prop) hvc).pow 2).inv₀
    (fun t ht => pow_ne_zero 2 (mul_ne_zero (Complex.exp_ne_zero _) (hv t ht)))
  have hFm : Measurable F := hc.measurable_piecewise continuousOn_const measurableSet_Ici
  have hFa : Tendsto F atTop (𝓝 1) := by
    have hlim : Tendsto a atTop (𝓝 1) := by simpa [a] using (ha.pow 2).inv₀ (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [Ici_mem_atTop b] with t ht using (indicator_of_mem ht a).symm
  have hFn (t : ℝ) : ‖F t‖ ≤ M := by
    by_cases ht : t ∈ Ici b
    · simpa [F, ht, a] using hb t ht
    · simpa [F, ht] using hM
  have hk' : (-(2 * k)).re < 0 := by
    simp [Complex.mul_re]
    linarith
  have hE := integrableOn_exp_mul_complex_Ioi hk' 0
  have hlim : Tendsto (fun x : ℝ => ∫ t in Ioi 0, E t * F (x - t))
      atTop (𝓝 (∫ t in Ioi 0, E t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖E t‖ * M)
      (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      (hE.norm.mul_const _) (Eventually.of_forall fun t => ?_)
    · exact (Measurable.mul (by fun_prop : Measurable E)
        (hFm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hFn _) (norm_nonneg _)
    · simpa [sub_eq_add_neg] using
        (hFa.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).const_mul (E t)
  have hvalue : (∫ t in Ioi 0, E t) = (2 * k)⁻¹ := by
    simpa [E, div_eq_mul_inv] using integral_exp_mul_complex_Ioi hk' 0
  rw [hvalue] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop b] with x hx
  exact integral_weighted_indicator_eq hx k v

/-- The derivative of the integral used in reduction of order. -/
private lemma hasDerivAt_integral_inverseSquare {b x : ℝ} (hx : b < x) {v : ℝ → ℂ}
    (hcc : ContinuousOn (fun t => (v t ^ 2)⁻¹) (Ici b)) :
    HasDerivAt (fun y => ∫ t in b..y, (v t ^ 2)⁻¹) ((v x ^ 2)⁻¹) x := by
  have hi : IntervalIntegrable (fun t => (v t ^ 2)⁻¹) volume b x :=
    (hcc.mono (by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hn := hcc.continuousAt (Ici_mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcc.mono Ioi_subset_Ici_self) x hx) hn

/-- Reduction of order produces the dominant solution when the exponential has positive growth. -/
private lemma exists_dominant {start : ℝ} {k : ℂ} (hk : 0 < k.re) {g : ℝ → ℂ}
    {v v' : ℝ → ℂ} (hv : ∀ x > start, HasDerivAt v (v' x) x ∧
      HasDerivAt v' ((k ^ 2 + g x) * v x) x)
    (ha : Tendsto (fun x : ℝ => Complex.exp (k * x) * v x) atTop (𝓝 1)) :
    ∃ b > start, ∃ w w' : ℝ → ℂ,
      (∀ x > b, HasDerivAt w (w' x) x ∧ HasDerivAt w' ((k ^ 2 + g x) * w x) x) ∧
      Tendsto (fun x : ℝ => Complex.exp (-k * x) * w x) atTop (𝓝 1) := by
  let a : ℝ → ℂ := fun t => Complex.exp (k * t) * v t
  have hn : ∀ᶠ t : ℝ in atTop, a t ≠ 0 := by
    exact ha.eventually_ne one_ne_zero
  have hb : ∀ᶠ t : ℝ in atTop, ‖(a t ^ 2)⁻¹‖ ≤ 2 := by
    have ht : Tendsto (fun t => ‖(a t ^ 2)⁻¹‖) atTop (𝓝 1) := by
      simpa [a] using ((ha.pow 2).inv₀ (by norm_num)).norm
    exact (ht.eventually_lt_const (by norm_num)).mono (fun _ h => h.le)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (hn.and (hb.and (eventually_gt_atTop start)))
  have hb2 := (hb b le_rfl).2.2
  have h0 (x : ℝ) (hx : b ≤ x) : v x ≠ 0 := right_ne_zero_of_mul (hb x hx).1
  let J : ℝ → ℂ := fun x => ∫ t in b..x, (v t ^ 2)⁻¹
  have hvc : ContinuousOn v (Ici b) := fun x hx =>
    (hv x (hb2.trans_le hx)).1.continuousAt.continuousWithinAt
  have hcc : ContinuousOn (fun x => (v x ^ 2)⁻¹) (Ici b) :=
    (hvc.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (h0 x hx))
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
  let w : ℝ → ℂ := fun x => 2 * k * (v x * J x)
  let w' : ℝ → ℂ := fun x => 2 * k * (v' x * J x + (v x)⁻¹)
  refine ⟨b, hb2, w, w', fun x hx => ?_, ?_⟩
  · have h := hv x (hb2.trans hx)
    have hne := h0 x hx.le
    have hJ : HasDerivAt J ((v x ^ 2)⁻¹) x := hasDerivAt_integral_inverseSquare hx hcc
    refine ⟨((h.1.mul hJ).const_mul _).congr_deriv ?_,
      (((h.2.mul hJ).add (h.1.inv hne)).const_mul _).congr_deriv ?_⟩
    · dsimp [w']
      field_simp
    · dsimp [w]
      rw [div_eq_mul_inv]
      ring
  · have hw := tendsto_weighted_primitive hk (M := 2) (by norm_num)
      hvc h0 (fun x hx => (hb x hx).2.1) ha
    have h := ((ha.mul hw).const_mul (2 * k))
    have hval : 2 * k * (1 * (2 * k)⁻¹) = 1 := by field_simp
    rw [hval] at h
    refine h.congr fun x => ?_
    have he : Complex.exp (k * (x : ℂ)) * Complex.exp (-(2 * k) * x) =
        Complex.exp (-k * x) := by rw [← Complex.exp_add]; congr 1; ring
    change 2 * k * ((Complex.exp (k * x) * v x) * (Complex.exp (-(2 * k) * x) * J x)) =
      Complex.exp (-k * x) * w x
    rw [← he]
    dsimp [w]
    ring

/-- **Exponential normalization at infinity.** If the perturbation `g` is continuous
on `(a, ∞)` and its norm is integrable on each smaller right half-line, the equation
`v'' = (k² + g) v` has a solution on a right half-line with `exp (k x) v(x) → 1`.
The construction uses the Liouville–Green integral equation for `0 ≤ re k` and
reduction of order for `re k < 0`. -/
theorem exists_solution_tendsto_exp_mul {a : ℝ} {k : ℂ} (hk : k ≠ 0) {g : ℝ → ℂ}
    (hgc : ContinuousOn g (Ioi a))
    (hgi : ∀ c : ℝ, a < c → IntegrableOn (fun t => ‖g t‖) (Ioi c) volume) :
    ∃ b ≥ a, ∃ v v' : ℝ → ℂ, (∀ x > b, HasDerivAt v (v' x) x ∧
      HasDerivAt v' ((k ^ 2 + g x) * v x) x) ∧
      Tendsto (fun x : ℝ => Complex.exp (k * x) * v x) atTop (𝓝 1) := by
  rcases le_or_gt 0 k.re with hkr | hkr
  · exact ⟨a, le_rfl, exists_recessive hk hkr hgc hgi⟩
  have hneg : 0 < (-k).re := by simpa using hkr
  obtain ⟨v, v', hv, ha⟩ := exists_recessive (neg_ne_zero.mpr hk) hneg.le hgc hgi
  obtain ⟨b, hb, w, w', hw, hwlim⟩ := exists_dominant hneg hv ha
  exact ⟨b, hb.le, w, w', by simpa using hw, by simpa using hwlim⟩

end ODE
