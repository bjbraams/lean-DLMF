/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ThreeReferenceLiouvilleGreen
public import DLMFMathlib.Analysis.ODE.TwoTurningPoints
import DLMFMathlib.Analysis.ODE.SturmLiouvilleReality
import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact scattering probabilities from three-reference endpoint errors

Olver, *Asymptotics and Special Functions*, Chapter 13, §15.1–15.2,
pp. 513–515. The inputs are the actual canonical
solutions, coefficient branches, unit-phase comparison waves and the explicitly
required vanishing endpoint errors. Connection coefficients and probabilities
are conclusions, and the scattering state uses its actual value and derivative
limits from `ODE.TwoTurningPoints.IsScatteringState`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology Real ComplexConjugate

namespace Complex.ThreeReferenceScattering

/-- The actual right-side relative error against the transmitted comparison wave,
with the common amplitude scale and its unit phase retained. -/
def rightRelativeError (F : ℝ → ℝ) (a b u scale : ℝ) (phase : ℂ)
    (W : ℂ → ℂ) (x : ℝ) : ℂ :=
  W x / ((scale * Real.exp (-u * ODE.TwoTurningPoints.barrierAction F a b) *
    ODE.TwoTurningPoints.potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) * phase *
      exp (I * u * ODE.TwoTurningPoints.rightAction F a b x)) - 1

/-- The defining actual boundary-wave relative error. -/
theorem rightRelativeError_def (F : ℝ → ℝ) (a b u scale : ℝ) (phase : ℂ)
    (W : ℂ → ℂ) (x : ℝ) :
    rightRelativeError F a b u scale phase W x =
      W x / ((scale * Real.exp (-u * ODE.TwoTurningPoints.barrierAction F a b) *
        ODE.TwoTurningPoints.potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) * phase *
          exp (I * u * ODE.TwoTurningPoints.rightAction F a b x)) - 1 := rfl

open ODE.TwoTurningPoints in
/-- The flux identity `‖A‖² - ‖B‖² = 1` of a scattering state, under the regularity and
positivity hypotheses only (the proof of `ODE.TwoTurningPoints.flux_identity` uses no
other field of `ODE.TwoTurningPoints.IsProblem`). Olver, Chapter 13, §10.2, p. 503. -/
theorem flux_identity_of_regular {F : ℝ → ℝ} {g : ℝ → ℂ} {a b u : ℝ}
    (hab : a < b) (hF : ContDiff ℝ 2 F) (hFpos : ∀ x, 0 < F x)
    (hg : ∀ x : ℝ, (g x).im = 0) (hu : 0 < u)
    {y : ℝ → ℂ} {A B : ℂ} (hy : IsScatteringState F g a b u y A B) :
    ‖A‖ ^ 2 - ‖B‖ ^ 2 = 1 ∧ A ≠ 0 ∧
      ‖A‖⁻¹ ^ 2 + ‖B‖ ^ 2 / ‖A‖ ^ 2 = 1 := by
  let J : ℝ → ℝ := fun x => (deriv y x * conj (y x)).im
  have hj (x : ℝ) : HasDerivAt J 0 x := by
    have hq : (((-u ^ 2 * potential F a b x + (g x).re : ℝ) : ℂ) - 0) * y x -
        (((0 : ℝ) / 1 : ℝ) : ℂ) * deriv y x =
        (-u ^ 2 * potential F a b x + g x) * y x := by
      have hgre : ((g x).re : ℂ) = g x := by
        apply Complex.ext <;> simp [hg x]
      simp only [ofReal_add, ofReal_mul, ofReal_neg, ofReal_pow, hgre, sub_zero, zero_div,
        ofReal_zero, zero_mul]
    have hd := ODE.hasDerivWithinAt_sturmLiouville_flux (p := fun _ => 1) (p' := 0)
      (c := 0) (s := univ) (q := -u ^ 2 * potential F a b x + (g x).re)
      (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt
      ((hy.1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
      (by rw [hq]; exact hy.2.1 x ▸
        (hy.1.differentiable_deriv_two x).hasDerivAt.hasDerivWithinAt)
      (by norm_num)
    simpa only [one_mul, ofReal_zero, zero_im, neg_zero, zero_mul] using
      hd.hasDerivAt (Filter.univ_mem)
  have hc (x : ℝ) : J x = J 0 :=
    is_const_of_deriv_eq_zero (fun t => (hj t).differentiableAt)
      (fun t => (hj t).deriv) x 0
  have hprod {l : Filter ℝ} {f g P Q : ℝ → ℂ}
      (hf : Tendsto (fun x => f x - P x) l (𝓝 0))
      (hg : Tendsto (fun x => g x - Q x) l (𝓝 0))
      (hP : IsBoundedUnder (· ≤ ·) l (norm ∘ P))
      (hQ : IsBoundedUnder (· ≤ ·) l (norm ∘ Q)) :
      Tendsto (fun x => f x * conj (g x) - P x * conj (Q x)) l (𝓝 0) := by
    have hg' : Tendsto (fun x => conj (g x) - conj (Q x)) l (𝓝 0) := by
      simpa only [map_sub, map_zero, Complex.star_def] using hg.star
    have hQ' : IsBoundedUnder (· ≤ ·) l (norm ∘ fun x => conj (Q x)) := by
      simpa only [Function.comp_def, Complex.norm_conj] using hQ
    have ht := ((hf.mul hg').add (hf.zero_mul_isBoundedUnder_le hQ')).add
      (Filter.isBoundedUnder_le_mul_tendsto_zero hP hg')
    simp only [mul_zero, add_zero] at ht
    convert ht using 1
    ext x
    ring
  have hunit (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    simp only [Complex.norm_exp, Complex.mul_re, I_re, ofReal_re, I_im, ofReal_im,
      zero_mul, mul_zero, sub_zero, Real.exp_zero]
  have hleft (z w : ℂ) :
      ((I * (u : ℂ) * (z - w)) * conj (z + w)).im =
        u * (‖z‖ ^ 2 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_im,
      Complex.mul_re, sub_re, sub_im, add_re, add_im, I_re, I_im,
      ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  let X : ℝ → ℂ := fun x => (potential F a b x ^ (1 / 4 : ℝ) : ℝ) * y x
  let V : ℝ → ℂ := fun x => deriv X x / (Real.sqrt (potential F a b x) : ℂ)
  have hscaled (x : ℝ) (hp : 0 < potential F a b x) :
      (V x * conj (X x)).im = J x := by
    have hpDiff : DifferentiableAt ℝ (potential F a b) x :=
      (((differentiableAt_id.sub_const a).mul
        (differentiableAt_id.sub_const b)).mul
          (hF.differentiable (by norm_num) x))
    have ha := hpDiff.rpow_const (p := (1 / 4 : ℝ)) (Or.inl hp.ne')
    have hsq : (potential F a b x ^ (1 / 4 : ℝ)) ^ 2 =
        Real.sqrt (potential F a b x) := by
      rw [← Real.rpow_mul_natCast hp.le, Real.sqrt_eq_rpow]
      norm_num
    dsimp only [V, X, J]
    rw [div_mul_eq_mul_div, Complex.div_ofReal_im,
      Complex.im_deriv_mul_conj_ofReal_mul ha (hy.1.differentiable (by norm_num) x), hsq]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hp).ne'
  let R : ℝ → ℂ := fun x => Complex.exp (I * u * rightAction F a b x)
  let L : ℝ → ℂ := fun x => A * Complex.exp (-I * u * leftAction F a b x)
  let T : ℝ → ℂ := fun x => B * Complex.exp (I * u * leftAction F a b x)
  have hR (x : ℝ) : ‖R x‖ = 1 := by
    simpa only [R, ofReal_mul, mul_assoc] using hunit (u * rightAction F a b x)
  have hL (x : ℝ) : ‖L x‖ = ‖A‖ := by
    have he : ‖Complex.exp (-I * u * leftAction F a b x)‖ = 1 := by
      simpa only [ofReal_mul, ofReal_neg, mul_neg, neg_mul, mul_assoc] using
        hunit (-u * leftAction F a b x)
    simp only [L, norm_mul, he, mul_one]
  have hT (x : ℝ) : ‖T x‖ = ‖B‖ := by
    have he : ‖Complex.exp (I * u * leftAction F a b x)‖ = 1 := by
      simpa only [ofReal_mul, mul_assoc] using hunit (u * leftAction F a b x)
    simp only [T, norm_mul, he, mul_one]
  have hrprod := hprod hy.2.2.2.1 hy.2.2.1
    (Filter.isBoundedUnder_of_eventually_le (a := ‖(I : ℂ) * u‖)
      (Filter.Eventually.of_forall (fun x => by
        dsimp only [Function.comp_def]
        rw [norm_mul, hR x, mul_one])))
    (Filter.isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall (fun x => (hR x).le)))
  have hr : Tendsto (fun x => J x - u) atTop (𝓝 0) := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp hrprod
    simp only [Function.comp_def, sub_im, zero_im] at him
    apply him.congr'
    filter_upwards [eventually_gt_atTop b] with x hx
    have hp : 0 < potential F a b x :=
      mul_pos (mul_pos (sub_pos.2 (hab.trans hx)) (sub_pos.2 hx))
        (hFpos x)
    have hri : ((I * u * R x) * conj (R x)).im = u := by
      simpa only [sub_zero, add_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        hR x, one_pow, mul_one] using hleft (R x) 0
    rw [← hscaled x hp]
    dsimp only [V, X, R] at hri ⊢
    rw [hri]
  have hlprod := hprod hy.2.2.2.2.2 hy.2.2.2.2.1
    (Filter.isBoundedUnder_of_eventually_le (a := ‖(I : ℂ) * u‖ * (‖A‖ + ‖B‖))
      (Filter.Eventually.of_forall (fun x => by
        dsimp only [Function.comp_def]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le (L x) (T x)).trans_eq (by rw [hL x, hT x])) (norm_nonneg _))))
    (Filter.isBoundedUnder_of_eventually_le (a := ‖A‖ + ‖B‖)
      (Filter.Eventually.of_forall (fun x =>
        (norm_add_le (L x) (T x)).trans_eq (by rw [hL x, hT x]))))
  have hl : Tendsto (fun x => J x - u * (‖A‖ ^ 2 - ‖B‖ ^ 2)) atBot (𝓝 0) := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp hlprod
    simp only [Function.comp_def, sub_im, zero_im] at him
    apply him.congr'
    filter_upwards [eventually_lt_atBot a] with x hx
    have hp : 0 < potential F a b x :=
      mul_pos (mul_pos_of_neg_of_neg (sub_neg.2 hx)
        (sub_neg.2 (hx.trans hab))) (hFpos x)
    have hli := hleft (L x) (T x)
    rw [hL x, hT x] at hli
    rw [← hscaled x hp]
    dsimp only [V, X, L, T] at hli ⊢
    rw [hli]
  have hrconst : Tendsto (fun _ : ℝ => J 0 - u) atTop (𝓝 0) :=
    hr.congr' (Filter.Eventually.of_forall (fun x => by rw [hc x]))
  have hlconst : Tendsto (fun _ : ℝ => J 0 - u * (‖A‖ ^ 2 - ‖B‖ ^ 2))
      atBot (𝓝 0) :=
    hl.congr' (Filter.Eventually.of_forall (fun x => by rw [hc x]))
  have hrzero : J 0 - u = 0 := tendsto_nhds_unique tendsto_const_nhds hrconst
  have hlzero : J 0 - u * (‖A‖ ^ 2 - ‖B‖ ^ 2) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlconst
  have hn : ‖A‖ ^ 2 - ‖B‖ ^ 2 = 1 := by nlinarith
  have ha : A ≠ 0 := by
    intro ha
    simp only [ha, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub] at hn
    nlinarith [sq_nonneg ‖B‖]
  refine ⟨hn, ha, ?_⟩
  field_simp [norm_ne_zero_iff.2 ha]
  nlinarith


section Helpers

open ODE.TwoTurningPoints

variable {F : ℝ → ℝ} {a b : ℝ}

/-- The two-turning-point potential is positive to the left of both turning points. -/
theorem potential_pos_of_lt (hab : a < b) (hFpos : ∀ x, 0 < F x) {x : ℝ} (hx : x < a) :
    0 < potential F a b x :=
  mul_pos (mul_pos_of_neg_of_neg (sub_neg.2 hx) (sub_neg.2 (hx.trans hab))) (hFpos x)

/-- The two-turning-point potential is positive to the right of both turning points. -/
theorem potential_pos_of_gt (hab : a < b) (hFpos : ∀ x, 0 < F x) {x : ℝ} (hx : b < x) :
    0 < potential F a b x :=
  mul_pos (mul_pos (sub_pos.2 (hab.trans hx)) (sub_pos.2 hx)) (hFpos x)

/-- The potential is continuous. -/
theorem continuous_potential (hF : Continuous F) : Continuous (potential F a b) :=
  ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).mul hF

/-- The right action has derivative `√V`. -/
theorem hasDerivAt_rightAction (hF : Continuous F) (x : ℝ) :
    HasDerivAt (rightAction F a b) (Real.sqrt (potential F a b x)) x :=
  ((Real.continuous_sqrt.comp (continuous_potential hF)).integral_hasStrictDerivAt b x).hasDerivAt

/-- The left action has derivative `-√V`. -/
theorem hasDerivAt_leftAction (hF : Continuous F) (x : ℝ) :
    HasDerivAt (leftAction F a b) (-Real.sqrt (potential F a b x)) x := by
  have h := ((Real.continuous_sqrt.comp (continuous_potential (a := a) (b := b) hF)
    ).integral_hasStrictDerivAt a x).hasDerivAt.neg
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [leftAction_def, intervalIntegral.integral_symm a t]
  rfl

/-- An exponential of a purely imaginary number has modulus one. -/
theorem norm_exp_eq_one_of_re {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [norm_exp, hz, Real.exp_zero]

/-- Derivative of `c exp Θ (1 + E)`, where the target agrees with this form near `x`. -/
theorem hasDerivAt_of_eventuallyEq_mul_exp {f Θ E : ℝ → ℂ} {Θ' E' c : ℂ} {x : ℝ}
    (hf : f =ᶠ[𝓝 x] fun t => c * exp (Θ t) * (1 + E t)) (hΘ : HasDerivAt Θ Θ' x)
    (hE : HasDerivAt E E' x) :
    HasDerivAt f (c * exp (Θ x) * (Θ' * (1 + E x) + E')) x := by
  have h := ((hΘ.cexp.const_mul c).mul ((hasDerivAt_const x (1 : ℂ)).add hE))
  refine (h.congr_of_eventuallyEq hf).congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- The potential is differentiable. -/
theorem differentiable_potential (hF : ContDiff ℝ 2 F) : Differentiable ℝ (potential F a b) :=
  ((differentiable_id.sub_const a).mul (differentiable_id.sub_const b)).mul
    (hF.differentiable (by norm_num))

/-- Value and derivative limits of `z = c exp Θ (1 + E)` against the comparison wave
`c exp Θ`, when `Θ' = I u √V` and the errors are negligible. -/
theorem tendsto_of_eq_mul_exp {l : Filter ℝ} {z E Θ : ℝ → ℂ} {V : ℝ → ℝ} {c : ℂ} {u : ℝ}
    (hid : ∀ᶠ x in l, z =ᶠ[𝓝 x] fun t => c * exp (Θ t) * (1 + E t))
    (hΘ : ∀ᶠ x in l, HasDerivAt Θ (I * u * Real.sqrt (V x)) x ∧ ‖exp (Θ x)‖ = 1 ∧
      0 < V x ∧ DifferentiableAt ℝ E x)
    (hE : Tendsto E l (𝓝 0)) (hE' : Tendsto (fun x => deriv E x / Real.sqrt (V x)) l (𝓝 0)) :
    Tendsto (fun x => z x - c * exp (Θ x)) l (𝓝 0) ∧
      Tendsto (fun x => deriv z x / Real.sqrt (V x) - I * u * (c * exp (Θ x))) l (𝓝 0) := by
  constructor
  · refine squeeze_zero_norm' ?_ (by simpa using hE.norm.const_mul ‖c‖)
    filter_upwards [hid, hΘ] with x hx hx'
    rw [hx.eq_of_nhds, show c * exp (Θ x) * (1 + E x) - c * exp (Θ x) =
      c * exp (Θ x) * E x by ring, norm_mul, norm_mul, hx'.2.1, mul_one]
  · refine squeeze_zero_norm' ?_ (by simpa using
      ((hE.norm.const_mul (‖c‖ * |u|)).add (hE'.norm.const_mul ‖c‖)))
    filter_upwards [hid, hΘ] with x hx hx'
    obtain ⟨hd, hn, hV, hEd⟩ := hx'
    rw [(hasDerivAt_of_eventuallyEq_mul_exp hx hd hEd.hasDerivAt).deriv]
    have hs : (Real.sqrt (V x) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV).ne'
    have he : c * exp (Θ x) * (I * u * Real.sqrt (V x) * (1 + E x) + deriv E x) /
        Real.sqrt (V x) - I * u * (c * exp (Θ x)) =
        c * exp (Θ x) * (I * u * E x + deriv E x / Real.sqrt (V x)) := by
      field_simp
      ring
    rw [he, norm_mul, norm_mul, hn, mul_one]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans_eq ?_
    simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_inv,
      div_eq_mul_inv]
    ring

/-- Removing the Liouville amplitude from the normalized transmitted solution gives the
transmitted wave times one plus the right relative error. -/
theorem rpow_mul_eq_right (hab : a < b) (hFpos : ∀ x, 0 < F x) {u scale : ℝ}
    {phase : ℂ} (hphase : phase ≠ 0) (W : ℂ → ℂ) {x : ℝ} (hx : b < x) :
    ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.exp (u * barrierAction F a b) : ℂ) / (scale * phase) * W x) =
      1 * exp (I * u * rightAction F a b x) * (1 + rightRelativeError F a b u scale phase W x) := by
  have hp := potential_pos_of_gt hab hFpos hx
  have h4 : potential F a b x ^ (1 / 4 : ℝ) * potential F a b x ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hp]; norm_num
  have he : Real.exp (u * barrierAction F a b) * Real.exp (-u * barrierAction F a b) = 1 := by
    rw [← Real.exp_add]; simp
  have hKeq : scale * Real.exp (-u * barrierAction F a b) * potential F a b x ^ (-(1 : ℝ) / 4) =
      scale / (potential F a b x ^ (1 / 4 : ℝ) * Real.exp (u * barrierAction F a b)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination scale * (Real.exp (u * barrierAction F a b) *
      Real.exp (-u * barrierAction F a b)) * h4 + scale * he
  rw [rightRelativeError_def, add_sub_cancel, hKeq]
  have : (0 : ℝ) < potential F a b x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp _
  push_cast
  field_simp

/-- The right relative error is differentiable to the right of both turning points. -/
theorem differentiableAt_rightRelativeError (hab : a < b) (hF : ContDiff ℝ 2 F)
    (hFpos : ∀ x, 0 < F x) {u scale : ℝ} (hscale : 0 < scale) {phase : ℂ} (hphase : phase ≠ 0)
    {W : ℂ → ℂ} (hW : Differentiable ℝ (fun x : ℝ => W x)) {x : ℝ} (hx : b < x) :
    DifferentiableAt ℝ (rightRelativeError F a b u scale phase W) x := by
  have hp := potential_pos_of_gt hab hFpos hx
  have hq : DifferentiableAt ℝ (fun t => scale * Real.exp (-u * barrierAction F a b) *
      potential F a b t ^ (-(1 : ℝ) / 4)) x :=
    ((differentiable_potential hF x).rpow_const (Or.inl hp.ne')).const_mul _
  have hne : ((scale * Real.exp (-u * barrierAction F a b) *
      potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * phase *
        exp (I * u * rightAction F a b x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) hphase) (exp_ne_zero _)
  exact ((hW x).div ((hq.hasDerivAt.ofReal_comp.differentiableAt.mul_const phase).mul
    (((hasDerivAt_rightAction hF.continuous x).ofReal_comp.const_mul (I * u)).cexp
      ).differentiableAt) hne).sub_const 1

/-- The right-hand asymptotic conditions of a scattering state for the normalized
transmitted solution. -/
theorem tendsto_right_of_rightRelativeError (hab : a < b) (hF : ContDiff ℝ 2 F)
    (hFpos : ∀ x, 0 < F x) {u scale : ℝ} (hscale : 0 < scale) {phase : ℂ} (hphase : phase ≠ 0)
    {W : ℂ → ℂ} (hW : Differentiable ℝ (fun x : ℝ => W x))
    (hzero : Tendsto (rightRelativeError F a b u scale phase W) atTop (𝓝 0))
    (hderiv : Tendsto (fun x : ℝ => deriv (rightRelativeError F a b u scale phase W) x /
      Real.sqrt (potential F a b x)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.exp (u * barrierAction F a b) : ℂ) / (scale * phase) * W x) -
        exp (I * u * rightAction F a b x)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => deriv (fun t : ℝ => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.exp (u * barrierAction F a b) : ℂ) / (scale * phase) * W t)) x /
        Real.sqrt (potential F a b x) - I * u * exp (I * u * rightAction F a b x))
          atTop (𝓝 0) := by
  have h := tendsto_of_eq_mul_exp (c := 1) (u := u) (Θ := fun t => I * u * rightAction F a b t)
    (z := fun t : ℝ => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      ((Real.exp (u * barrierAction F a b) : ℂ) / (scale * phase) * W t)) ?_ ?_ hzero hderiv
  · simpa only [one_mul] using h
  · filter_upwards [eventually_gt_atTop b] with x hx
    exact eventually_of_mem (Ioi_mem_nhds hx) fun t ht => rpow_mul_eq_right hab hFpos hphase W ht
  · filter_upwards [eventually_gt_atTop b] with x hx
    exact ⟨(hasDerivAt_rightAction hF.continuous x).ofReal_comp.const_mul (I * u),
      norm_exp_eq_one_of_re (by simp), potential_pos_of_gt hab hFpos hx,
      differentiableAt_rightRelativeError hab hF hFpos hscale hphase hW hx⟩

/-- Two-wave version of `tendsto_of_eq_mul_exp`: incident and reflected waves with
`Θ₁' = I u √V`, `Θ₂' = -I u √V` and negligible errors. -/
theorem tendsto_of_eq_mul_exp_add {l : Filter ℝ} {z E₁ E₂ Θ₁ Θ₂ : ℝ → ℂ} {V : ℝ → ℝ}
    {c₁ c₂ : ℂ} {u : ℝ}
    (hid : ∀ᶠ x in l, z =ᶠ[𝓝 x] fun t => c₁ * exp (Θ₁ t) * (1 + E₁ t) +
      c₂ * exp (Θ₂ t) * (1 + E₂ t))
    (hΘ : ∀ᶠ x in l, HasDerivAt Θ₁ (I * u * Real.sqrt (V x)) x ∧
      HasDerivAt Θ₂ (-(I * u * Real.sqrt (V x))) x ∧ ‖exp (Θ₁ x)‖ = 1 ∧ ‖exp (Θ₂ x)‖ = 1 ∧
      0 < V x ∧ DifferentiableAt ℝ E₁ x ∧ DifferentiableAt ℝ E₂ x)
    (hE₁ : Tendsto E₁ l (𝓝 0)) (hE₂ : Tendsto E₂ l (𝓝 0))
    (hE₁' : Tendsto (fun x => deriv E₁ x / Real.sqrt (V x)) l (𝓝 0))
    (hE₂' : Tendsto (fun x => deriv E₂ x / Real.sqrt (V x)) l (𝓝 0)) :
    Tendsto (fun x => z x - (c₁ * exp (Θ₁ x) + c₂ * exp (Θ₂ x))) l (𝓝 0) ∧
      Tendsto (fun x => deriv z x / Real.sqrt (V x) -
        I * u * (c₁ * exp (Θ₁ x) - c₂ * exp (Θ₂ x))) l (𝓝 0) := by
  constructor
  · have hb := (hE₁.norm.const_mul ‖c₁‖).add (hE₂.norm.const_mul ‖c₂‖)
    refine squeeze_zero_norm' ?_ (by simpa using hb)
    filter_upwards [hid, hΘ] with x hx hx'
    rw [hx.eq_of_nhds, show c₁ * exp (Θ₁ x) * (1 + E₁ x) + c₂ * exp (Θ₂ x) * (1 + E₂ x) -
      (c₁ * exp (Θ₁ x) + c₂ * exp (Θ₂ x)) =
        c₁ * exp (Θ₁ x) * E₁ x + c₂ * exp (Θ₂ x) * E₂ x by ring]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hx'.2.2.1, hx'.2.2.2.1, mul_one, mul_one]
  · refine squeeze_zero_norm' ?_ (by simpa using
      (((hE₁.norm.const_mul (‖c₁‖ * |u|)).add (hE₁'.norm.const_mul ‖c₁‖)).add
        ((hE₂.norm.const_mul (‖c₂‖ * |u|)).add (hE₂'.norm.const_mul ‖c₂‖))))
    filter_upwards [hid, hΘ] with x hx hx'
    obtain ⟨hd₁, hd₂, hn₁, hn₂, hV, hE₁d, hE₂d⟩ := hx'
    have h₁ := hasDerivAt_of_eventuallyEq_mul_exp (f := fun t => c₁ * exp (Θ₁ t) * (1 + E₁ t))
      EventuallyEq.rfl hd₁ hE₁d.hasDerivAt
    have h₂ := hasDerivAt_of_eventuallyEq_mul_exp (f := fun t => c₂ * exp (Θ₂ t) * (1 + E₂ t))
      EventuallyEq.rfl hd₂ hE₂d.hasDerivAt
    rw [((h₁.add h₂).congr_of_eventuallyEq hx).deriv]
    have hs : (Real.sqrt (V x) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV).ne'
    have he : (c₁ * exp (Θ₁ x) * (I * u * Real.sqrt (V x) * (1 + E₁ x) + deriv E₁ x) +
        c₂ * exp (Θ₂ x) * (-(I * u * Real.sqrt (V x)) * (1 + E₂ x) + deriv E₂ x)) /
          Real.sqrt (V x) - I * u * (c₁ * exp (Θ₁ x) - c₂ * exp (Θ₂ x)) =
        c₁ * exp (Θ₁ x) * (I * u * E₁ x + deriv E₁ x / Real.sqrt (V x)) +
          c₂ * exp (Θ₂ x) * (-(I * u * E₂ x) + deriv E₂ x / Real.sqrt (V x)) := by
      field_simp
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hn₁, norm_mul, norm_mul, hn₂, mul_one, mul_one]
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))).trans_eq ?_
    simp only [norm_neg, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_inv,
      div_eq_mul_inv]
    ring

/-- `exp (-2πi/3) = -exp (πi/3)`. -/
theorem exp_neg_two_pi_div_three : exp (-2 * π * I / 3) = -exp (π * I / 3) := by
  rw [show (-2 * π * I / 3 : ℂ) = π * I / 3 - π * I by ring, exp_sub, exp_pi_mul_I]; ring

/-- `exp (2πi/3) = -exp (-πi/3)`. -/
theorem exp_two_pi_div_three : exp (2 * π * I / 3) = -exp (-π * I / 3) := by
  rw [show (2 * π * I / 3 : ℂ) = -π * I / 3 + π * I by ring, exp_add, exp_pi_mul_I]; ring

/-- The algebra of the left-hand connection: the cyclic identity with `δ₁₂ = 0`
expresses the normalized transmitted solution through the incident and reflected waves. -/
theorem left_connection_algebra {p scale e lam u : ℝ} (hp : 0 < p) (hscale : 0 < scale)
    {iph rph tph δ₂ δ₃ w₀ w₁ w₂ E₁ E₂ : ℂ} (htph : tph ≠ 0)
    (hcyc : w₀ + exp (-2 * π * I / 3) * (1 + δ₃) * w₁ + exp (2 * π * I / 3) * (1 + δ₂) * w₂ = 0)
    (h₁ : w₁ = ((scale * p ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * iph * exp (-I * u * lam) * (1 + E₁))
    (h₂ : w₂ = ((scale * p ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * rph * exp (I * u * lam) * (1 + E₂)) :
    ((p ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((e : ℂ) / (scale * tph) * w₀) =
      (e : ℂ) * exp (π * I / 3) * (1 + δ₃) * iph / tph * exp (-I * u * lam) * (1 + E₁) +
        (e : ℂ) * exp (-π * I / 3) * (1 + δ₂) * rph / tph * exp (I * u * lam) * (1 + E₂) := by
  have h4 : ((p ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((p ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add hp]; norm_num
  rw [exp_neg_two_pi_div_three, exp_two_pi_div_three] at hcyc
  have hw : w₀ = exp (π * I / 3) * (1 + δ₃) * w₁ + exp (-π * I / 3) * (1 + δ₂) * w₂ := by
    linear_combination hcyc
  have hs : (scale : ℂ) ≠ 0 := ofReal_ne_zero.mpr hscale.ne'
  rw [hw, h₁, h₂, ofReal_mul]
  generalize ((p ^ (1 / 4 : ℝ) : ℝ) : ℂ) = P at h4 ⊢
  generalize ((p ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) = Q at h4 ⊢
  generalize exp (-I * u * lam) = X
  generalize exp (I * u * lam) = Y
  generalize exp (π * I / 3) = e₁
  generalize exp (-π * I / 3) = e₂
  field_simp
  linear_combination (e : ℂ) * (e₁ * (1 + δ₃) * iph * X * (1 + E₁) +
    e₂ * (1 + δ₂) * rph * Y * (1 + E₂)) * h4

/-- The source amplitude of a branch is nonzero on its branch domain. -/
theorem sourceAmplitude_ne_zero {v : ℂ} (D : ThreeReferenceLiouvilleGreen.Data v) {j : Fin 3}
    {z : ℂ} (hz : z ∈ D.branchDomain j) : D.sourceAmplitude j z ≠ 0 := by
  refine mul_ne_zero (D.multiplier_ne_zero j) fun h => ?_
  have := (D.branchData j).amplitude_fourth_mul z hz
  simp [h] at this

/-- A solution equals its source form times one plus its relative error on its branch. -/
theorem eq_mul_one_add_relativeError (D : ThreeReferenceLiouvilleGreen.Data 1)
    (W : Fin 3 → ℂ → ℂ) {j : Fin 3} {z : ℂ} (hz : z ∈ D.branchDomain j) :
    W j z = D.sourceAmplitude j z * exp (-D.phase j z) * (1 + D.relativeError W j z) := by
  rw [ThreeReferenceLiouvilleGreen.Data.relativeError_def, add_sub_cancel, neg_one_mul,
    mul_div_cancel₀]
  exact mul_ne_zero (sourceAmplitude_ne_zero D hz) (exp_ne_zero _)

/-- On the real axis inside a branch domain, the relative error of a solution analytic on
the domain is real-differentiable, with its complex derivative. -/
theorem hasDerivAt_relativeError_ofReal (D : ThreeReferenceLiouvilleGreen.Data 1)
    {W : Fin 3 → ℂ → ℂ} {j : Fin 3} (hW : AnalyticOnNhd ℂ (W j) D.domain) {x : ℝ}
    (hx : (x : ℂ) ∈ D.branchDomain j) :
    HasDerivAt (fun t : ℝ => D.relativeError W j t) (deriv (D.relativeError W j) x) x := by
  have hsA : DifferentiableAt ℂ (D.sourceAmplitude j) x :=
    DifferentiableAt.const_mul ((D.branchData j).analytic_amplitude _ hx).differentiableAt _
  have hph : DifferentiableAt ℂ (fun z => exp (-1 * D.phase j z)) x :=
    (DifferentiableAt.const_mul ((D.branchData j).analytic_phase _ hx).differentiableAt _).cexp
  have hd : DifferentiableAt ℂ (D.relativeError W j) x :=
    ((hW _ (D.branchDomain_subset j hx).1).differentiableAt.div (hsA.mul hph)
      (mul_ne_zero (sourceAmplitude_ne_zero D hx) (exp_ne_zero _))).sub_const 1
  exact hd.hasDerivAt.comp_ofReal

/-- On the left of the turning points, the normalized derivative of a relative error is
controlled by the amplitude-squared derivative, since `|amplitude|² u √V = 1` there. -/
theorem tendsto_deriv_div_sqrt_of_amplitude (hab : a < b) (hFpos : ∀ x, 0 < F x) {u : ℝ}
    (hu : 0 < u) (D : ThreeReferenceLiouvilleGreen.Data 1) {W : Fin 3 → ℂ → ℂ} {j : Fin 3}
    (hW : AnalyticOnNhd ℂ (W j) D.domain)
    (hcoefficient : ∀ x : ℝ, x < a → D.coefficient x = -(u : ℂ) ^ 2 * potential F a b x)
    (hmem : ∀ x : ℝ, x < a → (x : ℂ) ∈ D.branchDomain j)
    (h : Tendsto (fun x : ℝ => D.amplitude j x ^ 2 * deriv (D.relativeError W j) x) atBot
      (𝓝 0)) :
    Tendsto (fun x : ℝ => deriv (fun t : ℝ => D.relativeError W j t) x /
      Real.sqrt (potential F a b x)) atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using h.norm.const_mul u)
  filter_upwards [eventually_lt_atBot a] with x hx
  have hp := potential_pos_of_lt hab hFpos hx
  have h4 := congrArg norm ((D.branchData j).amplitude_fourth_mul _ (hmem x hx))
  rw [norm_mul, norm_pow, hcoefficient x hx, norm_mul, norm_neg, norm_pow, norm_real,
    norm_real, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hp.le, norm_one] at h4
  have hs := Real.sq_sqrt hp.le
  have hsp := Real.sqrt_pos.mpr hp
  have hA : ‖D.amplitude j x‖ ^ 2 * (u * Real.sqrt (potential F a b x)) = 1 := by
    have h0 : 0 ≤ ‖D.amplitude j x‖ ^ 2 * (u * Real.sqrt (potential F a b x)) := by positivity
    refine (pow_eq_one_iff_of_nonneg h0 two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, hs, ← pow_mul]
    linear_combination h4
  rw [(hasDerivAt_relativeError_ofReal D hW (hmem x hx)).deriv, norm_div, norm_real,
    Real.norm_of_nonneg hsp.le, div_le_iff₀ hsp]
  exact le_of_eq (by linear_combination -‖deriv (D.relativeError W j) x‖ * hA)

/-- The left-hand asymptotic conditions of a scattering state, from the cyclic identity
with `δ₁₂ = 0`, the incident and reflected source waves and their vanishing errors. -/
theorem tendsto_left_of_cyclic (hab : a < b) (hF : ContDiff ℝ 2 F) (hFpos : ∀ x, 0 < F x)
    {u scale : ℝ} (hu : 0 < u) (hscale : 0 < scale) {D : ThreeReferenceLiouvilleGreen.Data 1}
    {W : Fin 3 → ℂ → ℂ} (hW : ∀ j, AnalyticOnNhd ℂ (W j) D.domain)
    (hcoefficient : ∀ x : ℝ, x < a → D.coefficient x = -(u : ℂ) ^ 2 * potential F a b x)
    {iph rph tph δ₂ δ₃ : ℂ} (htph : tph ≠ 0)
    (hcyc : ∀ x : ℝ, x < a → W 0 x + exp (-2 * π * I / 3) * (1 + δ₃) * W 1 x +
      exp (2 * π * I / 3) * (1 + δ₂) * W 2 x = 0)
    (hleft : ∀ x : ℝ, x < a → (x : ℂ) ∈ D.branchDomain 1 ∩ D.branchDomain 2 ∧
      D.sourceAmplitude 1 x * exp (-D.phase 1 x) =
        (scale * potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) * iph *
          exp (-I * u * leftAction F a b x) ∧
      D.sourceAmplitude 2 x * exp (-D.phase 2 x) =
        (scale * potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) * rph *
          exp (I * u * leftAction F a b x))
    (hleftzero : ∀ j ∈ ({1, 2} : Set (Fin 3)),
      Tendsto (fun x : ℝ => D.relativeError W j x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ => D.amplitude j x ^ 2 * deriv (D.relativeError W j) x) atBot (𝓝 0)) :
    let y := fun x : ℝ => (Real.exp (u * barrierAction F a b) : ℂ) / (scale * tph) * W 0 x
    let A := (Real.exp (u * barrierAction F a b) : ℂ) * exp (π * I / 3) * (1 + δ₃) * iph / tph
    let B := (Real.exp (u * barrierAction F a b) : ℂ) * exp (-π * I / 3) * (1 + δ₂) * rph / tph
    Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y x -
      (A * exp (-I * u * leftAction F a b x) + B * exp (I * u * leftAction F a b x)))
        atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      deriv (fun t => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y t) x /
        Real.sqrt (potential F a b x) - I * u *
          (A * exp (-I * u * leftAction F a b x) - B * exp (I * u * leftAction F a b x)))
      atBot (𝓝 0) := by
  intro y A B
  have hm1 : ∀ x : ℝ, x < a → (x : ℂ) ∈ D.branchDomain 1 := fun x hx => (hleft x hx).1.1
  have hm2 : ∀ x : ℝ, x < a → (x : ℂ) ∈ D.branchDomain 2 := fun x hx => (hleft x hx).1.2
  refine tendsto_of_eq_mul_exp_add (u := u) (V := potential F a b)
    (E₁ := fun t : ℝ => D.relativeError W 1 t) (E₂ := fun t : ℝ => D.relativeError W 2 t)
    (Θ₁ := fun t => -I * u * leftAction F a b t) (Θ₂ := fun t => I * u * leftAction F a b t)
    ?_ ?_ (hleftzero 1 (by simp)).1 (hleftzero 2 (by simp)).1
    (tendsto_deriv_div_sqrt_of_amplitude hab hFpos hu D (hW 1) hcoefficient hm1
      (hleftzero 1 (by simp)).2)
    (tendsto_deriv_div_sqrt_of_amplitude hab hFpos hu D (hW 2) hcoefficient hm2
      (hleftzero 2 (by simp)).2)
  · filter_upwards [eventually_lt_atBot a] with x hx
    refine eventually_of_mem (Iio_mem_nhds hx) fun t ht => ?_
    have h₁ := eq_mul_one_add_relativeError D W (hm1 t ht)
    have h₂ := eq_mul_one_add_relativeError D W (hm2 t ht)
    rw [(hleft t ht).2.1] at h₁
    rw [(hleft t ht).2.2] at h₂
    exact left_connection_algebra (potential_pos_of_lt hab hFpos ht) hscale htph (hcyc t ht)
      h₁ h₂
  · filter_upwards [eventually_lt_atBot a] with x hx
    have hlam := (hasDerivAt_leftAction (a := a) (b := b) hF.continuous x).ofReal_comp
    refine ⟨(hlam.const_mul (-I * u)).congr_deriv (by push_cast; ring),
      (hlam.const_mul (I * u)).congr_deriv (by push_cast; ring),
      norm_exp_eq_one_of_re (by simp), norm_exp_eq_one_of_re (by simp),
      potential_pos_of_lt hab hFpos hx,
      (hasDerivAt_relativeError_ofReal D (hW 1) (hm1 x hx)).differentiableAt,
      (hasDerivAt_relativeError_ofReal D (hW 2) (hm2 x hx)).differentiableAt⟩

end Helpers

/-- Canonical solutions with the source's actual vanishing endpoint errors give both
exact probability quotients. Flux makes the incoming denominator nonzero and gives the
exponentially informative reflection identity. All comparison phases are unit-modulus;
the common positive amplitude scale cancels.
Olver, Chapter 13, (15.02)–(15.10). -/
theorem scattering_probabilities_of_canonical_family
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hFpos : ∀ x, 0 < F x)
    {g : ℝ → ℂ} (hg : Continuous g) (hgreal : ∀ x, (g x).im = 0)
    {a b u scale : ℝ} (hab : a < b) (hu : 0 < u) (hscale : 0 < scale)
    {D : ThreeReferenceLiouvilleGreen.Data 1} {W : Fin 3 → ℂ → ℂ}
    (hW : D.IsCanonicalFamily W)
    (hglobal : ∀ j, ContDiff ℝ 2 (fun x : ℝ => W j x) ∧
      ∀ x : ℝ, deriv (deriv (fun t : ℝ => W j t)) x =
        (-(u : ℂ) ^ 2 * ODE.TwoTurningPoints.potential F a b x + g x) * W j x)
    (hcoefficient : ∀ x : ℝ, x < a →
      D.coefficient x = -(u : ℂ) ^ 2 * ODE.TwoTurningPoints.potential F a b x)
    {incidentPhase reflectedPhase transmittedPhase : ℂ}
    (hphases : ‖incidentPhase‖ = 1 ∧ ‖reflectedPhase‖ = 1 ∧ ‖transmittedPhase‖ = 1)
    (hleft : ∀ x : ℝ, x < a → (x : ℂ) ∈ D.branchDomain 1 ∩ D.branchDomain 2 ∧
      D.sourceAmplitude 1 x * exp (-D.phase 1 x) =
        (scale * ODE.TwoTurningPoints.potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) *
          incidentPhase * exp (-I * u * ODE.TwoTurningPoints.leftAction F a b x) ∧
      D.sourceAmplitude 2 x * exp (-D.phase 2 x) =
        (scale * ODE.TwoTurningPoints.potential F a b x ^ (-(1 : ℝ) / 4) : ℝ) *
          reflectedPhase * exp (I * u * ODE.TwoTurningPoints.leftAction F a b x))
    (hcross : Tendsto (D.relativeError W 1 ∘ D.reference 2) atTop (𝓝 0))
    (hleftzero : ∀ j ∈ ({1, 2} : Set (Fin 3)),
      Tendsto (fun x : ℝ => D.relativeError W j x) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ => D.amplitude j x ^ 2 * deriv (D.relativeError W j) x)
        atBot (𝓝 0))
    (hrightzero : Tendsto (rightRelativeError F a b u scale transmittedPhase (W 0))
      atTop (𝓝 0))
    (hrightderiv : Tendsto (fun x : ℝ =>
      deriv (rightRelativeError F a b u scale transmittedPhase (W 0)) x /
        Real.sqrt (ODE.TwoTurningPoints.potential F a b x)) atTop (𝓝 0)) :
    ∃ δ₂ δ₃ : ℂ,
      Tendsto (D.relativeError W 0 ∘ D.reference 1) atTop (𝓝 δ₂) ∧
      Tendsto (D.relativeError W 0 ∘ D.reference 2) atTop (𝓝 δ₃) ∧
      ‖δ₂‖ ≤ (Real.exp (D.joinVariation 0 1) - 1) / 2 ∧
      ‖δ₃‖ ≤ (Real.exp (D.joinVariation 0 2) - 1) / 2 ∧ 1 + δ₃ ≠ 0 ∧
      let L := ODE.TwoTurningPoints.barrierAction F a b
      let y := fun x : ℝ => (Real.exp (u * L) : ℂ) / (scale * transmittedPhase) * W 0 x
      let A := (Real.exp (u * L) : ℂ) * exp (π * I / 3) *
        (1 + δ₃) * incidentPhase / transmittedPhase
      let B := (Real.exp (u * L) : ℂ) * exp (-π * I / 3) *
        (1 + δ₂) * reflectedPhase / transmittedPhase
      ODE.TwoTurningPoints.IsScatteringState F g a b u y A B ∧ A ≠ 0 ∧
        ‖A‖⁻¹ ^ 2 = Real.exp (-2 * u * L) / ‖1 + δ₃‖ ^ 2 ∧
        ‖B‖ ^ 2 / ‖A‖ ^ 2 = ‖1 + δ₂‖ ^ 2 / ‖1 + δ₃‖ ^ 2 ∧
        ‖A‖⁻¹ ^ 2 + ‖B‖ ^ 2 / ‖A‖ ^ 2 = 1 ∧
        ‖B‖ ^ 2 / ‖A‖ ^ 2 = 1 - Real.exp (-2 * u * L) / ‖1 + δ₃‖ ^ 2 := by
  obtain ⟨δ, hδ, hcyc⟩ := hW.connection_limits
  have h12 : δ 1 2 = 0 := tendsto_nhds_unique (hδ 1 2).2.2.1 hcross
  have htph : transmittedPhase ≠ 0 := norm_ne_zero_iff.mp (by rw [hphases.2.2]; exact one_ne_zero)
  have hcyc' : ∀ x : ℝ, x < a → W 0 x + exp (-2 * π * I / 3) * (1 + δ 0 2) * W 1 x +
      exp (2 * π * I / 3) * (1 + δ 0 1) * W 2 x = 0 := fun x hx => by
    have h := hcyc x (D.branchDomain_subset 1 (hleft x hx).1.1).1
    rwa [h12, (hδ 2 0).1, add_zero, one_mul] at h
  have hWa : ∀ j, AnalyticOnNhd ℂ (W j) D.domain := fun j => (hW j).1
  obtain ⟨hl1, hl2⟩ := tendsto_left_of_cyclic hab hF hFpos hu hscale hWa hcoefficient htph
    hcyc' hleft hleftzero
  obtain ⟨hr1, hr2⟩ := tendsto_right_of_rightRelativeError hab hF hFpos hscale htph
    ((hglobal 0).1.differentiable (by norm_num)) hrightzero hrightderiv
  set L := ODE.TwoTurningPoints.barrierAction F a b
  set A := (Real.exp (u * L) : ℂ) * exp (π * I / 3) * (1 + δ 0 2) * incidentPhase /
    transmittedPhase
  set B := (Real.exp (u * L) : ℂ) * exp (-π * I / 3) * (1 + δ 0 1) * reflectedPhase /
    transmittedPhase
  set y := fun x : ℝ => (Real.exp (u * L) : ℂ) / (scale * transmittedPhase) * W 0 x
  have hS : ODE.TwoTurningPoints.IsScatteringState F g a b u y A B := by
    refine ⟨contDiff_const.mul (hglobal 0).1, fun x => ?_, hr1, hr2, hl1, hl2⟩
    simp only [y, deriv_const_mul_field']
    rw [(hglobal 0).2 x]
    ring
  obtain ⟨-, hA0, hsum⟩ := flux_identity_of_regular hab hF hFpos hgreal hu hS
  have he : ‖(Real.exp (u * L) : ℂ)‖ = Real.exp (u * L) := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnA : ‖A‖ = Real.exp (u * L) * ‖1 + δ 0 2‖ := by
    simp only [A, norm_div, norm_mul, he, hphases.1, hphases.2.2,
      norm_exp_eq_one_of_re (show (π * I / 3).re = 0 by simp)]
    ring
  have hnB : ‖B‖ = Real.exp (u * L) * ‖1 + δ 0 1‖ := by
    simp only [B, norm_div, norm_mul, he, hphases.2.1, hphases.2.2,
      norm_exp_eq_one_of_re (show (-π * I / 3).re = 0 by simp)]
    ring
  have h3 : 1 + δ 0 2 ≠ 0 := fun h => hA0 (by simp [A, h])
  have hexp : Real.exp (-2 * u * L) = (Real.exp (u * L) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hT : ‖A‖⁻¹ ^ 2 = Real.exp (-2 * u * L) / ‖1 + δ 0 2‖ ^ 2 := by
    rw [hnA, hexp]; ring
  have hR : ‖B‖ ^ 2 / ‖A‖ ^ 2 = ‖1 + δ 0 1‖ ^ 2 / ‖1 + δ 0 2‖ ^ 2 := by
    rw [hnA, hnB, mul_pow, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (Real.exp_pos _).ne')
  refine ⟨δ 0 1, δ 0 2, (hδ 0 1).2.2.1, (hδ 0 2).2.2.1,
    by simpa using (hδ 0 1).2.2.2 (by decide), by simpa using (hδ 0 2).2.2.2 (by decide), h3,
    hS, hA0, hT, hR, hsum, by linarith⟩

end Complex.ThreeReferenceScattering
