/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.TurningPointCoordinates

import DLMFMathlib.Analysis.ODE.SturmLiouvilleReality
import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-turning-point bound states and transmission

Olver, *Asymptotics and Special Functions*, Chapter 13, §§8 and 10,
pp. 494–497 and 501–503.
The hypotheses concern actual coefficients, action integrals and Airy control
variations. Scattering coefficients are characterized by value and derivative
limits, rather than assuming a connection formula. The imaginary Sturm–Liouville flux
is constant for real perturbations; its two endpoint limits give exact transmission and
reflection conservation.
-/

@[expose] public noncomputable section
open Filter Set MeasureTheory Asymptotics Complex
open scoped Topology ComplexConjugate
namespace ODE.TwoTurningPoints

/-- The signed two-turning-point potential. Olver, Chapter 13, §8. -/
def potential (F : ℝ → ℝ) (a b x : ℝ) : ℝ := (x - a) * (x - b) * F x

/-- The positive action measured from the right turning point. -/
def rightAction (F : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∫ t in b..x, Real.sqrt (potential F a b t)

/-- The positive action measured to the left turning point. -/
def leftAction (F : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∫ t in x..a, Real.sqrt (potential F a b t)

/-- The positive barrier action between the two turning points. -/
def barrierAction (F : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-potential F a b t)

/-- The computed control density for a positively oriented simple turning root. -/
def controlDensity (H : ℝ → ℝ) (g : ℝ → ℂ) (r x : ℝ) : ℝ :=
  ‖ODE.RealTurningPoint.perturbation H g r x‖ /
    Real.sqrt |ODE.RealTurningPoint.coordinate H r x| *
      Real.sqrt (ODE.RealTurningPoint.scale H r x)

/-- The coefficient, endpoint and control-variation hypotheses for two simple
turning points. Olver, Chapter 13, §§8 and 10. The left half-line is reflected
so that both controls use the positive orientation at their turning root. -/
structure IsProblem (F : ℝ → ℝ) (g : ℝ → ℂ) (a b : ℝ) : Prop where
  ordered : a < b
  factor_regular : ContDiff ℝ 2 F
  factor_positive : ∀ x : ℝ, 0 < F x
  perturbation_continuous : Continuous g
  right_action : Tendsto (rightAction F a b) atTop atTop
  left_action : Tendsto (leftAction F a b) atBot atTop
  right_control : IntegrableOn
    (controlDensity (fun x => (x - a) * F x) g b) (Ioi ((a + b) / 2))
  left_control : IntegrableOn
    (controlDensity (fun x => (x + b) * F (-x)) (fun x => g (-x)) (-a))
      (Ioi (-(a + b) / 2))

/-- A nonzero solution recessive relative to the growing comparison at both ends.
This definition remains meaningful when the recessive solution does not tend to
zero as a function. Olver, Chapter 13, §8. -/
def IsTwoEndRecessive (F : ℝ → ℝ) (g : ℝ → ℂ) (a b u : ℝ) : Prop :=
  ∃ w : ℝ → ℂ, ContDiff ℝ 2 w ∧ w ≠ 0 ∧
    (∀ x : ℝ, deriv (deriv w) x = (u ^ 2 * potential F a b x + g x) * w x) ∧
    w =o[atTop] (fun x : ℝ =>
      ((potential F a b x ^ (-1 / 4 : ℝ)) * Real.exp (u * rightAction F a b x) : ℝ)) ∧
    w =o[atBot] (fun x : ℝ =>
      ((potential F a b x ^ (-1 / 4 : ℝ)) * Real.exp (u * leftAction F a b x) : ℝ))

/-- The defining characterization of `IsTwoEndRecessive`. -/
theorem isTwoEndRecessive_iff (F : ℝ → ℝ) (g : ℝ → ℂ) (a b u : ℝ) :
    IsTwoEndRecessive F g a b u ↔
      ∃ w : ℝ → ℂ, ContDiff ℝ 2 w ∧ w ≠ 0 ∧
      (∀ x : ℝ, deriv (deriv w) x = (u ^ 2 * potential F a b x + g x) * w x) ∧
      w =o[atTop] (fun x : ℝ =>
        ((potential F a b x ^ (-1 / 4 : ℝ)) * Real.exp (u * rightAction F a b x) : ℝ)) ∧
      w =o[atBot] (fun x : ℝ =>
        ((potential F a b x ^ (-1 / 4 : ℝ)) * Real.exp (u * leftAction F a b x) : ℝ)) := by
  unfold IsTwoEndRecessive; exact Iff.rfl

/-- The incoming, reflected and transmitted asymptotic data of an actual
classical solution, with unit outgoing amplitude on the right. Derivatives are
taken after removing the Liouville amplitude. Olver, Chapter 13, §10. -/
def IsScatteringState (F : ℝ → ℝ) (g : ℝ → ℂ) (a b u : ℝ)
    (y : ℝ → ℂ) (A B : ℂ) : Prop :=
  ContDiff ℝ 2 y ∧
    (∀ x : ℝ, deriv (deriv y) x = (-u ^ 2 * potential F a b x + g x) * y x) ∧
    Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y x -
      Complex.exp (Complex.I * u * rightAction F a b x)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      deriv (fun t => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y t) x /
        Real.sqrt (potential F a b x) -
          Complex.I * u * Complex.exp (Complex.I * u * rightAction F a b x))
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y x -
      (A * Complex.exp (-Complex.I * u * leftAction F a b x) +
        B * Complex.exp (Complex.I * u * leftAction F a b x))) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      deriv (fun t => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y t) x /
        Real.sqrt (potential F a b x) - Complex.I * u *
          (A * Complex.exp (-Complex.I * u * leftAction F a b x) -
            B * Complex.exp (Complex.I * u * leftAction F a b x))) atBot (𝓝 0)

/-- The defining characterization of `IsScatteringState`. -/
theorem isScatteringState_iff (F : ℝ → ℝ) (g : ℝ → ℂ) (a b u : ℝ) (y : ℝ → ℂ) (A B : ℂ) :
    IsScatteringState F g a b u y A B ↔
      ContDiff ℝ 2 y ∧
      (∀ x : ℝ, deriv (deriv y) x = (-u ^ 2 * potential F a b x + g x) * y x) ∧
      Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y x -
        Complex.exp (Complex.I * u * rightAction F a b x)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ =>
        deriv (fun t => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y t) x /
          Real.sqrt (potential F a b x) -
            Complex.I * u * Complex.exp (Complex.I * u * rightAction F a b x))
        atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => ((potential F a b x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y x -
        (A * Complex.exp (-Complex.I * u * leftAction F a b x) +
          B * Complex.exp (Complex.I * u * leftAction F a b x))) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ =>
        deriv (fun t => ((potential F a b t ^ (1 / 4 : ℝ) : ℝ) : ℂ) * y t) x /
          Real.sqrt (potential F a b x) - Complex.I * u *
            (A * Complex.exp (-Complex.I * u * leftAction F a b x) -
              B * Complex.exp (Complex.I * u * leftAction F a b x))) atBot (𝓝 0) := by
  unfold IsScatteringState; exact Iff.rfl

/-- The defining signed potential. -/
theorem potential_def (F : ℝ → ℝ) (a b x : ℝ) :
    potential F a b x = (x - a) * (x - b) * F x := rfl

/-- The defining right action. -/
theorem rightAction_def (F : ℝ → ℝ) (a b x : ℝ) : rightAction F a b x =
    ∫ t in b..x, Real.sqrt (potential F a b t) := rfl

/-- The defining left action. -/
theorem leftAction_def (F : ℝ → ℝ) (a b x : ℝ) : leftAction F a b x =
    ∫ t in x..a, Real.sqrt (potential F a b t) := rfl

/-- The defining barrier integral. -/
theorem barrierAction_def (F : ℝ → ℝ) (a b : ℝ) : barrierAction F a b =
    ∫ t in a..b, Real.sqrt (-potential F a b t) := rfl

/-- The defining Airy control density. -/
theorem controlDensity_def (H : ℝ → ℝ) (g : ℝ → ℂ) (r x : ℝ) :
    controlDensity H g r x =
      ‖ODE.RealTurningPoint.perturbation H g r x‖ /
        Real.sqrt |ODE.RealTurningPoint.coordinate H r x| *
          Real.sqrt (ODE.RealTurningPoint.scale H r x) := rfl

/-- The barrier action is strictly positive. Olver, Chapter 13, §8. -/
theorem barrierAction_pos {F : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (h : IsProblem F g a b) : 0 < barrierAction F a b := by
  have hF := h.factor_regular.continuous
  have hp : Continuous (potential F a b) := by
    exact ((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).mul hF
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Real.continuous_sqrt.comp hp.neg).intervalIntegrable a b)
    (fun x hx => Real.sqrt_pos.2 (neg_pos.2
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hx.1)
        (sub_neg.2 hx.2)) (h.factor_positive x)))) h.ordered

/-- Each real positive parameter has two canonically normalized recessive
solutions. Their midpoint Wronskian vanishes exactly when one solution is
recessive at both ends. Olver, Chapter 13, §8. -/
theorem exists_recessive_pair {F : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (h : IsProblem F g a b) {u : ℝ} (hu : 0 < u) :
    ∃ R S : ℝ → ℂ, ContDiff ℝ 2 R ∧ ContDiff ℝ 2 S ∧
      (∀ x : ℝ, deriv (deriv R) x =
        (u ^ 2 * potential F a b x + g x) * R x) ∧
      (∀ x : ℝ, deriv (deriv S) x =
        (u ^ 2 * potential F a b x + g x) * S x) ∧
      Tendsto (fun x : ℝ => R x /
        (potential F a b x ^ (-1 / 4 : ℝ) *
          Real.exp (-u * rightAction F a b x) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => S x /
        (potential F a b x ^ (-1 / 4 : ℝ) *
          Real.exp (-u * leftAction F a b x) : ℝ)) atBot (𝓝 1) ∧
      (IsTwoEndRecessive F g a b u ↔
        R ((a + b) / 2) * deriv S ((a + b) / 2) -
          deriv R ((a + b) / 2) * S ((a + b) / 2) = 0) := by
  sorry

/-- The necessary quantization law for the actual two-end recessive boundary
problem, with fixed potential and O(1/n) phase error.
Olver, Chapter 13, §8, (8.05), pp. 494–497. -/
theorem exists_quantization_bound {F : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (h : IsProblem F g a b) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ u : ℝ, U ≤ u →
      IsTwoEndRecessive F g a b u → ∃ n : ℕ, 1 ≤ n ∧
        |u * barrierAction F a b - ((n : ℝ) + 1 / 2) * Real.pi| ≤ C / n := by
  sorry

/-- The physical scattering coefficients have the barrier transmission and
reflection estimates. The theorem constructs the scattering states themselves.
Olver, Chapter 13, §10, (10.05)–(10.06), pp. 501–503. -/
theorem exists_scattering_family {F : ℝ → ℝ} {g : ℝ → ℂ} {a b : ℝ}
    (h : IsProblem F g a b) :
    ∃ y : ℝ → ℝ → ℂ, ∃ A B : ℝ → ℂ, ∃ U : ℝ, 0 < U ∧
      (∀ u : ℝ, U ≤ u → IsScatteringState F g a b u (y u) (A u) (B u) ∧ A u ≠ 0) ∧
      (fun u : ℝ => Real.exp (2 * u * barrierAction F a b) / ‖A u‖ ^ 2 - 1)
        =O[atTop] (fun u : ℝ => u⁻¹) ∧
      (fun u : ℝ => ‖B u‖ ^ 2 / ‖A u‖ ^ 2 - 1)
        =O[atTop] (fun u : ℝ => u⁻¹) := by
  sorry

/-- A real perturbation conserves the exact unit flux, before taking any
large-parameter approximation. In particular T+R=1. Olver, Chapter 13,
§10.2, p. 503. -/
theorem flux_identity {F : ℝ → ℝ} {g : ℝ → ℂ} {a b u : ℝ}
    (h : IsProblem F g a b) (hg : ∀ x : ℝ, (g x).im = 0) (hu : 0 < u)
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
          (h.factor_regular.differentiable (by norm_num) x))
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
      mul_pos (mul_pos (sub_pos.2 (h.ordered.trans hx)) (sub_pos.2 hx))
        (h.factor_positive x)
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
        (sub_neg.2 (hx.trans h.ordered))) (h.factor_positive x)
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

end ODE.TwoTurningPoints
