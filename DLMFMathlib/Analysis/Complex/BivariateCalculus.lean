/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Coordinate derivatives of jointly analytic functions

The coordinate partial derivatives of an analytic function on `ℂ × ℂ` are analytic and
its two mixed partial derivatives agree. The proofs express coordinate derivatives as
evaluations of Fréchet derivatives, then apply symmetry of the second Fréchet derivative.
Joint analyticity from separate analyticity uses TauCeti's Osgood theorem; Cauchy circle
integrals give joint analyticity of divided differences and removable sine quotients.

## Main results

* `Complex.deriv_fst_eq_fderiv`, `Complex.deriv_snd_eq_fderiv`: coordinate derivatives as
  evaluations of the Fréchet derivative.
* `Complex.analyticAt_deriv_fst`, `Complex.analyticAt_deriv_snd`: coordinate partial
  derivatives of jointly analytic functions are jointly analytic.
* `Complex.analyticAt_iteratedDeriv_fst`: iterated first partials of a jointly analytic function.
* `Complex.deriv_snd_deriv_fst_comm`: the mixed partial derivatives commute.
* `Complex.analyticOnNhd_prod_of_continuous_of_differentiable`: joint analyticity from
  continuity and separate differentiability, via TauCeti's Osgood theorem.
* `Complex.analyticOnNhd_dslope_snd`, `Complex.analyticAt_dslope_joint`: joint analyticity of
  divided differences.
* `Complex.analyticOnNhd_div_sin_mul_pi_extension`: joint analyticity across integer orders.
-/

open Filter Set Metric
open scoped Topology Real Classical
public noncomputable section
namespace Complex

/-- A derivative along the first coordinate is evaluation of the Fréchet derivative at `(1, 0)`. -/
lemma deriv_fst_eq_fderiv {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ F (x, y)) :
    deriv (fun z => F (z, y)) x = fderiv ℂ F (x, y) (1, 0) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

/-- A derivative along the second coordinate is evaluation of the Fréchet derivative at `(0, 1)`. -/
lemma deriv_snd_eq_fderiv {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : DifferentiableAt ℂ F (x, y)) :
    deriv (fun z => F (x, z)) y = fderiv ℂ F (x, y) (0, 1) := by
  exact (hF.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

/-- The first coordinate partial derivative of a jointly analytic function is jointly analytic. -/
lemma analyticAt_deriv_fst {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun z => F (z, p.2)) p.1) (x, y) := by
  have hA := ((ContinuousLinearMap.apply ℂ ℂ (1, 0)).analyticAt
    (fderiv ℂ F (x, y))).comp hF.fderiv
  apply hA.congr
  filter_upwards [hF.eventually_analyticAt] with p hp
  rcases p with ⟨u, v⟩
  exact (deriv_fst_eq_fderiv hp.differentiableAt).symm

/-- Iterated partial differentiation in the first coordinate preserves joint analyticity. -/
theorem analyticAt_iteratedDeriv_fst {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) (n : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => iteratedDeriv n (fun u => F (u, p.2)) p.1) (x, y) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero, Prod.eta] using hF
  | succ n ih => simpa only [iteratedDeriv_succ] using analyticAt_deriv_fst ih

/-- The second coordinate partial derivative of a jointly analytic function is jointly analytic. -/
lemma analyticAt_deriv_snd {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun z => F (p.1, z)) p.2) (x, y) := by
  have hA := ((ContinuousLinearMap.apply ℂ ℂ (0, 1)).analyticAt
    (fderiv ℂ F (x, y))).comp hF.fderiv
  apply hA.congr
  filter_upwards [hF.eventually_analyticAt] with p hp
  rcases p with ⟨u, v⟩
  exact (deriv_snd_eq_fderiv hp.differentiableAt).symm

/-- Differentiating first in the second coordinate and then in the first evaluates the Hessian. -/
private lemma mixed_x_y_hessian {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) :
    deriv (fun z => deriv (fun w => F (z, w)) y) x =
      fderiv ℂ (fderiv ℂ F) (x, y) (1, 0) (0, 1) := by
  have he := (show Tendsto (fun z : ℂ => (z, y)) (𝓝 x) (𝓝 (x, y)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hF.eventually_analyticAt
  have heq : (fun z => deriv (fun w => F (z, w)) y) =ᶠ[𝓝 x]
      (fun z => fderiv ℂ F (z, y) (0, 1)) := by
    filter_upwards [he] with z hz using deriv_snd_eq_fderiv hz.differentiableAt
  rw [heq.deriv_eq]
  have hD := hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hE := (ContinuousLinearMap.apply ℂ ℂ (0, 1)).hasFDerivAt.comp_hasDerivAt x hD
  exact hE.deriv

/-- Differentiating first in the first coordinate and then in the second evaluates the Hessian. -/
private lemma mixed_y_x_hessian {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) :
    deriv (fun w => deriv (fun z => F (z, w)) x) y =
      fderiv ℂ (fderiv ℂ F) (x, y) (0, 1) (1, 0) := by
  have he := (show Tendsto (fun w : ℂ => (x, w)) (𝓝 y) (𝓝 (x, y)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hF.eventually_analyticAt
  have heq : (fun w => deriv (fun z => F (z, w)) x) =ᶠ[𝓝 y]
      (fun w => fderiv ℂ F (x, w) (1, 0)) := by
    filter_upwards [he] with w hw using deriv_fst_eq_fderiv hw.differentiableAt
  rw [heq.deriv_eq]
  have hD := hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hE := (ContinuousLinearMap.apply ℂ ℂ (1, 0)).hasFDerivAt.comp_hasDerivAt y hD
  exact hE.deriv

/-- The mixed coordinate partial derivatives of a jointly complex analytic function commute. -/
lemma deriv_snd_deriv_fst_comm {F : ℂ × ℂ → ℂ} {x y : ℂ}
    (hF : AnalyticAt ℂ F (x, y)) :
    deriv (fun w => deriv (fun z => F (z, w)) x) y =
      deriv (fun z => deriv (fun w => F (z, w)) y) x := by
  rw [mixed_y_x_hessian hF, mixed_x_y_hessian hF]
  exact (hF.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top |>.eq _ _

/-- A continuous complex function on a product that is entire in each coordinate is jointly entire.
This is the two-coordinate form of TauCeti's Osgood theorem. -/
theorem analyticOnNhd_prod_of_continuous_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F : ℂ × ℂ → E} (hc : Continuous F)
    (hfst : ∀ y, Differentiable ℂ (fun x => F (x, y)))
    (hsnd : ∀ x, Differentiable ℂ (fun y => F (x, y))) :
    AnalyticOnNhd ℂ F Set.univ := by
  have hc' : Continuous (fun v : Fin 2 → ℂ => F (v 0, v 1)) :=
    hc.comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have hA : AnalyticOnNhd ℂ (fun v : Fin 2 → ℂ => F (v 0, v 1)) Set.univ := by
    refine hc'.continuousOn.analyticOnNhd_of_differentiableAt_update isOpen_univ ?_
    intro v _ i
    fin_cases i
    · simpa using (hfst (v 1)).differentiableAt (x := v 0)
    · simpa using (hsnd (v 0)).differentiableAt (x := v 1)
  intro p _
  simpa only [Function.comp_def, ContinuousLinearEquiv.finTwoArrow_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using
    (hA ((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm p) (mem_univ _)).comp
    ((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.analyticAt p)


/-- A divided difference in the second variable preserves joint analyticity on a product
of an open parameter domain and the complex plane. -/
theorem analyticOnNhd_dslope_snd_of_isOpen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {U : Set V} {F : V × ℂ → ℂ} (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F (U ×ˢ univ)) (c : ℂ) :
    AnalyticOnNhd ℂ (fun p : V × ℂ => dslope (fun z => F (p.1, z)) c p.2) (U ×ˢ univ) := by
  intro p hp
  let R : ℝ := ‖p.2 - c‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hpR : p.2 ∈ ball c R := by simp [R, mem_ball, dist_eq_norm]
  have hA : AnalyticAt ℂ
      (fun q : V × ℂ => (2 * π * I : ℂ)⁻¹ •
        ∮ z in C(c, R), (z - q.2)⁻¹ * ((F (q.1, z) - F (q.1, c)) / (z - c))) p := by
    have hCircle : AnalyticAt ℂ (fun q : V × ℂ =>
        ∮ z in C(c, R), (z - q.2)⁻¹ * ((F (q.1, z) - F (q.1, c)) / (z - c))) p := by
      refine TauCeti.analyticAt_circleIntegral (c := c) (R := R)
        (p₀ := p) (f := fun q : (V × ℂ) × ℂ =>
          (q.2 - q.1.2)⁻¹ * ((F (q.1.1, q.2) - F (q.1.1, c)) / (q.2 - c))) ?_
      intro z hz
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere
        (by simpa [abs_of_pos hR] using hz) hR.ne')
      have hzp : z - p.2 ≠ 0 := by
        intro he
        have heq : z = p.2 := sub_eq_zero.mp he
        subst z
        have hdist : dist p.2 c = R := by simpa [abs_of_pos hR] using mem_sphere.mp hz
        exact (mem_ball.mp hpR).ne hdist
      have h₁ : AnalyticAt ℂ (fun q : (V × ℂ) × ℂ => q.2 - q.1.2) (p, z) :=
        analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)
      have h₂ : AnalyticAt ℂ (fun q : (V × ℂ) × ℂ =>
          F (q.1.1, q.2) - F (q.1.1, c)) (p, z) :=
        ((hF (p.1, z) ⟨hp.1, trivial⟩).comp_of_eq
          ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).fun_sub
        ((hF (p.1, c) ⟨hp.1, trivial⟩).comp_of_eq
          ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const) rfl)
      exact (h₁.inv hzp).fun_mul (h₂.fun_div (analyticAt_snd.fun_sub analyticAt_const) hzc)
    exact hCircle.fun_const_smul
  apply hA.congr
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hpR),
    continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)] with q hq hqU
  have hline : Differentiable ℂ (fun z => F (q.1, z)) :=
    fun z => ((hF (q.1, z) ⟨hqU, trivial⟩).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  rw [dslope_eq_circleIntegral hline c hq, circleIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [deriv_circleMap, smul_eq_mul]

/-- The divided difference of a jointly entire family is jointly entire in its parameter and
its second argument, with the derivative as its value at the base point. -/
theorem analyticOnNhd_dslope_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {F : V × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F univ) (c : ℂ) :
    AnalyticOnNhd ℂ (fun p : V × ℂ => dslope (fun z => F (p.1, z)) c p.2) univ := by
  simpa only [univ_prod_univ] using
    analyticOnNhd_dslope_snd_of_isOpen isOpen_univ
      (by simpa only [univ_prod_univ] using hF) c

/-- A divided difference is jointly analytic near the diagonal, including its derivative value. -/
theorem analyticAt_dslope_joint {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => dslope g p.2 p.1) (c, c) := by
  obtain ⟨R, hR, hA⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  let r := R / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball (by dsimp only [r]; linarith)
  let F (p : ℂ × ℂ) := (2 * π * I : ℂ)⁻¹ •
    ∮ z in C(c, r), (z - p.1)⁻¹ * ((g z - g p.2) / (z - p.2))
  have hF : AnalyticAt ℂ F (c, c) := by
    refine AnalyticAt.fun_const_smul (TauCeti.analyticAt_circleIntegral
      (p₀ := (c, c)) (f := fun q : (ℂ × ℂ) × ℂ => (q.2 - q.1.1)⁻¹ *
        ((g q.2 - g q.1.2) / (q.2 - q.1.2))) ?_)
    intro z hz
    have hz' : z ∈ sphere c r := by simpa only [abs_of_pos hr] using hz
    have hne : z - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hz' hr.ne')
    have hzA : AnalyticAt ℂ g z := hA _ (hsub (sphere_subset_closedBall hz'))
    have hp₁ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) ((c, c), z) :=
      analyticAt_fst.comp analyticAt_fst
    have hp₂ : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) ((c, c), z) :=
      analyticAt_snd.comp analyticAt_fst
    have hz' : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.2) ((c, c), z) := analyticAt_snd
    have hzg : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => g q.2) ((c, c), z) := hzA.comp hz'
    have hpg : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => g q.1.2) ((c, c), z) := hg.comp hp₂
    exact ((hz'.fun_sub hp₁).inv hne).fun_mul
      ((hzg.fun_sub hpg).fun_div (hz'.fun_sub hp₂) hne)
  apply hF.congr
  have hmem : ball c r ∈ 𝓝 c := ball_mem_nhds c hr
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (show ball c r ∈ 𝓝 ((c, c) : ℂ × ℂ).1 from hmem),
    continuous_snd.continuousAt.preimage_mem_nhds
      (show ball c r ∈ 𝓝 ((c, c) : ℂ × ℂ).2 from hmem)] with p hp₁ hp₂
  change p.2 ∈ ball c r at hp₂
  have hd : DifferentiableOn ℂ (dslope g p.2) (closedBall c r) := fun z hz =>
    ((hA z (hsub hz)).dslope p.2).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (dslope g p.2) (ball c r) :=
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
  have hC := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp₁
  rw [← hC]
  apply congrArg ((2 * π * I : ℂ)⁻¹ • ·)
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hne : z ≠ p.2 := by
    intro he
    have h₁ := mem_sphere.mp hz
    have h₂ := mem_ball.mp hp₂
    change dist p.2 c < r at h₂
    rw [he] at h₁
    exact h₂.ne h₁
  simp only [smul_eq_mul, dslope_of_ne _ hne, slope_def_field]

/-- The integer-order limit completion of a sine quotient equals a quotient of divided
differences wherever the latter denominator is nonzero. -/
theorem div_sin_mul_pi_extension_eq_dslope {F : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hzero : ∀ n : ℤ, ∀ w, F (n, w) = 0)
    (n : ℤ) (μ w : ℂ)
    (hds : dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) μ ≠ 0) :
    (if ∃ k : ℤ, μ = k then
      limUnder (𝓝[≠] μ) (fun ν => F (ν, w) / sin (ν * π))
     else F (μ, w) / sin (μ * π)) =
      dslope (fun ν => F (ν, w)) (n : ℂ) μ /
        dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) μ := by
  classical
  have hline : Differentiable ℂ (fun ν => F (ν, w)) := fun ν =>
    ((hF (ν, w) (mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  have heq (ν : ℂ) (hν : ν ≠ (n : ℂ)) :
      dslope (fun ν => F (ν, w)) (n : ℂ) ν /
          dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) ν = F (ν, w) / sin (ν * π) := by
    rw [dslope_of_ne _ hν, dslope_of_ne _ hν, slope_def_field, slope_def_field,
      hzero, Complex.sin_int_mul_pi, sub_zero, sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hν) _ _
  by_cases hμ : μ = n
  · subst μ
    have hc : ContinuousAt (fun ν : ℂ => dslope (fun ν => F (ν, w)) (n : ℂ) ν /
        dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) ν) (n : ℂ) :=
      (continuousAt_dslope_same.mpr (hline n)).div
        (continuousAt_dslope_same.mpr (by fun_prop)) hds
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ))
    have ht' : Tendsto (fun ν => F (ν, w) / sin (ν * π)) (𝓝[≠] (n : ℂ))
        (𝓝 (dslope (fun ν => F (ν, w)) (n : ℂ) n /
          dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) n)) := by
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ν hν
      exact heq ν hν
    simp only [show ∃ k : ℤ, (n : ℂ) = k from ⟨n, rfl⟩, ↓reduceIte]
    exact ht'.limUnder_eq
  · have hs : sin (μ * π) ≠ 0 := by
      intro hz
      apply hds
      rw [dslope_of_ne _ hμ, slope_def_field, Complex.sin_int_mul_pi, sub_zero, hz, zero_div]
    have hni : ¬ ∃ k : ℤ, μ = k := by
      rintro ⟨k, rfl⟩
      exact hs (Complex.sin_int_mul_pi k)
    simp only [hni, ↓reduceIte]
    exact (heq μ hμ).symm

/-- A jointly entire numerator vanishing at every integer order has a jointly entire
extension after division by `sin (πν)`, with integer values defined by punctured limits. -/
theorem analyticOnNhd_div_sin_mul_pi_extension {F : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hzero : ∀ n : ℤ, ∀ w, F (n, w) = 0) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      if ∃ k : ℤ, p.1 = k then
        limUnder (𝓝[≠] p.1) (fun ν => F (ν, p.2) / sin (ν * π))
      else F p / sin (p.1 * π)) univ := by
  classical
  intro p _
  by_cases hp : ∃ n : ℤ, p.1 = n
  · obtain ⟨n, hn⟩ := hp
    have hs : Differentiable ℂ (fun ν : ℂ => sin (ν * π)) := by fun_prop
    have hds : Differentiable ℂ (dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ)) := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
      exact hs.differentiableOn
    have hds0 : dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) p.1 ≠ 0 := by
      have hdSin : HasDerivAt (fun ν : ℂ => sin (ν * π)) (cos ((n : ℂ) * π) * π) n := by
        simpa only [id_eq, one_mul] using (((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin)
      rw [hn, dslope_same, hdSin.deriv]
      have hcos : cos ((n : ℂ) * π) ≠ 0 := by
        intro hz
        have h := sin_sq_add_cos_sq ((n : ℂ) * π)
        simp only [Complex.sin_int_mul_pi, hz, zero_pow (by norm_num : 2 ≠ 0),
          add_zero] at h
        exact zero_ne_one h
      exact mul_ne_zero hcos (by exact_mod_cast Real.pi_ne_zero)
    have hswap : AnalyticOnNhd ℂ (fun q : ℂ × ℂ => F (q.2, q.1)) univ :=
      fun q _ => (hF (q.2, q.1) (mem_univ _)).comp_of_eq
        (analyticAt_snd.prod analyticAt_fst) rfl
    have hnum : AnalyticAt ℂ
        (fun q : ℂ × ℂ => dslope (fun ν => F (ν, q.2)) (n : ℂ) q.1) p := by
      simpa only [Function.comp_def] using
        (analyticOnNhd_dslope_snd hswap (n : ℂ) (p.2, p.1) (mem_univ _)).comp_of_eq
          (analyticAt_snd.prod analyticAt_fst) rfl
    have hden : AnalyticAt ℂ
        (fun q : ℂ × ℂ => dslope (fun ν : ℂ => sin (ν * π)) (n : ℂ) q.1) p := by
      simpa only [Function.comp_def] using (hds.analyticAt p.1).comp_of_eq analyticAt_fst rfl
    apply (hnum.fun_div hden hds0).congr
    filter_upwards [((hds.continuous.comp continuous_fst).continuousAt.eventually_ne hds0)]
      with q hq
    exact (div_sin_mul_pi_extension_eq_dslope hF hzero n q.1 q.2 hq).symm
  · have hs : sin (p.1 * π) ≠ 0 := by
      rw [Complex.sin_ne_zero_iff]
      intro k hk
      apply hp
      refine ⟨k, ?_⟩
      exact mul_right_cancel₀ (by exact_mod_cast Real.pi_ne_zero : (π : ℂ) ≠ 0) hk
    have hmul : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 * π) p :=
      analyticAt_fst.fun_mul analyticAt_const
    have hden : AnalyticAt ℂ (fun q : ℂ × ℂ => sin (q.1 * π)) p := by
      simpa only [Function.comp_def] using
        (Complex.analyticAt_sin (x := p.1 * π)).comp_of_eq hmul rfl
    apply ((hF p (mem_univ _)).fun_div hden hs).congr
    filter_upwards [hden.continuousAt.eventually_ne hs] with q hq
    have hni : ¬ ∃ k : ℤ, q.1 = k := by
      rintro ⟨k, hk⟩
      apply hq
      rw [hk, Complex.sin_int_mul_pi]
    simp only [hni, ↓reduceIte]

end Complex
