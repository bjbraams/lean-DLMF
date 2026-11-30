/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AlgebraicAnalytic.Calculus.Basic
import DLMFMathlib.Analysis.Calculus.TaylorRemainder
import DLMFMathlib.Analysis.Calculus.SecondDerivativeTest
import DLMFMathlib.Analysis.Calculus.Deriv.Prod
import DLMFMathlib.Analysis.Calculus.Deriv.Polar
import Mathlib.Analysis.Calculus.Deriv.Pow
import DLMFMathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import DLMFMathlib.Analysis.Calculus.Deriv.CompCurve
import DLMF.AlgebraicAnalytic.Calculus.PartialDerivatives

/-!
# Calculus of two or more variables (DLMF §1.5)

Taylor's theorem and the second derivative test, Leibniz's rule, multiple integrals over normal
domains, Jacobians and change of variables. Partial derivatives, chain rules, coordinate systems
and Laplacians live in `DLMF.AlgebraicAnalytic.Calculus.PartialDerivatives`. Riemann double
integrals (1.5.25–1.5.27), the extension by zero 1.5.28–1.5.29 and Fubini's theorem are
Mathlib's (`DLMF.AlgebraicAnalytic.Calculus.MathlibCoverage`).

## Main results

* `taylor_isLittleO_prod`: Taylor's theorem in two variables (DLMF 1.5.18).
* `isLocalMin_of_hessian_posDef`, `isLocalMax_of_hessian_negDef`: the second derivative test
  (DLMF 1.5.19–1.5.21).
* `hasDerivAt_integral_variable_limits`, `hasDerivAt_improper_integral_of_tendstoUniformlyOn`:
  Leibniz's rule (DLMF 1.5.22–1.5.24).
* `setIntegral_normalDomain_fst`, `setIntegral_normalDomain_snd`, `integral_normalDomain_swap`,
  `integral_integral_swap_of_abs`, `setIntegral_normalDomain_three`: multiple integrals
  (DLMF 1.5.30–1.5.37).
* `jacobianDet2_polar`, `jacobianDet3_spherical`: DLMF 1.5.39, 1.5.41.
* `integral_image_eq_integral_abs_det_of_injOn_diff_null`: change of variables with an
  exceptional null set (DLMF 1.5.42–1.5.43).

## Implementation notes

Partial derivatives are derivatives of sections, as in DLMF 1.5.3–1.5.4: for `f : ℝ × ℝ → ℝ`
we write `deriv (fun t => f (t, y)) x` for `∂f/∂x` at `(x, y)`, and on `Fin n → ℝ` we use
`partialDeriv` (`DLMF.AlgebraicAnalytic.Calculus.Basic`).
-/

public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DLMF.AlgebraicAnalytic

/-! ### §1.5(iii) Taylor's theorem; maxima and minima -/

/-- DLMF 1.5.18 (Taylor's theorem in two variables, Peano remainder): for `f` of class `Cⁿ⁺¹`
at `(a, b)`, `f(a + λ, b + μ) = ∑_{k ≤ n} (1/k!) (λ ∂_x + μ ∂_y)ᵏ f(a, b) + Rₙ` with
`Rₙ / (λ² + μ²)^{n/2} → 0`. The operator power `(λ∂_x + μ∂_y)ᵏ f` is the `k`-th Fréchet
derivative applied to `(λ, μ)` in each slot. -/
@[dlmf 1.5.E18]
theorem taylor_isLittleO_prod {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ (n + 1) f p) :
    (fun h : ℝ × ℝ => f (p + h) -
        ∑ k ∈ Finset.range (n + 1),
          (1 / (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f p (fun _ => h))
      =o[𝓝 0] fun h => Real.sqrt (h.1 ^ 2 + h.2 ^ 2) ^ n := by
  have hnorm (h : ℝ × ℝ) : ‖h‖ ≤ Real.sqrt (h.1 ^ 2 + h.2 ^ 2) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg h.2))
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg h.1))
  have hbound : (fun h : ℝ × ℝ => ‖h‖ ^ n) =O[𝓝 0]
      (fun h : ℝ × ℝ => Real.sqrt (h.1 ^ 2 + h.2 ^ 2) ^ n) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg h) n),
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) n), one_mul] using
      pow_le_pow_left₀ (norm_nonneg h) (hnorm h) n
  refine ((hf.isLittleO_sub_sum_iteratedFDeriv n).trans_isBigO hbound).congr_left ?_
  intro h
  simp only [one_div, smul_eq_mul]

/-- DLMF 1.5.19–1.5.21 (second derivative test, minimum): if `f` is `C²` at `(a, b)`,
`f_x = f_y = 0`, `f_xx > 0` and `f_xx f_yy - f_xy² > 0` at `(a, b)`, then `f` has a local
minimum at `(a, b)`. -/
@[dlmf 1.5.E19, dlmf 1.5.E20, dlmf 1.5.E21]
theorem isLocalMin_of_hessian_posDef {f : ℝ × ℝ → ℝ} {a b : ℝ} (hf : ContDiffAt ℝ 2 f (a, b))
    (hx : deriv (fun t => f (t, b)) a = 0) (hy : deriv (fun t => f (a, t)) b = 0)
    (hxx : 0 < deriv (fun s => deriv (fun t => f (t, b)) s) a)
    (hdet : 0 < deriv (fun s => deriv (fun t => f (t, b)) s) a *
        deriv (fun s => deriv (fun t => f (a, t)) s) b -
          deriv (fun s => deriv (fun t => f (t, s)) a) b ^ 2) :
    IsLocalMin f (a, b) := by
  have hd := hf.differentiableAt (by norm_num)
  let S := fderiv ℝ (fderiv ℝ f) (a, b)
  have h11 := hf.deriv_deriv_section_fst
  have h22 := hf.deriv_deriv_section_snd
  have h21 := hf.deriv_deriv_section_snd_fst
  have hsymm : S (1, 0) (0, 1) = S (0, 1) (1, 0) :=
    hf.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  let A := S (1, 0) (1, 0)
  let B := S (0, 1) (1, 0)
  let C := S (0, 1) (0, 1)
  have hA : 0 < A := by simpa only [h11] using hxx
  have hD : 0 < A * C - B ^ 2 := by simpa only [h11, h22, h21] using hdet
  have hgrad : fderiv ℝ f (a, b) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hfst := (hasDerivAt_section_fst (p := (a, b)) hd).deriv
    have hsnd := (hasDerivAt_section_snd (p := (a, b)) hd).deriv
    calc
      fderiv ℝ f (a, b) v =
          fderiv ℝ f (a, b) (v.1 • (1, 0) + v.2 • (0, 1)) := by
        congr 1
        ext <;> simp
      _ = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, ← hfst, ← hsnd, hx, hy,
          mul_zero, add_zero]
  have hquad (v : ℝ × ℝ) : S v v = A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C * v.2 ^ 2 := by
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    calc
      S v v = S (v.1 • (1, 0) + v.2 • (0, 1))
          (v.1 • (1, 0) + v.2 • (0, 1)) := by
        exact congrArg₂ (fun u w : ℝ × ℝ => S u w) hv hv
      _ = _ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        rw [hsymm]
        dsimp only [A, B, C]
        ring
  apply hf.isLocalMin_of_fderiv_eq_zero_of_pos_secondFDeriv hgrad
  intro v hv
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := by
      intro hz
      apply hv
      exact Prod.ext hz hv2
    rw [hquad, hv2]
    simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
      mul_pos hA (sq_pos_of_ne_zero hv1)
  have hp : 0 < (A * v.1 + B * v.2) ^ 2 + (A * C - B ^ 2) * v.2 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero hv2))
  have heq : A * (S v v) = (A * v.1 + B * v.2) ^ 2 + (A * C - B ^ 2) * v.2 ^ 2 := by
    rw [hquad]
    ring
  rw [← heq] at hp
  rcases mul_pos_iff.mp hp with h | h
  · exact h.2
  · exact False.elim ((not_lt_of_ge hA.le) h.1)

/-- DLMF 1.5.19–1.5.21 (second derivative test, maximum): as
`isLocalMin_of_hessian_posDef` with `f_xx < 0`; then `f` has a local maximum at `(a, b)`. -/
@[dlmf 1.5.E19, dlmf 1.5.E20, dlmf 1.5.E21]
theorem isLocalMax_of_hessian_negDef {f : ℝ × ℝ → ℝ} {a b : ℝ} (hf : ContDiffAt ℝ 2 f (a, b))
    (hx : deriv (fun t => f (t, b)) a = 0) (hy : deriv (fun t => f (a, t)) b = 0)
    (hxx : deriv (fun s => deriv (fun t => f (t, b)) s) a < 0)
    (hdet : 0 < deriv (fun s => deriv (fun t => f (t, b)) s) a *
        deriv (fun s => deriv (fun t => f (a, t)) s) b -
          deriv (fun s => deriv (fun t => f (t, s)) a) b ^ 2) :
    IsLocalMax f (a, b) := by
  have hm := isLocalMin_of_hessian_posDef (f := fun p => -f p) hf.neg
    (by simp only [deriv.fun_neg, hx, neg_zero])
    (by simp only [deriv.fun_neg, hy, neg_zero])
    (by simpa only [deriv.fun_neg] using neg_pos.mpr hxx)
    (by simpa only [deriv.fun_neg, neg_mul, mul_neg, neg_neg, neg_sq] using hdet)
  simpa only [neg_neg] using hm.neg

/-! ### §1.5(iv) Leibniz's theorem for differentiation of integrals -/

/-- A continuous partial derivative on a compact rectangle may be integrated under the
integral sign. The derivative is assumed to exist for interior parameter values. -/
lemma hasDerivAt_integral_fixed_limits {f : ℝ × ℝ → ℝ} {a b c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hfx : ContinuousOn (fun q => deriv (fun t => f (t, q.2)) q.1) (Icc a b ×ˢ Icc c d))
    (hdf : ∀ q ∈ Ioo a b ×ˢ Icc c d, DifferentiableAt ℝ (fun t => f (t, q.2)) q.1)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ y in c..d, f (x, y))
      (∫ y in c..d, deriv (fun t => f (t, y)) x) x := by
  have hfSlice (u : ℝ) (hu : u ∈ Icc a b) : ContinuousOn (fun y => f (u, y)) (Icc c d) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hu, hy⟩)
  have hfxSlice (u : ℝ) (hu : u ∈ Icc a b) :
      ContinuousOn (fun y => deriv (fun t => f (t, y)) u) (Icc c d) :=
    hfx.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hu, hy⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hfx
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => f (u, y)) (F' := fun u y => deriv (fun t => f (t, y)) u)
    (bound := fun _ => C) (s := Ioo a b) (Ioo_mem_nhds hx.1 hx.2) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
    have hm : AEStronglyMeasurable (fun y => f (u, y)) (volume.restrict (Icc c d)) :=
      (hfSlice u hu).aestronglyMeasurable measurableSet_Icc
    exact hm.mono_set (by rw [uIoc_of_le hcd]; exact Ioc_subset_Icc_self)
  · exact ContinuousOn.intervalIntegrable_of_Icc hcd (hfSlice x (Ioo_subset_Icc_self hx))
  · have hm : AEStronglyMeasurable (fun y => deriv (fun t => f (t, y)) x)
        (volume.restrict (Icc c d)) :=
      (hfxSlice x (Ioo_subset_Icc_self hx)).aestronglyMeasurable measurableSet_Icc
    exact hm.mono_set (by rw [uIoc_of_le hcd]; exact Ioc_subset_Icc_self)
  · filter_upwards [] with y hy u hu
    apply hC (u, y)
    exact ⟨Ioo_subset_Icc_self hu, by simpa only [uIcc_of_le hcd] using uIoc_subset_uIcc hy⟩
  · filter_upwards [] with y hy u hu
    exact (hdf (u, y) ⟨hu, by simpa only [uIcc_of_le hcd] using uIoc_subset_uIcc hy⟩).hasDerivAt

/-- DLMF 1.5.22 (Leibniz's rule with variable limits): if `f` and `∂f/∂x` are continuous on
`[a, b] × [c, d]`, with the partial derivative existing for interior `x`, and `α`, `β`
are continuously differentiable on `[a, b]` with values in
`[c, d]`, then for `x ∈ (a, b)`
`d/dx ∫_{α(x)}^{β(x)} f(x, y) dy = f(x, β(x)) β'(x) - f(x, α(x)) α'(x) + ∫_{α(x)}^{β(x)} f_x dy`.
-/
@[dlmf 1.5.E22]
theorem hasDerivAt_integral_variable_limits {f : ℝ × ℝ → ℝ} {α β : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hfx : ContinuousOn (fun q => deriv (fun t => f (t, q.2)) q.1) (Icc a b ×ˢ Icc c d))
    (hdf : ∀ q ∈ Ioo a b ×ˢ Icc c d, DifferentiableAt ℝ (fun t => f (t, q.2)) q.1)
    (hα : ContDiffOn ℝ 1 α (Icc a b)) (hβ : ContDiffOn ℝ 1 β (Icc a b))
    (hαI : ∀ x ∈ Icc a b, α x ∈ Icc c d) (hβI : ∀ x ∈ Icc a b, β x ∈ Icc c d)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ y in α x..β x, f (x, y))
      (f (x, β x) * deriv β x - f (x, α x) * deriv α x +
        ∫ y in α x..β x, deriv (fun t => f (t, y)) x) x := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  have hcd : c ≤ d := (hβI x (Ioo_subset_Icc_self hx)).1.trans (hβI x (Ioo_subset_Icc_self hx)).2
  set py : ℝ → ℝ := fun y => max c (min d y) with hpy
  set px : ℝ → ℝ := fun t => max a (min b t) with hpx
  have hpyc : Continuous py := by fun_prop
  have hpxc : Continuous px := by fun_prop
  have hpyI : ∀ y, py y ∈ Icc c d := fun y => ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hpxI : ∀ t, px t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hpyid : ∀ y ∈ Icc c d, py y = y := fun y hy => by
    simp only [hpy, min_eq_right hy.2, max_eq_right hy.1]
  have hpxid : ∀ t ∈ Icc a b, px t = t := fun t ht => by
    simp only [hpx, min_eq_right ht.2, max_eq_right ht.1]
  -- the extension of `f` in `y` and the clamped partial derivative
  set F : ℝ × ℝ → ℝ := fun q => f (q.1, py q.2) with hF
  set g : ℝ → ℝ → ℝ := fun t y => deriv (fun s => f (s, py y)) (px t) with hg
  have hgc : Continuous (Function.uncurry g) :=
    hfx.comp_continuous (hpxc.comp continuous_fst |>.prodMk (hpyc.comp continuous_snd))
      (fun q => ⟨hpxI _, hpyI _⟩)
  have hFc : ∀ t ∈ Icc a b, Continuous (fun y => F (t, y)) := fun t ht =>
    hf.comp_continuous (continuous_const.prodMk hpyc) (fun y => ⟨ht, hpyI _⟩)
  set Φ : ℝ → ℝ → ℝ := fun t v => ∫ y in (c - 1)..v, F (t, y) with hΦ
  set f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t v =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (∫ y in (c - 1)..v, g t y) with hf₁
  set f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t v =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (t, v)) with hf₂
  have hstrict : ∀ w ∈ Icc c d,
      HasStrictFDerivAt (Function.uncurry Φ) ((Function.uncurry f₁ (x, w)).coprod
        (Function.uncurry f₂ (x, w))) (x, w) := by
    intro w hw
    have hev : ∀ᶠ v : ℝ × ℝ in 𝓝 (x, w), v.1 ∈ Ioo a b ∧ c - 1 < v.2 :=
      (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)).and
        (continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by linarith [hw.1])))
    refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := Φ) (f₁ := f₁) (f₂ := f₂) ?_ ?_ ?_ ?_
    · filter_upwards [hev] with v hv
      have h := hasDerivAt_integral_fixed_limits (f := F) (a := a) (b := b) (c := c - 1)
        (d := v.2) hv.2.le
        (hf.comp (continuous_fst.prodMk (hpyc.comp continuous_snd)).continuousOn
          (fun q hq => ⟨hq.1, hpyI _⟩))
        (hfx.comp (continuous_fst.prodMk (hpyc.comp continuous_snd)).continuousOn
          (fun q hq => ⟨hq.1, hpyI _⟩))
        (fun q hq => hdf (q.1, py q.2) ⟨hq.1, hpyI _⟩) hv.1
      have he : (∫ y in (c - 1)..v.2, deriv (fun t => F (t, y)) v.1) =
          ∫ y in (c - 1)..v.2, g v.1 y := by
        simp only [hg, hF, hpxid v.1 (Ioo_subset_Icc_self hv.1)]
      rw [he] at h
      exact h.hasFDerivAt
    · filter_upwards [hev] with v hv
      have hc := hFc v.1 (Ioo_subset_Icc_self hv.1)
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasFDerivAt
    · have hcont := intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := volume) (a₀ := c - 1) hgc
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hcont).continuousAt
    · have hFat : ContinuousAt F (x, w) := by
        have hmap : Tendsto (fun q : ℝ × ℝ => (q.1, py q.2)) (𝓝 (x, w))
            (𝓝[Icc a b ×ˢ Icc c d] (x, py w)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · exact ((continuous_fst.prodMk (hpyc.comp continuous_snd)).tendsto _)
          · filter_upwards [hev] with v hv using ⟨Ioo_subset_Icc_self hv.1, hpyI _⟩
        exact (hf (x, py w) ⟨Ioo_subset_Icc_self hx, hpyI _⟩).tendsto.comp hmap
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp hFat)
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hcomp : ∀ γ : ℝ → ℝ, ContDiffOn ℝ 1 γ (Icc a b) → (∀ t ∈ Icc a b, γ t ∈ Icc c d) →
      HasDerivAt (fun t => Φ t (γ t))
        ((∫ y in (c - 1)..γ x, g x y) + F (x, γ x) * deriv γ x) x := by
    intro γ hγ hγI
    have hγd : HasDerivAt γ (deriv γ x) x :=
      ((hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
    have h := (hstrict (γ x) (hγI x hxI)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk hγd)
    convert h using 1
    · rfl
    · rw [ContinuousLinearMap.coprod_apply]
      simp only [Function.uncurry_apply_pair, hf₁, hf₂, ContinuousLinearMap.smulRight_apply]
      simp [mul_comm]
  have hdiff := (hcomp β hβ hβI).sub (hcomp α hα hαI)
  have hev : ∀ᶠ t in 𝓝 x, Φ t (β t) - Φ t (α t) = ∫ y in α t..β t, f (t, y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have htI := Ioo_subset_Icc_self ht
    rw [hΦ, intervalIntegral.integral_interval_sub_left ((hFc t htI).intervalIntegrable _ _)
      ((hFc t htI).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    simp only [hF, hpyid y (uIcc_subset_Icc (hαI t htI) (hβI t htI) hy)]
  refine (hdiff.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).congr_deriv ?_
  have hgI : Continuous (g x) := hgc.comp (continuous_const.prodMk continuous_id)
  have hsub := intervalIntegral.integral_interval_sub_left
    (hgI.intervalIntegrable (μ := volume) (c - 1) (β x))
    (hgI.intervalIntegrable (μ := volume) (c - 1) (α x))
  have hgeq : (∫ y in α x..β x, g x y) = ∫ y in α x..β x, deriv (fun t => f (t, y)) x := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    simp only [hg, hpxid x hxI, hpyid y (uIcc_subset_Icc (hαI x hxI) (hβI x hxI) hy)]
  have hFβ : F (x, β x) = f (x, β x) := by simp only [hF, hpyid _ (hβI x hxI)]
  have hFα : F (x, α x) = f (x, α x) := by simp only [hF, hpyid _ (hαI x hxI)]
  rw [hFα, hFβ, ← hgeq, ← hsub]
  ring

/-- DLMF 1.5.23–1.5.24 (Leibniz's rule for infinite integrals, `d = +∞`): suppose `f` and
`∂f/∂x` are continuous on `[a, b] × [c, ∞)`, `∫_c^∞ f(x, y) dy` converges to `I(x)` for
`x ∈ [a, b]`, and `∫_c^∞ ∂f/∂x dy` converges to `J(x)` uniformly on `[a, b]` (1.5.23, stated
as uniform convergence of `∫_c^R` as `R → ∞`, which is equivalent to the uniform smallness of
the tails). The partial derivative is required to exist for interior `x` and all `y ≥ c`;
continuity of a totalized derivative alone does not assert this. Then `I' = J` on `(a, b)`. -/
@[dlmf 1.5.E23, dlmf 1.5.E24]
theorem hasDerivAt_improper_integral_of_tendstoUniformlyOn {f : ℝ × ℝ → ℝ} {I J : ℝ → ℝ}
    {a b c : ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Ici c))
    (hfx : ContinuousOn (fun q => deriv (fun t => f (t, q.2)) q.1) (Icc a b ×ˢ Ici c))
    (hdf : ∀ q ∈ Ioo a b ×ˢ Ici c, DifferentiableAt ℝ (fun t => f (t, q.2)) q.1)
    (hI : ∀ x ∈ Icc a b, Tendsto (fun R => ∫ y in c..R, f (x, y)) atTop (𝓝 (I x)))
    (hJ : TendstoUniformlyOn (fun R x => ∫ y in c..R, deriv (fun t => f (t, y)) x) J atTop
      (Icc a b))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt I (J x) x := by
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (hJ.mono Ioo_subset_Icc_self) ?_ (fun u hu => hI u (Ioo_subset_Icc_self hu)) hx
  filter_upwards [eventually_ge_atTop c] with R hR u hu
  exact hasDerivAt_integral_fixed_limits hR
    (hf.mono fun q hq => ⟨hq.1, hq.2.1⟩)
    (hfx.mono fun q hq => ⟨hq.1, hq.2.1⟩)
    (fun q hq => hdf q ⟨hq.1, hq.2.1⟩) hu

/-! ### §1.5(v) Multiple integrals -/

/-- A planar region between two continuous graphs over a compact interval is compact. -/
lemma isCompact_normalDomain_fst {φ₁ φ₂ : ℝ → ℝ} {a b : ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, φ₁ x ≤ φ₂ x) :
    IsCompact {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)} := by
  exact isCompact_Icc.setOf_mem_Icc hφ₁ hφ₂ hφ

/-- DLMF 1.5.30–1.5.32: for `f` continuous on `D = {a ≤ x ≤ b, φ₁(x) ≤ y ≤ φ₂(x)}` with
`φ₁ ≤ φ₂` continuous, `∬_D f dA = ∫ₐᵇ (∫_{φ₁(x)}^{φ₂(x)} f(x, y) dy) dx`. -/
@[dlmf 1.5.E30, dlmf 1.5.E31, dlmf 1.5.E32]
theorem setIntegral_normalDomain_fst {f : ℝ × ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, φ₁ x ≤ φ₂ x)
    (hf : ContinuousOn f {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)}) :
    ∫ q in {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)}, f q =
      ∫ x in a..b, ∫ y in φ₁ x..φ₂ x, f (x, y) := by
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)}
  have hc : IsCompact S := isCompact_normalDomain_fst hφ₁ hφ₂ hφ
  have hm : MeasurableSet S := hc.measurableSet
  have hi : Integrable (S.indicator f) := (integrable_indicator_iff hm).mpr
    (hf.integrableOn_compact hc)
  have hslice (x : ℝ) : (∫ y : ℝ, S.indicator f (x, y)) =
      (Icc a b).indicator (fun x => ∫ y in Icc (φ₁ x) (φ₂ x), f (x, y)) x := by
    by_cases hx : x ∈ Icc a b
    · rw [Set.indicator_of_mem hx]
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext y
      simp only [mem_Icc] at hx
      simp [S, Set.indicator, hx]
    · have hx' : ¬ (a ≤ x ∧ x ≤ b) := hx
      simp [S, Set.indicator, hx']
  rw [← integral_indicator hm]
  change (∫ q, S.indicator f q) = _
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  change (∫ y in Icc (φ₁ x) (φ₂ x), f (x, y)) = ∫ y in φ₁ x..φ₂ x, f (x, y)
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hφ x hx)]

/-- DLMF 1.5.33–1.5.34: for `f` continuous on `D = {c ≤ y ≤ d, ψ₁(y) ≤ x ≤ ψ₂(y)}` with
`ψ₁ ≤ ψ₂` continuous, `∬_D f dA = ∫_c^d (∫_{ψ₁(y)}^{ψ₂(y)} f(x, y) dx) dy`. -/
@[dlmf 1.5.E33, dlmf 1.5.E34]
theorem setIntegral_normalDomain_snd {f : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hψ₁ : ContinuousOn ψ₁ (Icc c d)) (hψ₂ : ContinuousOn ψ₂ (Icc c d))
    (hψ : ∀ y ∈ Icc c d, ψ₁ y ≤ ψ₂ y)
    (hf : ContinuousOn f {q | q.2 ∈ Icc c d ∧ q.1 ∈ Icc (ψ₁ q.2) (ψ₂ q.2)}) :
    ∫ q in {q : ℝ × ℝ | q.2 ∈ Icc c d ∧ q.1 ∈ Icc (ψ₁ q.2) (ψ₂ q.2)}, f q =
      ∫ y in c..d, ∫ x in ψ₁ y..ψ₂ y, f (x, y) := by
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding f
      {q : ℝ × ℝ | q.2 ∈ Icc c d ∧ q.1 ∈ Icc (ψ₁ q.2) (ψ₂ q.2)}
  rw [Measure.volume_eq_prod, ← hswap]
  exact setIntegral_normalDomain_fst hcd hψ₁ hψ₂ hψ
    (hf.comp continuous_swap.continuousOn (fun q hq => hq))

/-- DLMF 1.5.35 (change of order of integration): if the domain `D` has both forms 1.5.30 and
1.5.33 and `f` is continuous on `D`, the two repeated integrals agree. -/
@[dlmf 1.5.E35]
theorem integral_normalDomain_swap {f : ℝ × ℝ → ℝ} {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, φ₁ x ≤ φ₂ x)
    (hψ₁ : ContinuousOn ψ₁ (Icc c d)) (hψ₂ : ContinuousOn ψ₂ (Icc c d))
    (hψ : ∀ y ∈ Icc c d, ψ₁ y ≤ ψ₂ y)
    (hD : {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)} =
      {q | q.2 ∈ Icc c d ∧ q.1 ∈ Icc (ψ₁ q.2) (ψ₂ q.2)})
    (hf : ContinuousOn f {q | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (φ₁ q.1) (φ₂ q.1)}) :
    ∫ x in a..b, ∫ y in φ₁ x..φ₂ x, f (x, y) = ∫ y in c..d, ∫ x in ψ₁ y..ψ₂ y, f (x, y) := by
  rw [← setIntegral_normalDomain_fst hab hφ₁ hφ₂ hφ hf, hD]
  rw [hD] at hf
  exact setIntegral_normalDomain_snd hcd hψ₁ hψ₂ hψ hf

/-- DLMF 1.5.36 (infinite double integrals): if `f` is (almost everywhere strongly)
measurable on `s × t` (for example piecewise continuous on `(a, b) × (c, d)`), its repeated
integral `∫_s (∫_t |f|)` is absolutely convergent and the inner integrals `∫_t f(x, ·)` exist
for almost every `x ∈ s`, then the two repeated integrals agree. The sets `s`, `t` may be
unbounded intervals. -/
@[dlmf 1.5.E36]
theorem integral_integral_swap_of_abs {f : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hm : AEStronglyMeasurable f ((volume.restrict s).prod (volume.restrict t)))
    (hin : ∀ᵐ x ∂(volume.restrict s), IntegrableOn (fun y => f (x, y)) t)
    (habs : IntegrableOn (fun x => ∫ y in t, |f (x, y)|) s) :
    ∫ x in s, ∫ y in t, f (x, y) = ∫ y in t, ∫ x in s, f (x, y) := by
  have hI : Integrable f ((volume.restrict s).prod (volume.restrict t)) := by
    rw [integrable_prod_iff hm]
    refine ⟨hin, ?_⟩
    simp only [Real.norm_eq_abs]
    exact habs
  exact integral_integral_swap (f := Function.curry f) (by rwa [Function.uncurry_curry])

/-- DLMF 1.5.37: triple integrals over `{a ≤ x ≤ b, φ₁(x) ≤ y ≤ φ₂(x), ψ₁(x, y) ≤ z ≤ ψ₂(x, y)}`
are repeated integrals, for `f` continuous on the region and continuous bounds. -/
@[dlmf 1.5.E37]
theorem setIntegral_normalDomain_three {f : ℝ × ℝ × ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ}
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ₁ : ContinuousOn φ₁ (Icc a b)) (hφ₂ : ContinuousOn φ₂ (Icc a b))
    (hφ : ∀ x ∈ Icc a b, φ₁ x ≤ φ₂ x)
    (hψ₁ : ContinuousOn ψ₁ {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (φ₁ p.1) (φ₂ p.1)})
    (hψ₂ : ContinuousOn ψ₂ {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (φ₁ p.1) (φ₂ p.1)})
    (hψ : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (φ₁ p.1) (φ₂ p.1)}, ψ₁ p ≤ ψ₂ p)
    (hf : ContinuousOn f {q | q.1 ∈ Icc a b ∧ q.2.1 ∈ Icc (φ₁ q.1) (φ₂ q.1) ∧
      q.2.2 ∈ Icc (ψ₁ (q.1, q.2.1)) (ψ₂ (q.1, q.2.1))}) :
    ∫ q in {q : ℝ × ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2.1 ∈ Icc (φ₁ q.1) (φ₂ q.1) ∧
        q.2.2 ∈ Icc (ψ₁ (q.1, q.2.1)) (ψ₂ (q.1, q.2.1))}, f q =
      ∫ x in a..b, ∫ y in φ₁ x..φ₂ x, ∫ z in ψ₁ (x, y)..ψ₂ (x, y), f (x, y, z) := by
  let K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (φ₁ p.1) (φ₂ p.1)}
  let S : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc a b ∧ q.2.1 ∈ Icc (φ₁ q.1) (φ₂ q.1) ∧
    q.2.2 ∈ Icc (ψ₁ (q.1, q.2.1)) (ψ₂ (q.1, q.2.1))}
  have hK : IsCompact K := isCompact_normalDomain_fst hφ₁ hφ₂ hφ
  have hS : IsCompact S := by
    have hc := hK.setOf_mem_Icc hψ₁ hψ₂ hψ
    convert hc.image (Homeomorph.prodAssoc ℝ ℝ ℝ).continuous using 1
    symm
    ext q
    constructor
    · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨hp, hz⟩, rfl⟩
      exact ⟨hp.1, hp.2, hz⟩
    · rintro ⟨hx, hy, hz⟩
      exact ⟨((q.1, q.2.1), q.2.2), ⟨⟨hx, hy⟩, hz⟩, rfl⟩
  have hm : MeasurableSet S := hS.measurableSet
  have hi : Integrable (S.indicator f) := (integrable_indicator_iff hm).mpr
    (hf.integrableOn_compact hS)
  have hslice (x : ℝ) : (∫ y : ℝ, ∫ z : ℝ, S.indicator f (x, y, z)) =
      (Icc a b).indicator (fun x => ∫ y in Icc (φ₁ x) (φ₂ x),
        ∫ z in Icc (ψ₁ (x, y)) (ψ₂ (x, y)), f (x, y, z)) x := by
    by_cases hx : x ∈ Icc a b
    · rw [Set.indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ Icc (φ₁ x) (φ₂ x)
      · rw [Set.indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
        congr 1
        funext z
        simp only [mem_Icc] at hx hy
        simp [S, Set.indicator, hx, hy]
      · have hy' : ¬ (φ₁ x ≤ y ∧ y ≤ φ₂ x) := hy
        simp [S, Set.indicator, hy']
    · have hx' : ¬ (a ≤ x ∧ x ≤ b) := hx
      simp [S, Set.indicator, hx']
  rw [← integral_indicator hm]
  change (∫ q, S.indicator f q) = _
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have hfub : (∫ x : ℝ, ∫ p : ℝ × ℝ, S.indicator f (x, p)) =
      ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, S.indicator f (x, y, z) := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with x hx
    exact integral_prod _ hx
  rw [hfub]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  change (∫ y in Icc (φ₁ x) (φ₂ x), ∫ z in Icc (ψ₁ (x, y)) (ψ₂ (x, y)), f (x, y, z)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hφ x hx)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (hφ x hx)] at hy
  change (∫ z in Icc (ψ₁ (x, y)) (ψ₂ (x, y)), f (x, y, z)) =
    ∫ z in ψ₁ (x, y)..ψ₂ (x, y), f (x, y, z)
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hψ (x, y) ⟨hx, hy⟩)]

/-! ### §1.5(vi) Jacobians and change of variables -/

/-- DLMF 1.5.39: the Jacobian of polar coordinates is `∂(x, y)/∂(r, φ) = r`. -/
@[dlmf 1.5.E39]
theorem jacobianDet2_polar (r φ : ℝ) :
    jacobianDet2 (fun q => q.1 * Real.cos q.2) (fun q => q.1 * Real.sin q.2) (r, φ) = r := by
  simp [jacobianDet2, Matrix.det_fin_two]
  linear_combination r * Real.sin_sq_add_cos_sq φ

/-- DLMF 1.5.41: the Jacobian of spherical coordinates is
`∂(x, y, z)/∂(ρ, θ, φ) = ρ² sin θ`. -/
@[dlmf 1.5.E41]
theorem jacobianDet3_spherical (q : Fin 3 → ℝ) :
    jacobianDet3 (fun y => sphericalCoord y 0) (fun y => sphericalCoord y 1)
      (fun y => sphericalCoord y 2) q = q 0 ^ 2 * Real.sin (q 1) := by
  simp [jacobianDet3, sphericalCoord, partialDeriv, Matrix.det_fin_three, Function.update_apply]
  linear_combination q 0 ^ 2 * Real.sin (q 1) *
    ((Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2) * Real.sin_sq_add_cos_sq (q 1) +
      Real.sin_sq_add_cos_sq (q 2))

/-- DLMF 1.5.42–1.5.43 (change of variables): if `Φ` is differentiable on the measurable set
`D*` with derivative `Φ'` and one-to-one on `D*` except on a null set `N`, then
`∫_{Φ(D*)} g = ∫_{D*} g(Φ(u)) |det Φ'(u)| du`. Stated for any finite-dimensional real space
with an additive Haar measure (`ℝ²`, `ℝ³`); `det Φ'` is the Jacobian of 1.5.38 and 1.5.40. -/
@[dlmf 1.5.E42, dlmf 1.5.E43]
theorem integral_image_eq_integral_abs_det_of_injOn_diff_null {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {Φ : E → E} {Φ' : E → E →L[ℝ] E}
    {D N : Set E} (hD : MeasurableSet D) (hN : μ N = 0)
    (hΦ' : ∀ x ∈ D, HasFDerivWithinAt Φ (Φ' x) D x) (hinj : InjOn Φ (D \ N)) (g : E → ℝ) :
    ∫ x in Φ '' D, g x ∂μ = ∫ x in D, |(Φ' x).det| * g (Φ x) ∂μ := by
  obtain ⟨T, hNT, hTm, hT0⟩ := exists_measurable_superset_of_null hN
  have hDT : MeasurableSet (D \ T) := hD.diff hTm
  have hinj' : InjOn Φ (D \ T) := hinj.mono (sdiff_subset_sdiff_right hNT)
  have hΦ'' : ∀ x ∈ D \ T, HasFDerivWithinAt Φ (Φ' x) (D \ T) x :=
    fun x hx => (hΦ' x hx.1).mono sdiff_subset
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul μ hDT hΦ'' hinj' g
  have himg0 : μ (Φ '' (D ∩ T)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x hx => (hΦ' x hx.1).differentiableWithinAt.mono inter_subset_left)
      (measure_mono_null inter_subset_right hT0)
  have hset : Φ '' D = Φ '' (D \ T) ∪ Φ '' (D ∩ T) := by rw [← image_union, sdiff_union_inter]
  rw [hset, setIntegral_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr himg0)), h1,
    setIntegral_congr_set (sdiff_null_ae_eq_self hT0)]
  simp [smul_eq_mul]

end DLMF.AlgebraicAnalytic
