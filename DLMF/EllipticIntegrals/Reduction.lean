/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import Carlson.Elliptic.QuarticIntegral
import Carlson.Elliptic.Asymptotic
import DLMF.EllipticIntegrals.SymmetricAddition.FirstAndSecondKinds
import DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import DLMF.EllipticIntegrals.ReductionExamples

/-!
# Reduction of general elliptic integrals (DLMF §19.14)

The reduction to Legendre's `F(φ, k)` (`incompleteEllipticF`, at real arguments) of the
integral of the reciprocal square root of a product of two quadratics (DLMF 19.14.4–19.14.10),
and its symmetric form (DLMF 19.29.19). The examples 19.14.1–19.14.3 live in
`DLMF.EllipticIntegrals.ReductionExamples`.

## Main results

* `integral_inv_sqrt_two_quadratics`: the reduction of
  `∫_y^x dt/√((a₁ + b₁t²)(a₂ + b₂t²))` (DLMF 19.14.4–19.14.6).
* `integral_inv_sqrt_two_quadratics_zero`, `integral_inv_sqrt_two_quadratics_infty`,
  `integral_inv_sqrt_two_quadratics_left`, `integral_inv_sqrt_two_quadratics_right`: the
  special cases DLMF 19.14.7–19.14.10.
* `integral_quadratic_product_eq_symmetricEllipticRF`,
  `integral_quadratic_product_eq_symmetricEllipticRF_of_pos`,
  `integral_Ioi_quadratic_product_eq_symmetricEllipticRF`: the symmetric form (DLMF 19.29.19, and
  its case `x = ∞`, 19.29.23) without an integrability hypothesis, from Carlson's exercise in
  `lean-codes` by a limit in the endpoints.
* `quadraticPairU_args_pos`: positivity of the three arguments of `R_F` in (19.29.19).

## Implementation notes

In (19.14.4)–(19.14.6) the amplitude
`φ ∈ [0, π/2]` is given by `sin²φ` (19.14.5); `α ≤ β ≤ γ` is the ordered permutation of
`0, a₁b₂, a₂b₁` (stated as a multiset equality), not all zero. The special cases (19.14.7),
(19.14.9), (19.14.10) are derived from (19.14.4)–(19.14.6) by computing `U`; (19.14.8)
(`x = ∞`) is the improper integral over `(y, ∞)`.

§19.14(ii) (Legendre's reduction of every elliptic integral to `F`, `E`, `Π` and elementary
functions, and the reduction algorithms of Labahn–Mutrie, Byrd–Friedman and Erdélyi et al.) is
descriptive and is not formalized; the symmetric-integral reduction is §19.29.

## References

* NIST DLMF §19.14.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- Failure of the stated nonvanishing alternative forces the scalar two to vanish. -/
private lemma two_eq_zero_of_not {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ¬ ((0 < A ∧ 0 < B) ∨ (0 < A ∧ 0 < C) ∨ (0 < B ∧ 0 < C))) :
    (A = 0 ∧ B = 0) ∨ (A = 0 ∧ C = 0) ∨ (B = 0 ∧ C = 0) := by
  rcases hA.eq_or_lt with h1 | h1 <;> rcases hB.eq_or_lt with h2 | h2 <;>
    rcases hC.eq_or_lt with h3 | h3 <;> first
    | exact absurd (by tauto) h
    | (left; exact ⟨h1.symm, h2.symm⟩)
    | (right; left; exact ⟨h1.symm, h3.symm⟩)
    | (right; right; exact ⟨h2.symm, h3.symm⟩)

/-- The product of the quadratic factors satisfies the displayed square identity. -/
private lemma quadratic_product_sq_identity {a₁ b₁ a₂ b₂ x y p₁ q₁ p₂ q₂ : ℝ}
    (hxy : x ^ 2 - y ^ 2 ≠ 0)
    (h₁ : p₁ ^ 2 = a₁ + b₁ * x ^ 2) (h₂ : p₂ ^ 2 = a₂ + b₂ * x ^ 2)
    (k₁ : q₁ ^ 2 = a₁ + b₁ * y ^ 2) (k₂ : q₂ ^ 2 = a₂ + b₂ * y ^ 2) :
    ((x * p₁ * q₂ + y * q₁ * p₂) / (x ^ 2 - y ^ 2)) ^ 2 =
      ((x * (q₁ * q₂) + y * (p₁ * p₂)) / (x ^ 2 - y ^ 2)) ^ 2 + a₂ * b₁ := by
  rw [div_pow, div_pow, div_add' _ _ _ (pow_ne_zero 2 hxy), div_left_inj₀ (pow_ne_zero 2 hxy)]
  linear_combination (x ^ 2 * q₂ ^ 2 - y ^ 2 * p₂ ^ 2) * h₁ -
    (x ^ 2 * q₂ ^ 2 - y ^ 2 * p₂ ^ 2) * k₁ +
    (-(b₁ * (x ^ 2 - y ^ 2)) * y ^ 2) * h₂ + (b₁ * (x ^ 2 - y ^ 2) * x ^ 2) * k₂

/-- Positivity of the three arguments of `R_F` in (19.29.19) for `0 < y < x` and both
quadratics positive on `[y, x]`. -/
theorem quadraticPairU_args_pos {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Icc y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    0 < quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ ∧
      0 < quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ ∧ 0 <
          quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 := by
  have hx0 : 0 < x := hy.trans hxy
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  obtain ⟨px1, px2⟩ := hQ x ⟨hxy.le, le_rfl⟩
  obtain ⟨py1, py2⟩ := hQ y ⟨le_rfl, hxy.le⟩
  have hU : 0 < quadraticPairU a₁ b₁ a₂ b₂ x y := by
    unfold quadraticPairU
    have : 0 < √((a₁ + b₁ * y ^ 2) * (a₂ + b₂ * y ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hsq : ∀ {c₁ d₁ c₂ d₂ : ℝ}, 0 < c₁ + d₁ * x ^ 2 → 0 < c₂ + d₂ * x ^ 2 →
      0 < c₁ + d₁ * y ^ 2 → 0 < c₂ + d₂ * y ^ 2 →
      0 < quadraticPairU c₁ d₁ c₂ d₂ x y ^ 2 + c₂ * d₁ := by
    intro c₁ d₁ c₂ d₂ g1 g2 g3 g4
    unfold quadraticPairU
    rw [Real.sqrt_mul g3.le, Real.sqrt_mul g1.le, ← quadratic_product_sq_identity hd.ne'
      (Real.sq_sqrt g1.le) (Real.sq_sqrt g2.le) (Real.sq_sqrt g3.le) (Real.sq_sqrt g4.le)]
    have := Real.sqrt_pos.mpr g1; have := Real.sqrt_pos.mpr g4
    positivity
  have hB : 0 < quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ := hsq px1 px2 py1 py2
  have hA : 0 < quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ := by
    have := hsq (c₁ := a₂) (d₁ := b₂) (c₂ := a₁) (d₂ := b₁) px2 px1 py2 py1
    have e : quadraticPairU a₂ b₂ a₁ b₁ x y = quadraticPairU a₁ b₁ a₂ b₂ x y := by
      unfold quadraticPairU; rw [mul_comm (a₂ + _), mul_comm (a₂ + b₂ * x ^ 2)]
    rwa [e] at this
  exact ⟨hA, hB, by positivity⟩

/-- DLMF 19.29.19 for `0 < y` and both quadratics positive on `[y, x]`, from Carlson's
Exercise 9.8-3 (`Carlson.integral_quadratic_mul_quadratic`). -/
theorem integral_quadratic_product_eq_symmetricEllipticRF_of_pos {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y)
    (hxy : y < x) (hQ : ∀ t ∈ Icc y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) := by
  have H := Carlson.integral_quadratic_mul_quadratic (a := b₁) (c := a₁) (α := b₂) (γ := a₂)
    hy hxy (fun t ht => by obtain ⟨h1, h2⟩ := hQ t ht; exact ⟨by linarith, by linarith⟩)
  have e1 : ∀ t : ℝ, (b₁ * t ^ 2 + a₁) * (b₂ * t ^ 2 + a₂) =
      (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := fun t => by ring
  simp only [e1] at H
  obtain ⟨hA, hB, hU2⟩ := quadraticPairU_args_pos hy hxy hQ
  have hint : ∀ t ∈ Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) =
      ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) ^ (-1 / 2 : ℝ) := by
    intro t ht
    obtain ⟨q1, q2⟩ := hQ t (Ioo_subset_Icc_self ht)
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg (by positivity), one_div]
  rw [setIntegral_congr_fun measurableSet_Ioo hint, H]
  rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right, symmetricEllipticRF_comm_left,
    symmetricEllipticRF_eq_carlsonRF (ofReal_mem_slitPlane.mpr hU2)
      (ofReal_mem_slitPlane.mpr hB) (ofReal_mem_slitPlane.mpr hA)]
  unfold quadraticPairU
  rw [mul_comm a₂ b₁]

/-- The limit argument behind (19.29.19): if `f ≥ 0` has integrals `R_F(aₙ, bₙ, cₙ)` over an
exhausting sequence `φ n` of `S`, with positive `aₙ, bₙ, cₙ → A, B, C`, then
`∫_S f = R_F(A, B, C)` in Lean's totalization (both sides are `0` when two of `A, B, C`
vanish, and then `f` is not integrable). -/
private lemma integral_eq_symmetricEllipticRF_of_aecover {S : Set ℝ} {φ : ℕ → Set ℝ} {f : ℝ → ℝ}
    (hcov : AECover (volume.restrict S) atTop φ) (hφS : ∀ n, φ n ⊆ S) (hf0 : ∀ t, 0 ≤ f t)
    (hfi : ∀ n, IntegrableOn f (φ n)) {a b c : ℕ → ℝ} {A B C : ℝ}
    (hA : Tendsto a atTop (𝓝 A)) (hB : Tendsto b atTop (𝓝 B)) (hC : Tendsto c atTop (𝓝 C))
    (hargs : ∀ n, 0 < a n ∧ 0 < b n ∧ 0 < c n)
    (hsub : ∀ n, ((∫ t in φ n, f t : ℝ) : ℂ) = symmetricEllipticRF (a n) (b n) (c n)) :
    ((∫ t in S, f t : ℝ) : ℂ) = symmetricEllipticRF A B C := by
  have hA0 : 0 ≤ A := ge_of_tendsto' hA fun n => (hargs n).1.le
  have hB0 : 0 ≤ B := ge_of_tendsto' hB fun n => (hargs n).2.1.le
  have hC0 : 0 ≤ C := ge_of_tendsto' hC fun n => (hargs n).2.2.le
  have hpos : ∀ᶠ n in atTop, 0 < a n ∧ 0 < b n ∧ 0 < c n := Eventually.of_forall hargs
  have hrr : ∀ n, (volume.restrict S).restrict (φ n) = volume.restrict (φ n) := by
    intro n
    rw [Measure.restrict_restrict (hcov.measurableSet n), inter_eq_left.mpr (hφS n)]
  have hre : ∀ n, (symmetricEllipticRF (a n) (b n) (c n)).re = ∫ t in φ n, f t := fun n => by
    rw [← hsub n, ofReal_re]
  by_cases hgood : (0 < A ∧ 0 < B) ∨ (0 < A ∧ 0 < C) ∨ (0 < B ∧ 0 < C)
  · have hRF := tendsto_symmetricEllipticRF_ofReal hA hB hC hpos hA0 hB0 hC0 hgood
    set R := symmetricEllipticRF A B C
    have hI : Tendsto (fun n => ((∫ t in φ n, f t : ℝ) : ℂ)) atTop (𝓝 R) := by
      simp_rw [hsub]; exact hRF
    have hIr : Tendsto (fun n => ∫ t in φ n, f t) atTop (𝓝 R.re) := by
      have := (continuous_re.tendsto _).comp hI
      simpa only [Function.comp_def, ofReal_re] using this
    have hint : Integrable f (volume.restrict S) := by
      refine hcov.integrable_of_integral_norm_bounded (R.re + 1) (fun n => ?_) ?_
      · rw [IntegrableOn, hrr]; exact hfi n
      · filter_upwards [hIr.eventually (eventually_le_nhds (by linarith : R.re < R.re + 1))]
          with n hn
        rw [hrr]
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hn
    have hconv := hcov.integral_tendsto_of_countably_generated hint
    simp only [hrr] at hconv
    exact tendsto_nhds_unique ((continuous_ofReal.tendsto _).comp hconv) hI
  · have hnot : ¬ IntegrableOn f S := by
      intro hint
      have hbd : ∀ n, ∫ t in φ n, f t ≤ ∫ t in S, f t := fun n =>
        setIntegral_mono_set hint (ae_of_all _ fun t => hf0 t)
          (Eventually.of_forall (hφS n))
      have htop : Tendsto (fun n => (symmetricEllipticRF (a n) (b n) (c n)).re) atTop atTop := by
        rcases two_eq_zero_of_not hA0 hB0 hC0 hgood with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
        · rw [h1] at hA; rw [h2] at hB
          exact tendsto_symmetricEllipticRF_re_atTop hA hB hC hpos
        · rw [h1] at hA; rw [h3] at hC
          simpa only [symmetricEllipticRF_comm_right] using
              tendsto_symmetricEllipticRF_re_atTop hA hC hB
            (by filter_upwards [hpos] with n hn; exact ⟨hn.1, hn.2.2, hn.2.1⟩)
        · rw [h2] at hB; rw [h3] at hC
          have := tendsto_symmetricEllipticRF_re_atTop hB hC hA
            (by filter_upwards [hpos] with n hn; exact ⟨hn.2.1, hn.2.2, hn.1⟩)
          simpa only [symmetricEllipticRF_comm_right, symmetricEllipticRF_comm_left] using this
      obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_atTop (∫ t in S, f t))).exists
      rw [hre n] at hn
      linarith [hbd n]
    rw [integral_undef hnot, ofReal_zero]
    rcases two_eq_zero_of_not hA0 hB0 hC0 hgood with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · rw [h1, h2, ofReal_zero, symmetricEllipticRF_zero_zero_ofReal hC0]
    · rw [h1, h3, ofReal_zero, symmetricEllipticRF_comm_right,
          symmetricEllipticRF_zero_zero_ofReal hB0]
    · rw [h2, h3, ofReal_zero, symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right,
        symmetricEllipticRF_zero_zero_ofReal hA0]

/-- The integrand `1/√((a₁ + b₁t²)(a₂ + b₂t²))` is nonnegative and integrable on every `Ioo`
whose closure lies in a set where both quadratics are positive. -/
private lemma integrableOn_inv_sqrt_quadratic_product {a₁ b₁ a₂ b₂ u v : ℝ} {S : Set ℝ}
    (hQ : ∀ t ∈ S, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) (hS : Icc u v ⊆ S) :
    IntegrableOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo u v) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) ?_
  intro t ht
  obtain ⟨q1, q2⟩ := hQ t (hS ht)
  exact (Real.sqrt_pos.mpr (mul_pos q1 q2)).ne'

/-- DLMF 19.29.19 for `0 ≤ y < x` and both quadratics positive on `(y, x)`, **without an
integrability hypothesis**: when the integrand is not integrable two arguments of `R_F` vanish
and both sides are `0` in Lean's totalization. -/
theorem integral_quadratic_product_eq_symmetricEllipticRF {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y)
    (hxy : y < x) (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) := by
  set d := (x - y) / 2 with hd_def
  have hd : 0 < d := by rw [hd_def]; linarith
  set δ : ℕ → ℝ := fun n => d / ((n : ℝ) + 2) with hδ_def
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδd : ∀ n, δ n < d := fun n => by
    rw [hδ_def, div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hlt : ∀ n, y + δ n < x - δ n := fun n => by have := hδd n; rw [hd_def] at this; linarith
  have hIcc : ∀ n, Icc (y + δ n) (x - δ n) ⊆ Ioo y x := fun n t ht =>
    ⟨by linarith [ht.1, hδpos n], by linarith [ht.2, hδpos n]⟩
  set Un : ℕ → ℝ := fun n => quadraticPairU a₁ b₁ a₂ b₂ (x - δ n) (y + δ n) with hUn
  have hcU : ContinuousAt (fun s : ℝ => quadraticPairU a₁ b₁ a₂ b₂ (x - s) (y + s)) 0 := by
    unfold quadraticPairU
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [sub_zero, add_zero]
    nlinarith
  have hU : Tendsto Un atTop (𝓝 (quadraticPairU a₁ b₁ a₂ b₂ x y)) := by
    have := hcU.tendsto.comp hδ0
    simp only [sub_zero, add_zero] at this
    exact this
  have hcov : AECover (volume.restrict (Ioo y x)) atTop
      (fun n => Ioo (y + δ n) (x - δ n)) := by
    refine ⟨(ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_),
      fun n => measurableSet_Ioo⟩
    have hm : 0 < min (t - y) (x - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [hδ0.eventually (gt_mem_nhds hm)] with n hn
    exact ⟨by linarith [min_le_left (t - y) (x - t)], by linarith [min_le_right (t - y) (x - t)]⟩
  exact integral_eq_symmetricEllipticRF_of_aecover hcov
    (fun n => Ioo_subset_Icc_self.trans (hIcc n))
    (fun t => div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (fun n => integrableOn_inv_sqrt_quadratic_product hQ (hIcc n))
    ((hU.pow 2).add_const _) ((hU.pow 2).add_const _) (hU.pow 2)
    (fun n => quadraticPairU_args_pos (by linarith [hδpos n]) (hlt n) fun t ht => hQ t (hIcc n ht))
    (fun n => integral_quadratic_product_eq_symmetricEllipticRF_of_pos
        (by linarith [hδpos n]) (hlt n)
      fun t ht => hQ t (hIcc n ht))

/-- Rewriting `U` of (19.29.19) in the variable `1/x`, for the limit `x → ∞`. -/
private lemma quadU_eq_inv_form {x w A B : ℝ} (hx : 0 < x) (hxw : x ^ 2 - w ^ 2 ≠ 0) :
    (x * A + w * B) / (x ^ 2 - w ^ 2) = (x⁻¹ * A + w * (B / x ^ 2)) / (1 - w ^ 2 * x⁻¹ ^ 2) := by
  have h2e : 1 - w ^ 2 * x⁻¹ ^ 2 = (x ^ 2 - w ^ 2) / x ^ 2 := by field_simp
  rw [h2e]
  field_simp

/-- The case `x = ∞` of (19.29.19): for `0 ≤ y`, both quadratics positive on `(y, ∞)` and
`b₁b₂ > 0`, `∫_y^∞ dt/√((a₁ + b₁t²)(a₂ + b₂t²)) = R_F(b₁b₂y² + a₁b₂, b₁b₂y² + a₂b₁, b₁b₂y²)`
(`U → y√(b₁b₂)` as `x → ∞`), without an integrability hypothesis. -/
theorem integral_Ioi_quadratic_product_eq_symmetricEllipticRF {a₁ b₁ a₂ b₂ y : ℝ} (hy : 0 ≤ y)
    (hQ : ∀ t ∈ Ioi y, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) (hb : 0 < b₁ * b₂) :
    ((∫ t in Ioi y, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (b₁ * b₂ * y ^ 2 + a₁ * b₂ : ℝ) (b₁ * b₂ * y ^ 2 + a₂ * b₁ : ℝ)
        (b₁ * b₂ * y ^ 2 : ℝ) := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδ_def
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n < 1 := fun n => by
    rw [hδ_def, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set X : ℕ → ℝ := fun n => y + n + 2 with hX_def
  have hXtop : Tendsto X atTop atTop :=
    tendsto_atTop_add_const_right _ 2 (tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop)
  have hlt : ∀ n, y + δ n < X n := fun n => by
    have := hδ1 n; simp only [hX_def]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hX0 : ∀ n, 0 < X n := fun n => by
    simp only [hX_def]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hIcc : ∀ n, Icc (y + δ n) (X n) ⊆ Ioi y := fun n t ht => by
    show y < t; linarith [ht.1, hδpos n]
  set Un : ℕ → ℝ := fun n => quadraticPairU a₁ b₁ a₂ b₂ (X n) (y + δ n) with hUn
  -- the limit of `U`
  set g : ℝ × ℝ → ℝ := fun p => (p.1 * √((a₁ + b₁ * p.2 ^ 2) * (a₂ + b₂ * p.2 ^ 2)) +
      p.2 * √((a₁ * p.1 ^ 2 + b₁) * (a₂ * p.1 ^ 2 + b₂))) / (1 - p.2 ^ 2 * p.1 ^ 2) with hg
  have hgc : ContinuousAt g (0, y) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp
  have hpair : Tendsto (fun n => ((X n)⁻¹, y + δ n)) atTop (𝓝 ((0 : ℝ), y)) := by
    refine (hXtop.inv_tendsto_atTop).prodMk_nhds ?_
    simpa using hδ0.const_add y
  have hgv : g (0, y) = y * √(b₁ * b₂) := by simp [hg]
  have hUg : ∀ n, Un n = g ((X n)⁻¹, y + δ n) := by
    intro n
    have hXn := hX0 n
    have hQX := hQ (X n) (hIcc n ⟨(hlt n).le, le_rfl⟩)
    have hdiv : (a₁ * (X n)⁻¹ ^ 2 + b₁) * (a₂ * (X n)⁻¹ ^ 2 + b₂) =
        (a₁ + b₁ * X n ^ 2) * (a₂ + b₂ * X n ^ 2) / (X n ^ 2) ^ 2 := by
      field_simp
    have hsq : √((a₁ * (X n)⁻¹ ^ 2 + b₁) * (a₂ * (X n)⁻¹ ^ 2 + b₂)) =
        √((a₁ + b₁ * X n ^ 2) * (a₂ + b₂ * X n ^ 2)) / X n ^ 2 := by
      rw [hdiv, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    simp only [hUn, hg, quadraticPairU, hsq]
    exact quadU_eq_inv_form hXn (by nlinarith [hlt n, hδpos n])
  have hU : Tendsto Un atTop (𝓝 (y * √(b₁ * b₂))) := by
    rw [← hgv]
    exact (hgc.tendsto.comp hpair).congr fun n => (hUg n).symm
  have hL : (y * √(b₁ * b₂)) ^ 2 = b₁ * b₂ * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]; ring
  have hcov : AECover (volume.restrict (Ioi y)) atTop (fun n => Ioo (y + δ n) (X n)) := by
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_),
      fun n => measurableSet_Ioo⟩
    have ht' : 0 < t - y := sub_pos.mpr ht
    filter_upwards [hδ0.eventually (gt_mem_nhds ht'), hXtop.eventually (eventually_gt_atTop t)]
      with n hn hXn
    exact ⟨by linarith, hXn⟩
  have hA := (hU.pow 2).add_const (a₁ * b₂)
  have hB := (hU.pow 2).add_const (a₂ * b₁)
  have hC := hU.pow 2
  rw [hL] at hA hB hC
  exact integral_eq_symmetricEllipticRF_of_aecover hcov
    (fun n => Ioo_subset_Icc_self.trans (hIcc n))
    (fun t => div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (fun n => integrableOn_inv_sqrt_quadratic_product hQ (hIcc n)) hA hB hC
    (fun n => quadraticPairU_args_pos (by linarith [hδpos n]) (hlt n) fun t ht => hQ t (hIcc n ht))
    (fun n => integral_quadratic_product_eq_symmetricEllipticRF_of_pos
        (by linarith [hδpos n]) (hlt n)
      fun t ht => hQ t (hIcc n ht))

/-- The six orderings of a three-element multiset equality. -/
private lemma multiset_triple_cases {α β γ p q r : ℝ}
    (h : ({α, β, γ} : Multiset ℝ) = {p, q, r}) :
    (α = p ∧ β = q ∧ γ = r) ∨ (α = p ∧ β = r ∧ γ = q) ∨ (α = q ∧ β = p ∧ γ = r) ∨
      (α = q ∧ β = r ∧ γ = p) ∨ (α = r ∧ β = p ∧ γ = q) ∨ (α = r ∧ β = q ∧ γ = p) := by
  have h' : [α, β, γ].Perm [p, q, r] := by
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons] at h
    exact Multiset.coe_eq_coe.mp h
  have hm : α ∈ [p, q, r] := h'.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm
  · rw [hm] at h'
    rcases List.perm_pair.mp h'.cons_inv with h2 | h2 <;>
      simp only [List.cons.injEq, and_true] at h2
    · exact Or.inl ⟨hm, h2⟩
    · exact Or.inr (Or.inl ⟨hm, h2⟩)
  · have h3 : [β, γ].Perm [p, r] := by
      rw [hm] at h'; exact (h'.trans (List.Perm.swap q p [r])).cons_inv
    rcases List.perm_pair.mp h3 with h2 | h2 <;> simp only [List.cons.injEq, and_true] at h2
    · exact Or.inr (Or.inr (Or.inl ⟨hm, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, h2⟩)))
  · have h3 : [β, γ].Perm [p, q] := by
      rw [hm] at h'
      exact (h'.trans ((List.Perm.cons p (List.Perm.swap r q ([] : List ℝ))).trans
        (List.Perm.swap r p [q]))).cons_inv
    rcases List.perm_pair.mp h3 with h2 | h2 <;> simp only [List.cons.injEq, and_true] at h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, h2⟩))))

/-- A function symmetric in its three arguments takes equal values on two triples with the
same multiset of entries. -/
private lemma eq_of_multiset_triple {g : ℝ → ℝ → ℝ → ℂ} (hl : ∀ a b c, g b a c = g a b c)
    (hr : ∀ a b c, g a c b = g a b c) {α β γ p q r : ℝ}
    (h : ({α, β, γ} : Multiset ℝ) = {p, q, r}) : g α β γ = g p q r := by
  have cyc : ∀ a b c, g a b c = g b c a := fun a b c => (hl a b c).symm.trans (hr b c a)
  rcases multiset_triple_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  first
    | rfl
    | exact cyc _ _ _
    | exact (cyc _ _ _).symm
    | exact (hl _ _ _).symm
    | exact (hr _ _ _).symm
    | exact ((hr _ _ _).symm.trans (cyc _ _ _))

/-- `R_F(u + α, u + β, u + γ)` depends only on the multiset `{α, β, γ}`. -/
private lemma symmetricEllipticRF_add_eq_of_multiset {α β γ p q r : ℝ} (u : ℝ)
    (h : ({α, β, γ} : Multiset ℝ) = {p, q, r}) :
    symmetricEllipticRF (u + α : ℝ) (u + β : ℝ) (u + γ : ℝ) =
      symmetricEllipticRF (u + p : ℝ) (u + q : ℝ) (u + r : ℝ) :=
  eq_of_multiset_triple (g := fun a b c => symmetricEllipticRF (u + a : ℝ) (u + b : ℝ) (u + c : ℝ))
    (fun _ _ _ => symmetricEllipticRF_comm_left _ _ _)
        (fun _ _ _ => symmetricEllipticRF_comm_right _ _ _) h

/-- The conversion of `R_F(V + a₁b₂, V + a₂b₁, V)` to Legendre's form in (19.14.4) and
(19.14.8): with `α ≤ β ≤ γ` the ordered permutation of `0, a₁b₂, a₂b₁`, not all zero, and
nonnegative arguments, it equals `(γ - α)^{-1/2} F(φ, k)`, `sin²φ = (γ - α)/(V + γ)`. -/
private lemma symmetricEllipticRF_eq_incompleteEllipticF_of_multiset {a₁ b₁ a₂ b₂ V α β γ : ℝ}
    (hperm : ({α, β, γ} : Multiset ℝ) = {0, a₁ * b₂, a₂ * b₁}) (h₁ : α ≤ β) (h₂ : β ≤ γ)
    (hne : ¬ (a₁ * b₂ = 0 ∧ a₂ * b₁ = 0)) (hA0 : 0 ≤ V + a₁ * b₂) (hB0 : 0 ≤ V + a₂ * b₁)
    (hC0 : 0 ≤ V) :
    symmetricEllipticRF (V + a₁ * b₂ : ℝ) (V + a₂ * b₁ : ℝ) (V : ℝ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin (Real.sqrt ((γ - α) / (V + γ))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  have hmem : ∀ w, w ∈ ({α, β, γ} : Multiset ℝ) → 0 ≤ V + w := by
    intro w hw
    rw [hperm] at hw
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simpa using hC0
    · exact hA0
    · exact hB0
  have hα0 := hmem α (by simp)
  have hβ0 := hmem β (by simp)
  have hγα : α < γ := by
    refine lt_of_le_of_ne (h₁.trans h₂) fun hαγ => hne ?_
    have hβα : β = α := le_antisymm (hαγ ▸ h₂) h₁
    have h0 : (0 : ℝ) ∈ ({α, β, γ} : Multiset ℝ) := by rw [hperm]; simp
    have h1 : a₁ * b₂ ∈ ({α, β, γ} : Multiset ℝ) := by rw [hperm]; simp
    have h2 : a₂ * b₁ ∈ ({α, β, γ} : Multiset ℝ) := by rw [hperm]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      hβα, ← hαγ, or_self] at h0 h1 h2
    exact ⟨h1.trans h0.symm, h2.trans h0.symm⟩
  have hga : 0 < γ - α := by linarith
  have hUγ : 0 < V + γ := by linarith
  -- the amplitude
  set s := (γ - α) / (V + γ) with hs
  have hs0 : 0 < s := div_pos hga hUγ
  have hs1 : s ≤ 1 := (div_le_one hUγ).mpr (by linarith)
  have hsq0 : 0 < √s := Real.sqrt_pos.mpr hs0
  have hsq1 : √s ≤ 1 := Real.sqrt_le_one.mpr hs1
  set φ := Real.arcsin √s with hφ
  have hsinφ : Real.sin φ = √s := Real.sin_arcsin (by linarith) hsq1
  have hφ0 : 0 < φ := Real.arcsin_pos.mpr hsq0
  have hφ1 : φ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hcsc : 1 / Real.sin φ ^ 2 = (V + γ) / (γ - α) := by
    rw [hsinφ, Real.sq_sqrt hs0.le, hs, one_div_div]
  rw [incompleteEllipticF_ofReal_eq_integral,
      ← symmetricEllipticRF_csc_sq_eq_integral hφ0 hφ1, hcsc]
  set k2 := (γ - β) / (γ - α) with hk2
  have hk20 : 0 ≤ k2 := div_nonneg (by linarith [h₂]) hga.le
  have hkk : ((√k2 : ℝ) : ℂ) ^ 2 = (k2 : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt hk20]
  rw [hkk]
  set l := 1 / (γ - α) with hl
  have hl0 : 0 < l := by positivity
  have e1 : (((V + γ) / (γ - α) : ℝ) : ℂ) - 1 = (l : ℂ) * ((V + α : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul]; congr 1; rw [hl]; field_simp [hga.ne']; ring
  have e2 : (((V + γ) / (γ - α) : ℝ) : ℂ) - (k2 : ℂ) =
      (l : ℂ) * ((V + β : ℝ) : ℂ) := by
    rw [← ofReal_sub, ← ofReal_mul]; congr 1; rw [hl, hk2]; field_simp [hga.ne']; ring
  have e3 : ((((V + γ) / (γ - α) : ℝ)) : ℂ) = (l : ℂ) * ((V + γ : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1; rw [hl]; field_simp [hga.ne']
  rw [e1, e2, e3, symmetricEllipticRF_scale hl0]
  have hlsq : ((l : ℂ) ^ (1 / 2 : ℂ))⁻¹ = ((√(γ - α) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hl0.le,
      ← Real.sqrt_eq_rpow, hl, Real.sqrt_div' _ hga.le, Real.sqrt_one]
    push_cast
    rw [inv_div, div_one]
  rw [hlsq, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hga).ne', ofReal_one,
    one_mul]
  have := symmetricEllipticRF_add_eq_of_multiset V hperm
  rw [this, add_zero, symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  exact (symmetricEllipticRF_comm_left _ _ _).symm.trans (symmetricEllipticRF_comm_right _ _ _)

/-- DLMF 19.14.4–19.14.6:
`∫_y^x dt/√((a₁ + b₁t²)(a₂ + b₂t²)) = (γ - α)^{-1/2} F(φ, k)`, `k² = (γ - β)/(γ - α)`,
`sin²φ = (γ - α)/(U² + γ)` with `U` of (19.14.6), `φ ∈ [0, π/2]`. -/
@[dlmf 19.14.E4, dlmf 19.14.E5, dlmf 19.14.E6]
theorem integral_inv_sqrt_two_quadratics {a₁ b₁ a₂ b₂ x y α β γ : ℝ}
    (h : QuadraticProductReductionHyp a₁ b₁ a₂ b₂ x y α β γ) :
    ((∫ t in y..x, (Real.sqrt ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin
            (Real.sqrt ((γ - α) / (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + γ))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  have hxy := h.y_lt_x
  have hy := h.y_nonneg
  rw [intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [inv_eq_one_div]
  rw [integral_quadratic_product_eq_symmetricEllipticRF hy hxy h.pos]
  set U := quadraticPairU a₁ b₁ a₂ b₂ x y with hU
  -- nonnegativity of the arguments
  have hc : ∀ {c d : ℝ}, Continuous fun t : ℝ => c + d * t ^ 2 := by intros; fun_prop
  have endpt : ∀ {c d : ℝ}, (∀ t ∈ Ioo y x, 0 < c + d * t ^ 2) →
      0 ≤ c + d * x ^ 2 ∧ 0 ≤ c + d * y ^ 2 := by
    intro c d hcd
    exact ⟨ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsLT hxy) fun t ht => (hcd t ht).le),
      ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsGT hxy) fun t ht => (hcd t ht).le)⟩
  obtain ⟨px1, py1⟩ := endpt fun t ht => (h.pos t ht).1
  obtain ⟨px2, py2⟩ := endpt fun t ht => (h.pos t ht).2
  have hd : x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have hUe : U = (x * (√(a₁ + b₁ * y ^ 2) * √(a₂ + b₂ * y ^ 2)) +
      y * (√(a₁ + b₁ * x ^ 2) * √(a₂ + b₂ * x ^ 2))) / (x ^ 2 - y ^ 2) := by
    rw [hU, quadraticPairU, Real.sqrt_mul py1, Real.sqrt_mul px1]
  have hB0 : 0 ≤ U ^ 2 + a₂ * b₁ := by
    rw [hUe, ← quadratic_product_sq_identity hd (Real.sq_sqrt px1) (Real.sq_sqrt px2)
      (Real.sq_sqrt py1) (Real.sq_sqrt py2)]
    positivity
  have hA0 : 0 ≤ U ^ 2 + a₁ * b₂ := by
    have e : U = (x * (√(a₂ + b₂ * y ^ 2) * √(a₁ + b₁ * y ^ 2)) +
        y * (√(a₂ + b₂ * x ^ 2) * √(a₁ + b₁ * x ^ 2))) / (x ^ 2 - y ^ 2) := by
      rw [hUe]; ring
    rw [e, ← quadratic_product_sq_identity hd (Real.sq_sqrt px2) (Real.sq_sqrt px1)
      (Real.sq_sqrt py2) (Real.sq_sqrt py1)]
    positivity
  have hC0 : 0 ≤ U ^ 2 := sq_nonneg U
  rw [one_div]
  exact symmetricEllipticRF_eq_incompleteEllipticF_of_multiset h.perm h.le₁ h.le₂
      h.not_all_zero hA0 hB0 hC0

/-- A function continuous on `[y, x]` and positive on `(y, x)` is nonnegative at `x`. -/
private lemma nonneg_right_of_pos_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (hyx : y < x)
    (hpos : ∀ t ∈ Ioo y x, 0 < f t) : 0 ≤ f x :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hyx) fun t ht => (hpos t ht).le)

/-- A function continuous on `[y, x]` and positive on `(y, x)` is nonnegative at `y`. -/
private lemma nonneg_left_of_pos_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (hyx : y < x)
    (hpos : ∀ t ∈ Ioo y x, 0 < f t) : 0 ≤ f y :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hyx) fun t ht => (hpos t ht).le)

/-- The product of the quadratics is nonnegative at both endpoints. -/
private lemma quadratic_product_nonneg {a₁ b₁ a₂ b₂ x y α β γ : ℝ}
    (h : QuadraticProductReductionHyp a₁ b₁ a₂ b₂ x y α β γ) :
    0 ≤ (a₁ + b₁ * x ^ 2) * (a₂ + b₂ * x ^ 2) ∧ 0 ≤ (a₁ + b₁ * y ^ 2) * (a₂ + b₂ * y ^ 2) := by
  have hc : Continuous fun t : ℝ => (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := by fun_prop
  have hp : ∀ t ∈ Ioo y x, 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := fun t ht =>
    mul_pos (h.pos t ht).1 (h.pos t ht).2
  exact ⟨nonneg_right_of_pos_on_Ioo hc h.y_lt_x hp, nonneg_left_of_pos_on_Ioo hc h.y_lt_x hp⟩

/-- DLMF 19.14.7 (the case `y = 0` of 19.14.4–19.14.6): `sin²φ = (γ - α)x²/(a₁a₂ + γx²)`. -/
@[dlmf 19.14.E7]
theorem integral_inv_sqrt_two_quadratics_zero {a₁ b₁ a₂ b₂ x α β γ : ℝ}
    (h : QuadraticProductReductionHyp a₁ b₁ a₂ b₂ x 0 α β γ) :
    ((∫ t in (0 : ℝ)..x, (Real.sqrt ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin (Real.sqrt ((γ - α) * x ^ 2 / (a₁ * a₂ + γ * x ^ 2))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  rw [integral_inv_sqrt_two_quadratics h]
  have hx : 0 < x := h.y_lt_x
  have h0 := (quadratic_product_nonneg h).2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
  have hU : quadraticPairU a₁ b₁ a₂ b₂ x 0 ^ 2 = a₁ * a₂ / x ^ 2 := by
    unfold quadraticPairU
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_mul, sub_zero]
    rw [div_pow, mul_pow, Real.sq_sqrt h0]
    field_simp
  congr 4
  rw [hU, show a₁ * a₂ / x ^ 2 + γ = (a₁ * a₂ + γ * x ^ 2) / x ^ 2 by field_simp,
    div_div_eq_mul_div]

/-- DLMF 19.14.8 (the case `x = ∞`): `∫_y^∞ dt/√((a₁ + b₁t²)(a₂ + b₂t²)) = (γ - α)^{-1/2} F(φ, k)`
with `sin²φ = (γ - α)/(b₁b₂y² + γ)`, for `y ≥ 0`, both quadratics positive on `(y, ∞)`,
`b₁b₂ > 0`, and `α ≤ β ≤ γ` as in (19.14.4). -/
@[dlmf 19.14.E8]
theorem integral_inv_sqrt_two_quadratics_infty {a₁ b₁ a₂ b₂ y α β γ : ℝ} (hy : 0 ≤ y)
    (hpos : ∀ t ∈ Ioi y, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) (hb : 0 < b₁ * b₂)
    (hperm : ({α, β, γ} : Multiset ℝ) = {0, a₁ * b₂, a₂ * b₁}) (h₁ : α ≤ β) (h₂ : β ≤ γ)
    (hne : ¬ (a₁ * b₂ = 0 ∧ a₂ * b₁ = 0)) :
    ((∫ t in Ioi y, (Real.sqrt ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin (Real.sqrt ((γ - α) / (b₁ * b₂ * y ^ 2 + γ))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  simp_rw [inv_eq_one_div]
  rw [integral_Ioi_quadratic_product_eq_symmetricEllipticRF hy hpos hb, one_div]
  -- both leading coefficients are positive
  have hlead : ∀ {c d : ℝ}, (∀ t ∈ Ioi y, 0 < c + d * t ^ 2) → 0 ≤ d := by
    intro c d hcd
    by_contra hd
    replace hd := not_le.mp hd
    have ht : y < |c| / (-d) + y + 1 := by
      have : 0 ≤ |c| / (-d) := div_nonneg (abs_nonneg c) (by linarith)
      linarith
    have h1 := hcd _ ht
    have hdiv : -d * (|c| / (-d)) = |c| := by field_simp [hd.ne]
    have hc := le_abs_self c
    have hz : 0 ≤ |c| / (-d) := div_nonneg (abs_nonneg c) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hz (by linarith : (0 : ℝ) ≤ -d)) hz,
      mul_nonneg (by linarith : (0 : ℝ) ≤ -d) (by linarith : (0 : ℝ) ≤ y + 1),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ -d) hy) hz]
  have hb₁ : 0 < b₁ := lt_of_le_of_ne (hlead fun t ht => (hpos t ht).1) fun h => by
    rw [← h, zero_mul] at hb; exact lt_irrefl _ hb
  have hb₂ : 0 < b₂ := lt_of_le_of_ne (hlead fun t ht => (hpos t ht).2) fun h => by
    rw [← h, mul_zero] at hb; exact lt_irrefl _ hb
  have hsub : Ioo y (y + 1) ⊆ Ioi y := Ioo_subset_Ioi_self
  have hA0 : 0 ≤ b₁ * b₂ * y ^ 2 + a₁ * b₂ := by
    have := nonneg_left_of_pos_on_Ioo (f := fun t => b₁ * b₂ * t ^ 2 + a₁ * b₂) (by fun_prop)
      (lt_add_one y) fun t ht => by
        have := mul_pos hb₂ (hpos t (hsub ht)).1
        linarith
    exact this
  have hB0 : 0 ≤ b₁ * b₂ * y ^ 2 + a₂ * b₁ := by
    have := nonneg_left_of_pos_on_Ioo (f := fun t => b₁ * b₂ * t ^ 2 + a₂ * b₁) (by fun_prop)
      (lt_add_one y) fun t ht => by
        have := mul_pos hb₁ (hpos t (hsub ht)).2
        linarith
    exact this
  exact symmetricEllipticRF_eq_incompleteEllipticF_of_multiset hperm h₁ h₂ hne hA0 hB0
      (by positivity)

/-- DLMF 19.14.9 (the case `a₁ + b₁y² = 0` of 19.14.4–19.14.6):
`sin²φ = (γ - α)(x² - y²)/(γ(x² - y²) - a₁(a₂ + b₂x²))`. -/
@[dlmf 19.14.E9]
theorem integral_inv_sqrt_two_quadratics_left {a₁ b₁ a₂ b₂ x y α β γ : ℝ}
    (h : QuadraticProductReductionHyp a₁ b₁ a₂ b₂ x y α β γ) (hy : a₁ + b₁ * y ^ 2 = 0) :
    ((∫ t in y..x, (Real.sqrt ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin (Real.sqrt ((γ - α) * (x ^ 2 - y ^ 2) /
            (γ * (x ^ 2 - y ^ 2) - a₁ * (a₂ + b₂ * x ^ 2)))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  rw [integral_inv_sqrt_two_quadratics h]
  have hxy : 0 < x ^ 2 - y ^ 2 := by
    have := h.y_nonneg; have := h.y_lt_x; nlinarith
  have h0 := (quadratic_product_nonneg h).1
  have hU : quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 = -a₁ * (a₂ + b₂ * x ^ 2) / (x ^ 2 - y ^ 2) := by
    unfold quadraticPairU
    rw [hy, zero_mul, Real.sqrt_zero, mul_zero, zero_add, div_pow, mul_pow, Real.sq_sqrt h0]
    have hb : b₁ * y ^ 2 = -a₁ := by linarith
    rw [show (a₁ + b₁ * x ^ 2) = b₁ * (x ^ 2 - y ^ 2) by linarith,
      div_eq_div_iff (pow_ne_zero 2 hxy.ne') hxy.ne']
    linear_combination (x ^ 2 - y ^ 2) ^ 2 * (a₂ + b₂ * x ^ 2) * hb
  congr 4
  rw [hU, show -a₁ * (a₂ + b₂ * x ^ 2) / (x ^ 2 - y ^ 2) + γ =
      (γ * (x ^ 2 - y ^ 2) - a₁ * (a₂ + b₂ * x ^ 2)) / (x ^ 2 - y ^ 2) by field_simp; ring,
    div_div_eq_mul_div]

/-- DLMF 19.14.10 (the case `a₁ + b₁x² = 0` of 19.14.4–19.14.6):
`sin²φ = (γ - α)(y² - x²)/(γ(y² - x²) - a₁(a₂ + b₂y²))`. -/
@[dlmf 19.14.E10]
theorem integral_inv_sqrt_two_quadratics_right {a₁ b₁ a₂ b₂ x y α β γ : ℝ}
    (h : QuadraticProductReductionHyp a₁ b₁ a₂ b₂ x y α β γ) (hx : a₁ + b₁ * x ^ 2 = 0) :
    ((∫ t in y..x, (Real.sqrt ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (γ - α))⁻¹ : ℝ) *
        incompleteEllipticF (Real.arcsin (Real.sqrt ((γ - α) * (y ^ 2 - x ^ 2) /
            (γ * (y ^ 2 - x ^ 2) - a₁ * (a₂ + b₂ * y ^ 2)))))
          (Real.sqrt ((γ - β) / (γ - α))) := by
  rw [integral_inv_sqrt_two_quadratics h]
  have hxy : 0 < x ^ 2 - y ^ 2 := by
    have := h.y_nonneg; have := h.y_lt_x; nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt h.y_nonneg h.y_lt_x
  have h0 := (quadratic_product_nonneg h).2
  have hU : quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 = a₁ * (a₂ + b₂ * y ^ 2) / (x ^ 2 - y ^ 2) := by
    unfold quadraticPairU
    rw [hx, zero_mul, Real.sqrt_zero, mul_zero, add_zero, div_pow, mul_pow, Real.sq_sqrt h0]
    have hb : b₁ * x ^ 2 = -a₁ := by linarith
    rw [show (a₁ + b₁ * y ^ 2) = -b₁ * (x ^ 2 - y ^ 2) by linarith,
      div_eq_div_iff (pow_ne_zero 2 hxy.ne') hxy.ne']
    linear_combination (-(x ^ 2 - y ^ 2) ^ 2 * (a₂ + b₂ * y ^ 2)) * hb
  congr 4
  rw [hU, show a₁ * (a₂ + b₂ * y ^ 2) / (x ^ 2 - y ^ 2) + γ =
      (a₁ * (a₂ + b₂ * y ^ 2) + γ * (x ^ 2 - y ^ 2)) / (x ^ 2 - y ^ 2) by field_simp,
    div_div_eq_mul_div, ← neg_div_neg_eq]
  ring_nf

end DLMF.EllipticIntegrals
