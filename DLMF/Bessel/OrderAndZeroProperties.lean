/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.SecondKind
public import DLMF.Bessel.DiniZeros
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import DLMF.Bessel.LargeOrder

/-!
# Order dependence and interlacing of cylinder zeros

Olver, *Asymptotics and Special Functions*, Chapter 7, Theorems 6.2–6.4,
7.1–7.2, pp. 245–249. Every zero enumeration here is complete and strictly
increasing, so the index starts at the first positive zero. The derivative is
complex differentiation of a fixed analytic branch; points on its cut are not
silently included as analytic points. Compactness in bounded orders and monotonicity
of the first zero give a zero-free interval uniform over orders bounded away from `-1`.
The normalized power-series tail estimate also gives a uniform zero-free interval for
derivatives of positive orders bounded away from zero.
-/

public noncomputable section

open Complex Set Filter Metric
open scoped Topology ContDiff

namespace DLMF.Bessel

/-- A neighborhood of the positive origin is zero-free uniformly for orders bounded
away from `-1`. Olver, Chapter 7, Lemma 6.1, p. 246. -/
theorem exists_uniform_besselJ_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν x : ℝ, -1 + ε ≤ ν → 0 < x → x ≤ δ →
      besselJ ν x ≠ 0 := by
  let a : ℝ := min (-1 + ε) 0
  have ha : -1 < a := lt_min (by linarith) (by norm_num)
  let F : ℝ × ℝ → ℂ := fun p => regularizedHGFun (∅ : Multiset ℂ)
    {(p.2 : ℂ) + 1} (-((p.1 : ℂ) ^ 2 / 4))
  have hmap : Continuous (fun p : ℝ × ℝ =>
      ((p.2 : ℂ) + 1, -((p.1 : ℂ) ^ 2 / 4))) := by fun_prop
  have hc : Continuous F := by
    simpa only [F, Function.comp_def] using continuous_regularized0F1.comp hmap
  have hzero (ν : ℝ) (hν : ν ∈ Icc a 0) : F (0, ν) ≠ 0 := by
    have hG : Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
      rw [← Gamma_ofReal]
      push_cast
      rfl
    have hG0 : Gamma ((ν : ℂ) + 1) ≠ 0 := by
      rw [hG]
      exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [hν.1])).ne'
    simpa [F, regularizedHGFun_zero, ← Multiset.empty_eq_zero,
      regularizedHGFunCoeff_empty] using inv_ne_zero hG0
  have he : ∀ᶠ x : ℝ in 𝓝 0, ∀ ν ∈ Icc a 0, F (x, ν) ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun ν hν => hc.continuousAt.eventually_ne (hzero ν hν))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp he
  let j : ℝ := sInf {x : ℝ | 0 < x ∧ besselJ 0 x = 0}
  have hj : 0 < j := (sInf_besselJ_zeros_spec (ν := 0) (by norm_num)).1.1
  refine ⟨min (d / 2) (j / 2), by positivity, ?_⟩
  intro ν x hν hx hxδ
  by_cases hν0 : ν ≤ 0
  · have hxball : x ∈ ball (0 : ℝ) d := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
      have hd' := (le_min_iff.mp hxδ).1
      linarith
    have hF := hball hxball ν ⟨(min_le_left _ _).trans hν, hν0⟩
    rw [besselJ_eq_regularized]
    apply mul_ne_zero _ hF
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => (by exact_mod_cast
      (div_pos hx (by norm_num : (0 : ℝ) < 2)).ne' : (x : ℂ) / 2 ≠ 0) h.1
  · have hnupos : 0 < ν := lt_of_not_ge hν0
    have hmon := besselJ_first_zero_lt (ν := 0) (μ := ν) (by norm_num) hnupos
    have hsmall : x < j := by
      have hxj := (le_min_iff.mp hxδ).2
      linarith
    have hpos := (sInf_besselJ_zeros_spec (ν := ν) (by linarith)).2 x
      ⟨hx, hsmall.trans hmon⟩
    intro hJ
    rw [hJ, zero_re] at hpos
    exact (lt_irrefl 0) hpos

/-- Derivatives are zero-free near the positive origin uniformly for orders bounded
away from zero. Olver, Chapter 7, Lemma 6.1, p. 246. -/
theorem exists_uniform_deriv_besselJ_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν x : ℝ, ε ≤ ν → 0 < x → x ≤ δ →
      deriv (besselJ ν) x ≠ 0 := by
  let F : ℝ → ℝ := fun x => (1 + x ^ 2 / (2 * ε)) * Real.exp (x ^ 2 / 4) - 1
  have hcF : Continuous F := by fun_prop
  have heF : ∀ᶠ x : ℝ in 𝓝 0, F x < 1 :=
    hcF.continuousAt.eventually_lt continuousAt_const (by norm_num [F])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp heF
  refine ⟨r / 2, by positivity, ?_⟩
  intro ν x hν hx hxδ hzero
  have hνpos : 0 < ν := hε.trans_le hν
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hν1 : (ν : ℂ) + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < ν + 1 := by linarith
    exact_mod_cast hpos.ne'
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl hx
  let v : ℂ := -((x : ℂ) ^ 2 / 4)
  let A : ℂ := Gamma ((ν : ℂ) + 1) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} v
  let B : ℂ := Gamma ((ν : ℂ) + 1 + 1) *
    regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + 1} v
  let c : ℝ := x ^ 2 / (2 * (ν + 1))
  have hcnonneg : 0 ≤ c := by dsimp [c]; positivity
  have hvnorm : ‖v‖ = x ^ 2 / 4 := by simp [v, norm_pow, Real.norm_of_nonneg hx.le]
  have hA : ‖1 - A‖ ≤ Real.exp (x ^ 2 / 4) - 1 := by
    simpa only [A, hvnorm, norm_sub_rev] using norm_Gamma_mul_regularized0F1_sub_one_le hνpos.le v
  have hB : ‖B‖ ≤ Real.exp (x ^ 2 / 4) := by
    simpa only [B, ofReal_add, ofReal_one, hvnorm] using
      norm_Gamma_mul_regularized0F1_le (ν := ν + 1) (by linarith) v
  have hd := (hasDerivAt_besselJ (ν := (ν : ℂ)) hslit).deriv
  rw [hzero, besselJ_eq_regularized, besselJ_eq_regularized,
    cpow_add _ _ (div_ne_zero hx0 two_ne_zero), cpow_one] at hd
  have hpref : ((x : ℂ) / 2) ^ (ν : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => div_ne_zero hx0 two_ne_zero h.1
  have hk : (ν : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} v =
      (x : ℂ) ^ 2 / 2 * regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1 + 1} v := by
    dsimp only [v]
    linear_combination (norm := (field_simp [hx0, hpref]; ring))
      (-(x : ℂ) / (((x : ℂ) / 2) ^ (ν : ℂ))) * hd
  have hAB : (ν : ℂ) * A = (c : ℂ) * B := by
    dsimp only [A, B, c]
    rw [Gamma_add_one ((ν : ℂ) + 1) hν1]
    push_cast
    field_simp [hν1]
    linear_combination (2 : ℂ) * Gamma ((ν : ℂ) + 1) * hk
  have heq : (ν : ℂ) = (ν : ℂ) * (1 - A) + (c : ℂ) * B := by
    linear_combination hAB
  have hineq : ν ≤ ν * ‖1 - A‖ + c * ‖B‖ := by
    have hn := norm_add_le ((ν : ℂ) * (1 - A)) ((c : ℂ) * B)
    rw [← heq] at hn
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hνpos.le,
      Real.norm_of_nonneg hcnonneg] using hn
  have hc1 : c ≤ x ^ 2 / 2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc2 : x ^ 2 / 2 ≤ ν * (x ^ 2 / (2 * ε)) := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hν)]
  have hfinal : ν ≤ ν * F x := by
    calc
      ν ≤ ν * (Real.exp (x ^ 2 / 4) - 1) + c * Real.exp (x ^ 2 / 4) :=
        hineq.trans (add_le_add (mul_le_mul_of_nonneg_left hA hνpos.le)
          (mul_le_mul_of_nonneg_left hB hcnonneg))
      _ ≤ ν * (Real.exp (x ^ 2 / 4) - 1) +
          (ν * (x ^ 2 / (2 * ε))) * Real.exp (x ^ 2 / 4) := by
        gcongr
        exact hc1.trans hc2
      _ = ν * F x := by dsimp only [F]; ring
  have hxball : x ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  exact (lt_irrefl ν) (hfinal.trans_lt (mul_lt_of_lt_one_right hνpos (hball hxball)))

/-- For an order between `-1` and zero, exactly one pair of nonreal derivative zeros
lies on the imaginary axis; all other zeros of the derivative on the principal
analytic branch are real. Olver, Chapter 7, Theorem 6.2, p. 245. -/
theorem existsUnique_imaginary_deriv_besselJ_zero {ν : ℝ} (hν : -1 < ν) (hν' : ν < 0) :
    ∃ r : ℝ, 0 < r ∧ deriv (besselJ ν) (r * I) = 0 ∧
      deriv (besselJ ν) (-(r * I)) = 0 ∧
      (∀ s : ℝ, 0 < s → deriv (besselJ ν) (s * I) = 0 → s = r) ∧
      ∀ z ∈ slitPlane, deriv (besselJ ν) z = 0 →
        z.im = 0 ∨ z = r * I ∨ z = -(r * I) := by
  sorry

/-- The positive `J` zeros form a complete ordered family that is `C1` and strictly
increasing in the order on `(-1,infinity)`. Olver, Chapter 7, Theorems 6.3–6.4,
p. 246, including the extension of monotonicity discussed there. -/
theorem exists_positive_besselJ_zero_family :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -1 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ besselJ ν (j ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi (-1)) ∧
        StrictMonoOn (fun ν => j ν n) (Ioi (-1)) := by
  sorry

/-- The positive derivative zeros form a complete ordered `C1` family for positive
order, and the first derivative zero exceeds the order. Olver, Chapter 7,
Theorems 6.3–6.4, p. 246. -/
theorem exists_positive_deriv_besselJ_zero_family :
    ∃ j : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, 0 < ν → StrictMono (j ν) ∧ Tendsto (j ν) atTop atTop ∧
        (∀ n : ℕ, 0 < j ν n ∧ deriv (besselJ ν) (j ν n) = 0) ∧
        ν < j ν 0 ∧
        ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, j ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => j ν n) (Ioi 0) := by
  sorry

/-- Ordered function and derivative zeros strictly interlace, including their first
members. Olver, Chapter 7, §6, p. 246. -/
theorem besselJ_deriv_positive_zeros_interlace {ν : ℝ} (hν : 0 < ν)
    (j d : ℕ → ℝ) (hj : StrictMono j) (hd : StrictMono d)
    (hJ : ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j n = x)
    (hD : ∀ x : ℝ, (0 < x ∧ deriv (besselJ ν) x = 0) ↔ ∃ n : ℕ, d n = x) :
    ∀ n : ℕ, d n < j n ∧ j n < d (n + 1) := by
  sorry

/-- Between consecutive positive zeros of one real cylinder function lies exactly
one zero of an independent real cylinder function. Olver, Chapter 7, Theorem 7.1,
p. 248. The coefficient determinant expresses their linear independence. -/
theorem existsUnique_cylinder_zero_between {ν A B C D a b : ℝ}
    (hindependent : A * D - B * C ≠ 0) (ha : 0 < a) (hab : a < b)
    (hleft : A * (besselJ ν a).re + B * (besselY ν a).re = 0)
    (hright : A * (besselJ ν b).re + B * (besselY ν b).re = 0)
    (hnext : ∀ x ∈ Ioo a b, A * (besselJ ν x).re + B * (besselY ν x).re ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ C * (besselJ ν x).re + D * (besselY ν x).re = 0 := by
  sorry

/-- The positive `Y` zeros form a complete ordered `C1` family increasing in the
order for `nu > -1/2`. Olver, Chapter 7, Theorem 7.2, pp. 248–249. -/
theorem exists_positive_besselY_zero_family :
    ∃ y : ℝ → ℕ → ℝ,
      (∀ ν : ℝ, -(1 / 2) < ν → StrictMono (y ν) ∧ Tendsto (y ν) atTop atTop ∧
        (∀ n : ℕ, 0 < y ν n ∧ besselY ν (y ν n) = 0) ∧
        ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y ν n = x) ∧
      ∀ n : ℕ, ContDiffOn ℝ 1 (fun ν => y ν n) (Ioi (-(1 / 2))) ∧
        StrictMonoOn (fun ν => y ν n) (Ioi (-(1 / 2))) := by
  sorry

/-- Ordered `Y` and `J` zeros strictly interlace with `Y` first for `nu > -1/2`.
Olver, Chapter 7, Theorem 7.2, p. 248. -/
theorem besselY_besselJ_positive_zeros_interlace {ν : ℝ} (hν : -(1 / 2) < ν)
    (j y : ℕ → ℝ) (hj : StrictMono j) (hy : StrictMono y)
    (hJ : ∀ x : ℝ, (0 < x ∧ besselJ ν x = 0) ↔ ∃ n : ℕ, j n = x)
    (hY : ∀ x : ℝ, (0 < x ∧ besselY ν x = 0) ↔ ∃ n : ℕ, y n = x) :
    ∀ n : ℕ, y n < j n ∧ j n < y (n + 1) := by
  sorry

end DLMF.Bessel
