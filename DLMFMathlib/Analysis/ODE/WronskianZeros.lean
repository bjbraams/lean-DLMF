/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Separation of zeros from a nonvanishing Wronskian

Two differentiable real functions with nonzero Wronskian cannot share a zero. Rolle's
theorem applied to their quotient shows that two zeros of either function enclose a zero
of the other. Consequently consecutive zeros of one function enclose exactly one zero
of the other. No differential equation or continuous derivative is required.

## Main results

* `ODE.exists_zero_Ioo_of_wronskian_ne_zero`: two zeros enclose a zero of the other function.
* `ODE.existsUnique_zero_Ioo_of_wronskian_ne_zero`: consecutive zeros enclose exactly one zero.
-/

public noncomputable section

open Set

namespace ODE

/-- If the Wronskian of two differentiable real functions never vanishes on a
closed interval, two zeros of the first function enclose a zero of the second. -/
theorem exists_zero_Ioo_of_wronskian_ne_zero {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hW : ∀ x ∈ Icc a b, wronskian u v x ≠ 0)
    (hua : u a = 0) (hub : u b = 0) : ∃ x ∈ Ioo a b, v x = 0 := by
  by_contra hnone
  have hne (x : ℝ) (hx : x ∈ Icc a b) : v x ≠ 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · intro hzero
      apply hW a hx
      simp only [wronskian, hua, hzero, zero_mul, sub_self]
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · intro hzero
      apply hW x hx
      simp only [wronskian, hub, hzero, zero_mul, sub_self]
    exact fun hzero => hnone ⟨x, ⟨hax, hxb⟩, hzero⟩
  have hquot (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun t => u t / v t)
        ((deriv u x * v x - u x * deriv v x) / v x ^ 2) x :=
    (hu x hx).hasDerivAt.div (hv x hx).hasDerivAt (hne x hx)
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx => (hquot x hx).continuousAt.continuousWithinAt)
    (by simp only [hua, hub, zero_div])
    (fun x hx => hquot x (Ioo_subset_Icc_self hx))
  have hn := (div_eq_zero_iff.mp heq).resolve_right (pow_ne_zero 2 (hne x (Ioo_subset_Icc_self hx)))
  apply hW x (Ioo_subset_Icc_self hx)
  dsimp only [wronskian]
  linear_combination -hn

/-- Consecutive zeros of a differentiable real function enclose exactly one zero
of another differentiable real function when their Wronskian is nonzero throughout. -/
theorem existsUnique_zero_Ioo_of_wronskian_ne_zero {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hW : ∀ x ∈ Icc a b, wronskian u v x ≠ 0)
    (hua : u a = 0) (hub : u b = 0) (hu0 : ∀ x ∈ Ioo a b, u x ≠ 0) :
    ∃! x : ℝ, x ∈ Ioo a b ∧ v x = 0 := by
  obtain ⟨x, hx, hzero⟩ := exists_zero_Ioo_of_wronskian_ne_zero hab hu hv hW hua hub
  refine ⟨x, ⟨hx, hzero⟩, ?_⟩
  intro y hy
  by_contra hxy
  have hbetween {l r : ℝ} (hl : l ∈ Ioo a b) (hr : r ∈ Ioo a b)
      (hlr : l < r) (hvl : v l = 0) (hvr : v r = 0) : False := by
    have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1.le hr.2.le
    obtain ⟨t, ht, hzero⟩ := exists_zero_Ioo_of_wronskian_ne_zero hlr
      (fun t ht => hv t (hsub ht)) (fun t ht => hu t (hsub ht))
      (fun t ht h => hW t (hsub ht) (by
        dsimp only [wronskian] at h ⊢
        linear_combination -h)) hvl hvr
    exact hu0 t ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩ hzero
  rcases lt_or_gt_of_ne hxy with hyx | hxy
  · exact hbetween hy.1 hx hyx hy.2 hzero
  · exact hbetween hx hy.1 hxy hzero hy.2

end ODE
