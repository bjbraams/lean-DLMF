/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Decaying monotone derivative chains

A monotone derivative with zero limit is one-sided in sign and absolutely integrable
on a ray when its primitive also tends to zero. If the primitive is nonnegative,
its derivative is nonpositive. Iterating this argument shows that every even jet
of a nonnegative decaying monotone derivative chain is nonnegative.

A zero initial jet vanishes on the ray, whereas a positive even initial jet forces
the next even initial jet to be positive. The zero-derivative uniqueness lemma allows
values in any real normed vector space and does not require completeness.

The proofs use Mathlib's mean-value monotonicity criterion, uniqueness for zero
within derivatives on convex sets, and the improper fundamental theorem of calculus.
-/

public noncomputable section
open Set Filter
open scoped Topology

namespace Real
/-- A nonnegative decaying function has a nonpositive monotone decaying derivative. -/
theorem nonpos_of_monotone_derivative_tendsto_zero {a : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt f (g x) (Ici a) x)
    (hf : ∀ x ∈ Ici a, 0 ≤ f x)
    (hm : MonotoneOn g (Ici a) ∨ AntitoneOn g (Ici a))
    (hlf : Tendsto f atTop (𝓝 0)) (hlg : Tendsto g atTop (𝓝 0)) :
    ∀ x ∈ Ici a, g x ≤ 0 := by
  have hupper {u : ℝ → ℝ} (hu : MonotoneOn u (Ici a))
      (hl : Tendsto u atTop (𝓝 0)) (x : ℝ) (hx : x ∈ Ici a) : u x ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hu hx (le_trans hx hxy) hxy
  rcases hm with hm | hm
  · exact hupper hm hlg
  have hg (x : ℝ) (hx : x ∈ Ici a) : 0 ≤ g x := by
    apply le_of_tendsto hlg
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hm hx (le_trans hx hxy) hxy
  have hfmono : MonotoneOn f (Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      (fun x hx => hg x (interior_subset hx))
  have hfzero (x : ℝ) (hx : x ∈ Ici a) : f x = 0 := le_antisymm (hupper hfmono hlf x hx) (hf x hx)
  intro x hx
  have hzero : HasDerivWithinAt f 0 (Ici a) x :=
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem hfzero hx
  have hu := (uniqueDiffOn_Ici a) x hx
  have h₁ := (hd x hx).derivWithin hu
  have h₂ := hzero.derivWithin hu
  linarith only [h₁, h₂]
/-- Even members of a decaying monotone derivative chain preserve the initial sign. -/
theorem even_nonneg_of_monotone_derivative_chain {a : ℝ} (F : ℕ → ℝ → ℝ)
    (hd : ∀ j, ∀ x ∈ Ici a, HasDerivWithinAt (F j) (F (j + 1) x) (Ici a) x)
    (hm : ∀ j, MonotoneOn (F j) (Ici a) ∨ AntitoneOn (F j) (Ici a))
    (hl : ∀ j, Tendsto (F j) atTop (𝓝 0)) (hf : ∀ x ∈ Ici a, 0 ≤ F 0 x) :
    ∀ n, ∀ x ∈ Ici a, 0 ≤ F (2 * n) x := by
  intro n
  induction n with
  | zero => simpa only [Nat.mul_zero] using hf
  | succ n ih =>
    have hneg := nonpos_of_monotone_derivative_tendsto_zero
      (hd (2 * n)) ih (hm (2 * n + 1)) (hl (2 * n)) (hl (2 * n + 1))
    have hdn : ∀ x ∈ Ici a, HasDerivWithinAt (-F (2 * n + 1))
        ((-F (2 * (n + 1))) x) (Ici a) x := by
      intro x hx
      simpa only [Pi.neg_apply, show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using
        (hd (2 * n + 1) x hx).neg
    have hmn : MonotoneOn (-F (2 * (n + 1))) (Ici a) ∨
        AntitoneOn (-F (2 * (n + 1))) (Ici a) := by
      rcases hm (2 * (n + 1)) with h | h
      · exact Or.inr h.neg
      · exact Or.inl h.neg
    have ht₁ : Tendsto (-F (2 * n + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => -F (2 * n + 1) x) atTop (𝓝 0) := by
        simpa only [neg_zero] using (hl (2 * n + 1)).neg
      exact h.congr' (Eventually.of_forall fun x => by simp only [Pi.neg_apply])
    have ht₂ : Tendsto (-F (2 * (n + 1))) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => -F (2 * (n + 1)) x) atTop (𝓝 0) := by
        simpa only [neg_zero] using (hl (2 * (n + 1))).neg
      exact h.congr' (Eventually.of_forall fun x => by simp only [Pi.neg_apply])
    have hh := nonpos_of_monotone_derivative_tendsto_zero hdn
      (by simpa only [Pi.neg_apply, neg_nonneg] using hneg) hmn ht₁ ht₂
    simpa only [Pi.neg_apply, neg_nonpos] using hh

/-- A monotone decaying derivative is absolutely integrable on its ray. -/
theorem integrableOn_of_monotone_derivative_tendsto_zero {a : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt f (g x) (Ici a) x)
    (hm : MonotoneOn g (Ici a) ∨ AntitoneOn g (Ici a))
    (hlf : Tendsto f atTop (𝓝 0)) (hlg : Tendsto g atTop (𝓝 0)) :
    MeasureTheory.IntegrableOn g (Ioi a) := by
  have hda (x : ℝ) (hx : x ∈ Ioi a) : HasDerivAt f (g x) x :=
    (hd x hx.le).hasDerivAt (Ici_mem_nhds hx)
  rcases hm with hm | hm
  · apply MeasureTheory.integrableOn_Ioi_deriv_of_nonpos 
      ((hd a le_rfl).continuousWithinAt) hda _ hlf
    intro x hx
    apply ge_of_tendsto hlg
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hm hx.le (le_trans hx.le hxy) hxy
  · apply MeasureTheory.integrableOn_Ioi_deriv_of_nonneg 
      ((hd a le_rfl).continuousWithinAt) hda _ hlf
    intro x hx
    apply le_of_tendsto hlg
    filter_upwards [eventually_ge_atTop x] with y hxy
    exact hm hx.le (le_trans hx.le hxy) hxy

/-- A monotone function tending to zero and zero at the start of a ray vanishes on it. -/
theorem eq_zero_of_monotone_tendsto_zero {a : ℝ} {g : ℝ → ℝ}
    (hm : MonotoneOn g (Ici a) ∨ AntitoneOn g (Ici a))
    (hl : Tendsto g atTop (𝓝 0)) (ha : g a = 0) : ∀ x ∈ Ici a, g x = 0 := by
  intro x hx
  rcases hm with hm | hm
  · have h₁ : 0 ≤ g x := by simpa only [ha] using hm le_rfl hx hx
    have h₂ : g x ≤ 0 := by
      apply ge_of_tendsto hl
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hm hx (le_trans hx hxy) hxy
    exact le_antisymm h₂ h₁
  · have h₁ : g x ≤ 0 := by simpa only [ha] using hm le_rfl hx hx
    have h₂ : 0 ≤ g x := by
      apply le_of_tendsto hl
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hm hx (le_trans hx hxy) hxy
    exact le_antisymm h₁ h₂

/-- A function with zero derivative on a ray and zero limit at infinity is zero there. -/
theorem eq_zero_of_hasDerivWithinAt_eq_zero_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} {f : ℝ → E}
    (hd : ∀ x ∈ Ici a, HasDerivWithinAt f 0 (Ici a) x)
    (hl : Tendsto f atTop (𝓝 0)) : ∀ x ∈ Ici a, f x = 0 := by
  have heq (x : ℝ) (hx : x ∈ Ici a) : f x = f a := by
    apply (convex_Ici a).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hd y hy).differentiableWithinAt) _ hx (le_refl a)
    intro y hy
    simpa using (hd y hy).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici a) y hy)
  have ht : Tendsto (fun _ : ℝ => f a) atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards [eventually_ge_atTop a] with x hx using heq x hx
  have hzero : f a = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  intro x hx
  rw [heq x hx, hzero]

end Real

namespace Real
/-- A positive even initial jet forces the next even initial jet to be positive. -/
theorem even_jet_pos_of_monotone_derivative_chain {a : ℝ} (F : ℕ → ℝ → ℝ)
    (hd : ∀ j, ∀ x ∈ Ici a, HasDerivWithinAt (F j) (F (j + 1) x) (Ici a) x)
    (hm : ∀ j, MonotoneOn (F j) (Ici a) ∨ AntitoneOn (F j) (Ici a))
    (hl : ∀ j, Tendsto (F j) atTop (𝓝 0))
    (hf : ∀ x ∈ Ici a, 0 ≤ F 0 x) {k : ℕ} (hp : 0 < F (2 * k) a) :
    0 < F (2 * (k + 1)) a := by
  have hn := even_nonneg_of_monotone_derivative_chain F hd hm hl hf (k + 1) a le_rfl
  by_contra h
  have hz := eq_zero_of_monotone_tendsto_zero (hm (2 * (k + 1))) (hl (2 * (k + 1)))
    (le_antisymm (le_of_not_gt h) hn)
  have hz₁ : ∀ x ∈ Ici a, F (2 * k + 1) x = 0 := by
    apply eq_zero_of_hasDerivWithinAt_eq_zero_tendsto _ (hl (2 * k + 1))
    intro x hx
    simpa only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hz x hx] using
      hd (2 * k + 1) x hx
  have hz₀ : ∀ x ∈ Ici a, F (2 * k) x = 0 := by
    apply eq_zero_of_hasDerivWithinAt_eq_zero_tendsto _ (hl (2 * k))
    intro x hx
    simpa only [hz₁ x hx] using hd (2 * k) x hx
  exact (ne_of_gt hp) (hz₀ a le_rfl)
end Real
