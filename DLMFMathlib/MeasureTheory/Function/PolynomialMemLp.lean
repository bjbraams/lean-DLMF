/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.MeasureTheory.Function.PolynomialMemLp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Nondegenerate polynomial evaluation against measures

If no finite set carries the entire measure, a polynomial that vanishes almost everywhere
is zero. This uses only a measurable commutative integral domain. Over any normed field,
every nonzero polynomial then has strictly positive squared evaluation norm whenever that
square is integrable; no completeness or topology assumption on the measure is added.

The finite-moment evaluation map `TauCeti.polynomialEvalLp` is consequently injective for
both real and complex target scalars. This extends Tau Ceti's polynomial integrability and
`L²` evaluation API directly, using its proved representative lemma rather than unfolding
or copying the map.

## Main results

* `Polynomial.eq_zero_of_ae_eval_eq_zero`: infinite essential support detects polynomials.
* `Polynomial.integral_norm_sq_eval_pos`: positivity of the integrable squared norm.
* `Polynomial.injective_polynomialEvalLp`: injectivity of Tau Ceti's `L²` evaluation map.
-/

public noncomputable section

open MeasureTheory Filter

namespace Polynomial
/-- A polynomial vanishing almost everywhere is zero if no finite set carries the measure. -/
theorem eq_zero_of_ae_eval_eq_zero {R : Type*} [CommRing R] [IsDomain R] [MeasurableSpace R]
    {μ : Measure R} (hμ : ∀ s : Finset R, μ (s : Set R)ᶜ ≠ 0) {P : R[X]}
    (hP : ∀ᵐ x ∂μ, P.eval x = 0) : P = 0 := by
  classical
  by_contra hne
  apply hμ P.roots.toFinset
  exact ae_iff.mp (hP.mono fun x hx => Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hx))
/-- Every nonzero polynomial has positive squared evaluation norm against an infinitely
supported measure when that square is integrable. The field need not be real or complex. -/
theorem integral_norm_sq_eval_pos {K : Type*} [NormedField K] [MeasurableSpace K]
    {μ : Measure K} (hμ : ∀ s : Finset K, μ (s : Set K)ᶜ ≠ 0) {P : K[X]} (hP : P ≠ 0)
    (hi : Integrable (fun x => ‖P.eval x‖ ^ 2) μ) :
    0<∫ x, ‖P.eval x‖ ^ 2 ∂μ := by
  by_contra! hle
  have hz : (∫ x, ‖P.eval x‖ ^ 2 ∂μ) = 0 := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖P.eval x‖) hi).mp hz
  exact hP (eq_zero_of_ae_eval_eq_zero hμ (hAE.mono fun x hx => norm_eq_zero.mp ((pow_eq_zero_iff
    (by decide : 2 ≠ 0)).mp hx)))
/-- Polynomial evaluation into `L²` is injective under finite moments and infinite essential
support, for either real or complex target scalars. -/
theorem injective_polynomialEvalLp {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hμ : ∀ s : Finset ℝ, μ (s : Set ℝ)ᶜ ≠ 0) :
    Function.Injective (TauCeti.polynomialEvalLp 𝕜 hmom) := by
  intro P Q hPQ
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_ae_eval_eq_zero hμ
  have hzero : TauCeti.polynomialEvalLp 𝕜 hmom (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  have hLpzero : ⇑(0 : Lp 𝕜 2 μ) =ᵐ[μ] (0 : ℝ → 𝕜) := Lp.coeFn_zero 𝕜 2 μ
  filter_upwards [TauCeti.coeFn_polynomialEvalLp 𝕜 hmom (P - Q), hLpzero] with x hx h0
  have hcast : algebraMap ℝ 𝕜 ((P - Q).eval x) = 0 := by rw [←hx, hzero]; exact h0
  exact (algebraMap ℝ 𝕜).injective (by simpa only [map_zero] using hcast)
end Polynomial
