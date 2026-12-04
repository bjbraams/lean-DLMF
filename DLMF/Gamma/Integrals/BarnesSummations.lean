/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Integrals.BarnesSecondLemma

/-!
# Barnes's second lemma and very-well-poised Barnes integrals

Andrews, Askey and Roy, *Special Functions*, Theorems 2.4.3, 3.6.1 and 3.6.3.
Vertical contours are oriented upward. Integration in the real height variable
absorbs the factor i in ds, leaving the normalization 1/(2π).
-/

public section

open MeasureTheory

noncomputable section

namespace DLMF.Gamma

namespace BarnesProducts

/-- A ratio of Gamma blocks along a vertical line. Lists retain repeated parameters.
Andrews–Askey–Roy, *Special Functions*, §§2.4, 3.6. -/
@[expose]
def verticalKernel (A B C D : List ℂ) (σ t : ℝ) : ℂ :=
  ((A.map fun a => Complex.Gamma (a + σ + Complex.I * t)).prod *
    (B.map fun b => Complex.Gamma (b - σ - Complex.I * t)).prod) /
  ((C.map fun c => Complex.Gamma (c + σ + Complex.I * t)).prod *
    (D.map fun d => Complex.Gamma (d - σ - Complex.I * t)).prod)

/-- The Gamma-product kernel on the chosen vertical line. -/
theorem verticalKernel_def (A B C D : List ℂ) (σ t : ℝ) :
    verticalKernel A B C D σ t =
      ((A.map fun a => Complex.Gamma (a + σ + Complex.I * t)).prod *
        (B.map fun b => Complex.Gamma (b - σ - Complex.I * t)).prod) /
      ((C.map fun c => Complex.Gamma (c + σ + Complex.I * t)).prod *
        (D.map fun d => Complex.Gamma (d - σ - Complex.I * t)).prod) := rfl

end BarnesProducts

/-- Barnes's second lemma on an explicitly separating vertical line.
Andrews–Askey–Roy, *Special Functions*, Theorem 2.4.3. -/
theorem barnes_second_lemma (a b c d e : ℂ) (σ : ℝ)
    (hplus : ∀ u ∈ [a, b, c], 0 < (u + σ).re)
    (hminus : ∀ u ∈ [d, e], 0 < (u - σ).re) :
    Integrable (BarnesProducts.verticalKernel [a, b, c] [d, e]
      [a + b + c + d + e] [] σ) ∧
    (∫ t : ℝ, BarnesProducts.verticalKernel [a, b, c] [d, e]
      [a + b + c + d + e] [] σ t) / (2 * Real.pi) =
      Complex.Gamma (a + d) * Complex.Gamma (b + d) * Complex.Gamma (c + d) *
        Complex.Gamma (a + e) * Complex.Gamma (b + e) * Complex.Gamma (c + e) /
        (Complex.Gamma (a + b + d + e) * Complex.Gamma (a + c + d + e) *
          Complex.Gamma (b + c + d + e)) := by
  let a' : ℂ := a + σ
  let b' : ℂ := b + σ
  let c' : ℂ := c + σ
  let d' : ℂ := d - σ
  let e' : ℂ := e - σ
  have ha : 0 < a'.re := hplus a (by simp)
  have hb : 0 < b'.re := hplus b (by simp)
  have hc : 0 < c'.re := hplus c (by simp)
  have hd : 0 < d'.re := hminus d (by simp)
  have he : 0 < e'.re := hminus e (by simp)
  have h := barnes_second_lemma_at_zero a' b' c' d' e' ha hb hc hd he
  dsimp only at h
  have hs : a' + b' + c' + d' + e' = a + b + c + d + e + σ := by
    dsimp only [a', b', c', d', e']
    ring
  have hI : BarnesProducts.verticalKernel [a, b, c] [d, e] [a + b + c + d + e] [] σ =
      fun t : ℝ => (Complex.Gamma (a' + Complex.I * t) * Complex.Gamma (b' + Complex.I * t) *
        Complex.Gamma (c' + Complex.I * t) * (Complex.Gamma (d' - Complex.I * t) *
          Complex.Gamma (e' - Complex.I * t))) /
            Complex.Gamma (a' + b' + c' + d' + e' + Complex.I * t) := by
    funext t
    simp only [BarnesProducts.verticalKernel, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hs, a', b', c', d', e']
    ring
  rw [hI]
  refine ⟨h.1, h.2.trans ?_⟩
  have had : a' + d' = a + d := by dsimp only [a', d']; ring
  have hbd : b' + d' = b + d := by dsimp only [b', d']; ring
  have hcd : c' + d' = c + d := by dsimp only [c', d']; ring
  have hae : a' + e' = a + e := by dsimp only [a', e']; ring
  have hbe : b' + e' = b + e := by dsimp only [b', e']; ring
  have hce : c' + e' = c + e := by dsimp only [c', e']; ring
  have hsum (u v : ℂ) : (u + σ) + (v + σ) + d' + e' = u + v + d + e := by
    dsimp only [d', e']
    ring
  rw [had, hbd, hcd, hae, hbe, hce, hsum a b, hsum a c, hsum b c]

/-- The very-well-poised seven-Gamma Barnes evaluation.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.6.1. -/
theorem barnes_very_well_poised_seven (a b c d : ℂ) (σ : ℝ)
    (hplus : ∀ u ∈ [a, 1 + a / 2, b, c, d], 0 < (u + σ).re)
    (hminus : ∀ u ∈ [b - a, 0], 0 < (u - σ).re) :
    Integrable (BarnesProducts.verticalKernel [a, 1 + a / 2, b, c, d] [b - a, 0]
      [a / 2, 1 + a - c, 1 + a - d] [] σ) ∧
    (∫ t : ℝ, BarnesProducts.verticalKernel [a, 1 + a / 2, b, c, d] [b - a, 0]
      [a / 2, 1 + a - c, 1 + a - d] [] σ t) / (2 * Real.pi) =
      Complex.Gamma b * Complex.Gamma c * Complex.Gamma d *
        Complex.Gamma (b + c - a) * Complex.Gamma (b + d - a) /
        (2 * Complex.Gamma (1 + a - c - d) * Complex.Gamma (b + c + d - a)) := by
  sorry

/-- The balanced nine-Gamma Barnes evaluation.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.6.3. -/
theorem barnes_balanced_nine (a b c d e f : ℂ) (σ : ℝ)
    (hbalance : 2 * a + 1 = b + c + d + e + f)
    (hplus : ∀ u ∈ [a, 1 + a / 2, b, c, d, e, f], 0 < (u + σ).re)
    (hminus : ∀ u ∈ [b - a, 0], 0 < (u - σ).re) :
    Integrable (BarnesProducts.verticalKernel [a, 1 + a / 2, b, c, d, e, f]
      [b - a, 0] [a / 2, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a - f] [] σ) ∧
    (∫ t : ℝ, BarnesProducts.verticalKernel [a, 1 + a / 2, b, c, d, e, f]
      [b - a, 0] [a / 2, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a - f] [] σ t) /
        (2 * Real.pi) =
      Complex.Gamma b * Complex.Gamma c * Complex.Gamma d * Complex.Gamma e *
        Complex.Gamma f * Complex.Gamma (b + c - a) * Complex.Gamma (b + d - a) *
        Complex.Gamma (b + e - a) * Complex.Gamma (b + f - a) /
        (2 * Complex.Gamma (1 + a - c - d) * Complex.Gamma (1 + a - c - e) *
          Complex.Gamma (1 + a - c - f) * Complex.Gamma (1 + a - d - e) *
          Complex.Gamma (1 + a - d - f) * Complex.Gamma (1 + a - e - f)) := by
  sorry

end DLMF.Gamma
