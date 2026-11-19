/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.Definitions
public import Mathlib.Topology.UniformSpace.UniformConvergence
import DLMF.Gamma.ComplexBinet
import Mathlib.Tactic

/-!
# Stirling's magnitude formula uniformly on vertical strips

Andrews, Askey and Roy, *Special Functions*, Corollaries 1.4.3–1.4.5,
pp. 20–22 (synopsis AAR-1.4.1–1.4.5). Both signs of the imaginary part
are included. Uniformity is with respect to the real part on any compact interval.
Binet's remainder and the bounded-real-part vertical limit in `ComplexBinet` give
convergence along a product filter. Mathlib's product-filter criterion converts this
to uniform convergence; Gamma conjugation supplies the negative imaginary direction.
-/

public section

open Complex ComplexConjugate Filter Set Asymptotics
open scoped Real Topology

namespace DLMF.Gamma

/-- Stirling's Gamma magnitude asymptotic is uniform when the real part stays in a
compact interval. Andrews–Askey–Roy, *Special Functions*, Corollaries 1.4.3–1.4.5,
pp. 20–22 (synopsis AAR-1.4.1–1.4.5); DLMF 5.11.9. The two-sided filter
expresses `|t| → ∞`, retaining both conjugate vertical directions. -/
theorem tendstoUniformlyOn_norm_Gamma_vertical_div (a b : ℝ) :
    TendstoUniformlyOn
      (fun (t : ℝ) (σ : ℝ) => ‖Complex.Gamma (σ + t * Complex.I)‖ /
        (Real.sqrt (2 * Real.pi) * |t| ^ (σ - 1 / 2) *
          Real.exp (-Real.pi * |t| / 2)))
      (fun _ => (1 : ℝ)) (atTop ⊔ atBot) (Set.Icc a b) := by
  let F : ℝ → ℝ → ℝ := fun t σ => ‖Complex.Gamma (σ + t * I)‖ /
    (Real.sqrt (2 * π) * |t| ^ (σ - 1 / 2) * Real.exp (-π * |t| / 2))
  have hpos : TendstoUniformlyOn F (fun _ => (1 : ℝ)) atTop (Icc a b) := by
    apply tendsto_prod_principal_iff.mp
    have hx : (fun p : ℝ × ℝ => p.2) =O[(atTop : Filter ℝ) ×ˢ 𝓟 (Icc a b)]
        (fun _ => (1 : ℝ)) := by
      apply IsBigO.of_bound (max |a| |b|)
      rw [eventually_prod_principal_iff]
      exact Eventually.of_forall fun t σ hσ => by
        simp only [Real.norm_eq_abs, norm_one, mul_one]
        apply abs_le.mpr
        constructor
        · have h := le_max_left |a| |b|
          linarith [neg_abs_le a, hσ.1]
        · exact hσ.2.trans ((le_abs_self b).trans (le_max_right _ _))
    have h := tendsto_norm_Gamma_vertical_div_of_isBigO_one (fun p : ℝ × ℝ => p.2)
        (fun p => p.1) hx (tendsto_fst :
          Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓟 (Icc a b)) atTop)
    convert h using 1
    funext p
    dsimp only [F, Function.HasUncurry.uncurry, Function.hasUncurryBase,
      Function.hasUncurryInduction]
    rw [mul_comm I]
    simp only [id_eq]
  have heven (t σ : ℝ) : F (-t) σ = F t σ := by
    have hz : (σ : ℂ) + (-t : ℝ) * I = conj ((σ : ℂ) + t * I) := by
      simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg]
      ring
    dsimp only [F]
    rw [hz, Gamma_conj, norm_conj, abs_neg]
  have hneg : TendstoUniformlyOn F (fun _ => (1 : ℝ)) atBot (Icc a b) := by
    intro U hU
    have h := tendsto_neg_atBot_atTop.eventually (hpos U hU)
    exact h.mono fun t ht σ hσ => by simpa only [heven] using ht σ hσ
  intro U hU
  rw [eventually_sup]
  exact ⟨hpos U hU, hneg U hU⟩

end DLMF.Gamma
