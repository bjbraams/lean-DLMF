/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Basic.ModulusPhase
public import DLMF.Airy.Bessel
public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.IntegralTools
import DLMFMathlib.Analysis.Asymptotics.Isometry
import DLMF.Airy.ModulusTools
import DLMF.Airy.Asymptotics.RealRemainders

import DLMF.Airy.Asymptotics.BinomialRemainders
/-!
# Leading real Airy asymptotics

The four real Airy functions and derivatives have their normalized exponential
leading terms on the positive axis (DLMF 9.7.5–9.7.8).
`airyFunction_isEquivalent_airyPrefactor` obtains the first term for every
`AiryKind` from its one-term Poincaré bound. The real equivalents use the
isometric inclusion of real scalars into the complex field.
-/

public noncomputable section

namespace DLMF.Airy
open Complex Filter Asymptotics
open scoped Topology

/-- Each Airy function and its derivative is asymptotic to its exponential
prefactor on the positive real axis. -/
theorem airyFunction_isEquivalent_airyPrefactor (kind : AiryKind) :
    (fun x : ℝ => airyFunction kind x) ~[atTop] (fun x : ℝ => airyPrefactor kind x) := by
  have hζ : Tendsto (fun x : ℝ => (airyZeta x)⁻¹) atTop (𝓝 0) :=
    tendsto_airyZeta.inv_tendsto_atTop
  have hζC : Tendsto (fun x : ℝ => (airyZetaComplex x)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have he := Complex.continuous_ofReal.continuousAt.tendsto.comp hζ
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Function.comp_def]
    rw [RealRemainders.zeta_ofReal hx, ← ofReal_inv]
  have hsmall : (fun x : ℝ => (airyZetaComplex x)⁻¹) =o[atTop] (fun _ => (1 : ℂ)) :=
    (isLittleO_one_iff ℂ).mpr hζC
  have hs : (fun x : ℝ => airyPrefactor kind x / airyZetaComplex x) =o[atTop]
      (fun x : ℝ => airyPrefactor kind x) := by
    simpa only [Pi.mul_apply, div_eq_mul_inv, mul_one] using
      (isBigO_refl (fun x : ℝ => airyPrefactor kind x) atTop).mul_isLittleO hsmall
  exact (IntegralRepresentation.poincare_real kind).trans_isLittleO hs

/-- The positive-axis leading term of real `Ai` (DLMF 9.7.5). -/
theorem Real.airyAi_isEquivalent :
    Real.airyAi ~[atTop] (fun x : ℝ =>
      _root_.Real.exp (-airyZeta x) / (2 * _root_.Real.sqrt _root_.Real.pi *
        x ^ (1 / 4 : ℝ))) := by
  apply (RCLike.isEquivalent_ofReal_iff (K := ℂ)).mp
  exact DLMF.Airy.airyAi_isEquivalent.congr_left (Eventually.of_forall fun x => airyAi_ofReal_eq x)

/-- The positive-axis leading term of real `Bi` (DLMF 9.7.7). -/
theorem Real.airyBi_isEquivalent :
    Real.airyBi ~[atTop] (fun x : ℝ =>
      _root_.Real.exp (airyZeta x) / (_root_.Real.sqrt _root_.Real.pi *
        x ^ (1 / 4 : ℝ))) := by
  apply (RCLike.isEquivalent_ofReal_iff (K := ℂ)).mp
  exact DLMF.Airy.airyBi_isEquivalent.congr_left (Eventually.of_forall fun x => airyBi_ofReal_eq x)

/-- The positive-axis leading term of real `Ai'` (DLMF 9.7.6). -/
theorem Real.airyAiDeriv_isEquivalent :
    Real.airyAiDeriv ~[atTop] (fun x : ℝ =>
      -x ^ (1 / 4 : ℝ) * _root_.Real.exp (-airyZeta x) /
        (2 * _root_.Real.sqrt _root_.Real.pi)) := by
  apply (RCLike.isEquivalent_ofReal_iff (K := ℂ)).mp
  refine ((airyFunction_isEquivalent_airyPrefactor .aiDeriv).congr_left
    (Eventually.of_forall fun x => airyAiDeriv_ofReal_eq x)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [airyPrefactor]
  rw [IntegralRepresentation.cpow_quarter_ofReal hx, RealRemainders.zeta_ofReal hx]
  push_cast
  rw [← ofReal_neg (airyZeta x), ← ofReal_exp]
  rfl

/-- The positive-axis leading term of real `Bi'` (DLMF 9.7.8). -/
theorem Real.airyBiDeriv_isEquivalent :
    Real.airyBiDeriv ~[atTop] (fun x : ℝ =>
      x ^ (1 / 4 : ℝ) * _root_.Real.exp (airyZeta x) / _root_.Real.sqrt _root_.Real.pi) := by
  apply (RCLike.isEquivalent_ofReal_iff (K := ℂ)).mp
  refine ((airyFunction_isEquivalent_airyPrefactor .biDeriv).congr_left
    (Eventually.of_forall fun x => airyBiDeriv_ofReal_eq x)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  dsimp only [airyPrefactor]
  rw [IntegralRepresentation.cpow_quarter_ofReal hx, RealRemainders.zeta_ofReal hx]
  push_cast
  rw [← ofReal_exp]
  rfl
end DLMF.Airy
