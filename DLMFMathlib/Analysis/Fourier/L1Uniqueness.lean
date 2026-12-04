/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the Fourier transform on L1

Andrews, Askey and Roy, *Special Functions*, Theorem 6.5.1, pp. 306–307.
Equality is almost everywhere; no continuity
hypothesis is imposed on the original integrable functions. The scalar theorem
extends to complex Banach-valued functions on finite-dimensional real inner-product spaces.
-/

public section

open MeasureTheory

namespace MeasureTheory.Integrable

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Two integrable functions with equal Fourier transforms agree almost everywhere.
Andrews–Askey–Roy, *Special Functions*, Theorem 6.5.1, pp. 306–307.
The measure is the canonical Euclidean volume. -/
theorem ae_eq_of_fourier_eq {f g : V → F} (hf : Integrable f) (hg : Integrable g)
    (hFourier : FourierTransform.fourier f = FourierTransform.fourier g) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
    fun u hu hsupp => ?_
  have h₂ : HasCompactSupport (Complex.ofRealCLM ∘ u) := hsupp.comp_left rfl
  set ψ : SchwartzMap V ℂ := h₂.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu)
  have hF : FourierTransform.fourier
      ((FourierTransformInv.fourierInv ψ : SchwartzMap V ℂ) : V → ℂ) = ψ := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (⇑) (FourierInvPair.fourier_fourierInv_eq (F := SchwartzMap V ℂ) ψ)
  have key : ∀ h : V → F, Integrable h → ∫ x, u x • h x =
      ∫ ξ, (FourierTransformInv.fourierInv ψ : SchwartzMap V ℂ) ξ •
        FourierTransform.fourier h ξ := by
    intro h hh
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner
      ((FourierTransformInv.fourierInv ψ : SchwartzMap V ℂ).integrable (μ := volume)) hh
    rw [show (∫ ξ, (FourierTransformInv.fourierInv ψ : SchwartzMap V ℂ) ξ •
        FourierTransform.fourier h ξ) = ∫ x, FourierTransform.fourier
          ((FourierTransformInv.fourierInv ψ : SchwartzMap V ℂ) : V → ℂ) x • h x by
      simpa using! hflip.symm, hF]
    congr 1
  rw [key f hf, key g hg, hFourier]

/-- An integrable function with identically zero Fourier transform vanishes almost
everywhere. Andrews–Askey–Roy, *Special Functions*, Theorem 6.5.1, pp. 306–307.
-/
theorem ae_eq_zero_of_fourier_eq_zero {f : V → F} (hf : Integrable f)
    (hFourier : FourierTransform.fourier f = 0) : f =ᵐ[volume] 0 := by
  apply hf.ae_eq_of_fourier_eq (integrable_zero V F volume)
  rw [hFourier]
  ext x
  simp [Real.fourier_eq]

end MeasureTheory.Integrable
