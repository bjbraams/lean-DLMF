module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.Normalization
import all DLMF.Lame.AsMathieu.EigenvalueLimit
import all DLMF.Lame.AsMathieu.SpectrumBridge
import all DLMF.Lame.AsMathieu.Reflection
import all DLMF.Lame.AsMathieu.BasicSolution
import all DLMF.Lame.AsMathieu.EllipticData
import all DLMF.Mathieu.SpectralContinuity
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Basic.Eigenfunctions

/-!
# Identification of the normalized limit with Mathieu functions

For `k → 0⁺` with `k²ν(ν+1) = 4θ`, the normalization integral at zero modulus fixes the Mathieu
amplitude. The Lamé cosine and sine modes tend to `mathieuCe` and `mathieuSe` at the reflected
argument `π/2 - x`, with positive mode index in the sine case.
-/

noncomputable section

open Set Filter MeasureTheory DLMF.Elliptic DLMF.Mathieu DLMF.Mathieu.SpectralContinuity
open scoped Real Topology

namespace DLMF.Lame

/-- The integral over `[0,2π]` of an even `π`-periodic function is four times its quarter
integral. -/
private theorem integral_four_of_periodic_even {g : ℝ → ℂ} (hg : Continuous g)
    (hp : Function.Periodic g π) (he : ∀ x, g (-x) = g x) :
    (∫ x in (0 : ℝ)..2 * π, g x) = 4 * (∫ x in (0 : ℝ)..π / 2, g x) := by
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 π) (hg.intervalIntegrable π (2 * π))
  have J := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (π / 2)) (hg.intervalIntegrable (π / 2) π)
  have heq : (∫ x in π..2 * π, g x) = ∫ x in (0 : ℝ)..π, g x := by
    have H' := intervalIntegral.integral_comp_add_right (a := 0) (b := π) g π
    have hp' (x : ℝ) : g (x + π) = g x := hp x
    simpa only [hp', zero_add, ← two_mul] using H'.symm
  have hqr : (∫ x in π / 2..π, g x) = ∫ x in (0 : ℝ)..π / 2, g x := by
    have J' := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) g π
    have hp' (x : ℝ) : g (π - x) = g x := by
      rw [sub_eq_add_neg, add_comm, hp, he]
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at J'
    simpa only [hp'] using J'.symm
  rw [heq] at H
  rw [hqr] at J
  linear_combination -H - 2 * J

/-- The Mathieu sine or cosine mode selected by the parity flag. -/
private def limitMathieuMode (sine : Bool) (m : ℕ) (q : ℝ) (z : ℂ) : ℂ :=
  if sine then mathieuSe m z q else mathieuCe m z q

/-- The characteristic value associated with the selected Mathieu mode. -/
private def limitMathieuEigenvalue (sine : Bool) (m : ℕ) (q : ℝ) : ℝ :=
  if sine then mathieuB m q else mathieuA m q

/-- The derivative at zero for sine modes or the value at zero for cosine modes. -/
private def limitMathieuAmplitude (sine : Bool) (m : ℕ) (q : ℝ) : ℝ :=
  if sine then mathieuSeDerivZero m q else mathieuCeZero m q

/-- The selected initial amplitude is positive for an admissible mode index. -/
private theorem limitMathieuAmplitude_pos (sine : Bool) (m : ℕ) (q : ℝ) :
    0 < limitMathieuAmplitude sine m q := by
  cases sine
  · exact mathieuCeZero_pos m q
  · exact mathieuSeDerivZero_pos m q

/-- At real arguments the Mathieu mode is represented by its real initial amplitude and basic
solution. -/
private theorem limitMathieuMode_ofReal (sine : Bool) (m : ℕ) (q x : ℝ) :
    limitMathieuMode sine m q (x : ℂ) =
      ((limitMathieuAmplitude sine m q *
        limitBasicSolution q sine 0 (limitMathieuEigenvalue sine m q) x : ℝ) : ℂ) := by
  rw [limitBasicSolution_zero_eq_mathieu, Complex.ofReal_mul, ← fundamentalSolution_eq_ofReal]
  cases sine <;> rfl

/-- The square of each selected Mathieu mode is `π`-periodic. -/
private theorem periodic_limitMathieuMode_sq (sine : Bool) (m : ℕ) (q : ℝ)
    (hm : sine = true → m ≠ 0) :
    Function.Periodic (fun x : ℝ => limitMathieuMode sine m q (x : ℂ) ^ 2) π := by
  intro x
  simp only [Complex.ofReal_add]
  cases sine
  · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · simp [limitMathieuMode, mathieuCe_even_add_pi]
    · simp [limitMathieuMode, mathieuCe_odd_add_pi]
  · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := hm rfl; omega⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]
      simp [limitMathieuMode, mathieuSe_even_add_pi]
    · simp [limitMathieuMode, mathieuSe_odd_add_pi]

/-- The squared Mathieu mode integrates to `π/4` on the first quarter period. -/
private theorem integral_limitMathieuMode_sq (sine : Bool) (m : ℕ) (q : ℝ)
    (hm : sine = true → m ≠ 0) :
    (∫ x in (0 : ℝ)..π / 2, limitMathieuMode sine m q (x : ℂ) ^ 2) = (π : ℂ) / 4 := by
  let g (x : ℝ) := limitMathieuMode sine m q (x : ℂ) ^ 2
  have hg : Continuous g := by
    cases sine
    · exact (((isMathieuSolution_mathieuCe m q).differentiable.continuous).comp
        Complex.continuous_ofReal).pow 2
    · exact (((isMathieuSolution_mathieuSe m q).differentiable.continuous).comp
        Complex.continuous_ofReal).pow 2
  have he (x : ℝ) : g (-x) = g x := by
    cases sine <;> simp [g, limitMathieuMode, mathieuCe_neg, mathieuSe_neg]
  have hN : (∫ x in (0 : ℝ)..2 * π, g x) = (π : ℂ) := by
    cases sine
    · exact integral_mathieuCe_sq m q
    · exact integral_mathieuSe_sq (n := m) q
  have H := integral_four_of_periodic_even hg (periodic_limitMathieuMode_sq sine m q hm) he
  rw [hN] at H
  exact (eq_div_iff (by norm_num)).mpr (by linear_combination -H)

/-- At zero modulus the inverse coordinate is reflection about `π/4`. -/
private theorem limitInverseCoordinate_at_zero (x : ℝ) :
    limitInverseCoordinate 0 x = π / 2 - x := by
  rw [limitInverseCoordinate, limitEllipticK_zero, limitEllipticScale_zero, div_one]

/-- At zero modulus the normalization integral is the squared basic solution integrated to `π/2`.
-/
private theorem limitNormalizationIntegral_at_zero (θ : ℝ) (sine : Bool) (a : ℝ) :
    limitNormalizationIntegral θ sine 0 a =
      ∫ x in (0 : ℝ)..π / 2, limitBasicSolution θ sine 0 a x ^ 2 := by
  have hd (x : ℝ) : Real.jacobiDnOfParameter x (limitEllipticParameter 0) = 1 := by
    norm_num [limitEllipticParameter, Real.jacobiDnOfParameter]
  simp only [limitNormalizationIntegral, limitEllipticK_zero, hd, one_mul,
    limitInverseCoordinate_at_zero]
  have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
    (fun x => limitBasicSolution θ sine 0 a x ^ 2) (π / 2)
  simpa only [sub_self, sub_zero] using H

/-- The squared initial amplitude times the normalization integral is `π/4`. -/
private theorem limitMathieuAmplitude_sq_mul_integral (sine : Bool) (m : ℕ) (θ : ℝ)
    (hm : sine = true → m ≠ 0) :
    limitMathieuAmplitude sine m θ ^ 2 *
      limitNormalizationIntegral θ sine 0 (limitMathieuEigenvalue sine m θ) = π / 4 := by
  have H := integral_limitMathieuMode_sq sine m θ hm
  simp_rw [limitMathieuMode_ofReal, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
    mul_pow, intervalIntegral.integral_const_mul, ← limitNormalizationIntegral_at_zero] at H
  exact_mod_cast H

/-- At the limiting eigenvalue normalization gives the reflected Mathieu mode. -/
private theorem limitNormalizedValue_eq_mathieu (sine : Bool) (m : ℕ) (θ x : ℝ)
    (hm : sine = true → m ≠ 0) :
    limitNormalizationIntegral θ sine 0 (limitMathieuEigenvalue sine m θ) ≠ 0 ∧
    (limitNormalizedValue θ sine 0 (limitMathieuEigenvalue sine m θ) x : ℂ) =
      limitMathieuMode sine m θ ((π : ℂ) / 2 - x) := by
  have h := limitMathieuAmplitude_sq_mul_integral sine m θ hm
  refine ⟨fun hz => (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)).ne' ?_, ?_⟩
  · simpa only [hz, mul_zero] using h.symm
  have hc := positive_eq_sqrt_normalization (limitMathieuAmplitude_pos sine m θ) h
  have hx : (π : ℂ) / 2 - x = ((π / 2 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, limitMathieuMode_ofReal, limitNormalizedValue, limitInverseCoordinate_at_zero, ← hc]

/-- Under Mathieu scaling the Lamé cosine mode converges to the reflected Mathieu cosine. -/
private theorem tendsto_lameEc_mathieuCe_of_scaling {θ : ℝ} (m : ℕ) (x : ℝ) {ν k : ℕ → ℝ}
    (hk : Tendsto k atTop (𝓝[>] 0)) (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ) :
    Tendsto (fun j => (Real.lameEc (ν j) m x (k j) : ℂ)) atTop
      (𝓝 (mathieuCe m (π / 2 - x) θ)) := by
  obtain ⟨hA, hAc⟩ := mathieuA_spec m θ
  rw [← limitSpectrum_zero_eq_mathieuSpecA] at hA hAc
  obtain ⟨hI, he⟩ := limitNormalizedValue_eq_mathieu false m θ x (by simp)
  have H := tendsto_lameEigenfunction_of_eigenvalue_limit hk hνk m.bodd false (m / 2) x
    (tendsto_limitEigenvalueTransform_of_mathieu hk hνk m.bodd false (m / 2) hA hAc) hI
  have H' := (Complex.continuous_ofReal.tendsto _).comp H
  change Tendsto (fun j => (Real.lameEc (ν j) m x (k j) : ℂ)) atTop
    (𝓝 (↑(limitNormalizedValue θ false 0 (limitMathieuEigenvalue false m θ) x) : ℂ)) at H'
  rw [he] at H'
  exact H'

/-- Under Mathieu scaling a positive-index Lamé sine mode converges to the reflected Mathieu sine.
-/
private theorem tendsto_lameEs_mathieuSe_of_scaling {θ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (x : ℝ) {ν k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝[>] 0))
    (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ) :
    Tendsto (fun j => (Real.lameEs (ν j) m x (k j) : ℂ)) atTop
      (𝓝 (mathieuSe m (π / 2 - x) θ)) := by
  have hm' : m ≠ 0 := by omega
  obtain ⟨hB, hBc⟩ := mathieuB_spec hm' θ
  rw [← limitSpectrum_zero_eq_mathieuSpecB] at hB hBc
  obtain ⟨hI, he⟩ := limitNormalizedValue_eq_mathieu true m θ x (fun _ => hm')
  have H := tendsto_lameEigenfunction_of_eigenvalue_limit hk hνk (!m.bodd) true ((m - 1) / 2) x
    (tendsto_limitEigenvalueTransform_of_mathieu hk hνk (!m.bodd) true ((m - 1) / 2) hB hBc) hI
  have H' := (Complex.continuous_ofReal.tendsto _).comp H
  change Tendsto (fun j => (Real.lameEs (ν j) m x (k j) : ℂ)) atTop
    (𝓝 (↑(limitNormalizedValue θ true 0 (limitMathieuEigenvalue true m θ) x) : ℂ)) at H'
  rw [he] at H'
  exact H'

end DLMF.Lame
