module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.Reflection
import all DLMF.Lame.AsMathieu.BasicSolution
import all DLMF.Mathieu.SpectralContinuity
import DLMF.Lame.Existence

/-!
# Identification of the reflected spectrum

Reflection interchanges the two boundary conditions. Positive affine scaling preserves the
order of eigenvalues. At zero modulus the reflected potential is the Mathieu potential.
-/

noncomputable section

open Set Filter DLMF.Elliptic
open scoped Real Topology

namespace DLMF.Lame

open DLMF.EllipticIntegrals.Real

/-- Spectrum of the rescaled separated boundary problem. -/
private def limitSpectrum (θ : ℝ) (oddRight oddLeft : Bool) (k : ℝ) : Set ℝ :=
  ODE.separatedSpectrum (lameMathieuPotential θ k) (π / 2) oddRight oddLeft

/-- Spectral membership is equivalent to vanishing of the characteristic function. -/
private theorem mem_limitSpectrum_iff {θ k a : ℝ} {oddRight oddLeft : Bool} :
    a ∈ limitSpectrum θ oddRight oddLeft k ↔ limitCharacteristic θ oddRight oddLeft k a = 0 :=
  ODE.mem_separatedSpectrum_iff (continuous_lameMathieuPotential θ k) oddRight oddLeft

/-- Reflection exchanges the separated endpoint conditions. -/
private theorem reflectedBC_iff {V w : ℝ → ℝ} {h : ℝ}
    (hw : ODE.IsSturmLiouvilleSolution V h w) (k : ℝ) (oddLeft oddRight : Bool) :
    ODE.SatisfiesSeparatedBC (π / 2) oddRight oddLeft (fun u => w (limitCoordinate k u)) ↔
      ODE.SatisfiesSeparatedBC (limitEllipticK k) oddLeft oddRight w := by
  have hd := funext fun u => (hasDerivAt_sturm_comp_limitCoordinate hw k u).deriv
  simp only [ODE.satisfiesSeparatedBC_iff, hd, limitCoordinate_zero, limitCoordinate_half_pi]
  cases oddLeft <;> cases oddRight <;>
    simp [mul_eq_zero, (limitEllipticScale_pos k).ne', and_comm]

/-- The rescaled spectrum is the image of the Lamé spectrum. -/
private theorem limitSpectrum_eq_image_lameSpectrum {θ ν k : ℝ}
    (hk : k ^ 2 ≤ 1 / 2) (hνk : k ^ 2 * (ν * (ν + 1)) = 4 * θ)
    (oddLeft oddRight : Bool) :
    limitSpectrum θ oddRight oddLeft k =
      limitEigenvalueTransform θ k '' Real.lameSpectrum ν k oddLeft oddRight := by
  ext a
  rw [lameSpectrum_eq_separatedSpectrum]
  have hK : limitEllipticK k = completeEllipticKOfParameter (k ^ 2) := by
    rw [limitEllipticK, limitEllipticParameter_eq hk]
  rw [← hK]
  constructor
  · intro ha
    obtain ⟨y, hy, hb, hne⟩ := ha
    let h := (a + 2 * θ) / (limitEllipticScale k ^ 2)
    let w (x : ℝ) := y (limitInverseCoordinate k x)
    have hw : ODE.IsSturmLiouvilleSolution (lamePotential ν k) h w :=
      unreflected_lameSolution hk hνk hy
    have he : (fun u => w (limitCoordinate k u)) = y := by
      funext u
      change y (limitInverseCoordinate k (limitCoordinate k u)) = y u
      rw [limitInverseCoordinate_inverse]
    have hbc : ODE.SatisfiesSeparatedBC (limitEllipticK k) oddLeft oddRight w :=
      (reflectedBC_iff hw k oddLeft oddRight).mp (he.symm ▸ hb)
    have hwne : w ≠ 0 := by
      intro hz
      apply hne
      rw [← he, hz]
      rfl
    refine ⟨h, ⟨w, hw, hbc, hwne⟩, ?_⟩
    change limitEllipticScale k ^ 2 * ((a + 2 * θ) / limitEllipticScale k ^ 2) - 2 * θ = a
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (limitEllipticScale_pos k).ne'), add_sub_cancel_right]
  · rintro ⟨h, ⟨w, hw, hbc, hne⟩, rfl⟩
    refine ⟨fun u => w (limitCoordinate k u), reflected_lameSolution hk hνk hw,
      (reflectedBC_iff hw k oddLeft oddRight).mpr hbc, fun he => hne ?_⟩
    funext x
    have H := congrFun he (limitInverseCoordinate k x)
    simpa only [limitCoordinate_inverse, Pi.zero_apply] using H

/-- The ordered rescaled eigenvalues correspond to the Lamé eigenvalues. -/
private theorem nthLeast_limitSpectrum_eq_lameEigenvalue {θ ν k : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hk : k ^ 2 ≤ 1 / 2)
    (hνk : k ^ 2 * (ν * (ν + 1)) = 4 * θ) (oddLeft oddRight : Bool) (j : ℕ) :
    Set.nthLeast (limitSpectrum θ oddRight oddLeft k) j =
      limitEigenvalueTransform θ k (Real.lameEigenvalue ν k oddLeft oddRight j) := by
  let h := Real.lameEigenvalue ν k oddLeft oddRight j
  let T := limitEigenvalueTransform θ k
  let S := Real.lameSpectrum ν k oddLeft oddRight
  have hT := limitEigenvalueTransform_strictMono θ k
  have hN := Real.isNthLameEigenvalue_lameEigenvalue (ν := ν) hk0 hk1 oddLeft oddRight j
  rw [limitSpectrum_eq_image_lameSpectrum hk hνk oddLeft oddRight]
  apply Set.nthLeast_eq_of (show T h ∈ T '' S from ⟨h, hN.1, rfl⟩)
  have he : (T '' S) ∩ Iio (T h) = T '' (S ∩ Iio h) := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
      exact ⟨y, ⟨hy, hT.lt_iff_lt.mp hy'⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hT hy'⟩
  rw [he, hT.injective.injOn.encard_image]
  change (Real.lameSpectrum ν k oddLeft oddRight ∩ Iio
    (Real.lameEigenvalue ν k oddLeft oddRight j)).encard = ↑j
  rw [← hN.2.1.cast_ncard_eq, hN.2.2]

open DLMF.Mathieu DLMF.Mathieu.SpectralContinuity

/-- At zero modulus the basic solution is the corresponding Mathieu solution. -/
private theorem limitBasicSolution_zero_eq_mathieu (θ : ℝ) (oddRight : Bool) (a : ℝ) :
    limitBasicSolution θ oddRight 0 a = realFundamentalSolution oddRight a θ := by
  have hV := continuous_lameMathieuPotential θ 0
  obtain ⟨h₀, h₁, hsol⟩ := limitBasicSolution_initial_and_isSol θ oddRight 0 a
  have hd : deriv (realFundamentalSolution oddRight a θ) = realFundamentalDerivative oddRight a θ :=
    funext fun x => (hasDerivAt_realFundamentalSolution oddRight a θ x).deriv
  have hs : ODE.IsSturmLiouvilleSolution (lameMathieuPotential θ 0) a
      (realFundamentalSolution oddRight a θ) := by
    refine ⟨fun x => (hasDerivAt_realFundamentalSolution oddRight a θ x).differentiableAt, ?_⟩
    rw [lameMathieuPotential_zero, hd]
    exact hasDerivAt_realFundamentalDerivative oddRight a θ
  exact ODE.isSturmLiouvilleSolution_eq_of_eq_of_deriv_eq hV hsol hs
    (h₀.trans (realFundamentalSolution_zero oddRight a θ).symm)
    (h₁.trans (by rw [hd]; exact (realFundamentalDerivative_zero oddRight a θ).symm))

/-- At zero modulus the characteristic function is the Mathieu characteristic function. -/
private theorem limitCharacteristic_zero_eq_mathieu (θ : ℝ) (oddRight oddLeft : Bool)
    (a : ℝ) : limitCharacteristic θ oddRight oddLeft 0 a =
      characteristicValue (!oddLeft) oddRight a θ := by
  have hd : deriv (realFundamentalSolution oddRight a θ) = realFundamentalDerivative oddRight a θ :=
    funext fun x => (hasDerivAt_realFundamentalSolution oddRight a θ x).deriv
  change (if oddLeft then limitBasicSolution θ oddRight 0 a (π / 2)
    else deriv (limitBasicSolution θ oddRight 0 a) (π / 2)) = _
  rw [limitBasicSolution_zero_eq_mathieu, hd]
  cases oddLeft <;> rfl

/-- The even endpoint problem at zero modulus gives the Mathieu A spectrum. -/
private theorem limitSpectrum_zero_eq_mathieuSpecA (θ : ℝ) (m : ℕ) :
    limitSpectrum θ false m.bodd 0 = mathieuSpecA m θ := by
  ext a
  rw [mem_limitSpectrum_iff, limitCharacteristic_zero_eq_mathieu, mathieuSpecA_eq]
  have he : (!m.bodd) = decide (Even m) := by
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩ <;> simp [Nat.bodd_mul]
  rw [he]
  rfl

/-- The odd endpoint problem at zero modulus gives the Mathieu B spectrum. -/
private theorem limitSpectrum_zero_eq_mathieuSpecB (θ : ℝ) (m : ℕ) :
    limitSpectrum θ true (!m.bodd) 0 = mathieuSpecB m θ := by
  ext a
  rw [mem_limitSpectrum_iff, limitCharacteristic_zero_eq_mathieu, mathieuSpecB_eq]
  have he : (!m.bodd) = decide (Even m) := by
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩ <;> simp [Nat.bodd_mul]
  rw [he]
  rfl

end DLMF.Lame
