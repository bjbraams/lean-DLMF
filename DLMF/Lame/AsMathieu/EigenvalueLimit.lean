module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Lame.AsMathieu.CharacteristicContinuity
import all DLMF.Lame.AsMathieu.SpectrumBridge
import all DLMF.Lame.AsMathieu.EllipticData
import all DLMF.Lame.AsMathieu.Reflection
import all DLMF.Lame.AsMathieu.BasicSolution
import DLMFMathlib.Analysis.ODE.SturmDeformationContinuity
import DLMF.Mathieu.Basic.SpectralExistence

/-!
# Ordered eigenvalue limits for the reflected Lamé problem

A lower spectral bound and continuity of the characteristic function control the ordered
eigenvalues. Under `k²ν(ν+1) = 4θ` as `k → 0⁺`, the transformed Lamé eigenvalue converges to the
member of the limiting spectrum with the same number of predecessors.
-/

noncomputable section

open Set Filter DLMF.Mathieu
open scoped Real Topology

namespace DLMF.Lame

/-- A uniform spatial bound for the absolute reflected potential at modulus `k`. -/
private def limitPotentialBound (θ k : ℝ) : ℝ :=
  4 * |θ| * limitEllipticScale k ^ 2 + 2 * |θ|

/-- The potential bound depends continuously on the modulus. -/
private theorem continuous_limitPotentialBound (θ : ℝ) : Continuous (limitPotentialBound θ) :=
  ((continuous_limitEllipticScale.pow 2).const_mul (4 * |θ|)).add_const _

/-- The characteristic cannot vanish below the negative potential bound. -/
private theorem limitCharacteristic_ne_zero_of_lt (θ k : ℝ) (oddRight oddLeft : Bool) {a : ℝ}
    (ha : a < -limitPotentialBound θ k) : limitCharacteristic θ oddRight oddLeft k a ≠ 0 := by
  obtain ⟨h₀, h₁, hw⟩ := limitBasicSolution_initial_and_isSol θ oddRight k a
  have H := ODE.endpoint_ne_zero_of_lt_neg (L := π / 2) (half_pos Real.pi_pos)
    (fun x _ => abs_lameMathieuPotential_le θ k x) ha hw.hasDerivAt hw.2
    (by cases oddRight <;> norm_num [h₀, h₁, ODE.basicInitValue, ODE.basicInitSlope])
    (by cases oddRight <;> norm_num [h₀, h₁, ODE.basicInitValue, ODE.basicInitSlope])
  cases oddLeft
  · exact H.2
  · exact H.1

/-- At vanishing modulus the ordered spectral value tends to the limit root of the same index. -/
private theorem tendsto_nthLeast_limitSpectrum (θ : ℝ) (oddRight oddLeft : Bool) (j : ℕ)
    {z : ℝ} (hz : z ∈ limitSpectrum θ oddRight oddLeft 0)
    (hzj : (limitSpectrum θ oddRight oddLeft 0 ∩ Iio z).encard = j) :
    Tendsto (fun k => Set.nthLeast (limitSpectrum θ oddRight oddLeft k) j) (𝓝 0) (𝓝 z) := by
  let F := limitCharacteristic θ oddRight oddLeft
  let A := -limitPotentialBound θ 0 - 2
  have hnear : ∀ᶠ k in 𝓝 (0 : ℝ), limitPotentialBound θ k < limitPotentialBound θ 0 + 1 :=
    (continuous_limitPotentialBound θ).continuousAt.tendsto.eventually (Iio_mem_nhds (by linarith))
  have hlow : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ a ≤ A + 1, F k a ≠ 0 := by
    filter_upwards [hnear] with k hk a ha
    exact limitCharacteristic_ne_zero_of_lt θ k oddRight oddLeft (by dsimp only [A] at ha; linarith)
  have heq : ∀ᶠ k in 𝓝 (0 : ℝ),
      {a | A < a ∧ F k a = 0} = limitSpectrum θ oddRight oddLeft k := by
    filter_upwards [hlow] with k hk
    ext a
    rw [mem_limitSpectrum_iff]
    exact ⟨fun h => h.2, fun h => ⟨not_le.mp fun he => hk a
      (he.trans (by linarith)) h, h⟩⟩
  have hz0 : F 0 z = 0 := mem_limitSpectrum_iff.mp hz
  have hzA : A < z :=
    not_le.mp fun he => hlow.self_of_nhds z (he.trans (by linarith)) hz0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := ODE.SturmDeformation.eventually_exists_zero_encard_inter_Iio_eq
    (Y := F) (Y' := fun k a => limitCharacteristicSlope θ oddRight oddLeft k a a)
    isOpen_univ (continuous_limitCharacteristic θ oddRight oddLeft).continuousOn
    (((continuous_limitCharacteristicSlope θ oddRight oddLeft).comp
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1, p.2, p.2)))).continuousOn)
    (fun k _ a _ => hasDerivAt_limitCharacteristic θ oddRight oddLeft k a)
    (fun k _ a _ h => limitCharacteristicSlope_ne_zero θ oddRight oddLeft h) (mem_univ 0)
    (η := 1) one_pos (hlow.mono fun k h x hx => h x hx.2)
    hzA hz0 (heq.self_of_nhds.symm ▸ hzj) hε
  filter_upwards [h, heq] with k hk he
  obtain ⟨a, ha, -, hf, hj⟩ := hk
  rw [he] at hj
  rw [Set.nthLeast_eq_of (mem_limitSpectrum_iff.mpr hf) hj, Real.dist_eq]
  exact ha

/-- A modulus tending to zero from above eventually has square at most one half and lies in
`(0,1)`. -/
private theorem eventually_lame_modulus_small {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝[>] 0)) :
    ∀ᶠ j in atTop, 0 < k j ∧ k j < 1 ∧ k j ^ 2 ≤ 1 / 2 := by
  have h := hk.mono_right nhdsWithin_le_nhds
  filter_upwards [hk.eventually self_mem_nhdsWithin,
    h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj hj'
  change 0 < k j at hj
  change k j < 1 / 2 at hj'
  exact ⟨hj, by linarith, by nlinarith⟩

/-- Under Mathieu scaling each transformed eigenvalue tends to the corresponding ordered limit
root. -/
private theorem tendsto_limitEigenvalueTransform_of_mathieu {θ : ℝ} {ν k : ℕ → ℝ}
    (hk : Tendsto k atTop (𝓝[>] 0)) (hνk : ∀ j, k j ^ 2 * (ν j * (ν j + 1)) = 4 * θ)
    (oddLeft oddRight : Bool) (p : ℕ) {z : ℝ} (hz : z ∈ limitSpectrum θ oddRight oddLeft 0)
    (hzp : (limitSpectrum θ oddRight oddLeft 0 ∩ Iio z).encard = p) :
    Tendsto (fun j => limitEigenvalueTransform θ (k j)
      (Real.lameEigenvalue (ν j) (k j) oddLeft oddRight p)) atTop (𝓝 z) := by
  have H := (tendsto_nthLeast_limitSpectrum θ oddRight oddLeft p hz hzp).comp
    (hk.mono_right nhdsWithin_le_nhds)
  refine H.congr' ?_
  filter_upwards [eventually_lame_modulus_small hk] with j hj
  exact nthLeast_limitSpectrum_eq_lameEigenvalue hj.1 hj.2.1 hj.2.2 (hνk j) _ _ _

end DLMF.Lame
