module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.Branches
import all DLMF.Heun.Pochhammer.LogLift
import all DLMF.Heun.Pochhammer.Path

/-!
# Heun weights on a contour about an arbitrary pair of singularities

The predicate `HeunContourGeometry` ensures that the circles through `ζ` avoid `0, 1, a`. We
continue the three powers of the polynomial orthogonality weight around the loop, identify the
initial and final germs and compute the derivative of the weight.
-/

noncomputable section

open Complex Set TauCeti
open scoped Real

namespace DLMF.Heun

/-- Geometric conditions for the two Pochhammer circles through `ζ` to avoid the finite
singularities `0, 1, a`. -/
private structure HeunContourGeometry (a p₁ p₂ ζ : ℂ) : Prop where
  /-- The circle about `p₁` has nonzero radius. -/
  ne_left : ζ ≠ p₁
  /-- The circle about `p₂` has nonzero radius. -/
  ne_right : ζ ≠ p₂
  /-- Each closed disk excludes every finite Heun singularity other than its center. -/
  circles : ∀ r ∈ ({0, 1, a} : Set ℂ),
    (r = p₁ ∨ ‖ζ - p₁‖ < ‖r - p₁‖) ∧ (r = p₂ ∨ ‖ζ - p₂‖ < ‖r - p₂‖)

/-- An interior base point on the joining segment yields valid circles if other singularities lie
outside both disks. -/
private theorem heunContourGeometry_of_segment {a p₁ p₂ ζ : ℂ} (hp : p₁ ≠ p₂)
    (hζ : ∃ s ∈ Ioo (0 : ℝ) 1, ζ = p₁ + s * (p₂ - p₁))
    (hout : ∀ r ∈ ({0, 1, a} : Set ℂ), r ≠ p₁ → r ≠ p₂ →
      ‖ζ - p₁‖ < ‖r - p₁‖ ∧ ‖ζ - p₂‖ < ‖r - p₂‖) :
    HeunContourGeometry a p₁ p₂ ζ := by
  obtain ⟨s, hs, rfl⟩ := hζ
  let ζ := p₁ + (s : ℂ) * (p₂ - p₁)
  have he₁ : ζ - p₁ = s * (p₂ - p₁) := by dsimp only [ζ]; ring
  have he₂ : ζ - p₂ = (1 - (s : ℂ)) * (p₁ - p₂) := by dsimp only [ζ]; ring
  have hnorm₁ : ‖ζ - p₁‖ = s * ‖p₂ - p₁‖ := by
    rw [he₁, norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]
  have hnorm₂ : ‖ζ - p₂‖ = (1 - s) * ‖p₁ - p₂‖ := by
    rw [he₂, norm_mul, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
  have h₁ : 0 < ‖p₂ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have h₂ : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hlt₁ : ‖ζ - p₁‖ < ‖p₂ - p₁‖ := by
    rw [hnorm₁]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 h₁
  have hlt₂ : ‖ζ - p₂‖ < ‖p₁ - p₂‖ := by
    rw [hnorm₂]
    simpa only [one_mul] using mul_lt_mul_of_pos_right (sub_lt_self 1 hs.1) h₂
  have hz₁ : ζ ≠ p₁ := by
    apply sub_ne_zero.mp
    rw [he₁]
    exact mul_ne_zero (ofReal_ne_zero.mpr hs.1.ne') (sub_ne_zero.mpr hp.symm)
  have hz₂ : ζ ≠ p₂ := by
    apply sub_ne_zero.mp
    rw [he₂, ← ofReal_one, ← ofReal_sub]
    exact mul_ne_zero (ofReal_ne_zero.mpr (sub_pos.mpr hs.2).ne') (sub_ne_zero.mpr hp)
  refine ⟨hz₁, hz₂, fun r hr => ?_⟩
  rcases eq_or_ne r p₁ with rfl | hr₁
  · exact ⟨Or.inl rfl, Or.inr hlt₂⟩
  rcases eq_or_ne r p₂ with rfl | hr₂
  · exact ⟨Or.inr hlt₁, Or.inl rfl⟩
  exact ⟨Or.inr (hout r hr hr₁ hr₂).1, Or.inr (hout r hr hr₁ hr₂).2⟩

/-- The lifted logarithm recovers the displacement from each finite singularity under
exponentiation. -/
private theorem HeunContourGeometry.exp_log {a p₁ p₂ ζ : ℂ} (h : HeunContourGeometry a p₁ p₂ ζ)
    {r : ℂ} (hr : r ∈ ({0, 1, a} : Set ℂ)) (t : ℝ) :
    cexp (pochhammerLog p₁ p₂ ζ r t) = pochhammerLoop p₁ p₂ ζ t - r :=
  exp_pochhammerLog h.ne_left h.ne_right (h.circles r hr).1 (h.circles r hr).2 t

/-- The geometric separation conditions exclude singularities along the loop. -/
private theorem HeunContourGeometry.avoid {a p₁ p₂ ζ : ℂ} (h : HeunContourGeometry a p₁ p₂ ζ)
    (t : ℝ) : ∀ r ∈ ({0, 1, a} : Set ℂ), pochhammerLoop p₁ p₂ ζ t ≠ r :=
  fun _ hr => sub_ne_zero.mp (h.exp_log hr t ▸ Complex.exp_ne_zero _)

/-- A power germ around a finite singularity on the two-center loop without logarithmic offset. -/
private def polynomialContourPower (p₁ p₂ ζ r s : ℂ) : ℝ → ℂ → ℂ :=
  liftedPower (pochhammerLoop p₁ p₂ ζ) (pochhammerLog p₁ p₂ ζ r) r 0 s

/-- The continued product of powers of `z`, `z-1` and `z-a` for Heun polynomials. -/
private def polynomialContourWeight (p₁ p₂ ζ a γ δ ε : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  polynomialContourPower p₁ p₂ ζ 0 γ t z * polynomialContourPower p₁ p₂ ζ 1 δ t z *
    polynomialContourPower p₁ p₂ ζ a ε t z

/-- Each individual power continues along a loop satisfying the separation conditions. -/
private theorem polynomialContourPower_isContinuation {a p₁ p₂ ζ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) {r : ℂ} (hr : r ∈ ({0, 1, a} : Set ℂ)) (s : ℂ) :
    IsAnalyticContinuationAlong (polynomialContourPower p₁ p₂ ζ r s)
      (pochhammerLoop p₁ p₂ ζ) (Icc 0 1) :=
  isAnalyticContinuationAlong_liftedPower (continuousOn_pochhammerLoop p₁ p₂ ζ)
    (continuousOn_pochhammerLog (h.circles r hr).1 (h.circles r hr).2)
    (fun t _ => h.exp_log hr t) 0 s

/-- The polynomial weight continues analytically along the two-center loop. -/
private theorem polynomialContourWeight_isContinuation {a p₁ p₂ ζ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (γ δ ε : ℂ) :
    IsAnalyticContinuationAlong (polynomialContourWeight p₁ p₂ ζ a γ δ ε)
      (pochhammerLoop p₁ p₂ ζ) (Icc 0 1) :=
  ((polynomialContourPower_isContinuation h (r := 0) (by simp) γ).mul
    (polynomialContourPower_isContinuation h (r := 1) (by simp) δ)).mul
    (polynomialContourPower_isContinuation h (r := a) (by simp) ε)

/-- At time zero the polynomial weight uses the branches anchored at `ζ`. -/
private theorem polynomialContourWeight_zero (p₁ p₂ ζ a γ δ ε z : ℂ) :
    polynomialContourWeight p₁ p₂ ζ a γ δ ε 0 z =
      localBranchCpow ζ γ z * localBranchCpow (ζ - 1) δ (z - 1) *
        localBranchCpow (ζ - a) ε (z - a) := by
  simp only [polynomialContourWeight, polynomialContourPower, liftedPower, liftedLog,
    pochhammerLog_zero, pochhammerLoop_zero, localBranchCpow, zero_add, sub_zero]

/-- The polynomial weight returns to its initial branch. -/
private theorem polynomialContourWeight_one (p₁ p₂ ζ a γ δ ε z : ℂ) :
    polynomialContourWeight p₁ p₂ ζ a γ δ ε 1 z =
      polynomialContourWeight p₁ p₂ ζ a γ δ ε 0 z := by
  simp only [polynomialContourWeight, polynomialContourPower, liftedPower, liftedLog,
    pochhammerLog_zero, pochhammerLog_one, pochhammerLoop_zero, pochhammerLoop_one]

/-- The Heun coefficient of the first derivative multiplies the weight to give its derivative. -/
private theorem hasDerivAt_polynomialContourWeight {a p₁ p₂ ζ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (γ δ ε : ℂ) (t : ℝ) :
    let z := pochhammerLoop p₁ p₂ ζ t
    HasDerivAt (polynomialContourWeight p₁ p₂ ζ a γ δ ε t)
      (heunCoeffP a γ δ ε z * polynomialContourWeight p₁ p₂ ζ a γ δ ε t z) z := by
  dsimp only
  have h₀ := hasDerivAt_liftedPower (L := pochhammerLog p₁ p₂ ζ 0)
    (h.avoid t 0 (by simp)) 0 γ
  have h₁ := hasDerivAt_liftedPower (L := pochhammerLog p₁ p₂ ζ 1)
    (h.avoid t 1 (by simp)) 0 δ
  have h₂ := hasDerivAt_liftedPower (L := pochhammerLog p₁ p₂ ζ a)
    (h.avoid t a (by simp)) 0 ε
  refine ((h₀.mul h₁).mul h₂).congr_deriv ?_
  simp only [heunCoeffP, polynomialContourWeight, polynomialContourPower, sub_zero, Pi.mul_apply]
  ring

/-- Lowering all three exponents by one extracts the factor `z(z-1)(z-a)`. -/
private theorem polynomialContourWeight_sub_one {a p₁ p₂ ζ : ℂ}
    (h : HeunContourGeometry a p₁ p₂ ζ) (γ δ ε : ℂ) (t : ℝ) :
    let z := pochhammerLoop p₁ p₂ ζ t
    polynomialContourWeight p₁ p₂ ζ a γ δ ε t z =
      z * (z - 1) * (z - a) * polynomialContourWeight p₁ p₂ ζ a (γ - 1) (δ - 1) (ε - 1) t z := by
  dsimp only
  have h₀ := liftedPower_add_one (offset := 0) (s := γ - 1) (h.exp_log (r := 0) (by simp) t)
  have h₁ := liftedPower_add_one (offset := 0) (s := δ - 1) (h.exp_log (r := 1) (by simp) t)
  have h₂ := liftedPower_add_one (offset := 0) (s := ε - 1) (h.exp_log (r := a) (by simp) t)
  simp only [sub_add_cancel, exp_zero, one_mul, sub_zero] at h₀ h₁ h₂
  simp only [polynomialContourWeight, polynomialContourPower, h₀, h₁, h₂]
  ring

end DLMF.Heun
