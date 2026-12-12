module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.Branches
import all DLMF.Heun.Pochhammer.LogLift
import all DLMF.Heun.Pochhammer.Path
import all DLMF.Heun.Pochhammer.EigenfunctionLift

/-!
# Heun weights on the Pochhammer contour about zero and one

For `0 < ζ < 1`, `|a| > 1` and `|a-1| > 1-ζ`, the two circles avoid the singularities and stay
in the eigenfunction domain. We continue the factors of `z^γ (1-z)^δ (z-a)^ε`, compute the
derivative of their product and show that the weight returns to its initial germ.
-/

noncomputable section

open Complex Set Filter TauCeti
open scoped Real Topology

namespace DLMF.Heun

/-- Distances of an interior real base point to the endpoints of the unit interval. -/
private theorem norm_basePoint {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) :
    ‖(ζ : ℂ)‖ = ζ ∧ ‖(ζ : ℂ) - 1‖ = 1 - ζ := by
  refine ⟨by rw [norm_real, Real.norm_of_nonneg hζ.1.le], ?_⟩
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hζ.2.le), neg_sub]

/-- Each finite singularity is the center of its circle or lies strictly outside it. -/
private theorem heunContour_geometry {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖)
    {r : ℂ} (hr : r = 0 ∨ r = 1 ∨ r = a) :
    (r = 0 ∨ ‖(ζ : ℂ) - 0‖ < ‖r - 0‖) ∧ (r = 1 ∨ ‖(ζ : ℂ) - 1‖ < ‖r - 1‖) := by
  obtain ⟨h₀, h₁⟩ := norm_basePoint hζ
  rcases hr with rfl | rfl | rfl
  · refine ⟨Or.inl rfl, Or.inr ?_⟩
    rw [h₁, zero_sub, norm_neg, norm_one]
    exact sub_lt_self 1 hζ.1
  · exact ⟨Or.inr (by simpa only [sub_zero, h₀, norm_one] using hζ.2), Or.inl rfl⟩
  · exact ⟨Or.inr (by simpa only [sub_zero, h₀] using hζ.2.trans ha),
      Or.inr (by rw [h₁]; exact ha₁)⟩

/-- The continued logarithm exponentiates to the displacement from the singularity. -/
private theorem heunContour_exp_log {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖)
    {r : ℂ} (hr : r = 0 ∨ r = 1 ∨ r = a) (t : ℝ) :
    cexp (pochhammerLog 0 1 ζ r t) = pochhammerLoop 0 1 ζ t - r := by
  obtain ⟨h₀, h₁⟩ := heunContour_geometry hζ ha ha₁ hr
  have hζn : (ζ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hζ.1.ne'
  have hζn' : (ζ : ℂ) ≠ 1 := by exact_mod_cast hζ.2.ne
  exact exp_pochhammerLog hζn hζn' h₀ h₁ t

/-- The two circles avoid all three finite Heun singularities. -/
private theorem heunContour_ne {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖)
    {r : ℂ} (hr : r = 0 ∨ r = 1 ∨ r = a) (t : ℝ) :
    pochhammerLoop 0 1 ζ t ≠ r :=
  sub_ne_zero.mp (heunContour_exp_log hζ ha ha₁ hr t ▸ Complex.exp_ne_zero _)

/-- The Pochhammer loop stays in the union of the eigenfunction disks. -/
private theorem heunContour_mem_eigenfunctionDisk {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖) (t : ℝ) :
    pochhammerLoop 0 1 ζ t ∈ heunEigenfunctionDisk a := by
  obtain ⟨h₀, h₁⟩ := norm_basePoint hζ
  have hLeft (s : ℝ) : circleArc 0 ζ s ∈ Metric.ball 0 ‖a‖ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_circleArc_sub_center, sub_zero, h₀]
    exact hζ.2.trans ha
  have hRight (s : ℝ) : circleArc 1 ζ s ∈ Metric.ball 1 (heunLocalRadius (1 - a)) := by
    rw [Metric.mem_ball, dist_eq_norm, norm_circleArc_sub_center, h₁, heunLocalRadius,
      lt_min_iff, norm_sub_rev (1 : ℂ)]
    exact ⟨sub_lt_self 1 hζ.1, ha₁⟩
  rw [pochhammerLoop_eq_quarterJoin]
  simp only [heunEigenfunctionDisk, quarterJoin]
  split_ifs
  · exact Or.inr (hRight _)
  · exact Or.inl (hLeft _)
  · exact Or.inr (hRight _)
  · exact Or.inl (hLeft _)

/-- The branch of a power continued around the loop about zero and one. -/
private def heunContourPower (ζ : ℝ) (r offset s : ℂ) : ℝ → ℂ → ℂ :=
  liftedPower (pochhammerLoop 0 1 ζ) (pochhammerLog 0 1 ζ r) r offset s

/-- The lifted power germs continue analytically along the full loop. -/
private theorem heunContourPower_isContinuation {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖)
    {r : ℂ} (hr : r = 0 ∨ r = 1 ∨ r = a) (offset s : ℂ) :
    IsAnalyticContinuationAlong (heunContourPower ζ r offset s)
      (pochhammerLoop 0 1 ζ) (Icc 0 1) := by
  obtain ⟨h₀, h₁⟩ := heunContour_geometry hζ ha ha₁ hr
  exact isAnalyticContinuationAlong_liftedPower (continuousOn_pochhammerLoop 0 1 ζ)
    (continuousOn_pochhammerLog h₀ h₁) (fun t _ => heunContour_exp_log hζ ha ha₁ hr t) offset s

/-- The initial power uses the base-point logarithm and the chosen offset. -/
private theorem heunContourPower_zero (ζ : ℝ) (r offset s z : ℂ) :
    heunContourPower ζ r offset s 0 z =
      cexp (s * (offset + log ((ζ : ℂ) - r) + log ((z - r) / ((ζ : ℂ) - r)))) := by
  simp only [heunContourPower, liftedPower, liftedLog, pochhammerLog_zero, pochhammerLoop_zero,
    add_assoc]

/-- The power returns to its initial branch after the commutator loop. -/
private theorem heunContourPower_one (ζ : ℝ) (r offset s z : ℂ) :
    heunContourPower ζ r offset s 1 z = heunContourPower ζ r offset s 0 z := by
  simp only [heunContourPower, liftedPower, liftedLog, pochhammerLog_zero, pochhammerLog_one,
    pochhammerLoop_zero, pochhammerLoop_one]

/-- The logarithmic correction changing the factor `z - 1` to `1 - z`. -/
private def heunContourOffset (ζ : ℝ) : ℂ :=
  log (1 - (ζ : ℂ)) - log ((ζ : ℂ) - 1)

/-- Exponentiating the logarithmic correction changes the sign. -/
private theorem exp_heunContourOffset {ζ : ℝ} (hζ : ζ < 1) :
    cexp (heunContourOffset ζ) = -1 := by
  have h : (ζ : ℂ) ≠ 1 := by exact_mod_cast hζ.ne
  rw [heunContourOffset, Complex.exp_sub, Complex.exp_log (sub_ne_zero.mpr h.symm),
    Complex.exp_log (sub_ne_zero.mpr h), div_eq_iff (sub_ne_zero.mpr h)]
  ring

/-- The continued product of powers of `z`, `1-z` and `z-a`. -/
private def heunContourWeight (ζ : ℝ) (a γ δ ε : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  heunContourPower ζ 0 0 γ t z * heunContourPower ζ 1 (heunContourOffset ζ) δ t z *
    heunContourPower ζ a 0 ε t z

/-- The three weight factors together continue analytically around the loop. -/
private theorem heunContourWeight_isContinuation {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖) (γ δ ε : ℂ) :
    IsAnalyticContinuationAlong (heunContourWeight ζ a γ δ ε) (pochhammerLoop 0 1 ζ) (Icc 0 1) :=
  ((heunContourPower_isContinuation hζ ha ha₁ (Or.inl rfl) 0 γ).mul
    (heunContourPower_isContinuation hζ ha ha₁ (Or.inr (Or.inl rfl)) (heunContourOffset ζ) δ)).mul
    (heunContourPower_isContinuation hζ ha ha₁ (Or.inr (Or.inr rfl)) 0 ε)

/-- The initial weight uses the three branches anchored at the base point. -/
private theorem heunContourWeight_zero (ζ : ℝ) (a γ δ ε z : ℂ) :
    heunContourWeight ζ a γ δ ε 0 z =
      localBranchCpow ζ γ z * localBranchCpow (1 - (ζ : ℂ)) δ (1 - z) *
        localBranchCpow ((ζ : ℂ) - a) ε (z - a) := by
  simp only [heunContourWeight, heunContourPower_zero, localBranchCpow, sub_zero, zero_add,
    heunContourOffset, sub_add_cancel]
  rw [show (z - 1) / ((ζ : ℂ) - 1) = (1 - z) / (1 - (ζ : ℂ)) by
    rw [show 1 - z = -(z - 1) by ring, show 1 - (ζ : ℂ) = -((ζ : ℂ) - 1) by ring,
      neg_div_neg_eq]]

/-- The final weight germ equals its initial germ. -/
private theorem heunContourWeight_one (ζ : ℝ) (a γ δ ε z : ℂ) :
    heunContourWeight ζ a γ δ ε 1 z = heunContourWeight ζ a γ δ ε 0 z := by
  simp only [heunContourWeight, heunContourPower_one]

/-- The derivative of the weight is the Heun first-derivative coefficient times the weight. -/
private theorem hasDerivAt_heunContourWeight {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖) (γ δ ε : ℂ) (t : ℝ) :
    let z := pochhammerLoop 0 1 ζ t
    HasDerivAt (heunContourWeight ζ a γ δ ε t)
      (heunCoeffP a γ δ ε z * heunContourWeight ζ a γ δ ε t z) z := by
  dsimp only
  have h₀ := hasDerivAt_liftedPower (L := pochhammerLog 0 1 ζ 0)
    (heunContour_ne hζ ha ha₁ (Or.inl rfl) t) 0 γ
  have h₁ := hasDerivAt_liftedPower (L := pochhammerLog 0 1 ζ 1)
    (heunContour_ne hζ ha ha₁ (Or.inr (Or.inl rfl)) t) (heunContourOffset ζ) δ
  have h₂ := hasDerivAt_liftedPower (L := pochhammerLog 0 1 ζ a)
    (heunContour_ne hζ ha ha₁ (Or.inr (Or.inr rfl)) t) 0 ε
  refine ((h₀.mul h₁).mul h₂).congr_deriv ?_
  simp only [heunCoeffP, heunContourWeight, heunContourPower, sub_zero, Pi.mul_apply]
  ring

/-- Lowering all three exponents by one extracts `z(1-z)(z-a)`. -/
private theorem heunContourWeight_sub_one {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖) (γ δ ε : ℂ) (t : ℝ) :
    let z := pochhammerLoop 0 1 ζ t
    heunContourWeight ζ a γ δ ε t z =
      -(z * (z - 1) * (z - a)) * heunContourWeight ζ a (γ - 1) (δ - 1) (ε - 1) t z := by
  dsimp only
  have h₀ := liftedPower_add_one (offset := 0) (s := γ - 1)
    (heunContour_exp_log hζ ha ha₁ (Or.inl rfl) t)
  have h₁ := liftedPower_add_one (offset := heunContourOffset ζ) (s := δ - 1)
    (heunContour_exp_log hζ ha ha₁ (Or.inr (Or.inl rfl)) t)
  have h₂ := liftedPower_add_one (offset := 0) (s := ε - 1)
    (heunContour_exp_log hζ ha ha₁ (Or.inr (Or.inr rfl)) t)
  simp only [sub_add_cancel, exp_zero, one_mul, sub_zero, exp_heunContourOffset hζ.2] at h₀ h₁ h₂
  simp only [heunContourWeight, heunContourPower, h₀, h₁, h₂]
  ring

end DLMF.Heun
