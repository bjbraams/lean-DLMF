module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Heun.Pochhammer.ContourWeights
import all DLMF.Heun.Pochhammer.EigenfunctionLift
import all DLMF.Heun.Pochhammer.Primitive
import all DLMF.Heun.Pochhammer.Path
import all DLMF.Heun.Pochhammer.Wronskian
import DLMF.Heun.LocalSeries

/-!
# Off-diagonal Pochhammer orthogonality for Heun eigenfunctions

For distinct accessory parameters the product integrand is a nonzero constant times the
derivative of a weighted Wronskian. Its continued primitive returns to the starting value.
-/

noncomputable section

open Complex Set Filter TauCeti
open scoped Real Topology

namespace DLMF.Heun

/-- Differentiating the weighted Heun Wronskian gives a weighted product of solutions. -/
private theorem deriv_weightedHeunWronskian {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a q₁ q₂ α β γ δ ε : ℂ} (ha : 1 < ‖a‖) (ha₁ : 1 - ζ < ‖a - 1‖)
    {u v : ℂ → ℂ} {U : Set ℂ} (t : ℝ)
    (hz : pochhammerLoop 0 1 ζ t ∈ U)
    (hu : IsHeunSolutionOn a q₁ α β γ δ ε u U)
    (hv : IsHeunSolutionOn a q₂ α β γ δ ε v U) :
    let z := pochhammerLoop 0 1 ζ t
    deriv (fun z => heunContourWeight ζ a γ δ ε t z * heunWronskian u v z) z =
      (q₂ - q₁) * (heunContourWeight ζ a (γ - 1) (δ - 1) (ε - 1) t z * u z * v z) := by
  dsimp only
  let z := pochhammerLoop 0 1 ζ t
  have h₀ : z ≠ 0 := heunContour_ne hζ ha ha₁ (Or.inl rfl) t
  have h₁ : z ≠ 1 := heunContour_ne hζ ha ha₁ (Or.inr (Or.inl rfl)) t
  have h₂ : z ≠ a := heunContour_ne hζ ha ha₁ (Or.inr (Or.inr rfl)) t
  have H := (hasDerivAt_heunContourWeight hζ ha ha₁ γ δ ε t).mul
    (hasDerivAt_heunWronskian hz hu hv)
  change HasDerivAt (fun w => heunContourWeight ζ a γ δ ε t w * heunWronskian u v w) _ z at H
  rw [H.deriv]
  change heunCoeffP a γ δ ε z * heunContourWeight ζ a γ δ ε t z * heunWronskian u v z +
    heunContourWeight ζ a γ δ ε t z *
      ((heunCoeffR a q₂ α β z - heunCoeffR a q₁ α β z) * (u z * v z) -
        heunCoeffP a γ δ ε z * heunWronskian u v z) = _
  rw [show heunCoeffR a q₂ α β z - heunCoeffR a q₁ α β z =
      (q₁ - q₂) / (z * (z - 1) * (z - a)) by
    rw [heunCoeffR, heunCoeffR, ← sub_div]
    congr 1
    ring]
  have hW := heunContourWeight_sub_one hζ ha ha₁ γ δ ε t
  change heunContourWeight ζ a γ δ ε t z = _ at hW
  rw [hW]
  field_simp [h₀, sub_ne_zero.mpr h₁, sub_ne_zero.mpr h₂]
  ring

/-- The local Heun solution agrees with its germ at the base point. -/
private theorem eventuallyEq_heunLocal_at_base {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    {a q α β γ δ : ℂ} (ha : 1 < ‖a‖) (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ))
    {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (heunEigenfunctionDisk a))
    (h₀ : u =ᶠ[𝓝 0] heunLocal a q α β γ δ) :
    u =ᶠ[𝓝 (ζ : ℂ)] heunLocal a q α β γ δ := by
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (one_pos.trans ha)
  have he : heunLocalRadius a = 1 := min_eq_left ha.le
  have hU : Metric.ball (0 : ℂ) 1 ⊆ heunEigenfunctionDisk a :=
    (Metric.ball_subset_ball ha.le).trans subset_union_left
  have hloc := (heunLocal_isHeunSolutionOn (q := q) (α := α) (β := β) (δ := δ) ha₀ hγ).1
  rw [he] at hloc
  have H := (hu.mono hU).eqOn_of_preconnected_of_eventuallyEq hloc
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self one_pos) h₀
  have hζb : (ζ : ℂ) ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, (norm_basePoint hζ).1]
    exact hζ.2
  exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζb) (fun _ hz => H hz)

/-- A primitive for the weighted product gives orthogonality along the Pochhammer loop. -/
private theorem heun_orthogonality_ne_of_primitive {a α β γ δ : ℂ} (ha : 1 < ‖a‖)
    (hγ : ∀ n : ℕ, γ ≠ -(n : ℂ)) (hδ : ∀ n : ℕ, δ ≠ -(n : ℂ))
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (ha₁ : 1 - ζ < ‖a - 1‖)
    {q₁ q₂ : ℂ} (h₁ : IsHeunEigenvalue01 a q₁ α β γ δ) (h₂ : IsHeunEigenvalue01 a q₂ α β γ δ)
    (hne : q₁ ≠ q₂) :
    continuedPathIntegral (pochhammerLoop 0 1 ζ)
      (fun z => localBranchCpow ζ (γ - 1) z * localBranchCpow (1 - ζ) (δ - 1) (1 - z) *
        localBranchCpow (ζ - a) (heunEpsilon α β γ δ - 1) (z - a) *
        heunLocal a q₁ α β γ δ z * heunLocal a q₂ α β γ δ z) = 0 := by
  obtain ⟨u, hu, hu₀, huS⟩ := exists_heunEigenfunction_on_two_disks ha hδ h₁
  obtain ⟨v, hv, hv₀, hvS⟩ := exists_heunEigenfunction_on_two_disks ha hδ h₂
  let C := pochhammerLoop 0 1 ζ
  let ε := heunEpsilon α β γ δ
  let A := heunContourWeight ζ a γ δ ε
  let B := heunContourWeight ζ a (γ - 1) (δ - 1) (ε - 1)
  let F (t : ℝ) (z : ℂ) := B t z * u z * v z
  let W (t : ℝ) (z : ℂ) := A t z * heunWronskian u v z
  have hC := continuousOn_pochhammerLoop 0 1 ζ
  have hm (t : ℝ) : C t ∈ heunEigenfunctionDisk a :=
    heunContour_mem_eigenfunctionDisk hζ ha ha₁ t
  have hU := IsAnalyticContinuationAlong.const hC (fun t _ => hu _ (hm t))
  have hV := IsAnalyticContinuationAlong.const hC (fun t _ => hv _ (hm t))
  have hA := heunContourWeight_isContinuation hζ ha ha₁ γ δ ε
  have hB := heunContourWeight_isContinuation hζ ha ha₁ (γ - 1) (δ - 1) (ε - 1)
  have hF : IsAnalyticContinuationAlong F C (Icc 0 1) := (hB.mul hU).mul hV
  have hW : IsAnalyticContinuationAlong W C (Icc 0 1) :=
    hA.mul ((hU.deriv.mul hV).sub (hU.mul hV.deriv))
  have hm' (t : ℝ) : C t ∈ heunEigenfunctionDisk a \ ({0, 1, a} : Set ℂ) := by
    refine ⟨hm t, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨heunContour_ne hζ ha ha₁ (Or.inl rfl) t,
      heunContour_ne hζ ha ha₁ (Or.inr (Or.inl rfl)) t,
      heunContour_ne hζ ha ha₁ (Or.inr (Or.inr rfl)) t⟩
  refine continuedPathIntegral_eq_zero_of_closed_primitive hF hW ?_ ?_ (sub_ne_zero.mpr hne.symm)
    (fun t _ => deriv_weightedHeunWronskian hζ ha ha₁ t (hm' t) huS hvS)
  · rw [pochhammerLoop_zero]
    filter_upwards [eventuallyEq_heunLocal_at_base hζ ha hγ hu hu₀,
      eventuallyEq_heunLocal_at_base hζ ha hγ hv hv₀] with z hzu hzv
    simp only [F, B, heunContourWeight_zero, hzu, hzv, ε]
  · simp only [W, A, heunContourWeight_one]

end DLMF.Heun
