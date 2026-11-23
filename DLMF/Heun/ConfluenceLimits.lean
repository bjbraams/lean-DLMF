/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Equation
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Square-root confluence of Heun's equation

Kristensson, *Second Order Differential Equations*, §§8.5–8.6, pp. 158–161.
As the singular point `A` tends to positive infinity, square-root growth
of the two exponents with accessory parameter `q = α β h` gives locally uniform
limits for the two coefficients off `0,1`. The limiting equation has zero constant
first-derivative coefficient. Pullback by the square map gives the confluent
equation in the spheroidal variable, including the undivided zero-frequency case.
-/

public section

open Complex Filter Set
open scoped Topology

noncomputable section

namespace DLMF.Heun

/-- Kristensson, (8.17), p. 158: square-root growth of the two exponents at
infinity gives locally uniform limits of both Heun coefficients off `0,1`. -/
theorem tendstoLocallyUniformlyOn_heun_coefficients_sqrt
    (k₁ k₂ c d h : ℂ) :
    TendstoLocallyUniformlyOn
      (fun A : ℝ => heunCoeffP A c d
        (k₁ * Real.sqrt A + k₂ * Real.sqrt A + 1 - c - d))
      (fun z => c / z + d / (z - 1)) atTop ({0, 1} : Set ℂ)ᶜ ∧
    TendstoLocallyUniformlyOn
      (fun A : ℝ => heunCoeffR A
        ((k₁ * Real.sqrt A) * (k₂ * Real.sqrt A) * h)
        (k₁ * Real.sqrt A) (k₂ * Real.sqrt A))
      (fun z => -(k₁ * k₂) * (z - h) / (z * (z - 1)))
      atTop ({0, 1} : Set ℂ)ᶜ := by
  have hU : IsOpen (({0, 1} : Set ℂ)ᶜ) := by
    rw [show ({0, 1} : Set ℂ) = {0} ∪ {1} by ext z; simp [or_comm]]
    exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
  suffices (∀ z ∈ ({0, 1} : Set ℂ)ᶜ,
      Tendsto (fun p : ℝ × ℂ => (c / p.2 + d / (p.2 - 1),
        heunCoeffP p.1 c d (k₁ * Real.sqrt p.1 + k₂ * Real.sqrt p.1 + 1 - c - d) p.2))
        (atTop ×ˢ 𝓝 z) (uniformity ℂ)) ∧
      (∀ z ∈ ({0, 1} : Set ℂ)ᶜ,
      Tendsto (fun p : ℝ × ℂ => (-(k₁ * k₂) * (p.2 - h) / (p.2 * (p.2 - 1)),
        heunCoeffR p.1 (k₁ * Real.sqrt p.1 * (k₂ * Real.sqrt p.1) * h)
          (k₁ * Real.sqrt p.1) (k₂ * Real.sqrt p.1) p.2))
        (atTop ×ˢ 𝓝 z) (uniformity ℂ)) from
    ⟨hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr this.1,
      hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr this.2⟩
  have hlimits (z : ℂ) (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) :
      let l : Filter (ℝ × ℂ) := atTop ×ˢ 𝓝 z
      Tendsto (fun p : ℝ × ℂ => heunCoeffP p.1 c d
        (k₁ * Real.sqrt p.1 + k₂ * Real.sqrt p.1 + 1 - c - d) p.2)
        l (𝓝 (c / z + d / (z - 1))) ∧
      Tendsto (fun p : ℝ × ℂ => heunCoeffR p.1
        (k₁ * Real.sqrt p.1 * (k₂ * Real.sqrt p.1) * h)
        (k₁ * Real.sqrt p.1) (k₂ * Real.sqrt p.1) p.2)
        l (𝓝 (-(k₁ * k₂) * (z - h) / (z * (z - 1)))) := by
    dsimp only
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
    have hz1 := sub_ne_zero.mpr hz'.2
    let l : Filter (ℝ × ℂ) := atTop ×ˢ 𝓝 z
    have hf : Tendsto (fun p : ℝ × ℂ => p.1) l atTop := tendsto_fst
    have hv : Tendsto (fun p : ℝ × ℂ => p.2) l (𝓝 z) := tendsto_snd
    have hA : Tendsto (fun p : ℝ × ℂ => ((p.1 : ℝ) : ℂ)⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv, Pi.inv_apply] using
        (Complex.continuous_ofReal.tendsto 0).comp hf.inv_tendsto_atTop
    have hS : Tendsto (fun p : ℝ × ℂ => ((Real.sqrt p.1 : ℝ) : ℂ)⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv, Pi.inv_apply] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (Real.tendsto_sqrt_atTop.comp hf).inv_tendsto_atTop
    have hd : Tendsto (fun p : ℝ × ℂ => p.2 * ((p.1 : ℝ) : ℂ)⁻¹ - 1) l (𝓝 (-1)) := by
      simpa only [mul_zero, zero_sub] using (hv.mul hA).sub_const 1
    have hev := hf.eventually (eventually_gt_atTop 0)
    have hn (p : ℝ × ℂ) (hp : 0 < p.1) :
        (Real.sqrt p.1 : ℂ) ^ 2 = p.1 := by
      exact_mod_cast Real.sq_sqrt hp.le
    constructor
    · have hreg := ((tendsto_const_nhds (x := c)).div hv hz'.1).add
        ((tendsto_const_nhds (x := d)).div (hv.sub_const 1) hz1)
      have hn' := (hS.const_mul (k₁ + k₂)).add (hA.const_mul (1 - c - d))
      simp only [mul_zero, add_zero] at hn'
      have hp := hreg.add (hn'.div hd (by norm_num : (-1 : ℂ) ≠ 0))
      simp only [zero_div, add_zero] at hp
      refine hp.congr' ?_
      filter_upwards [hev, hd.eventually_ne (by norm_num : (-1 : ℂ) ≠ 0)] with p hp hd'
      have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      have hs0 : (Real.sqrt p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
      have hpz : p.2 - (p.1 : ℂ) ≠ 0 := by
        intro h
        rw [sub_eq_zero.mp h, mul_inv_cancel₀ hp0, sub_self] at hd'
        exact hd' rfl
      simp only [heunCoeffP, Pi.div_apply]
      congr 1
      rw [← hn p hp] at hpz hd' ⊢
      field_simp [hs0, hpz, hd']
      ring
    · have hnum := (hv.sub_const h).const_mul (k₁ * k₂)
      have hden := (hv.mul (hv.sub_const 1)).mul hd
      have ht := hnum.div hden
        (mul_ne_zero (mul_ne_zero hz'.1 hz1) (by norm_num : (-1 : ℂ) ≠ 0))
      have ht' : Tendsto (fun p : ℝ × ℂ => k₁ * k₂ * (p.2 - h) /
          (p.2 * (p.2 - 1) * (p.2 * (p.1 : ℂ)⁻¹ - 1))) l
          (𝓝 (-(k₁ * k₂) * (z - h) / (z * (z - 1)))) := by
        simpa only [Pi.div_def, mul_neg_one, div_neg, neg_mul, neg_div] using ht
      refine ht'.congr' ?_
      filter_upwards [hev, hv.eventually_ne hz'.1,
        (hv.sub_const 1).eventually_ne hz1,
        hd.eventually_ne (by norm_num : (-1 : ℂ) ≠ 0)] with p hp hz0 hz1' hd'
      have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      have hpz : p.2 - (p.1 : ℂ) ≠ 0 := by
        intro h
        rw [sub_eq_zero.mp h, mul_inv_cancel₀ hp0, sub_self] at hd'
        exact hd' rfl
      simp only [heunCoeffR]
      rw [← hn p hp] at hpz hd' ⊢
      have hs0 : (Real.sqrt p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
      field_simp [hs0, hz0, hz1', hpz, hd']
  constructor
  · intro z hz
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
    have hv : Tendsto (fun p : ℝ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hleft := ((tendsto_const_nhds (x := c)).div hv hz'.1).add
      ((tendsto_const_nhds (x := d)).div (hv.sub_const 1) (sub_ne_zero.mpr hz'.2))
    exact (hleft.prodMk_nhds (hlimits z hz).1).mono_right (nhds_le_uniformity _)
  · intro z hz
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa using hz
    have hv : Tendsto (fun p : ℝ × ℂ => p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hleft := ((hv.sub_const h).const_mul (-(k₁ * k₂))).div
      (hv.mul (hv.sub_const 1)) (mul_ne_zero hz'.1 (sub_ne_zero.mpr hz'.2))
    exact (hleft.prodMk_nhds (hlimits z hz).2).mono_right (nhds_le_uniformity _)

/-- Kristensson, (8.18), p. 159: the square substitution in the singly
confluent equation, with its exact first- and zeroth-order coefficients. -/
theorem isLinearODE2On_comp_sq_of_confluentHeun {c d K h : ℂ}
    {u : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (himage : (fun t : ℂ => t ^ 2) '' U ⊆ V)
    (hzero : ∀ t ∈ U, t ≠ 0) (hone : ∀ t ∈ U, t ^ 2 ≠ 1)
    (hu : IsConfluentHeunSolutionOn (-(K * h)) (-K) c d 0 u V) :
    IsLinearODE2On
      (fun t => (2 * c - 1) / t - 2 * d * t / (1 - t ^ 2))
      (fun t => -4 * K * (h - t ^ 2) / (1 - t ^ 2))
      (fun t => u (t ^ 2)) U := by
  refine isLinearODE2On_comp (φ₁ := fun t => 2 * t) (φ₂ := fun _ => 2) hU
    (fun t _ => by simpa using hasDerivAt_pow (𝕜 := ℂ) 2 t)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2 : ℂ))
    (fun t ht => himage ⟨t, ht, rfl⟩) ?_ ?_ hu
  · intro t ht
    have ht0 := hzero t ht
    have ht1 := sub_ne_zero.mpr (hone t ht)
    have ht1' := sub_ne_zero.mpr (Ne.symm (hone t ht))
    simp only [add_zero]
    field_simp
    ring
  · intro t ht
    have ht0 := hzero t ht
    have ht1 := sub_ne_zero.mpr (hone t ht)
    have ht1' := sub_ne_zero.mpr (Ne.symm (hone t ht))
    field_simp
    ring

/-- Kristensson, §8.6, pp. 160–161: the entire spheroidal factor equation is a
square pullback of the singly confluent Heun equation. The undivided accessory
parameter also covers `χ=0`, where the book's parameter `h` is not defined. -/
theorem isLinearODE2On_spheroidalFactor_of_confluentHeun {lam χ m : ℂ}
    {u : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (himage : (fun t : ℂ => t ^ 2) '' U ⊆ V)
    (hzero : ∀ t ∈ U, t ≠ 0) (hone : ∀ t ∈ U, t ^ 2 ≠ 1)
    (hu : IsConfluentHeunSolutionOn ((lam + χ ^ 2 - m * (m + 1)) / 4)
      (χ ^ 2 / 4) (1 / 2) (m + 1) 0 u V) :
    IsLinearODE2On
      (fun t => -2 * (m + 1) * t / (1 - t ^ 2))
      (fun t => (lam - m * (m + 1) + χ ^ 2 * (1 - t ^ 2)) / (1 - t ^ 2))
      (fun t => u (t ^ 2)) U := by
  refine isLinearODE2On_comp (φ₁ := fun t => 2 * t) (φ₂ := fun _ => 2) hU
    (fun t _ => by simpa using hasDerivAt_pow (𝕜 := ℂ) 2 t)
    (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2 : ℂ))
    (fun t ht => himage ⟨t, ht, rfl⟩) ?_ ?_ hu
  · intro t ht
    have ht0 := hzero t ht
    have ht1 := sub_ne_zero.mpr (hone t ht)
    have ht1' := sub_ne_zero.mpr (Ne.symm (hone t ht))
    simp only [add_zero]
    field_simp
    ring
  · intro t ht
    have ht0 := hzero t ht
    have ht1 := sub_ne_zero.mpr (hone t ht)
    have ht1' := sub_ne_zero.mpr (Ne.symm (hone t ht))
    field_simp
    ring

end DLMF.Heun
