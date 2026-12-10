/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.SimplePoleCoefficients
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Legendre simple-pole perturbation and coefficient data

The perturbation is analytic through the removable pole at zero. The first
coefficient family has its integration constants fixed by the second family
at zero, with the signed order retained. See Olver, *Asymptotics and Special
Functions*, Chapter 12, (12.07) and (12.10)–(12.12).
-/

public noncomputable section

open Complex Set Filter ODE
open scoped Real Topology

namespace DLMF.Legendre.SimplePole

/-- The analytic perturbation at `zeta=0`, with its exact removable value.
Its other poles are `zeta=-(k*pi)^2`, `k>=1`.
Olver, Chapter 12, (12.07), p. 464. -/
@[expose]
def perturbation (m ζ : ℂ) : ℂ :=
  if ζ = 0 then -(m ^ 2 - 1 / 4) / 12 else
    (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt ζ))⁻¹ ^ 2 - ζ⁻¹)

/-- The defining removable simple-pole perturbation. -/
theorem perturbation_def (m ζ : ℂ) : perturbation m ζ =
    if ζ = 0 then -(m ^ 2 - 1 / 4) / 12 else
      (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt ζ))⁻¹ ^ 2 - ζ⁻¹) := rfl

/-- The canonical coefficient normalization is
`A_(s+1)(0)=2*m*B_s(0)`. Substitution of negative `m` retains that sign.
Olver, Chapter 12, (12.10)–(12.12), p. 465. -/
@[expose]
def IsCoefficientSequence (m : ℂ) (A B : ℕ → ℂ → ℂ) (D : Set ℂ) : Prop :=
  IsSimplePoleCoefficientSequence (perturbation m) m A B D ∧
    ∀ s, A (s + 1) 0 = 2 * m * B s 0

/-- The recurrence and the exact integration constants. -/
theorem isCoefficientSequence_iff (m : ℂ) (A B : ℕ → ℂ → ℂ) (D : Set ℂ) :
    IsCoefficientSequence m A B D ↔
      IsSimplePoleCoefficientSequence (perturbation m) m A B D ∧
        ∀ s, A (s + 1) 0 = 2 * m * B s 0 := Iff.rfl

/-- The principal square root squares back. -/
theorem sqrt_sq_eq (z : ℂ) : sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

/-- Fifth-order Taylor bound for `sinh` on the unit disc. -/
theorem norm_sinh_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖sinh w - w - w ^ 3 / 6‖ ≤ ‖w‖ ^ 5 := by
  have h1 := Complex.exp_bound hw (n := 5) (by norm_num)
  have h2 := Complex.exp_bound (x := -w) (by rwa [norm_neg]) (n := 5) (by norm_num)
  rw [norm_neg] at h2
  have he : sinh w - w - w ^ 3 / 6 = ((exp w - ∑ m ∈ Finset.range 5, w ^ m / m.factorial) -
      (exp (-w) - ∑ m ∈ Finset.range 5, (-w) ^ m / m.factorial)) / 2 := by
    rw [sinh]; simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [he, norm_div, Complex.norm_two]
  have := norm_sub_le (exp w - ∑ m ∈ Finset.range 5, w ^ m / m.factorial)
    (exp (-w) - ∑ m ∈ Finset.range 5, (-w) ^ m / m.factorial)
  norm_num [Nat.factorial] at h1 h2
  have h5 : 0 ≤ ‖w‖ ^ 5 := by positivity
  linarith

/-- Squares of `sinh` do not depend on the choice of square root. -/
theorem sinh_sq_eq_of_sq_eq {w v : ℂ} (h : w ^ 2 = v ^ 2) : sinh w ^ 2 = sinh v ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> simp [h, sinh_neg]

/-- `ζ ↦ sinh(√ζ)²` is complex differentiable away from zero. -/
theorem differentiableAt_sinh_sqrt_sq {ζ : ℂ} (hζ : ζ ≠ 0) :
    DifferentiableAt ℂ (fun z => sinh (sqrt z) ^ 2) ζ := by
  by_cases hs : ζ ∈ slitPlane
  · exact ((differentiableAt_sqrt hs).csinh).pow 2
  · have hs' : -ζ ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push Not at hs
      have : ζ.re ≠ 0 := fun h => hζ (Complex.ext h (by simpa using hs.2))
      left; simp only [neg_re]; exact neg_pos.mpr (lt_of_le_of_ne hs.1 this)
    have heq : (fun z => sinh (sqrt z) ^ 2) = fun z => sinh (I * sqrt (-z)) ^ 2 := by
      funext z
      exact sinh_sq_eq_of_sq_eq (by rw [sqrt_sq_eq, mul_pow, sqrt_sq_eq, I_sq]; ring)
    rw [heq]
    exact (((differentiableAt_sqrt hs').comp ζ differentiableAt_id.neg).const_mul I).csinh.pow 2

/-- `sinh(√ζ)` vanishes only at `ζ = -(kπ)²`. -/
theorem sinh_sqrt_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0)
    (hpoles : ∀ k : ℕ, 0 < k → ζ ≠ -((k : ℂ) * Real.pi) ^ 2) : sinh (sqrt ζ) ≠ 0 := by
  intro h0
  have : sin (sqrt ζ * I) = 0 := by rw [sin_mul_I, h0, zero_mul]
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp this
  have hsq : ζ = -((k : ℂ) * Real.pi) ^ 2 := by
    have := congrArg (· ^ 2) hk
    simp only [mul_pow, sqrt_sq_eq, I_sq] at this
    linear_combination -this
  have hk0 : k ≠ 0 := by rintro rfl; simp at hsq; exact hζ hsq
  refine hpoles k.natAbs (Int.natAbs_pos.mpr hk0) ?_
  rw [hsq]
  have h := congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_sq k)
  simp only [Int.cast_pow, Int.cast_natCast] at h
  rw [mul_pow, mul_pow, h]

/-- The removable value of the perturbation at zero is its limit. -/
theorem tendsto_perturbation (m : ℂ) :
    Tendsto (perturbation m) (𝓝[≠] 0) (𝓝 (perturbation m 0)) := by
  set b : ℂ → ℂ := fun ζ => (sinh (sqrt ζ) - sqrt ζ - sqrt ζ ^ 3 / 6) / (sqrt ζ * ζ)
  have hnorm (ζ : ℂ) : ‖sqrt ζ‖ ^ 2 = ‖ζ‖ := by rw [← norm_pow, sqrt_sq_eq]
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
    have hle : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖b ζ‖ ≤ ‖ζ‖ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with ζ hζ h1
      rw [mem_compl_singleton_iff] at hζ
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have hw1 : ‖sqrt ζ‖ ≤ 1 := by nlinarith [hnorm ζ, norm_nonneg (sqrt ζ)]
      have hw0 : 0 < ‖sqrt ζ‖ := by
        rcases (norm_nonneg (sqrt ζ)).lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [← hnorm, ← h]; simp) (norm_ne_zero_iff.mpr hζ)
      simp only [b, norm_div, norm_mul]
      rw [div_le_iff₀ (by positivity), ← hnorm ζ]
      calc _ ≤ ‖sqrt ζ‖ ^ 5 := norm_sinh_sub_le hw1
        _ = _ := by ring
    have h0 : Tendsto (fun ζ : ℂ => ‖ζ‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hle h0
  have hlim : Tendsto (fun ζ => (m ^ 2 - 1 / 4) / 4 *
      (-(2 * (1 / 6 + b ζ) + ζ * (1 / 6 + b ζ) ^ 2) / (1 + ζ * (1 / 6 + b ζ)) ^ 2))
      (𝓝[≠] 0) (𝓝 (perturbation m 0)) := by
    have hz : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have := (((hb.const_add (1 / 6)).const_mul 2).add
      (hz.mul ((hb.const_add (1 / 6)).pow 2))).neg.div
      (((hz.mul (hb.const_add (1 / 6))).const_add 1).pow 2) (by simp)
    convert this.const_mul ((m ^ 2 - 1 / 4) / 4) using 2
    simp [perturbation]; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
    (by positivity : (0 : ℝ) < Real.pi ^ 2))] with ζ hζ hball
  rw [mem_compl_singleton_iff] at hζ
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hsh : sinh (sqrt ζ) ≠ 0 := sinh_sqrt_ne_zero hζ fun k hk h => by
    rw [h, norm_neg, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le] at hball
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : Real.pi ≤ k * Real.pi := le_mul_of_one_le_left Real.pi_pos.le this
    nlinarith [Real.pi_pos]
  have hw : sqrt ζ ≠ 0 := fun h => hζ (by rw [← sqrt_sq_eq ζ, h]; ring)
  have hsinh : sinh (sqrt ζ) = sqrt ζ * (1 + ζ * (1 / 6 + b ζ)) := by
    have key : ∀ w : ℂ, w ≠ 0 →
        sinh w = w * (1 + w ^ 2 * (1 / 6 + (sinh w - w - w ^ 3 / 6) / (w * w ^ 2))) := by
      intro w hw; field_simp; ring
    have := key (sqrt ζ) hw
    rwa [sqrt_sq_eq] at this
  have h1 : (1 + ζ * (1 / 6 + b ζ)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hsinh; exact hsh hsinh
  simp only [perturbation, hζ, ↓reduceIte]
  rw [hsinh]
  generalize b ζ = β at h1 ⊢
  generalize hwdef : sqrt ζ = w at hw ⊢
  have hζw : ζ = w ^ 2 := by rw [← hwdef, sqrt_sq_eq]
  subst hζw
  congr 1
  generalize 1 / 6 + β = a at h1 ⊢
  have e : -(2 * a + w ^ 2 * a ^ 2) = (1 - (1 + w ^ 2 * a) ^ 2) / w ^ 2 := by
    field_simp; ring
  rw [e]
  generalize 1 + w ^ 2 * a = D at h1 ⊢
  field_simp

/-- The perturbation is analytic away from the action poles. -/
theorem analyticOnNhd_perturbation {D : Set ℂ} (hD : IsOpen D)
    (hpoles : ∀ k : ℕ, 0 < k → -((k : ℂ) * Real.pi) ^ 2 ∉ D) (m : ℂ) :
    AnalyticOnNhd ℂ (perturbation m) D := by
  have hdiff : DifferentiableOn ℂ (perturbation m) (D ∩ {0}ᶜ) := by
    intro ζ ⟨hζD, hζ⟩
    rw [mem_compl_singleton_iff] at hζ
    have hsh := sinh_sqrt_ne_zero hζ fun k hk h => hpoles k hk (h ▸ hζD)
    have hev : (fun z => (m ^ 2 - 1 / 4) / 4 * ((sinh (sqrt z) ^ 2)⁻¹ - z⁻¹)) =ᶠ[𝓝 ζ]
        perturbation m := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hζ)]
        with z hz
      have hz' : z ≠ 0 := hz
      simp only [perturbation, hz', ↓reduceIte, inv_pow]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm).differentiableWithinAt
    exact ((((differentiableAt_sinh_sqrt_sq hζ).inv (pow_ne_zero 2 hsh)).sub
      (differentiableAt_inv hζ)).const_mul _)
  intro ζ hζ
  by_cases h0 : ζ = 0
  · subst h0
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousWithinAt_compl_self.mp (tendsto_perturbation m))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hD.mem_nhds hζ)] with z hz hzD
    exact (hdiff z ⟨hzD, hz⟩).differentiableAt
      ((hD.inter isOpen_compl_singleton).mem_nhds ⟨hzD, hz⟩)
  · exact hdiff.analyticAt ((hD.inter isOpen_compl_singleton).mem_nhds
      ⟨hζ, mem_compl_singleton_iff.mpr h0⟩)

/-- Restriction of a coefficient sequence to a smaller set. -/
theorem coeffSeq_mono {ψ : ℂ → ℂ} {ν : ℂ} {A B : ℕ → ℂ → ℂ} {D U : Set ℂ}
    (h : IsSimplePoleCoefficientSequence ψ ν A B D) (hU : U ⊆ D) :
    IsSimplePoleCoefficientSequence ψ ν A B U :=
  ⟨h.1.mono hU, fun n => (h.2.1 n).mono hU, fun n => (h.2.2.1 n).mono hU,
    fun z hz => h.2.2.2.1 z (hU hz), fun n z hz => h.2.2.2.2.1 n z (hU hz),
    fun n z hz => h.2.2.2.2.2 n z (hU hz)⟩

end DLMF.Legendre.SimplePole
