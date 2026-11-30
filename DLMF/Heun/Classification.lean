/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import DLMFMathlib.Analysis.ODE.FuchsianClassification

import DLMFMathlib.Analysis.ODE.FuchsianSingularities
/-!
# Classification of the normalized four-singularity equation

After moving three finite singularities to `0,1,A` and setting one exponent at
each to zero, the equation has exactly Heun's coefficients and one arbitrary
accessory parameter. This is Kristensson, *Second Order Differential Equations*,
Chapter 4, §4.4, pp. 56–58. Actual analytic functions off the marked points are
specified, so arbitrary totalizations do not invalidate the coefficient identities.
Finite and reciprocal partial fractions identify the residues and the accessory parameter.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.Heun

/-- The normalized finite/infinity indicial germs identify Heun's equation and its
unique accessory parameter. The infinity exponent sum derives the Fuchs relation;
the exponent product fixes the leading numerator but leaves the accessory free.
Kristensson, Chapter 4, (4.10)–(4.11), pp. 56–58. -/
theorem existsUnique_heun_coefficients_of_regularSingular
    {A α β c d e : ℂ} (hA₀ : A ≠ 0) (hA₁ : A ≠ 1) {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p ({0, 1, A} : Set ℂ)ᶜ)
    (hq : AnalyticOnNhd ℂ q ({0, 1, A} : Set ℂ)ᶜ)
    (hlocal : ∀ i : Fin 3, ∃ P Q : ℂ → ℂ,
      AnalyticAt ℂ P (![0, 1, A] i) ∧ AnalyticAt ℂ Q (![0, 1, A] i) ∧
      (fun z => (z - ![0, 1, A] i) * p z) =ᶠ[𝓝[≠] ![0, 1, A] i] P ∧
      (fun z => (z - ![0, 1, A] i) ^ 2 * q z) =ᶠ[𝓝[≠] ![0, 1, A] i] Q ∧
      P (![0, 1, A] i) = ![c, d, e] i ∧ Q (![0, 1, A] i) = 0)
    (hinfty : ∃ P Q : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (fun t => 2 - p t⁻¹ / t) =ᶠ[𝓝[≠] 0] P ∧
      (fun t => q t⁻¹ / t ^ 2) =ᶠ[𝓝[≠] 0] Q ∧
      P 0 = 1 - α - β ∧ Q 0 = α * β) :
    α + β + 1 = c + d + e ∧
      ∃! accessory : ℂ, ∀ z : ℂ, z ∉ ({0, 1, A} : Set ℂ) →
        p z = heunCoeffP A c d e z ∧ q z = heunCoeffR A accessory α β z := by
  let a : Fin 3 → ℂ := ![0, 1, A]
  have ha : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a, eq_comm]
  have hrange : range a = {0, 1, A} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [a]
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hfinite (i : Fin 3) : LinearODEAtMostRegularAt ![q, p] (a i) := by
    obtain ⟨P, Q, hP, hQ, heP, heQ, _⟩ := hlocal i
    intro j
    fin_cases j
    · exact ⟨Q, hQ, by simpa using heQ⟩
    · exact ⟨P, hP, by simpa using heP⟩
  obtain ⟨P, Q, hP, hQ, heP, heQ, hP0, hQ0⟩ := hinfty
  have hinf : LinearODEAtMostRegularAtInfinity ![q, p] := by
    intro j
    fin_cases j
    · refine ⟨Q, hQ, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heQ] with u hu huQ
      have hu' : u ≠ 0 := hu
      rw [sub_zero]
      change u ^ 2 * linearODEReciprocalCoeff ![q, p] 0 u = Q u
      rw [(linearODEReciprocalCoeff_two p q hu').1, ← huQ]
      field_simp
    · refine ⟨P, hP, ?_⟩
      filter_upwards [self_mem_nhdsWithin, heP] with u hu huP
      have hu' : u ≠ 0 := hu
      rw [sub_zero]
      change u ^ 1 * linearODEReciprocalCoeff ![q, p] 1 u = P u
      rw [pow_one, (linearODEReciprocalCoeff_two p q hu').2, ← huP]
      field_simp
  obtain ⟨r, s, t, ht, hformula⟩ :=
    exists_partial_fractions_of_linearODEAtMostRegularAtInfinity a ha p q
      (hrange ▸ hp) (hrange ▸ hq) hfinite hinf
  have hcoeff (i : Fin 3) : r i = ![c, d, e] i ∧ s i = 0 := by
    obtain ⟨Pᵢ, Qᵢ, hPᵢ, hQᵢ, hePᵢ, heQᵢ, hPᵢ0, hQᵢ0⟩ := hlocal i
    obtain ⟨U, V, hU, hV, heU, heV, hU0, hV0⟩ :=
      exists_analytic_weighted_partial_fractions a r s t (a i)
    have hU0' : U (a i) = r i := by
      simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hU0
    have hV0' : V (a i) = s i := by
      simpa only [ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hV0
    have haway : ∀ᶠ z in 𝓝[≠] (a i), z ∉ range a :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp
        (compl_finite_mem_codiscreteWithin (finite_range a)) (a i)
    have hPU : Pᵢ =ᶠ[𝓝[≠] a i] U := by
      filter_upwards [hePᵢ, heU, haway] with z hzP hzU hz
      rw [← hzP, (hformula z hz).1, hzU]
    have hQV : Qᵢ =ᶠ[𝓝[≠] a i] V := by
      filter_upwards [heQᵢ, heV, haway] with z hzQ hzV hz
      rw [← hzQ, (hformula z hz).2, hzV]
    have hPU0 : Pᵢ (a i) = U (a i) := tendsto_nhds_unique
      (hPᵢ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hPU.symm)
    have hQV0 : Qᵢ (a i) = V (a i) := tendsto_nhds_unique
      (hQᵢ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hQV.symm)
    exact ⟨hU0'.symm.trans (hPU0.symm.trans hPᵢ0), hV0'.symm.trans (hQV0.symm.trans hQᵢ0)⟩
  have hr : r = ![c, d, e] := funext fun i => (hcoeff i).1
  have hs : s = 0 := funext fun i => (hcoeff i).2
  subst r
  subst s
  obtain ⟨U, V, hU, hV, heU, heV, hU0, hV0⟩ :=
    exists_analytic_reciprocal_partial_fractions_with_residue a ![c, d, e] 0 t
  have haway : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u⁻¹ ∉ range a :=
    tendsto_inv₀_nhdsNE_zero.eventually
      (Bornology.isBounded_def.mp (finite_range a).isBounded)
  have hPU : P =ᶠ[𝓝[≠] 0] U := by
    filter_upwards [heP, heU, haway] with u huP huU hu
    rw [← huP, (hformula u⁻¹ hu).1, huU]
  have hQV : Q =ᶠ[𝓝[≠] 0] V := by
    filter_upwards [heQ, heV, haway] with u huQ huV hu
    rw [← huQ, (hformula u⁻¹ hu).2, huV, ht, zero_div, add_zero]
  have hPU0 : P 0 = U 0 := tendsto_nhds_unique
    (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hPU.symm)
  have hQV0 : Q 0 = V 0 := tendsto_nhds_unique
    (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hQV.symm)
  have hbalance : α + β + 1 = c + d + e := by
    rw [hP0, hU0] at hPU0
    simp [Fin.sum_univ_three] at hPU0
    linear_combination -hPU0
  have hmoment : t 1 + A * t 2 = α * β := by
    rw [hQ0, hV0] at hQV0
    simpa [Fin.sum_univ_three, a] using hQV0.symm
  have hsum : t 0 + t 1 + t 2 = 0 := by
    simpa only [Fin.sum_univ_three, add_assoc] using ht
  have hsolution (z : ℂ) (hz : z ∉ ({0, 1, A} : Set ℂ)) :
      p z = heunCoeffP A c d e z ∧ q z = heunCoeffR A (-(A * t 0)) α β z := by
    have hz' : z ∉ range a := hrange.symm ▸ hz
    have h₀ : z ≠ 0 := fun h => hz (by simp [h])
    have h₁ : z - 1 ≠ 0 := sub_ne_zero.mpr fun h => hz (by simp [h])
    have hA : z - A ≠ 0 := sub_ne_zero.mpr fun h => hz (by simp [h])
    refine ⟨?_, ?_⟩
    · simpa [Fin.sum_univ_three, a, heunCoeffP, add_assoc] using (hformula z hz').1
    · rw [(hformula z hz').2]
      simp only [Fin.sum_univ_three, Pi.zero_apply, zero_div, add_zero, zero_add, heunCoeffR]
      change t 0 / (z - 0) + t 1 / (z - 1) + t 2 / (z - A) =
        (α * β * z - -(A * t 0)) / (z * (z - 1) * (z - A))
      rw [sub_zero]
      field_simp [h₀, h₁, hA]
      linear_combination z * (z - 1 - A) * hsum + z * (hmoment)
  refine ⟨hbalance, -(A * t 0), hsolution, ?_⟩
  intro accessory hacc
  obtain ⟨z, hz⟩ := (hrange ▸ finite_range a : ({0, 1, A} : Set ℂ).Finite).exists_notMem
  have h₀ : z ≠ 0 := fun h => hz (by simp [h])
  have h₁ : z - 1 ≠ 0 := sub_ne_zero.mpr fun h => hz (by simp [h])
  have hA : z - A ≠ 0 := sub_ne_zero.mpr fun h => hz (by simp [h])
  have h' := (hacc z hz).2.symm.trans (hsolution z hz).2
  dsimp only [heunCoeffR] at h'
  simp only [div_left_inj₀ (mul_ne_zero (mul_ne_zero h₀ h₁) hA)] at h'
  linear_combination -h'

end DLMF.Heun
