/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Asymptotics.OscillatoryForms
import DLMF.Airy.Basic.Properties

/-!
# Rotated expansions of the Airy function Bi

The connection formulas for `Bi` transfer the sector expansions to the rotated arguments
`z e^{±πi/3}`, with absolute error envelopes, and the normalized expansions are restated as
the Poincaré expansions of DLMF 9.7.5–9.7.8.

## Main results

* `airyBi_rotated_expansion`, `airyBiDeriv_rotated_expansion`: expansions of `Bi(z e^{±πi/3})`
  and `Bi'(z e^{±πi/3})` in `|arg z| ≤ 2π/3 - δ` (DLMF 9.7.13, 9.7.14).
* `airyAi_poincare`, `airyAiDeriv_poincare`: the expansions of `Ai` and `Ai'` in
  `|arg z| ≤ π - δ` (DLMF 9.7.5, 9.7.6).
* `airyBi_poincare`, `airyBiDeriv_poincare`: the expansions of `Bi` and `Bi'` in
  `|arg z| ≤ π/3 - δ` (DLMF 9.7.7, 9.7.8).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-- At `z` with `|arg z| < 2π/3`, `Bi(z e^{±iπ/3})` is the rotated prefactor times the
cosine/sine combination of the even and odd parts of the normalized `Ai` (via 9.2.11). -/
private lemma RotatedExpansions.bi_rotation_eq {z : ℂ} (hz0 : z ≠ 0)
    (hz3 : |arg z| < 2 * π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    airyBi (z * exp (ε * (π * I / 3))) =
      (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (ε * (π * I / 6)) * z ^ (-1 / 4 : ℂ) *
        (((exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) +
            (exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) *
            RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) z +
          I * ((exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) -
            (exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) *
            RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  have hu6 := RotatedExpansions.u_six
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hl : exp (-((Real.log 2 : ℂ) / 2)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [exp_neg, RotatedExpansions.exp_half_log_two]
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .ai
      (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .ai
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  have split1 : airyAi (z * exp ((π / 3 : ℝ) * I)) =
      airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) *
      (airyAi (z * exp ((π / 3 : ℝ) * I)) / airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I))) := by
    field_simp
  have split2 : airyAi (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAi (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I))) := by field_simp
  have hneg : z ^ (-1 / 4 : ℂ) = (z ^ (1 / 4 : ℂ))⁻¹ := by
    rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, cpow_neg]
  rcases hε with rfl | rfl
  · simp only [ofReal_one, one_mul]
    rw [RotatedExpansions.airyBi_rotation_pos z, split1, split2, ← mul_assoc, ← mul_assoc,
      RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
    have ep : I * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (π * I / 6) * z ^ (-1 / 4 : ℂ) *
          (exp (π * I / 4) * exp (-((Real.log 2 : ℂ) / 2)) / 2 *
            exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor]
      rw [d1, d3, RotatedExpansions.two_div_pi_cpow, hl, hneg, u2, u3]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      rw [← hu6]
      field_simp
    have em : 2 * exp (-π * I / 6) * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (π * I / 6) * z ^ (-1 / 4 : ℂ) *
          (exp (-(π * I / 4)) * exp ((Real.log 2 : ℂ) / 2) / 2 * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor]
      rw [d2, d4, RotatedExpansions.two_div_pi_cpow, RotatedExpansions.exp_half_log_two, hneg, u2,
          um2, um3, neg_neg]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      field_simp
      linear_combination -hs
    rw [ep, em]
    ring_nf
  · simp only [ofReal_neg, ofReal_one, neg_one_mul]
    rw [RotatedExpansions.airyBi_rotation_neg z, split1, split2, sub_eq_add_neg,
        ← neg_mul, ← mul_assoc,
      ← mul_assoc, RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
    have ep : 2 * exp (π * I / 6) * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-(π * I / 6)) * z ^ (-1 / 4 : ℂ) *
          (exp (π * I / 4) * exp ((Real.log 2 : ℂ) / 2) / 2 *
            exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor]
      rw [d1, d3, RotatedExpansions.two_div_pi_cpow,
          RotatedExpansions.exp_half_log_two, hneg, u2, u3,
        show -(π * I / 6) = -π * I / 6 by ring, um2]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      field_simp
      linear_combination -hs
    have em : -I * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-(π * I / 6)) * z ^ (-1 / 4 : ℂ) *
          (exp (-(π * I / 4)) * exp (-((Real.log 2 : ℂ) / 2)) / 2 *
            exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor]
      rw [d2, d4, RotatedExpansions.two_div_pi_cpow, hl, hneg, um3,
        show -(π * I / 6) = -π * I / 6 by ring, um2, neg_neg]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      rw [← hu6]
      field_simp
      linear_combination -u12
    rw [ep, em]
    ring_nf

/-- `airyRotatedBiApprox false ε N M z` in the cosine/sine form used by
`RotatedExpansions.oscillatory_bound`. -/
private lemma RotatedExpansions.bi_approximation_eq (ε : ℝ) (N M : ℕ) (z : ℂ) :
    airyRotatedBiApprox false ε N M z =
      (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (ε * (π * I / 6)) * z ^ (-1 / 4 : ℂ) *
        (((exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) +
            (exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) * airyOscillatorySum false 0 N z +
          I * ((exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) -
            (exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) * airyOscillatorySum false 1 M z) := by
  simp only [airyRotatedBiApprox, Bool.false_eq_true, ite_false, Complex.cos, Complex.sin]
  have e1 : exp ((airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2) * I) =
      exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) * exp (airyZetaComplex z * I) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (-(ε : ℂ) * Real.log 2 / 2) * I_sq
  have e2 : exp (-(airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2) * I) =
      exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) * exp (-(airyZetaComplex z * I)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination ((ε : ℂ) * Real.log 2 / 2) * I_sq
  rw [e1, e2]
  ring

/-- The expansion of `Bi(z e^{±πi/3})` in `|arg z| ≤ 2π/3 - δ` by the rotated oscillatory
series `airyRotatedBiApprox` (DLMF 9.7.13). -/
@[dlmf 9.7.E13]
theorem airyBi_rotated_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyBi (z * exp (ε * (π * I / 3))) -
        airyRotatedBiApprox false ε N M z) (airyOscillatoryError .bi N M) := by
  obtain ⟨hE', hO'⟩ := RotatedExpansions.ai_parts hδ hδ' N M
  refine (RotatedExpansions.oscillatory_bound (X := fun z => airyBi (z * exp (ε * (π * I / 3))))
    (Y := airyRotatedBiApprox false ε N M)
    (pref := fun z => (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (ε * (π * I / 6)) * z ^ (-1 / 4 : ℂ))
    (exp (π * I / 4) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2)
    (exp (-(π * I / 4)) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) hE' hO' ?_ ?_).trans
    (RotatedExpansions.envelope .bi _ N M (RotatedExpansions.norm_rotation_prefactor ε))
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    exact RotatedExpansions.bi_rotation_eq hz.1 (hz.2.trans_lt (by linarith)) hε
  · exact Eventually.of_forall (RotatedExpansions.bi_approximation_eq ε N M)

/-- Chain rule for `z ↦ f (z c)`: the derivative is `c f'(z c)`. -/
theorem RotatedExpansions.hasDerivAt_comp_mul {f f' : ℂ → ℂ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (c z : ℂ) :
    HasDerivAt (fun z => f (z * c)) (c * f' (z * c)) z := by
  have := (hf (z * c)).comp z ((hasDerivAt_id' z).mul_const c)
  rw [show c * f' (z * c) = f' (z * c) * (1 * c) by ring]
  exact this

/-- `Bi'(z e^{iπ/3}) = i Ai'(z e^{iπ/3}) - 2 e^{iπ/6} Ai'(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyBiDeriv_rotation_pos (z : ℂ) :
    airyBiDeriv (z * exp (π * I / 3)) = I * airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) +
      -2 * exp (π * I / 6) * airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) := by
  have h := RotatedExpansions.deriv_of_eq
      (RotatedExpansions.hasDerivAt_comp_mul hasDerivAt_airyBi (exp (π * I / 3)))
    hasDerivAt_airyAi _ _ _ _ RotatedExpansions.airyBi_rotation_pos z
  obtain ⟨u4, um4, -, -, u2, um2, u12⟩ := RotatedExpansions.u_powers
  obtain ⟨k1, k2⟩ := RotatedExpansions.exp_third_ofReal
  have hu6 := RotatedExpansions.u_six
  rw [k1, k2] at h ⊢
  simp only [u4, um4, u2, um2] at h ⊢
  set u := exp (π * I / 12)
  set A := airyAiDeriv (z * u ^ 4)
  set B := airyAiDeriv (z * (u ^ 4)⁻¹)
  set X := airyBiDeriv (z * u ^ 4)
  have hu0 : u ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero 4 hu0)
  rw [h, ← hu6]
  field_simp
  linear_combination 2 * B * u12

/-- `Bi'(z e^{-iπ/3}) = -2 e^{-iπ/6} Ai'(z e^{iπ/3}) - i Ai'(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyBiDeriv_rotation_neg (z : ℂ) :
    airyBiDeriv (z * exp (-(π * I / 3))) = -2 * exp (-π * I / 6) *
      airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) + -I *
          airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) := by
  have hc : ∀ z, airyBi (z * exp (-(π * I / 3))) = 2 * exp (π * I / 6) *
      airyAi (z * exp ((π / 3 : ℝ) * I)) + -I * airyAi (z * exp ((-(π / 3) : ℝ) * I)) := fun z => by
    rw [RotatedExpansions.airyBi_rotation_neg]; ring
  have h := RotatedExpansions.deriv_of_eq
    (RotatedExpansions.hasDerivAt_comp_mul hasDerivAt_airyBi (exp (-(π * I / 3))))
    hasDerivAt_airyAi _ _ _ _ hc z
  obtain ⟨u4, um4, -, -, u2, um2, u12⟩ := RotatedExpansions.u_powers
  obtain ⟨k1, k2⟩ := RotatedExpansions.exp_third_ofReal
  have hu6 := RotatedExpansions.u_six
  have k3 : exp (-(π * I / 3)) = exp (-π * I / 3) := by congr 1; ring
  rw [k1, k2, k3] at h ⊢
  simp only [u4, um4, u2, um2] at h ⊢
  set u := exp (π * I / 12)
  set A := airyAiDeriv (z * u ^ 4)
  set B := airyAiDeriv (z * (u ^ 4)⁻¹)
  set X := airyBiDeriv (z * (u ^ 4)⁻¹)
  have hu0 : u ≠ 0 := exp_ne_zero _
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 4 hu0))
  rw [h, ← hu6]
  field_simp
  linear_combination 2 * A * u12

/-- At `z` with `|arg z| < 2π/3`, `Bi'(z e^{±iπ/3})` is the rotated prefactor times the
cosine/sine combination of the even and odd parts of the normalized `Ai'` (via 9.2.11). -/
private lemma RotatedExpansions.biDeriv_rotation_eq {z : ℂ} (hz0 : z ≠ 0)
    (hz3 : |arg z| < 2 * π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    airyBiDeriv (z * exp (ε * (π * I / 3))) =
      (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-ε * (π * I / 6)) * z ^ (1 / 4 : ℂ) *
        (((exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) +
            (exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) *
            RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z +
          I * ((exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) -
            (exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) *
            RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z) := by
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  have hu6 := RotatedExpansions.u_six
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hl : exp (-((Real.log 2 : ℂ) / 2)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [exp_neg, RotatedExpansions.exp_half_log_two]
  obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
  have hp1 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
  have hp2 := RotatedExpansions.prefactor_ne_zero .aiDeriv
    (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
  have split1 : airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) *
      (airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I))) := by
    field_simp
  have split2 : airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
      airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) *
      (airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) /
        airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I))) := by field_simp
  rcases hε with rfl | rfl
  · simp only [ofReal_one, one_mul, neg_one_mul]
    rw [RotatedExpansions.airyBiDeriv_rotation_pos z, split1, split2, ← mul_assoc, ← mul_assoc,
      RotatedExpansions.decomposition (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
    have ep : I * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-(π * I / 6)) * z ^ (1 / 4 : ℂ) *
          (exp (-(π * I / 4)) * exp (-((Real.log 2 : ℂ) / 2)) / 2 *
            exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor]
      rw [d1, d3, RotatedExpansions.two_div_pi_cpow, hl, show -(π * I / 6) = -π * I / 6 by ring,
        um2, um3]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      rw [← hu6]
      field_simp
      linear_combination -u12
    have em : -2 * exp (π * I / 6) * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-(π * I / 6)) * z ^ (1 / 4 : ℂ) *
          (exp (π * I / 4) * exp ((Real.log 2 : ℂ) / 2) / 2 * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor]
      rw [d2, d4, RotatedExpansions.two_div_pi_cpow, RotatedExpansions.exp_half_log_two,
        show -(π * I / 6) = -π * I / 6 by ring, u2, um2, u3, neg_neg]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      field_simp
      linear_combination -hs
    rw [ep, em]
    ring_nf
  · simp only [ofReal_neg, ofReal_one, neg_one_mul, neg_neg, one_mul]
    rw [RotatedExpansions.airyBiDeriv_rotation_neg z, split1, split2, ← mul_assoc,
      ← mul_assoc, RotatedExpansions.decomposition
          (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
    have ep : -2 * exp (-π * I / 6) * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (π * I / 6) * z ^ (1 / 4 : ℂ) *
          (exp (-(π * I / 4)) * exp ((Real.log 2 : ℂ) / 2) / 2 *
            exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor]
      rw [d1, d3, RotatedExpansions.two_div_pi_cpow,
          RotatedExpansions.exp_half_log_two, u2, um2, um3]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      field_simp
      linear_combination -hs
    have em : -I * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (π * I / 6) * z ^ (1 / 4 : ℂ) *
          (exp (π * I / 4) * exp (-((Real.log 2 : ℂ) / 2)) / 2 *
            exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor]
      rw [d2, d4, RotatedExpansions.two_div_pi_cpow, hl, u3, u2, neg_neg]
      set u := exp (π * I / 12)
      have hu0 : u ≠ 0 := exp_ne_zero _
      rw [← hu6]
      field_simp
    rw [ep, em]
    ring_nf

/-- `airyRotatedBiApprox true ε N M z` in the cosine/sine form used by
`RotatedExpansions.oscillatory_bound`. -/
private lemma RotatedExpansions.biDeriv_approximation_eq (ε : ℝ) (N M : ℕ) (z : ℂ) :
    airyRotatedBiApprox true ε N M z =
      (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-ε * (π * I / 6)) * z ^ (1 / 4 : ℂ) *
        (((exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) +
            (exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) * airyOscillatorySum true 0 N z +
          I * ((exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2) *
              exp (-(airyZetaComplex z * I)) -
            (exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) *
              exp (airyZetaComplex z * I)) * airyOscillatorySum true 1 M z) := by
  simp only [airyRotatedBiApprox, ↓reduceIte]
  rw [show cos (airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2) =
        sin (airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2 + π / 2) from
      (Complex.sin_add_pi_div_two _).symm,
    show sin (airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2) =
        -cos (airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2 + π / 2) by
      rw [Complex.cos_add_pi_div_two]; ring]
  simp only [Complex.cos, Complex.sin]
  have e1 : exp ((airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2 + π / 2) * I) =
      exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) * exp (airyZetaComplex z * I) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (-(ε : ℂ) * Real.log 2 / 2) * I_sq
  have e2 : exp (-(airyZetaComplex z - π / 4 - ε * I * Real.log 2 / 2 + π / 2) * I) =
      exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) *
        exp (-(airyZetaComplex z * I)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination ((ε : ℂ) * Real.log 2 / 2) * I_sq
  rw [e1, e2]
  ring

/-- The expansion of `Bi'(z e^{±πi/3})` in `|arg z| ≤ 2π/3 - δ` by the rotated oscillatory
series `airyRotatedBiApprox` (DLMF 9.7.14). -/
@[dlmf 9.7.E14]
theorem airyBiDeriv_rotated_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyBiDeriv (z * exp (ε * (π * I / 3))) -
        airyRotatedBiApprox true ε N M z) (airyOscillatoryError .biDeriv N M) := by
  obtain ⟨hE', hO'⟩ := RotatedExpansions.aiDeriv_parts hδ hδ' N M
  refine (RotatedExpansions.oscillatory_bound
      (X := fun z => airyBiDeriv (z * exp (ε * (π * I / 3))))
    (Y := airyRotatedBiApprox true ε N M)
    (pref := fun z => (2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-ε * (π * I / 6)) * z ^ (1 / 4 : ℂ))
    (exp (-(π * I / 4)) * exp (-((ε : ℂ) * Real.log 2 / 2)) / 2)
    (exp (π * I / 4) * exp ((ε : ℂ) * Real.log 2 / 2) / 2) hE' hO' ?_ ?_).trans
    (RotatedExpansions.envelope .biDeriv _ N M (RotatedExpansions.norm_rotation_prefactor' ε))
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    exact RotatedExpansions.biDeriv_rotation_eq hz.1 (hz.2.trans_lt (by linarith)) hε
  · exact Eventually.of_forall (RotatedExpansions.biDeriv_approximation_eq ε N M)

/-- Eventually in `DLMF.Core.sector α`, the Airy prefactor is nonzero. -/
theorem RotatedExpansions.eventually_prefactor_ne_zero (kind : AiryKind) (α : ℝ) :
    ∀ᶠ z in DLMF.Core.sector α, airyPrefactor kind z ≠ 0 :=
  (RotatedExpansions.eventually_ne_zero α).mono fun _ hz =>
      RotatedExpansions.prefactor_ne_zero kind hz

/-- `Ai(z) = e^{-ζ}/(2√π z^{1/4}) (∑_{k<N} (-1)^k u_k ζ^{-k} + O(ζ^{-N}))` in
`|arg z| ≤ π - δ` (DLMF 9.7.5). -/
@[dlmf 9.7.E5]
theorem airyAi_poincare {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) (N : ℕ) :
    IsBigO (DLMF.Core.sector (π - δ)) (fun z => airyFunction .ai z -
      airyPrefactor .ai z * airyExponentialSum .ai N z)
      (fun z => airyPrefactor .ai z / airyZetaComplex z ^ N) :=
  RotatedExpansions.isBigO_of_expansion (RotatedExpansions.airyAi_expansion hδ hδ')
    (RotatedExpansions.eventually_prefactor_ne_zero .ai _) N

/-- `Ai'(z) = -z^{1/4} e^{-ζ}/(2√π) (∑_{k<N} (-1)^k v_k ζ^{-k} + O(ζ^{-N}))` in
`|arg z| ≤ π - δ` (DLMF 9.7.6). -/
@[dlmf 9.7.E6]
theorem airyAiDeriv_poincare {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π) (N : ℕ) :
    IsBigO (DLMF.Core.sector (π - δ)) (fun z => airyFunction .aiDeriv z -
      airyPrefactor .aiDeriv z * airyExponentialSum .aiDeriv N z)
      (fun z => airyPrefactor .aiDeriv z / airyZetaComplex z ^ N) :=
  RotatedExpansions.isBigO_of_expansion (RotatedExpansions.airyAiDeriv_expansion hδ hδ')
    (RotatedExpansions.eventually_prefactor_ne_zero .aiDeriv _) N

/-- `Bi(z) = e^{ζ}/(√π z^{1/4}) (∑_{k<N} u_k ζ^{-k} + O(ζ^{-N}))` in `|arg z| ≤ π/3 - δ`
(DLMF 9.7.7). -/
@[dlmf 9.7.E7]
theorem airyBi_poincare {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 3) (N : ℕ) :
    IsBigO (DLMF.Core.sector (π / 3 - δ)) (fun z => airyFunction .bi z -
      airyPrefactor .bi z * airyExponentialSum .bi N z)
      (fun z => airyPrefactor .bi z / airyZetaComplex z ^ N) :=
  RotatedExpansions.isBigO_of_expansion (RotatedExpansions.airyBi_expansion hδ hδ')
    (RotatedExpansions.eventually_prefactor_ne_zero .bi _) N

/-- `Bi'(z) = z^{1/4} e^{ζ}/√π (∑_{k<N} v_k ζ^{-k} + O(ζ^{-N}))` in `|arg z| ≤ π/3 - δ`
(DLMF 9.7.8). -/
@[dlmf 9.7.E8]
theorem airyBiDeriv_poincare {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 3) (N : ℕ) :
    IsBigO (DLMF.Core.sector (π / 3 - δ)) (fun z => airyFunction .biDeriv z -
      airyPrefactor .biDeriv z * airyExponentialSum .biDeriv N z)
      (fun z => airyPrefactor .biDeriv z / airyZetaComplex z ^ N) :=
  RotatedExpansions.isBigO_of_expansion (RotatedExpansions.airyBiDeriv_expansion hδ hδ')
    (RotatedExpansions.eventually_prefactor_ne_zero .biDeriv _) N

end DLMF.Airy
end
