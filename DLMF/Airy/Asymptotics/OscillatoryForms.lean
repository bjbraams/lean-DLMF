/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import DLMF.Airy.Basic.Connections
import DLMF.Airy.Basic.Properties
public import DLMF.Airy.Asymptotics.Rotations

/-!
# Oscillatory forms of Airy expansions

The connection formulas for `Ai(-z)`, `Bi(-z)` and their derivatives written through the rotated
points `z e^{±iπ/3}`, the parity of the expansion coefficients, and the resulting oscillatory
expansions of `Ai`, `Bi` and their derivatives on the negative axis, in `|arg z| ≤ 2π/3 - δ`
(DLMF §9.7). The rotations, the Poincaré expansions of `Bi` and `Bi'` and the even and odd
subseries live in `DLMF.Airy.Asymptotics.Rotations`.

## Main results

* `RotatedExpansions.airyAi_neg`, `RotatedExpansions.airyBi_neg`: the connection formulas for
  `Ai(-z)` and `Bi(-z)` with the rotations written as `e^{iα}`.
* `RotatedExpansions.coeff_parity`: the even coefficients of `Ai` and `Ai'` are `u_{2j}`
  (resp. `v_{2j}`) and the odd ones their negatives.
* `RotatedExpansions.airyBi_rotation_pos`: `Bi(z e^{iπ/3}) = i Ai(z e^{iπ/3}) + 2 e^{-iπ/6}
  Ai(z e^{-iπ/3})`.
* `airyAi_oscillatory_expansion`, `airyAiDeriv_oscillatory_expansion`,
  `airyBi_oscillatory_expansion`, `airyBiDeriv_oscillatory_expansion`: the oscillatory
  expansions of `Ai(-z)`, `Ai'(-z)`, `Bi(-z)`, `Bi'(-z)` (DLMF 9.7.9–9.7.12).
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### The oscillatory expansions on the negative axis -/

/-- Rewriting `α₊ F(z e^{iπ/3}) + α₋ F(z e^{-iπ/3})` through the even and odd parts. -/
theorem RotatedExpansions.decomposition (F : ℂ → ℂ) (z αp αm : ℂ) :
    αp * F (z * exp ((π / 3 : ℝ) * I)) + αm * F (z * exp ((-(π / 3) : ℝ) * I)) =
      (αp + αm) * RotatedExpansions.even F z + I * (αp - αm) * RotatedExpansions.odd F z := by
  simp only [RotatedExpansions.even, RotatedExpansions.odd]
  field_simp
  ring

/-- For `|arg z| < 2π/3`, `arg z ± π/3` lies in `(-π, π]`. -/
theorem RotatedExpansions.arg_third_bounds {z : ℂ} (hz : |arg z| < 2 * π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : -π < arg z + ε * (π / 3) ∧ arg z + ε * (π / 3) ≤ π := by
  have h1 := abs_lt.mp hz
  have hπ := Real.pi_pos
  rcases hε with h | h <;> subst h <;> constructor <;> linarith

/-- The data of `ζ` and `z^{1/4}` at the points `z e^{±iπ/3}`. -/
theorem RotatedExpansions.third_data {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < 2 * π / 3) :
    airyZetaComplex (z * exp ((π / 3 : ℝ) * I)) = airyZetaComplex z * I ∧
    airyZetaComplex (z * exp ((-(π / 3) : ℝ) * I)) = -(airyZetaComplex z * I) ∧
    (z * exp ((π / 3 : ℝ) * I)) ^ (1 / 4 : ℂ) = z ^ (1 / 4 : ℂ) * exp (π * I / 12) ∧
    (z * exp ((-(π / 3) : ℝ) * I)) ^ (1 / 4 : ℂ) = z ^ (1 / 4 : ℂ) * (exp (π * I / 12))⁻¹ := by
  obtain ⟨a1, a2⟩ := RotatedExpansions.arg_third_bounds hz (Or.inl rfl)
  obtain ⟨b1, b2⟩ := RotatedExpansions.arg_third_bounds hz (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at a1 a2 b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RotatedExpansions.zeta_mul_exp hz0 a1 a2, RotatedExpansions.exp_third_three_halves.1]
  · rw [RotatedExpansions.zeta_mul_exp hz0 b1 b2, RotatedExpansions.exp_third_three_halves.2]; ring
  · rw [Complex.cpow_mul_exp_ofReal_mul_I hz0 a1 a2]; congr 2; push_cast; ring
  · rw [Complex.cpow_mul_exp_ofReal_mul_I hz0 b1 b2, ← exp_neg]; congr 2; push_cast; ring

/-- The connection formula for `Ai(-z)` with the rotations written as `e^{iα}`. -/
theorem RotatedExpansions.airyAi_neg (z : ℂ) :
    airyAi (-z) = exp (π * I / 3) * airyAi (z * exp ((π / 3 : ℝ) * I)) +
      exp (-π * I / 3) * airyAi (z * exp ((-(π / 3) : ℝ) * I)) := by
  rw [airyAi_neg_connection z]
  congr 4 <;> push_cast <;> ring_nf

/-- `Bi(-z)` with the rotations written as `e^{iα}`. -/
theorem RotatedExpansions.airyBi_neg (z : ℂ) :
    airyBi (-z) = exp (-π * I / 6) * airyAi (z * exp ((π / 3 : ℝ) * I)) +
      exp (π * I / 6) * airyAi (z * exp ((-(π / 3) : ℝ) * I)) := by
  rw [airyBi_neg_connection z]
  congr 4 <;> push_cast <;> ring_nf

/-- The twelfth root of `-1`, `u = e^{iπ/12}`, and the exponentials used below. -/
theorem RotatedExpansions.u_powers :
    exp (π * I / 3) = exp (π * I / 12) ^ 4 ∧ exp (-π * I / 3) = (exp (π * I / 12) ^ 4)⁻¹ ∧
    exp (π * I / 4) = exp (π * I / 12) ^ 3 ∧ exp (-(π * I / 4)) = (exp (π * I / 12) ^ 3)⁻¹ ∧
    exp (π * I / 6) = exp (π * I / 12) ^ 2 ∧ exp (-π * I / 6) = (exp (π * I / 12) ^ 2)⁻¹ ∧
    exp (π * I / 12) ^ 12 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← exp_nat_mul, ← exp_neg]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · rw [show ((12 : ℕ) : ℂ) * (π * I / 12) = π * I by push_cast; ring, exp_pi_mul_I]

/-- The sum identity behind the even subseries. -/
theorem RotatedExpansions.sum_even {d : ℕ → ℂ} (c : ℕ → ℂ) (hc : ∀ j, c (2 * j) = d (2 * j))
    (N : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range N, ((airyZetaComplex z) ^ (2 * j))⁻¹ • ((-1) ^ j * c (2 * j)) =
      ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k * d (2 * k) / airyZetaComplex z ^ (2 * k) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc, smul_eq_mul]; ring

/-- The odd part of a series with sign-flipped coefficients is
`∑ (-1)^k d_{2k+1} ζ^{-(2k+1)}`. -/
theorem RotatedExpansions.sum_odd {d : ℕ → ℂ} (c : ℕ → ℂ) (hc : ∀ j, c (2 * j + 1) = -d (2 * j + 1))
    (M : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range M, ((airyZetaComplex z) ^ (2 * j + 1))⁻¹ • (-((-1) ^ j * c (2 * j + 1))) =
      ∑ k ∈ Finset.range M, (-1 : ℂ) ^ k * d (2 * k + 1) / airyZetaComplex z ^ (2 * k + 1) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc, smul_eq_mul]; ring

/-- For `Ai` and `Ai'`, the even coefficients are `u_{2j}` (resp. `v_{2j}`) and the odd ones
their negatives. -/
theorem RotatedExpansions.coeff_parity (kind : AiryKind)
    (hk : kind = .ai ∨ kind = .aiDeriv) (j : ℕ) :
    airyExpansionCoeff kind (2 * j) =
      ((if kind = .aiDeriv then airyV (2 * j) else airyU (2 * j) : ℝ) : ℂ) ∧
    airyExpansionCoeff kind (2 * j + 1) =
      -((if kind = .aiDeriv then airyV (2 * j + 1) else airyU (2 * j + 1) : ℝ) : ℂ) := by
  have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  have h2 : (-1 : ℂ) ^ (2 * j + 1) = -1 := by rw [pow_succ, h1]; norm_num
  rcases hk with h | h <;> subst h <;> simp [airyExpansionCoeff, h1, h2]

/-- The even and odd parts of the normalized `Ai` at `z e^{±iπ/3}` are approximated by the
oscillatory subseries (used for `Ai(-z)`, `Bi(-z)`, `Bi(z e^{±iπ/3})`) in `|arg z| ≤ 2π/3 - δ`. -/
lemma RotatedExpansions.ai_parts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    (fun z => RotatedExpansions.even (fun w => airyAi w / airyPrefactor .ai w) z -
      airyOscillatorySum false 0 N z) =O[DLMF.Core.sector (2 * π / 3 - δ)]
      (fun z => ((airyZetaComplex z) ^ (2 * N))⁻¹) ∧
    (fun z => RotatedExpansions.odd (fun w => airyAi w / airyPrefactor .ai w) z -
      airyOscillatorySum false 1 M z) =O[DLMF.Core.sector (2 * π / 3 - δ)]
      (fun z => ((airyZetaComplex z) ^ (2 * M + 1))⁻¹) := by
  have hF := RotatedExpansions.airyAi_expansion hδ (by linarith [Real.pi_pos])
  have hE := (RotatedExpansions.even_expansion hδ hF) N
  have hO := (RotatedExpansions.odd_expansion hδ hF) M
  refine ⟨?_, ?_⟩
  · refine hE.congr_left fun z => ?_
    dsimp only
    rw [RotatedExpansions.sum_even (d := fun k => ((airyU k : ℝ) : ℂ)) _
      (fun j => by simpa using (RotatedExpansions.coeff_parity .ai (Or.inl rfl) j).1) N z]
    simp [airyOscillatorySum]
  · refine hO.congr_left fun z => ?_
    dsimp only
    rw [RotatedExpansions.sum_odd (d := fun k => ((airyU k : ℝ) : ℂ)) _
      (fun j => by simpa using (RotatedExpansions.coeff_parity .ai (Or.inl rfl) j).2) M z]
    simp [airyOscillatorySum]

/-- The oscillatory expansion of `Ai(-z)` in `|arg z| ≤ 2π/3 - δ`: the cosine/sine-weighted
even and odd truncations differ from `Ai(-z)` by `O` of the error envelope (DLMF 9.7.9). -/
@[dlmf 9.7.E9]
theorem airyAi_oscillatory_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyFunction .ai (-z) - airyOscillatoryApproximation .ai N M z)
      (airyOscillatoryError .ai N M) := by
  have hπ := Real.pi_pos
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  refine RotatedExpansions.oscillatory_bound
      (E := RotatedExpansions.even fun w => airyAi w / airyPrefactor .ai w)
    (O := RotatedExpansions.odd fun w => airyAi w / airyPrefactor .ai w)
    (P := airyOscillatorySum false 0 N) (Q := airyOscillatorySum false 1 M)
    (exp (π * I / 4) / 2) (exp (-(π * I / 4)) / 2) ?_ ?_ ?_ ?_
  · exact (RotatedExpansions.ai_parts hδ hδ' N M).1
  · exact (RotatedExpansions.ai_parts hδ hδ' N M).2
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < 2 * π / 3 := hz.2.trans_lt (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hp1 := RotatedExpansions.prefactor_ne_zero .ai
        (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
    have hp2 := RotatedExpansions.prefactor_ne_zero .ai
      (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
    simp only [airyFunction]
    rw [RotatedExpansions.airyAi_neg z]
    rw [show airyAi (z * exp ((π / 3 : ℝ) * I)) = airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) *
        (airyAi (z * exp ((π / 3 : ℝ) * I)) / airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I))) by
        field_simp,
      show airyAi (z * exp ((-(π / 3) : ℝ) * I)) =
        airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) *
        (airyAi (z * exp ((-(π / 3) : ℝ) * I)) /
          airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
    rw [← mul_assoc, ← mul_assoc]
    rw [RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
    have ep : exp (π * I / 3) * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
        airyOscillatoryPrefactor .ai z *
            (exp (π * I / 4) / 2 * exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d1, d3, u4, u3]
      field_simp
      rw [hu]; ring_nf
    have em : exp (-π * I / 3) * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
        airyOscillatoryPrefactor .ai z *
            (exp (-(π * I / 4)) / 2 * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d2, d4, um4, um3, neg_neg]
      field_simp
      rw [hu]; ring_nf
    rw [ep, em]
    ring
  · filter_upwards with z
    simp only [airyOscillatoryApproximation, Complex.cos, Complex.sin]
    have e1 : exp ((airyZetaComplex z - π / 4) * I) =
        exp (-(π * I / 4)) * exp (airyZetaComplex z * I) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(airyZetaComplex z - π / 4) * I) =
        exp (π * I / 4) * exp (-(airyZetaComplex z * I)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    ring

/-- `exp ((±π/3 : ℝ) i) = exp (±πi/3)` (cast normalization). -/
theorem RotatedExpansions.exp_third_ofReal :
    exp ((π / 3 : ℝ) * I) = exp (π * I / 3) ∧ exp ((-(π / 3) : ℝ) * I) = exp (-π * I / 3) := by
  constructor <;> (congr 1; push_cast; ring)

/-- `Ai'(-z) = e^{-iπ/3} Ai'(z e^{iπ/3}) + e^{iπ/3} Ai'(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyAiDeriv_neg (z : ℂ) :
    airyAiDeriv (-z) = exp (-π * I / 3) * airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) +
      exp (π * I / 3) * airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) := by
  have h := RotatedExpansions.deriv_of_eq (f := fun z => airyAi (-z))
      (f' := fun z => -airyAiDeriv (-z))
    (fun z => by simpa [Function.comp_def] using
      (hasDerivAt_airyAi (-z)).comp z (hasDerivAt_id z).neg)
    hasDerivAt_airyAi _ _ _ _ RotatedExpansions.airyAi_neg z
  obtain ⟨u4, um4, -, -, -, -, u12⟩ := RotatedExpansions.u_powers
  obtain ⟨k1, k2⟩ := RotatedExpansions.exp_third_ofReal
  rw [k1, k2] at h ⊢
  rw [u4, um4] at h ⊢
  have hu0 : exp (π * I / 12) ≠ 0 := exp_ne_zero _
  have h' : airyAiDeriv (-z) = (-(exp (π * I / 12) ^ 4 * exp (π * I / 12) ^ 4)) *
      airyAiDeriv (z * exp (π * I / 12) ^ 4) + (-((exp (π * I / 12) ^ 4)⁻¹ *
      (exp (π * I / 12) ^ 4)⁻¹)) * airyAiDeriv (z * (exp (π * I / 12) ^ 4)⁻¹) := by
    linear_combination -h
  have e1 : -(exp (π * I / 12) ^ 4 * exp (π * I / 12) ^ 4) = (exp (π * I / 12) ^ 4)⁻¹ := by
    field_simp; linear_combination -u12
  have e2 : -((exp (π * I / 12) ^ 4)⁻¹ * (exp (π * I / 12) ^ 4)⁻¹) = exp (π * I / 12) ^ 4 := by
    field_simp; linear_combination -u12
  rw [h', e1, e2]

/-- `Bi'(-z) = -e^{iπ/6} Ai'(z e^{iπ/3}) - e^{-iπ/6} Ai'(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyBiDeriv_neg (z : ℂ) :
    airyBiDeriv (-z) = -exp (π * I / 6) * airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) +
      -exp (-π * I / 6) * airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) := by
  have h := RotatedExpansions.deriv_of_eq (f := fun z => airyBi (-z))
      (f' := fun z => -airyBiDeriv (-z))
    (fun z => by simpa [Function.comp_def] using
      (hasDerivAt_airyBi (-z)).comp z (hasDerivAt_id z).neg)
    hasDerivAt_airyAi _ _ _ _ RotatedExpansions.airyBi_neg z
  obtain ⟨u4, um4, -, -, u2, um2, u12⟩ := RotatedExpansions.u_powers
  obtain ⟨k1, k2⟩ := RotatedExpansions.exp_third_ofReal
  rw [k1, k2] at h ⊢
  rw [u4, um4, u2, um2] at h ⊢
  have hu0 : exp (π * I / 12) ≠ 0 := exp_ne_zero _
  have e1 : (exp (π * I / 12) ^ 2)⁻¹ * exp (π * I / 12) ^ 4 = exp (π * I / 12) ^ 2 := by
    field_simp
  have e2 : exp (π * I / 12) ^ 2 * (exp (π * I / 12) ^ 4)⁻¹ = (exp (π * I / 12) ^ 2)⁻¹ := by
    field_simp
  rw [e1, e2] at h
  linear_combination -h

/-- The even and odd parts of the normalized `Ai'` at `z e^{±iπ/3}` are approximated by the
oscillatory subseries (used for the derivatives) in `|arg z| ≤ 2π/3 - δ`. -/
lemma RotatedExpansions.aiDeriv_parts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    (fun z => RotatedExpansions.even (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z -
      airyOscillatorySum true 0 N z) =O[DLMF.Core.sector (2 * π / 3 - δ)]
      (fun z => ((airyZetaComplex z) ^ (2 * N))⁻¹) ∧
    (fun z => RotatedExpansions.odd (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w) z -
      airyOscillatorySum true 1 M z) =O[DLMF.Core.sector (2 * π / 3 - δ)]
      (fun z => ((airyZetaComplex z) ^ (2 * M + 1))⁻¹) := by
  have hF := RotatedExpansions.airyAiDeriv_expansion hδ (by linarith [Real.pi_pos])
  have hE := (RotatedExpansions.even_expansion hδ hF) N
  have hO := (RotatedExpansions.odd_expansion hδ hF) M
  refine ⟨?_, ?_⟩
  · refine hE.congr_left fun z => ?_
    dsimp only
    rw [RotatedExpansions.sum_even (d := fun k => ((airyV k : ℝ) : ℂ)) _
      (fun j => by simpa using (RotatedExpansions.coeff_parity .aiDeriv (Or.inr rfl) j).1) N z]
    simp [airyOscillatorySum]
  · refine hO.congr_left fun z => ?_
    dsimp only
    rw [RotatedExpansions.sum_odd (d := fun k => ((airyV k : ℝ) : ℂ)) _
      (fun j => by simpa using (RotatedExpansions.coeff_parity .aiDeriv (Or.inr rfl) j).2) M z]
    simp [airyOscillatorySum]

/-- The oscillatory expansion of `Ai'(-z)` in `|arg z| ≤ 2π/3 - δ`, with error `O` of the
envelope `airyOscillatoryError` (DLMF 9.7.10). -/
@[dlmf 9.7.E10]
theorem airyAiDeriv_oscillatory_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyFunction .aiDeriv (-z) - airyOscillatoryApproximation .aiDeriv N M z)
      (airyOscillatoryError .aiDeriv N M) := by
  have hπ := Real.pi_pos
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  refine RotatedExpansions.oscillatory_bound
      (E := RotatedExpansions.even fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)
    (O := RotatedExpansions.odd fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)
    (P := airyOscillatorySum true 0 N) (Q := airyOscillatorySum true 1 M)
    (-(exp (-(π * I / 4)) / 2)) (-(exp (π * I / 4) / 2)) ?_ ?_ ?_ ?_
  · exact (RotatedExpansions.aiDeriv_parts hδ hδ' N M).1
  · exact (RotatedExpansions.aiDeriv_parts hδ hδ' N M).2
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < 2 * π / 3 := hz.2.trans_lt (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hp1 := RotatedExpansions.prefactor_ne_zero .aiDeriv
      (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
    have hp2 := RotatedExpansions.prefactor_ne_zero .aiDeriv
      (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
    simp only [airyFunction]
    rw [RotatedExpansions.airyAiDeriv_neg z]
    rw [show airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) *
        (airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) /
          airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I))) by field_simp,
      show airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) *
        (airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) /
          airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
    rw [← mul_assoc, ← mul_assoc]
    rw [RotatedExpansions.decomposition (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
    have ep : exp (-π * I / 3) * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        airyOscillatoryPrefactor .aiDeriv z *
          (-(exp (-(π * I / 4)) / 2) * exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d1, d3, ← hu, um4, um3]
      field_simp
    have em : exp (π * I / 3) * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        airyOscillatoryPrefactor .aiDeriv z *
            (-(exp (π * I / 4) / 2) * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d2, d4, ← hu, u4, u3, neg_neg]
      field_simp
    rw [ep, em]
    ring
  · filter_upwards with z
    simp only [airyOscillatoryApproximation]
    rw [show cos (airyZetaComplex z - π / 4) = sin (airyZetaComplex z - π / 4 + π / 2) from
        (Complex.sin_add_pi_div_two _).symm,
      show sin (airyZetaComplex z - π / 4) = -cos (airyZetaComplex z - π / 4 + π / 2) by
        rw [Complex.cos_add_pi_div_two]; ring]
    simp only [Complex.cos, Complex.sin]
    have e1 : exp ((airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (π * I / 4) * exp (airyZetaComplex z * I) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (-(π * I / 4)) * exp (-(airyZetaComplex z * I)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    ring

/-- The oscillatory expansion of `Bi(-z)` in `|arg z| ≤ 2π/3 - δ`, with error `O` of the
envelope `airyOscillatoryError` (DLMF 9.7.11). -/
@[dlmf 9.7.E11]
theorem airyBi_oscillatory_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyFunction .bi (-z) - airyOscillatoryApproximation .bi N M z)
      (airyOscillatoryError .bi N M) := by
  have hπ := Real.pi_pos
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  refine RotatedExpansions.oscillatory_bound
      (E := RotatedExpansions.even fun w => airyAi w / airyPrefactor .ai w)
    (O := RotatedExpansions.odd fun w => airyAi w / airyPrefactor .ai w)
    (P := airyOscillatorySum false 0 N) (Q := airyOscillatorySum false 1 M)
    (exp (-(π * I / 4)) / 2) (exp (π * I / 4) / 2) ?_ ?_ ?_ ?_
  · exact (RotatedExpansions.ai_parts hδ hδ' N M).1
  · exact (RotatedExpansions.ai_parts hδ hδ' N M).2
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < 2 * π / 3 := hz.2.trans_lt (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hp1 := RotatedExpansions.prefactor_ne_zero .ai
      (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
    have hp2 := RotatedExpansions.prefactor_ne_zero .ai
      (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
    simp only [airyFunction]
    rw [RotatedExpansions.airyBi_neg z]
    rw [show airyAi (z * exp ((π / 3 : ℝ) * I)) =
        airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) *
        (airyAi (z * exp ((π / 3 : ℝ) * I)) /
          airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I))) by field_simp,
      show airyAi (z * exp ((-(π / 3) : ℝ) * I)) =
        airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) *
        (airyAi (z * exp ((-(π / 3) : ℝ) * I)) /
          airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
    rw [← mul_assoc, ← mul_assoc]
    rw [RotatedExpansions.decomposition (fun w => airyAi w / airyPrefactor .ai w)]
    have ep : exp (-π * I / 6) * airyPrefactor .ai (z * exp ((π / 3 : ℝ) * I)) =
        airyOscillatoryPrefactor .bi z *
          (exp (-(π * I / 4)) / 2 * exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d1, d3, ← hu, um2, um3]
      field_simp
    have em : exp (π * I / 6) * airyPrefactor .ai (z * exp ((-(π / 3) : ℝ) * I)) =
        airyOscillatoryPrefactor .bi z * (exp (π * I / 4) / 2 * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d2, d4, ← hu, u2, u3, neg_neg]
      field_simp
    rw [ep, em]
    ring
  · filter_upwards with z
    simp only [airyOscillatoryApproximation]
    rw [show cos (airyZetaComplex z - π / 4) = sin (airyZetaComplex z - π / 4 + π / 2) from
        (Complex.sin_add_pi_div_two _).symm,
      show sin (airyZetaComplex z - π / 4) = -cos (airyZetaComplex z - π / 4 + π / 2) by
        rw [Complex.cos_add_pi_div_two]; ring]
    simp only [Complex.cos, Complex.sin]
    have e1 : exp ((airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (π * I / 4) * exp (airyZetaComplex z * I) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(airyZetaComplex z - π / 4 + π / 2) * I) =
        exp (-(π * I / 4)) * exp (-(airyZetaComplex z * I)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    ring

/-- The oscillatory expansion of `Bi'(-z)` in `|arg z| ≤ 2π/3 - δ`, with error `O` of the
envelope `airyOscillatoryError` (DLMF 9.7.12). -/
@[dlmf 9.7.E12]
theorem airyBiDeriv_oscillatory_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * π / 3) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (2 * π / 3 - δ))
      (fun z => airyFunction .biDeriv (-z) - airyOscillatoryApproximation .biDeriv N M z)
      (airyOscillatoryError .biDeriv N M) := by
  have hπ := Real.pi_pos
  obtain ⟨u4, um4, u3, um3, u2, um2, u12⟩ := RotatedExpansions.u_powers
  set u := exp (π * I / 12) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  refine RotatedExpansions.oscillatory_bound
      (E := RotatedExpansions.even fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)
    (O := RotatedExpansions.odd fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)
    (P := airyOscillatorySum true 0 N) (Q := airyOscillatorySum true 1 M)
    (exp (π * I / 4) / 2) (exp (-(π * I / 4)) / 2) ?_ ?_ ?_ ?_
  · exact (RotatedExpansions.aiDeriv_parts hδ hδ' N M).1
  · exact (RotatedExpansions.aiDeriv_parts hδ hδ' N M).2
  · filter_upwards [RotatedExpansions.eventually_arg (2 * π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < 2 * π / 3 := hz.2.trans_lt (by linarith)
    obtain ⟨d1, d2, d3, d4⟩ := RotatedExpansions.third_data hz0 hz3
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    have hp1 := RotatedExpansions.prefactor_ne_zero .aiDeriv
      (mul_ne_zero hz0 (exp_ne_zero ((π / 3 : ℝ) * I)))
    have hp2 := RotatedExpansions.prefactor_ne_zero .aiDeriv
      (mul_ne_zero hz0 (exp_ne_zero ((-(π / 3) : ℝ) * I)))
    simp only [airyFunction]
    rw [RotatedExpansions.airyBiDeriv_neg z]
    rw [show airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) *
        (airyAiDeriv (z * exp ((π / 3 : ℝ) * I)) /
          airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I))) by field_simp,
      show airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) *
        (airyAiDeriv (z * exp ((-(π / 3) : ℝ) * I)) /
          airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I))) by field_simp]
    rw [← mul_assoc, ← mul_assoc]
    rw [RotatedExpansions.decomposition (fun w => airyAiDeriv w / airyPrefactor .aiDeriv w)]
    have ep : -exp (π * I / 6) * airyPrefactor .aiDeriv (z * exp ((π / 3 : ℝ) * I)) =
        airyOscillatoryPrefactor .biDeriv z *
          (exp (π * I / 4) / 2 * exp (-(airyZetaComplex z * I))) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d1, d3, ← hu, u2, u3]
      field_simp
    have em : -exp (-π * I / 6) * airyPrefactor .aiDeriv (z * exp ((-(π / 3) : ℝ) * I)) =
        airyOscillatoryPrefactor .biDeriv z *
            (exp (-(π * I / 4)) / 2 * exp (airyZetaComplex z * I)) := by
      simp only [airyPrefactor, airyOscillatoryPrefactor]
      rw [d2, d4, ← hu, um2, um3, neg_neg]
      field_simp
    rw [ep, em]
    ring
  · filter_upwards with z
    simp only [airyOscillatoryApproximation, Complex.cos, Complex.sin]
    have e1 : exp ((airyZetaComplex z - π / 4) * I) =
        exp (-(π * I / 4)) * exp (airyZetaComplex z * I) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(airyZetaComplex z - π / 4) * I) =
        exp (π * I / 4) * exp (-(airyZetaComplex z * I)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    ring

/-- `(e^{πi/12})^6 = i`. -/
theorem RotatedExpansions.u_six : exp (π * I / 12) ^ 6 = I := by
  rw [← exp_nat_mul, show ((6 : ℕ) : ℂ) * (π * I / 12) = (π / 2 : ℂ) * I by push_cast; ring,
    exp_pi_div_two_mul_I]

/-- `Bi(z e^{iπ/3}) = i Ai(z e^{iπ/3}) + 2 e^{-iπ/6} Ai(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyBi_rotation_pos (z : ℂ) :
    airyBi (z * exp (π * I / 3)) = I * airyAi (z * exp ((π / 3 : ℝ) * I)) +
      2 * exp (-π * I / 6) * airyAi (z * exp ((-(π / 3) : ℝ) * I)) := by
  rw [airyBi_eq_airyAi_omega,
    show z * exp (π * I / 3) * exp (-(2 * π * I / 3)) = z * exp ((-(π / 3) : ℝ) * I) by
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring,
    show z * exp (π * I / 3) * exp (2 * π * I / 3) = -z by
      rw [mul_assoc, ← exp_add, show π * I / 3 + 2 * π * I / 3 = π * I by ring, exp_pi_mul_I]
      ring,
    RotatedExpansions.airyAi_neg z]
  obtain ⟨u4, um4, -, -, u2, um2, u12⟩ := RotatedExpansions.u_powers
  have k : exp (-(π * I / 6)) = exp (-π * I / 6) := by congr 1; ring
  have hu6 := RotatedExpansions.u_six
  rw [k, u4, um4, u2, um2]
  set u := exp (π * I / 12)
  set A := airyAi (z * exp ((π / 3 : ℝ) * I))
  set B := airyAi (z * exp ((-(π / 3) : ℝ) * I))
  have hu0 : u ≠ 0 := exp_ne_zero _
  rw [← hu6]
  field_simp
  ring

/-- `Bi(z e^{-iπ/3}) = 2 e^{iπ/6} Ai(z e^{iπ/3}) - i Ai(z e^{-iπ/3})`. -/
theorem RotatedExpansions.airyBi_rotation_neg (z : ℂ) :
    airyBi (z * exp (-(π * I / 3))) = 2 * exp (π * I / 6) * airyAi (z * exp ((π / 3 : ℝ) * I)) -
      I * airyAi (z * exp ((-(π / 3) : ℝ) * I)) := by
  rw [airyBi_eq_airyAi_omega,
    show z * exp (-(π * I / 3)) * exp (2 * π * I / 3) = z * exp ((π / 3 : ℝ) * I) by
      rw [mul_assoc, ← exp_add]; congr 2; push_cast; ring,
    show z * exp (-(π * I / 3)) * exp (-(2 * π * I / 3)) = -z by
      rw [mul_assoc, ← exp_add, show -(π * I / 3) + -(2 * π * I / 3) = -(π * I) by ring,
        exp_neg, exp_pi_mul_I]
      ring,
    RotatedExpansions.airyAi_neg z]
  obtain ⟨u4, um4, -, -, u2, um2, u12⟩ := RotatedExpansions.u_powers
  have k : exp (-(π * I / 6)) = exp (-π * I / 6) := by congr 1; ring
  have hu6 := RotatedExpansions.u_six
  rw [k, u4, um4, u2, um2]
  set u := exp (π * I / 12)
  set A := airyAi (z * exp ((π / 3 : ℝ) * I))
  set B := airyAi (z * exp ((-(π / 3) : ℝ) * I))
  have hu0 : u ≠ 0 := exp_ne_zero _
  rw [← hu6]
  field_simp
  linear_combination B * u12

/-- `exp (log 2 / 2) = √2`. -/
theorem RotatedExpansions.exp_half_log_two : exp ((Real.log 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
  rw [show (Real.log 2 : ℂ) / 2 = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]; ring_nf

/-- `(2/π)^{1/2} = √2/√π` in `ℂ`. -/
theorem RotatedExpansions.two_div_pi_cpow :
    (2 / π : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) / (Real.sqrt π : ℂ) := by
  rw [show (2 / π : ℂ) = ((2 / π : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ Real.pi_pos.le]
  push_cast; ring

/-- `‖exp (ε c i)‖ = 1` for real `ε, c`. -/
theorem RotatedExpansions.norm_exp_real_mul (ε : ℝ) (c : ℝ) : ‖exp (ε * (c * I))‖ = 1 := by
  rw [show (ε : ℂ) * (c * I) = ((ε * c : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- `‖(2/π)^{1/2}‖ = √2/√π`. -/
theorem RotatedExpansions.norm_two_div_pi_cpow :
    ‖(2 / π : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt 2 / Real.sqrt π := by
  rw [RotatedExpansions.two_div_pi_cpow, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The prefactor of 9.7.13 is `√2` times that of 9.7.11 in norm. -/
theorem RotatedExpansions.norm_rotation_prefactor (ε : ℝ) (z : ℂ) :
    ‖(2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (ε * (π * I / 6)) * z ^ (-1 / 4 : ℂ)‖ =
      Real.sqrt 2 * ‖airyOscillatoryPrefactor .bi z‖ := by
  rw [show (ε : ℂ) * (π * I / 6) = ε * (((π / 6 : ℝ) : ℂ) * I) by push_cast; ring,
    norm_mul, norm_mul, RotatedExpansions.norm_exp_real_mul, RotatedExpansions.norm_two_div_pi_cpow,
    show (-1 / 4 : ℂ) = -(1 / 4) by ring, cpow_neg, airyOscillatoryPrefactor, norm_div, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [norm_one]
  ring

/-- The prefactor of 9.7.14 is `√2` times that of 9.7.12 in norm. -/
theorem RotatedExpansions.norm_rotation_prefactor' (ε : ℝ) (z : ℂ) :
    ‖(2 / π : ℂ) ^ (1 / 2 : ℂ) * exp (-ε * (π * I / 6)) * z ^ (1 / 4 : ℂ)‖ =
      Real.sqrt 2 * ‖airyOscillatoryPrefactor .biDeriv z‖ := by
  rw [show (-ε : ℂ) * (π * I / 6) = ((-ε : ℝ) : ℂ) * (((π / 6 : ℝ) : ℂ) * I) by push_cast; ring,
    norm_mul, norm_mul, RotatedExpansions.norm_exp_real_mul, RotatedExpansions.norm_two_div_pi_cpow,
    airyOscillatoryPrefactor, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- Passing from the `√2`-scaled envelope to `airyOscillatoryError`. -/
theorem RotatedExpansions.envelope {l : Filter ℂ} (kind : AiryKind) (pref : ℂ → ℂ) (N M : ℕ)
    (h : ∀ z, ‖pref z‖ = Real.sqrt 2 * ‖airyOscillatoryPrefactor kind z‖) :
    (fun z => ‖pref z‖ * Real.exp |(airyZetaComplex z).im| *
      (‖airyZetaComplex z‖ ^ (-(2 * N : ℤ)) + ‖airyZetaComplex z‖ ^ (-(2 * M + 1 : ℤ))))
      =O[l] airyOscillatoryError kind N M := by
  refine ((isBigO_refl (airyOscillatoryError kind N M) l).const_mul_left (Real.sqrt 2)).congr_left
    fun z => ?_
  rw [h, airyOscillatoryError]; ring

end DLMF.Airy
end
