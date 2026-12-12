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

/-!
# Rotations of the variable in the Airy expansions

Rotations of the variable, the Poincaré expansions of `Bi` and `Bi'` in `|arg z| ≤ π/3 - δ`,
even and odd parts on the negative axis, and the oscillatory error envelope.

## Main definitions

* `RotatedExpansions.even`, `RotatedExpansions.odd`: the even and odd parts of a function at
  `z e^{±iπ/3}`.

## Main results

* `RotatedExpansions.rotation_expansion`: an expansion on `|arg z| ≤ π - δ` restricts along a
  rotation `z ↦ z e^{iα}`.
* `RotatedExpansions.airyBi_expansion`, `RotatedExpansions.airyBiDeriv_expansion`: Poincaré
  expansions of the normalized `Bi` and `Bi'` (DLMF 9.7.7, 9.7.8).
* `RotatedExpansions.even_expansion`, `RotatedExpansions.odd_expansion`: the even and odd
  subseries.
* `RotatedExpansions.oscillatory_bound`: the oscillatory error envelope.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology Interval

namespace DLMF.Airy

/-! ### Rotations of the variable -/

/-- `ζ(z e^{iα}) = ζ(z) e^{3iα/2}` when `arg z + α ∈ (-π, π]`. -/
theorem RotatedExpansions.zeta_mul_exp {z : ℂ} (hz : z ≠ 0) {α : ℝ} (h1 : -π < arg z + α)
    (h2 : arg z + α ≤ π) :
    airyZetaComplex (z * exp (α * I)) = airyZetaComplex z * exp (α * I * (3 / 2)) := by
  unfold airyZetaComplex
  rw [Complex.cpow_mul_exp_ofReal_mul_I hz h1 h2]
  ring

/-- Rotation by `c` maps the sector `|arg z| ≤ α` into `|arg z| ≤ β` when `|c| + α ≤ β < π`. -/
theorem RotatedExpansions.tendsto_rotate {α β c : ℝ} (hc : |c| + α ≤ β) (hβ : β < π) :
    Tendsto (fun z : ℂ => z * exp (c * I)) (DLMF.Core.sector α) (DLMF.Core.sector β) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · refine (tendsto_comap.mono_left inf_le_left).congr fun z => ?_
    simp only [Function.comp_apply, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  · filter_upwards [RotatedExpansions.eventually_arg α] with z hz
    refine ⟨mul_ne_zero hz.1 (exp_ne_zero _), ?_⟩
    have h1 := abs_le.mp hz.2
    have h2 := le_abs_self c
    have h3 := neg_abs_le c
    rw [Complex.arg_mul_exp_ofReal_mul_I hz.1 (by linarith) (by linarith)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exponents `e^{±2πi/3}` in the form `e^{iα}`. -/
theorem RotatedExpansions.exp_two_pi_div_three :
    exp (2 * π * I / 3) = exp (((2 * π / 3 : ℝ) : ℂ) * I) ∧
      exp (-(2 * π * I / 3)) = exp (((-(2 * π / 3)) : ℝ) * I) := by
  constructor <;> congr 1 <;> push_cast <;> ring

/-- An expansion on `|arg z| ≤ π - δ` gives, at the two rotated points `z e^{±2πi/3}`,
expansions on `|arg z| ≤ π/3 - δ` with alternating coefficients. -/
theorem RotatedExpansions.rotated_expansion {F : ℂ → ℂ} {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : HasAsymptoticExpansion (DLMF.Core.sector (π - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    HasAsymptoticExpansion (DLMF.Core.sector (π / 3 - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) (fun n => (-1) ^ n * c n)
      (fun z => F (z * exp (((ε * (2 * π / 3)) : ℝ) * I))) := by
  have hπ := Real.pi_pos
  have habs : |ε * (2 * π / 3)| = 2 * π / 3 := by
    rcases hε with h | h <;> subst h <;> simp [abs_of_pos (by positivity : (0:ℝ) < 2 * π / 3)]
  have h := hF.comp_tendsto (RotatedExpansions.tendsto_rotate (α := π / 3 - δ) (β := π - δ)
    (c := ε * (2 * π / 3)) (by rw [habs]; linarith) (by linarith))
  refine (h.smul_scale (κ := fun n => (-1 : ℂ) ^ n)
    (ψ := fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) fun n => ?_).congr_coeff (congrFun ?_)
  · filter_upwards [RotatedExpansions.eventually_arg (π / 3 - δ)] with z hz
    have h1 := abs_le.mp hz.2
    have h2 : -π < arg z + ε * (2 * π / 3) ∧ arg z + ε * (2 * π / 3) ≤ π := by
      rcases hε with h | h <;> subst h <;> constructor <;> linarith
    rw [RotatedExpansions.zeta_mul_exp hz.1 h2.1 h2.2]
    have he : exp (((ε * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = -1 := by
      rcases hε with h | h <;> subst h
      · rw [show (((1 * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = π * I by push_cast; ring,
          exp_pi_mul_I]
      · rw [show ((((-1) * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = -(π * I) by push_cast; ring,
          exp_neg, exp_pi_mul_I]; norm_num
    rw [he, mul_neg_one, neg_pow, mul_inv, ← inv_pow, inv_neg, inv_one]
  · funext n
    simp only [smul_eq_mul]

/-- `exp ((±2π/3) · i · 3/2) = -1`. -/
theorem RotatedExpansions.exp_rotation_three_halves {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    exp (((ε * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = -1 := by
  rcases hε with h | h <;> subst h
  · rw [show (((1 * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = π * I by push_cast; ring,
      exp_pi_mul_I]
  · rw [show ((((-1) * (2 * π / 3) : ℝ) : ℂ) * I * (3 / 2)) = -(π * I) by push_cast; ring,
      exp_neg, exp_pi_mul_I]; norm_num

/-- For `|arg z| < π/3`, `arg z ± 2π/3` lies in `(-π, π]`. -/
theorem RotatedExpansions.arg_rotation_bounds {z : ℂ} (hz : |arg z| < π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    -π < arg z + ε * (2 * π / 3) ∧ arg z + ε * (2 * π / 3) ≤ π := by
  have h1 := abs_lt.mp hz
  have hπ := Real.pi_pos
  rcases hε with h | h <;> subst h <;> constructor <;> linarith

/-- `ζ(z e^{±2πi/3}) = -ζ(z)` for `|arg z| ≤ π/3`. -/
theorem RotatedExpansions.zeta_rotation {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    airyZetaComplex (z * exp (((ε * (2 * π / 3)) : ℝ) * I)) = -airyZetaComplex z := by
  obtain ⟨h1, h2⟩ := RotatedExpansions.arg_rotation_bounds hz hε
  rw [RotatedExpansions.zeta_mul_exp hz0 h1 h2,
      RotatedExpansions.exp_rotation_three_halves hε, mul_neg_one]

/-- `(z e^{±2πi/3})^{1/4} = z^{1/4} e^{±πi/6}`. -/
theorem RotatedExpansions.quarter_rotation {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 3) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    (z * exp (((ε * (2 * π / 3)) : ℝ) * I)) ^ (1 / 4 : ℂ) =
      z ^ (1 / 4 : ℂ) * exp (((ε * (π / 6)) : ℝ) * I) := by
  obtain ⟨h1, h2⟩ := RotatedExpansions.arg_rotation_bounds hz hε
  rw [Complex.cpow_mul_exp_ofReal_mul_I hz0 h1 h2]
  congr 2
  push_cast; ring

/-- `e^w e^{-w} = 1`. -/
theorem RotatedExpansions.exp_mul_exp_neg (w : ℂ) : exp w * exp (-w) = 1 := by
  rw [← exp_add]; simp

/-- **Poincaré expansion of the normalized `Bi`** in `|arg z| ≤ π/3 - δ` (DLMF 9.7.7). -/
theorem RotatedExpansions.airyBi_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 3) :
    HasAsymptoticExpansion (DLMF.Core.sector (π / 3 - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .bi) (fun z => airyBi z / airyPrefactor .bi z) := by
  have hπ := Real.pi_pos
  have hA := RotatedExpansions.airyAi_expansion hδ (by linarith)
  have hp := RotatedExpansions.rotated_expansion hδ hA (Or.inl rfl)
  have hm := RotatedExpansions.rotated_expansion hδ hA (Or.inr rfl)
  refine ((hp.const_smul (1 / 2 : ℂ)).add (hm.const_smul (1 / 2 : ℂ))).congr_coeff
      (congrFun ?_) |>.congr' ?_
  · funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, airyExpansionCoeff]
    have h1 : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (airyU n : ℂ) * h1
  · filter_upwards [RotatedExpansions.eventually_arg (π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < π / 3 := hz.2.trans_lt (by linarith)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    rw [airyBi_eq_airyAi_omega z, RotatedExpansions.exp_two_pi_div_three.1,
        RotatedExpansions.exp_two_pi_div_three.2]
    simp only [airyPrefactor]
    rw [RotatedExpansions.zeta_rotation hz0 hz3 (Or.inl rfl),
        RotatedExpansions.zeta_rotation hz0 hz3 (Or.inr rfl),
      RotatedExpansions.quarter_rotation hz0 hz3 (Or.inl rfl),
          RotatedExpansions.quarter_rotation hz0 hz3 (Or.inr rfl)]
    rw [show (((1 : ℝ) * (2 * π / 3) : ℝ) : ℂ) = ((2 * π / 3 : ℝ) : ℂ) by push_cast; ring,
      show (((-1 : ℝ) * (2 * π / 3) : ℝ) : ℂ) = ((-(2 * π / 3) : ℝ) : ℂ) by push_cast; ring]
    have e1 : exp ((((1 : ℝ) * (π / 6) : ℝ) : ℂ) * I) = exp (π * I / 6) := by
      congr 1; push_cast; ring
    have e2 : exp ((((-1 : ℝ) * (π / 6) : ℝ) : ℂ) * I) = exp (-(π * I / 6)) := by
      congr 1; push_cast; ring
    rw [e1, e2]
    have h6 := RotatedExpansions.exp_mul_exp_neg (π * I / 6)
    have hz2 := RotatedExpansions.exp_mul_exp_neg (airyZetaComplex z)
    rw [neg_neg]
    field_simp
    ring_nf

/-- Differentiating an identity `f(z) = c₁ g(z w₁) + c₂ g(z w₂)`. -/
theorem RotatedExpansions.deriv_of_eq {f g f' g' : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hg : ∀ z, HasDerivAt g (g' z) z) (c₁ c₂ w₁ w₂ : ℂ)
    (h : ∀ z, f z = c₁ * g (z * w₁) + c₂ * g (z * w₂)) (z : ℂ) :
    f' z = c₁ * w₁ * g' (z * w₁) + c₂ * w₂ * g' (z * w₂) := by
  have h1 : HasDerivAt (fun z => c₁ * g (z * w₁) + c₂ * g (z * w₂))
      (c₁ * (g' (z * w₁) * w₁) + c₂ * (g' (z * w₂) * w₂)) z :=
    (((hg (z * w₁)).comp z ((hasDerivAt_id z).mul_const w₁)).const_mul c₁).add
      (((hg (z * w₂)).comp z ((hasDerivAt_id z).mul_const w₂)).const_mul c₂) |>.congr_deriv
      (by simp)
  rw [← funext h] at h1
  rw [(hf z).unique h1]
  ring

/-- `Bi'(z) = e^{-5πi/6} Ai'(z e^{-2πi/3}) + e^{5πi/6} Ai'(z e^{2πi/3})`. -/
theorem RotatedExpansions.airyBiDeriv_eq (z : ℂ) :
    airyBiDeriv z = exp (-(π * I / 6)) * exp (-(2 * π * I / 3)) *
        airyAiDeriv (z * exp (-(2 * π * I / 3))) +
      exp (π * I / 6) * exp (2 * π * I / 3) * airyAiDeriv (z * exp (2 * π * I / 3)) :=
  RotatedExpansions.deriv_of_eq hasDerivAt_airyBi hasDerivAt_airyAi _ _ _ _ airyBi_eq_airyAi_omega z

/-- **Poincaré expansion of the normalized `Bi'`** in `|arg z| ≤ π/3 - δ` (DLMF 9.7.8). -/
theorem RotatedExpansions.airyBiDeriv_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 3) :
    HasAsymptoticExpansion (DLMF.Core.sector (π / 3 - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (airyExpansionCoeff .biDeriv) (fun z => airyBiDeriv z / airyPrefactor .biDeriv z) := by
  have hπ := Real.pi_pos
  have hA := RotatedExpansions.airyAiDeriv_expansion hδ (by linarith)
  have hp := RotatedExpansions.rotated_expansion hδ hA (Or.inl rfl)
  have hm := RotatedExpansions.rotated_expansion hδ hA (Or.inr rfl)
  refine ((hp.const_smul (1 / 2 : ℂ)).add (hm.const_smul (1 / 2 : ℂ))).congr_coeff
      (congrFun ?_) |>.congr' ?_
  · funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, airyExpansionCoeff]
    have h1 : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (airyV n : ℂ) * h1
  · filter_upwards [RotatedExpansions.eventually_arg (π / 3 - δ)] with z hz
    have hz0 := hz.1
    have hz3 : |arg z| < π / 3 := hz.2.trans_lt (by linarith)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hπs : (Real.sqrt π : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz0)
    rw [RotatedExpansions.airyBiDeriv_eq z, RotatedExpansions.exp_two_pi_div_three.1,
      RotatedExpansions.exp_two_pi_div_three.2]
    simp only [airyPrefactor]
    rw [RotatedExpansions.zeta_rotation hz0 hz3 (Or.inl rfl),
        RotatedExpansions.zeta_rotation hz0 hz3 (Or.inr rfl),
      RotatedExpansions.quarter_rotation hz0 hz3 (Or.inl rfl),
          RotatedExpansions.quarter_rotation hz0 hz3 (Or.inr rfl)]
    rw [show (((1 : ℝ) * (2 * π / 3) : ℝ) : ℂ) = ((2 * π / 3 : ℝ) : ℂ) by push_cast; ring,
      show (((-1 : ℝ) * (2 * π / 3) : ℝ) : ℂ) = ((-(2 * π / 3)) : ℝ) by push_cast; ring]
    set u := exp (π * I / 6) with hu
    have e1 : exp ((((1 : ℝ) * (π / 6) : ℝ) : ℂ) * I) = u := by
      rw [hu]; congr 1; push_cast; ring
    have e2 : exp ((((-1 : ℝ) * (π / 6) : ℝ) : ℂ) * I) = u⁻¹ := by
      rw [hu, ← exp_neg]; congr 1; push_cast; ring
    have e3 : exp (((2 * π / 3 : ℝ) : ℂ) * I) = u ^ 4 := by
      rw [hu, ← exp_nat_mul]; congr 1; push_cast; ring
    have e4 : exp (((-(2 * π / 3) : ℝ) : ℂ) * I) = (u ^ 4)⁻¹ := by
      rw [hu, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
    have e5 : exp (-(π * I / 6)) = u⁻¹ := by rw [hu, exp_neg]
    have hu6 : u ^ 6 = -1 := by
      rw [hu, ← exp_nat_mul, show ((6 : ℕ) : ℂ) * (π * I / 6) = π * I by push_cast; ring,
        exp_pi_mul_I]
    have hu0 : u ≠ 0 := exp_ne_zero _
    rw [e1, e2, e3, e4, e5]
    have hz2 := RotatedExpansions.exp_mul_exp_neg (airyZetaComplex z)
    rw [neg_neg]
    field_simp
    linear_combination (-(airyAiDeriv (z / u ^ 4) + u ^ 4 * airyAiDeriv (z * u ^ 4))) * hu6

/-! ### Even and odd parts on the negative axis -/

/-- An expansion on `|arg z| ≤ π - δ` restricts along the rotation `z ↦ z e^{iα}` to the sector
`|arg z| ≤ β`, for `|α| + β ≤ π - δ`. -/
theorem RotatedExpansions.rotation_expansion {F : ℂ → ℂ} {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : HasAsymptoticExpansion (DLMF.Core.sector (π - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F) {α β : ℝ} (hαβ : |α| + β ≤ π - δ) :
    HasAsymptoticExpansion (DLMF.Core.sector β)
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹)
      (fun n => ((exp (α * I * (3 / 2))) ^ n)⁻¹ * c n)
      (fun z => F (z * exp (α * I))) := by
  have hπ := Real.pi_pos
  have h := hF.comp_tendsto (RotatedExpansions.tendsto_rotate (α := β) (β := π - δ) (c := α) hαβ
    (by linarith))
  refine (h.smul_scale (κ := fun n => ((exp (α * I * (3 / 2))) ^ n)⁻¹)
    (ψ := fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) fun n => ?_).congr_coeff (congrFun ?_)
  · filter_upwards [RotatedExpansions.eventually_arg β] with z hz
    have h1 := abs_le.mp hz.2
    have h2 := le_abs_self α
    have h3 := neg_abs_le α
    rw [RotatedExpansions.zeta_mul_exp hz.1 (by linarith) (by linarith), mul_pow, mul_inv, mul_comm]
  · funext n
    simp only [smul_eq_mul]

/-- The even part `(F(z e^{iπ/3}) + F(z e^{-iπ/3}))/2`. -/
@[expose]
def RotatedExpansions.even (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F (z * exp ((π / 3 : ℝ) * I)) + F (z * exp ((-(π / 3) : ℝ) * I))) / 2

/-- The odd part `(F(z e^{iπ/3}) - F(z e^{-iπ/3}))/(2i)`. -/
@[expose]
def RotatedExpansions.odd (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (F (z * exp ((π / 3 : ℝ) * I)) - F (z * exp ((-(π / 3) : ℝ) * I))) / (2 * I)

/-- `exp ((π/3) · i · 3/2) = i` and `exp ((-π/3) · i · 3/2) = -i`. -/
theorem RotatedExpansions.exp_third_three_halves :
    exp (((π / 3 : ℝ) : ℂ) * I * (3 / 2)) = I ∧ exp (((-(π / 3)) : ℝ) * I * (3 / 2)) = -I := by
  constructor
  · rw [show (((π / 3 : ℝ) : ℂ) * I * (3 / 2)) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I]
    simp
  · rw [show ((((-(π / 3)) : ℝ) : ℂ) * I * (3 / 2)) = ((-(π / 2)) : ℝ) * I by push_cast; ring,
      exp_mul_I]
    simp

/-- Even powers: `(i^{-2j} + (-i)^{-2j})/2 = (-1)^j` and the odd combination vanishes. -/
theorem RotatedExpansions.I_pow_inv_even (j : ℕ) :
    ((I ^ (2 * j))⁻¹ + ((-I) ^ (2 * j))⁻¹) / 2 = (-1) ^ j ∧
      ((I ^ (2 * j))⁻¹ - ((-I) ^ (2 * j))⁻¹) / (2 * I) = 0 := by
  have h1 : I ^ (2 * j) = (-1) ^ j := by rw [pow_mul, I_sq]
  have h2 : (-I) ^ (2 * j) = (-1) ^ j := by rw [pow_mul, neg_sq, I_sq]
  rw [h1, h2]
  constructor
  · rw [← inv_pow, inv_neg, inv_one]; ring
  · simp

/-- Odd powers: `(i^{-(2j+1)} + (-i)^{-(2j+1)})/2 = 0` and the odd combination is `-(-1)^j`. -/
theorem RotatedExpansions.I_pow_inv_odd (j : ℕ) :
    ((I ^ (2 * j + 1))⁻¹ + ((-I) ^ (2 * j + 1))⁻¹) / 2 = 0 ∧
      ((I ^ (2 * j + 1))⁻¹ - ((-I) ^ (2 * j + 1))⁻¹) / (2 * I) = -(-1) ^ j := by
  have h1 : I ^ (2 * j + 1) = (-1) ^ j * I := by rw [pow_succ, pow_mul, I_sq]
  have h2 : (-I) ^ (2 * j + 1) = -((-1) ^ j * I) := by rw [pow_succ, pow_mul, neg_sq, I_sq]; ring
  rw [h1, h2]
  have hI : I ≠ 0 := I_ne_zero
  have hm : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm2 : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  constructor
  · rw [inv_neg]; ring
  · field_simp
    linear_combination (2 : ℂ) * I_sq + (2 * I ^ 2) * hm2

/-- An expansion in `ζ^{-n}` on `|arg z| ≤ π - δ` gives expansions of `F(z e^{±iπ/3})` with
coefficients `(±i)^{-n} c_n` on `|arg z| ≤ 2π/3 - δ`. -/
theorem RotatedExpansions.plusMinus_expansions {F : ℂ → ℂ} {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : HasAsymptoticExpansion (DLMF.Core.sector (π - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F) :
    HasAsymptoticExpansion (DLMF.Core.sector (2 * π / 3 - δ))
        (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) (fun n => (I ^ n)⁻¹ * c n)
        (fun z => F (z * exp ((π / 3 : ℝ) * I))) ∧
      HasAsymptoticExpansion (DLMF.Core.sector (2 * π / 3 - δ))
        (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) (fun n => ((-I) ^ n)⁻¹ * c n)
        (fun z => F (z * exp ((-(π / 3) : ℝ) * I))) := by
  have hπ := Real.pi_pos
  constructor
  · have h := RotatedExpansions.rotation_expansion hδ hF (α := π / 3) (β := 2 * π / 3 - δ)
      (by rw [abs_of_pos (by positivity)]; linarith)
    rwa [RotatedExpansions.exp_third_three_halves.1] at h
  · have h := RotatedExpansions.rotation_expansion hδ hF (α := -(π / 3)) (β := 2 * π / 3 - δ)
      (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    rwa [RotatedExpansions.exp_third_three_halves.2] at h

/-- The even part has the even subseries `∑ (-1)^j c_{2j} ζ^{-2j}`. -/
theorem RotatedExpansions.even_expansion {F : ℂ → ℂ} {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : HasAsymptoticExpansion (DLMF.Core.sector (π - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F) :
    HasAsymptoticExpansion (DLMF.Core.sector (2 * π / 3 - δ))
      (fun (j : ℕ) z => ((airyZetaComplex z) ^ (2 * j))⁻¹) (fun j => (-1) ^ j * c (2 * j))
      (RotatedExpansions.even F) := by
  obtain ⟨hp, hm⟩ := RotatedExpansions.plusMinus_expansions hδ hF
  have h := ((hp.add hm).const_smul (1 / 2 : ℂ)).congr' (g := RotatedExpansions.even F)
    (Eventually.of_forall fun z => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RotatedExpansions.even]; ring)
  have h' := h.even (fun j => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have := (RotatedExpansions.I_pow_inv_odd j).1
    linear_combination (c (2 * j + 1)) * this)
  refine h'.congr_coeff (fun j => ?_)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have := (RotatedExpansions.I_pow_inv_even j).1
  linear_combination (c (2 * j)) * this

/-- The odd part has the odd subseries `-∑ (-1)^j c_{2j+1} ζ^{-2j-1}`. -/
theorem RotatedExpansions.odd_expansion {F : ℂ → ℂ} {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : HasAsymptoticExpansion (DLMF.Core.sector (π - δ))
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F) :
    HasAsymptoticExpansion (DLMF.Core.sector (2 * π / 3 - δ))
      (fun (j : ℕ) z => ((airyZetaComplex z) ^ (2 * j + 1))⁻¹)
      (fun j => -((-1) ^ j * c (2 * j + 1))) (RotatedExpansions.odd F) := by
  obtain ⟨hp, hm⟩ := RotatedExpansions.plusMinus_expansions hδ hF
  have h := ((hp.sub hm).const_smul (1 / (2 * I) : ℂ)).congr' (g := RotatedExpansions.odd F)
    (Eventually.of_forall fun z => by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RotatedExpansions.odd]; ring)
  have h' := h.odd (fun j => by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have := (RotatedExpansions.I_pow_inv_even j).2
    linear_combination (c (2 * j)) * this)
  refine h'.congr_coeff (fun j => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have := (RotatedExpansions.I_pow_inv_odd j).2
  linear_combination (c (2 * j + 1)) * this

/-! ### The oscillatory error envelope -/

/-- `‖e^{∓iw}‖ ≤ e^{|Im w|}`. -/
theorem RotatedExpansions.norm_exp_mul_I_le (w : ℂ) :
    ‖exp (-(w * I))‖ ≤ Real.exp |w.im| ∧ ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
  constructor <;> rw [Complex.norm_exp] <;> apply Real.exp_le_exp.mpr <;> simp <;>
    [exact le_abs_self _; exact neg_le_abs _]

/-- `‖(w^k)⁻¹‖ = ‖w‖^{-k}`. -/
theorem RotatedExpansions.norm_inv_pow (w : ℂ) (k : ℕ) : ‖(w ^ k)⁻¹‖ = ‖w‖ ^ (-(k : ℤ)) := by
  rw [norm_inv, norm_pow, zpow_neg, zpow_natCast]

/-- **The oscillatory envelope.** If `X = pref (a E + b O)` and `Y = pref (a P + b Q)` with
`a, b` combinations of `e^{∓iζ}`, then `X - Y` is bounded by the envelope
`|pref| e^{|im ζ|} (|ζ|^{-2N} + |ζ|^{-2M-1})`. -/
theorem RotatedExpansions.oscillatory_bound {l : Filter ℂ} {E O P Q pref X Y : ℂ → ℂ}
    {N M : ℕ} (κp κm : ℂ)
    (hE : (fun z => E z - P z) =O[l] (fun z => ((airyZetaComplex z) ^ (2 * N))⁻¹))
    (hO : (fun z => O z - Q z) =O[l] (fun z => ((airyZetaComplex z) ^ (2 * M + 1))⁻¹))
    (hX : ∀ᶠ z in l, X z = pref z *
      ((κp * exp (-(airyZetaComplex z * I)) + κm * exp (airyZetaComplex z * I)) * E z +
        I * (κp * exp (-(airyZetaComplex z * I)) - κm * exp (airyZetaComplex z * I)) * O z))
    (hY : ∀ᶠ z in l, Y z = pref z *
      ((κp * exp (-(airyZetaComplex z * I)) + κm * exp (airyZetaComplex z * I)) * P z +
        I * (κp * exp (-(airyZetaComplex z * I)) - κm * exp (airyZetaComplex z * I)) * Q z)) :
    IsBigO l (fun z => X z - Y z) (fun z => ‖pref z‖ * Real.exp |(airyZetaComplex z).im| *
      (‖airyZetaComplex z‖ ^ (-(2 * N : ℤ)) + ‖airyZetaComplex z‖ ^ (-(2 * M + 1 : ℤ)))) := by
  obtain ⟨C1, hC1, h1⟩ := hE.exists_pos
  obtain ⟨C2, hC2, h2⟩ := hO.exists_pos
  set K := ‖κp‖ + ‖κm‖
  refine IsBigO.of_bound (K * (C1 + C2)) ?_
  filter_upwards [h1.bound, h2.bound, hX, hY] with z hz1 hz2 hzX hzY
  rw [hzX, hzY]
  set ζ := airyZetaComplex z
  obtain ⟨he1, he2⟩ := RotatedExpansions.norm_exp_mul_I_le ζ
  set A := κp * exp (-(ζ * I)) + κm * exp (ζ * I)
  set B := I * (κp * exp (-(ζ * I)) - κm * exp (ζ * I))
  have hA : ‖A‖ ≤ K * Real.exp |ζ.im| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := norm_nonneg κp; have := norm_nonneg κm
    nlinarith
  have hB : ‖B‖ ≤ K * Real.exp |ζ.im| := by
    rw [norm_mul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := norm_nonneg κp; have := norm_nonneg κm
    nlinarith
  have heq : pref z * (A * E z + B * O z) - pref z * (A * P z + B * Q z) =
      pref z * (A * (E z - P z) + B * (O z - Q z)) := by ring
  rw [heq]
  rw [RotatedExpansions.norm_inv_pow] at hz1 hz2
  have hr1 : (0 : ℝ) ≤ ‖ζ‖ ^ (-(2 * N : ℤ)) := by positivity
  have hr2 : (0 : ℝ) ≤ ‖ζ‖ ^ (-(2 * M + 1 : ℤ)) := by positivity
  have hex := Real.exp_pos |ζ.im|
  have hK : 0 ≤ K := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  rw [norm_mul]
  push_cast at hz1 hz2 ⊢
  calc ‖pref z‖ * ‖A * (E z - P z) + B * (O z - Q z)‖
      ≤ ‖pref z‖ * (‖A‖ * ‖E z - P z‖ + ‖B‖ * ‖O z - Q z‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖pref z‖ * (K * Real.exp |ζ.im| * (C1 * ‖ζ‖ ^ (-(2 * (N : ℤ)))) +
          K * Real.exp |ζ.im| * (C2 * ‖ζ‖ ^ (-(2 * (M : ℤ) + 1)))) := by
        gcongr
    _ ≤ K * (C1 + C2) * (‖pref z‖ * Real.exp |ζ.im| *
          (‖ζ‖ ^ (-(2 * (N : ℤ))) + ‖ζ‖ ^ (-(2 * (M : ℤ) + 1)))) := by
        have := norm_nonneg (pref z)
        have hp1 : 0 ≤ ‖pref z‖ * Real.exp |ζ.im| := by positivity
        nlinarith [mul_nonneg hp1 hr1, mul_nonneg hp1 hr2, mul_nonneg hK hC1.le,
          mul_nonneg hK hC2.le, mul_nonneg (mul_nonneg hp1 hr1) (mul_nonneg hK hC2.le),
          mul_nonneg (mul_nonneg hp1 hr2) (mul_nonneg hK hC1.le)]

end DLMF.Airy
end
