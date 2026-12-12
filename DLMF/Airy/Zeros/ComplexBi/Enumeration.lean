/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Zeros.RealAndAi
public import DLMF.Airy.Asymptotics.LaplaceSectors
import DLMF.Airy.Zeros.BiSectors
import DLMFMathlib.Analysis.ODE.SturmSpectrum
import TauCeti.Analysis.Analytic.IsolatedZeros
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Airy.Asymptotics.RealRemainders
import DLMF.Airy.Asymptotics.BinomialRemainders
import DLMF.Airy.Asymptotics.OscillatoryForms
import DLMF.Confluent.Zeros.ExpModelZeros
import DLMFMathlib.Analysis.Asymptotics.WatsonRotated
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import DLMF.Airy.Basic.Properties
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Complex zeros of the Airy functions Bi and Bi': localization and enumeration (DLMF §9.9(i))

Localization and enumeration of the nonreal zeros of `Bi` and `Bi'` near model zeros. Compact
finiteness of the complex zero sets uses the analytic isolated-zero theorem from TauCeti.

## Main definitions

* `ComplexBiZeros.inverseZeta`, `ComplexBiZeros.rotatedInverseZeta`, `ComplexBiZeros.normalizedBi`,
  `ComplexBiZeros.normalizedBiDeriv`, `ComplexBiZeros.center`: the variable `u = -2ζ`, the
  normalized `Bi`, `Bi'` and the model zeros.

## Main results

* `airyBi_complex_zeros_sector`, `airyBi_infinite_complex_zeros`, `airyBiComplexZero_spec`,
  `airyBiComplexZero_enumeration`: the complex zeros of `Bi`.
* `airyBiDeriv_complex_zeros_sector`, `airyBiDeriv_infinite_complex_zeros`,
  `airyBiDerivComplexZero_spec`, `airyBiDerivComplexZero_enumeration`: the complex zeros of
  `Bi'`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology ComplexConjugate

namespace DLMF.Airy

/-! ### Complex zeros of `Bi` and `Bi'` near the model zeros

In the variable `u = -2ζ`, the normalized `Bi` and `Bi'` are `1 ± (i/2) e^u + o(1)` in the upper
sector; a Rouché argument on discs of radius `1/2` gives one zero near each model zero. -/

section UpperZeros
open Metric

/-- The inverse of `z ↦ -2ζ(z)` on the upper sector. -/
@[expose]
noncomputable def ComplexBiZeros.inverseZeta (u : ℂ) : ℂ := exp (2 / 3 * log (-(3 / 4 : ℂ) * u))

/-- The defining equation of `inverseZeta`. -/
theorem ComplexBiZeros.inverseZeta_def (u : ℂ) :
    ComplexBiZeros.inverseZeta u = exp (2 / 3 * log (-(3 / 4 : ℂ) * u)) := rfl

/-- The imaginary part of `(2/3) log(-(3/4) u)` lies in `(-π, π]`. -/
theorem ComplexBiZeros.im_bound (u : ℂ) :
    -π < (2 / 3 * log (-(3 / 4 : ℂ) * u)).im ∧ (2 / 3 * log (-(3 / 4 : ℂ) * u)).im ≤ π := by
  have h1 := neg_pi_lt_arg (-(3 / 4 : ℂ) * u)
  have h2 := arg_le_pi (-(3 / 4 : ℂ) * u)
  have hπ := Real.pi_pos
  have : (2 / 3 * log (-(3 / 4 : ℂ) * u)).im = 2 / 3 * arg (-(3 / 4 : ℂ) * u) := by
    simp [log_im]
  rw [this]; constructor <;> nlinarith

/-- `log Z(u) = (2/3) log(-(3/4) u)`. -/
theorem ComplexBiZeros.log_inverseZeta (u : ℂ) : log (ComplexBiZeros.inverseZeta u) = 2 / 3 * log
    (-(3 / 4 : ℂ) * u) :=
  log_exp (ComplexBiZeros.im_bound u).1 (ComplexBiZeros.im_bound u).2

/-- `arg Z(u) = (2/3) arg(-(3/4) u)`. -/
theorem ComplexBiZeros.arg_inverseZeta (u : ℂ) : arg (ComplexBiZeros.inverseZeta u) = 2 / 3 *
    arg (-(3 / 4 : ℂ) * u) := by
  rw [← log_im, ComplexBiZeros.log_inverseZeta]; simp [log_im]

/-- `Z(u) ≠ 0`. -/
theorem ComplexBiZeros.inverseZeta_ne_zero (u : ℂ) : ComplexBiZeros.inverseZeta u ≠ 0 := exp_ne_zero
    _

/-- Complex powers of `Z(u)`: `Z(u)^w = exp((2/3) log(-(3/4) u) w)`. -/
theorem ComplexBiZeros.cpow_inverseZeta (u w : ℂ) :
    ComplexBiZeros.inverseZeta u ^ w = exp (2 / 3 * log (-(3 / 4 : ℂ) * u) * w) := by
  rw [cpow_def_of_ne_zero (ComplexBiZeros.inverseZeta_ne_zero u), ComplexBiZeros.log_inverseZeta]

/-- `ζ(Z(u)) = -u/2` for `u ≠ 0`, so `Z` inverts `z ↦ -2ζ(z)`. -/
theorem ComplexBiZeros.zeta_inverseZeta {u : ℂ} (hu : u ≠ 0) : airyZetaComplex
    (ComplexBiZeros.inverseZeta u) = -u / 2 := by
  unfold airyZetaComplex
  rw [ComplexBiZeros.cpow_inverseZeta, show 2 / 3 * log (-(3 / 4 : ℂ) * u) * (3 / 2) =
      log (-(3 / 4 : ℂ) * u) by ring,
    exp_log (mul_ne_zero (by norm_num) hu)]
  ring

/-- `Z(u)^{1/4} = exp(log(-(3/4) u)/6)`. -/
theorem ComplexBiZeros.quarter_inverseZeta (u : ℂ) :
    ComplexBiZeros.inverseZeta u ^ (1 / 4 : ℂ) = exp (log (-(3 / 4 : ℂ) * u) / 6) := by
  rw [ComplexBiZeros.cpow_inverseZeta]; congr 1; ring

/-- `‖Z(u)‖ = exp((2/3) log ‖(3/4) u‖)`, the modulus `‖(3/4) u‖^{2/3}` for `u ≠ 0`. -/
theorem ComplexBiZeros.norm_inverseZeta (u : ℂ) : ‖ComplexBiZeros.inverseZeta u‖ =
    Real.exp (2 / 3 * Real.log ‖-(3 / 4 : ℂ) * u‖) := by
  rw [ComplexBiZeros.inverseZeta, norm_exp]; congr 1; simp [log_re]

/-- Upper-sector bounds on the argument. -/
theorem ComplexBiZeros.arg_bounds {v : ℂ} (h1 : v.re < 0) (h2 : -v.re < v.im) :
    π / 2 < arg v ∧ arg v < 3 * π / 4 := by
  have hπ := Real.pi_pos
  have hv : v ≠ 0 := fun h => by simp [h] at h1
  have ha : π / 2 < arg v := by
    by_contra h
    rcases arg_le_pi_div_two_iff.mp (not_lt.mp h) with h' | h' <;> linarith
  refine ⟨ha, ?_⟩
  have hrot := Complex.arg_mul_exp_ofReal_mul_I hv (α := -(π / 4)) (by linarith)
    (by linarith [arg_le_pi v])
  have hre : 0 < (v * exp (((-(π / 4) : ℝ) : ℂ) * I)).re := by
    rw [show (((-(π / 4) : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I from rfl, exp_mul_I]
    simp only [mul_re, add_re, mul_im, add_im, ← ofReal_cos, ← ofReal_sin, ofReal_re, ofReal_im,
      I_re, I_im]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have : 0 < Real.sqrt 2 := by positivity
    nlinarith
  have := arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [hrot] at this; linarith

/-- `1/ζ(z) → 0` as `z → ∞` in the sector `|arg z| ≤ α`. -/
theorem ComplexBiZeros.zeta_inv_tendsto (α : ℝ) :
    Tendsto (fun z => ((airyZetaComplex z) ^ 1)⁻¹) (DLMF.Core.sector α) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : ∀ z : ℂ, ‖((airyZetaComplex z) ^ 1)⁻¹‖ = (2 / 3 * ‖z‖ ^ (3 / 2 : ℝ))⁻¹ := by
    intro z
    rw [pow_one, norm_inv, airyZetaComplex, norm_mul,
      show ((3 / 2 : ℂ)) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
    norm_num
  simp only [hn]
  exact ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    (tendsto_comap.mono_left inf_le_left)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2 / 3))).inv_tendsto_atTop

/-- The leading-order part of a normalized expansion, in quantitative form. -/
theorem ComplexBiZeros.small {F : ℂ → ℂ} {c : ℕ → ℂ} {α : ℝ}
    (h : HasAsymptoticExpansion (DLMF.Core.sector α)
      (fun (n : ℕ) z => ((airyZetaComplex z) ^ n)⁻¹) c F)
    (hc : c 0 = 1) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ w : ℂ, w ≠ 0 → |arg w| ≤ α → R ≤ ‖w‖ → ‖F w - 1‖ < η := by
  have h1 := (h 1).trans_tendsto (ComplexBiZeros.zeta_inv_tendsto α)
  have h2 : ∀ᶠ w in DLMF.Core.sector α, ‖F w - 1‖ < η := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h1).eventually (gt_mem_nhds hη)]
      with w hw
    simpa [hc] using hw
  obtain ⟨s, hs, hsub⟩ := mem_comap.mp (mem_inf_principal.mp h2)
  obtain ⟨R, hR⟩ := mem_atTop_sets.mp hs
  exact ⟨R, fun w hw0 hwa hwR => hsub (hR _ hwR) ⟨hw0, hwa⟩⟩

/-- `e^{-πi/6} e^{-πi/3} = -i`. -/
theorem ComplexBiZeros.exp_neg_pi_half : exp (-(π * I / 6)) * exp (-(π * I / 3)) = -I := by
  rw [← exp_add, show -(π * I / 6) + -(π * I / 3) = -((π / 2 : ℂ) * I) by ring, exp_neg,
    exp_pi_div_two_mul_I, inv_I]

/-- `Bi(z) = 2 e^{-πi/6} Ai(z e^{-2πi/3}) + i Ai(z)`, a rearranged connection formula. -/
theorem ComplexBiZeros.bi_eq (z : ℂ) :
    airyBi z = 2 * exp (-(π * I / 6)) * airyAi (z * exp (-(2 * π * I / 3))) + I *
        airyAi (z * 1) := by
  rw [airyAi_mul_omega_recip, mul_one]
  have h := ComplexBiZeros.exp_neg_pi_half
  linear_combination (-(airyAi z + I * airyBi z)) * h + airyBi z * I_sq

/-- The derivative form of `ComplexBiZeros.bi_eq`:
`Bi'(z) = 2 e^{-πi/6} e^{-2πi/3} Ai'(z e^{-2πi/3}) + i Ai'(z)`. -/
theorem ComplexBiZeros.biDeriv_eq (z : ℂ) :
    airyBiDeriv z = 2 * exp (-(π * I / 6)) * exp (-(2 * π * I / 3)) *
      airyAiDeriv (z * exp (-(2 * π * I / 3))) + I * 1 * airyAiDeriv (z * 1) :=
  RotatedExpansions.deriv_of_eq hasDerivAt_airyBi hasDerivAt_airyAi _ _ _ _ ComplexBiZeros.bi_eq z

/-- The rotated point `Z(u) e^{-2πi/3}`. -/
@[expose]
noncomputable def ComplexBiZeros.rotatedInverseZeta (u : ℂ) : ℂ := ComplexBiZeros.inverseZeta u *
    exp (((-(2 * π / 3)) : ℝ) * I)

/-- For `arg(-(3/4) u) ≥ 0`, the rotation of `Z(u)` by `-2π/3` stays within the principal
argument range. -/
theorem ComplexBiZeros.arg_rotation_bounds {u : ℂ} (hu : 0 ≤ arg (-(3 / 4 : ℂ) * u)) :
    -π < arg (ComplexBiZeros.inverseZeta u) + (-(2 * π / 3)) ∧ arg (ComplexBiZeros.inverseZeta u) +
        (-(2 * π / 3)) ≤ π := by
  rw [ComplexBiZeros.arg_inverseZeta]
  have := arg_le_pi (-(3 / 4 : ℂ) * u)
  have hπ := Real.pi_pos
  constructor <;> nlinarith

/-- `ζ(W(u)) = u/2` when `u ≠ 0` and `arg(-(3/4) u) ≥ 0`. -/
theorem ComplexBiZeros.zeta_rotatedInverseZeta {u : ℂ} (hu0 : u ≠ 0) (hu : 0 ≤ arg (-(3 / 4 : ℂ) *
    u)) :
    airyZetaComplex (ComplexBiZeros.rotatedInverseZeta u) = u / 2 := by
  rw [ComplexBiZeros.rotatedInverseZeta,
      RotatedExpansions.zeta_mul_exp (ComplexBiZeros.inverseZeta_ne_zero u)
      (ComplexBiZeros.arg_rotation_bounds hu).1 (ComplexBiZeros.arg_rotation_bounds hu).2,
    ComplexBiZeros.zeta_inverseZeta hu0, show (((-(2 * π / 3)) : ℝ) : ℂ) * I * (3 / 2) = -(π * I) by
        push_cast; ring,
    exp_neg, exp_pi_mul_I]
  ring

/-- `W(u)^{1/4} = exp(log(-(3/4) u)/6) e^{-πi/6}` when `arg(-(3/4) u) ≥ 0`. -/
theorem ComplexBiZeros.quarter_rotatedInverseZeta {u : ℂ} (hu : 0 ≤ arg (-(3 / 4 : ℂ) * u)) :
    ComplexBiZeros.rotatedInverseZeta u ^ (1 / 4 : ℂ) = exp (log (-(3 / 4 : ℂ) * u) / 6) * exp (-(π
      * I / 6)) := by
  rw [ComplexBiZeros.rotatedInverseZeta,
      Complex.cpow_mul_exp_ofReal_mul_I (ComplexBiZeros.inverseZeta_ne_zero u)
      (ComplexBiZeros.arg_rotation_bounds hu).1
    (ComplexBiZeros.arg_rotation_bounds hu).2, ComplexBiZeros.quarter_inverseZeta]
  congr 2; push_cast; ring

/-- `W(u) = Z(u) e^{-2πi/3}`. -/
theorem ComplexBiZeros.rotatedInverseZeta_eq (u : ℂ) : ComplexBiZeros.rotatedInverseZeta u =
    ComplexBiZeros.inverseZeta u *
    exp (-(2 * π * I / 3)) := by
  rw [ComplexBiZeros.rotatedInverseZeta, RotatedExpansions.exp_two_pi_div_three.2]

/-- The normalized `Bi` in the variable `u = -2ζ`. -/
@[expose]
noncomputable def ComplexBiZeros.normalizedBi (u : ℂ) : ℂ :=
  airyBi (ComplexBiZeros.inverseZeta u) * (Real.sqrt π * exp (log (-(3 / 4 : ℂ) * u) / 6) * exp (u /
    2))

/-- The normalized `Bi` as a combination of the normalized `Ai` at `W(u)` and at `Z(u)`. -/
theorem ComplexBiZeros.normalizedBi_eq {u : ℂ} (hu0 : u ≠ 0) (hu : 0 ≤ arg (-(3 / 4 : ℂ) * u)) :
    ComplexBiZeros.normalizedBi u = airyAi (ComplexBiZeros.rotatedInverseZeta u) /
        airyPrefactor .ai (ComplexBiZeros.rotatedInverseZeta u) +
      I / 2 * exp u * (airyAi (ComplexBiZeros.inverseZeta u) / airyPrefactor .ai
        (ComplexBiZeros.inverseZeta u)) := by
  simp only [ComplexBiZeros.normalizedBi, airyPrefactor]
  rw [ComplexBiZeros.zeta_rotatedInverseZeta hu0 hu, ComplexBiZeros.quarter_rotatedInverseZeta hu,
    ComplexBiZeros.zeta_inverseZeta hu0,
      ComplexBiZeros.quarter_inverseZeta, ComplexBiZeros.bi_eq,
    mul_one, ← ComplexBiZeros.rotatedInverseZeta_eq]
  have hπs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set a := exp (u / 2)
  set b := exp (log (-(3 / 4 : ℂ) * u) / 6)
  have ha : exp (-(-u / 2)) = a := by congr 1; ring
  have ha' : exp (-(u / 2)) = a⁻¹ := by rw [exp_neg]
  have hu2 : exp u = a * a := by rw [← exp_add]; congr 1; ring
  have hq : exp (-(π * I / 6)) ≠ 0 := exp_ne_zero _
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hb0 : b ≠ 0 := exp_ne_zero _
  rw [ha, ha', hu2]
  field_simp

/-- The normalized `Bi'` in the variable `u = -2ζ`. -/
@[expose]
noncomputable def ComplexBiZeros.normalizedBiDeriv (u : ℂ) : ℂ :=
  airyBiDeriv (ComplexBiZeros.inverseZeta u) *
      (Real.sqrt π * exp (-(log (-(3 / 4 : ℂ) * u) / 6)) * exp (u / 2))

/-- The normalized `Bi'` as a combination of the normalized `Ai'` at `W(u)` and `Z(u)`. -/
theorem ComplexBiZeros.normalizedBiDeriv_eq {u : ℂ} (hu0 : u ≠ 0)
    (hu : 0 ≤ arg (-(3 / 4 : ℂ) * u)) :
    ComplexBiZeros.normalizedBiDeriv u = airyAiDeriv (ComplexBiZeros.rotatedInverseZeta u) /
        airyPrefactor .aiDeriv (ComplexBiZeros.rotatedInverseZeta u) -
      I / 2 * exp u * (airyAiDeriv (ComplexBiZeros.inverseZeta u) /
          airyPrefactor .aiDeriv (ComplexBiZeros.inverseZeta u)) := by
  simp only [ComplexBiZeros.normalizedBiDeriv, airyPrefactor]
  rw [ComplexBiZeros.zeta_rotatedInverseZeta hu0 hu, ComplexBiZeros.quarter_rotatedInverseZeta hu,
    ComplexBiZeros.zeta_inverseZeta hu0,
      ComplexBiZeros.quarter_inverseZeta, ComplexBiZeros.biDeriv_eq,
    mul_one, mul_one, ← ComplexBiZeros.rotatedInverseZeta_eq]
  have hπs : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  set a := exp (u / 2)
  set L := log (-(3 / 4 : ℂ) * u)
  have ha : exp (-(-u / 2)) = a := by congr 1; ring
  have ha' : exp (-(u / 2)) = a⁻¹ := by rw [exp_neg]
  have hu2 : exp u = a * a := by rw [← exp_add]; congr 1; ring
  have hb' : exp (-(L / 6)) = (exp (L / 6))⁻¹ := by rw [exp_neg]
  have hq : exp (-(π * I / 6)) * exp (-(π * I / 6)) * exp (-(2 * π * I / 3)) = -1 := by
    rw [← exp_add, ← exp_add, show -(π * I / 6) + -(π * I / 6) + -(2 * π * I / 3) =
        -(π * I) by ring,
      exp_neg, exp_pi_mul_I]; norm_num
  have hq0 : exp (-(π * I / 6)) ≠ 0 := exp_ne_zero _
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hb0 : exp (L / 6) ≠ 0 := exp_ne_zero _
  rw [ha, ha', hu2, hb']
  field_simp
  linear_combination 2 * airyAiDeriv (ComplexBiZeros.rotatedInverseZeta u) * hq

/-- Centres of the model zeros in the variable `u = -2ζ`. -/
@[expose]
noncomputable def ComplexBiZeros.center (θ : ℝ) (k : ℕ) : ℂ :=
  ((Real.log 2 : ℝ) : ℂ) - ((2 * π * (k + θ) : ℝ) : ℂ) * I

/-- The defining equation of `center`. -/
theorem ComplexBiZeros.center_def (θ : ℝ) (k : ℕ) :
    ComplexBiZeros.center θ k = ((Real.log 2 : ℝ) : ℂ) - ((2 * π * (k + θ) : ℝ) : ℂ) * I := rfl

/-- The model-zero centres have real part `log 2`. -/
theorem ComplexBiZeros.center_re (θ : ℝ) (k : ℕ) : (ComplexBiZeros.center θ k).re = Real.log 2 := by
  simp only [ComplexBiZeros.center, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- The model-zero centre `u_k` has imaginary part `-2π(k + θ)`. -/
theorem ComplexBiZeros.center_im (θ : ℝ) (k : ℕ) : (ComplexBiZeros.center θ k).im =
    -(2 * π * (k + θ)) := by
  simp only [ComplexBiZeros.center, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

/-- `e^{u_k}` does not depend on `k`. -/
theorem ComplexBiZeros.exp_center (θ : ℝ) (k : ℕ) : exp (ComplexBiZeros.center θ k) =
    exp (ComplexBiZeros.center θ 0) := by
  have : ComplexBiZeros.center θ k = ComplexBiZeros.center θ 0 + ((-(k : ℤ) : ℤ) : ℂ) *
      (2 * π * I) := by
    apply Complex.ext
    · simp only [ComplexBiZeros.center_re, add_re, mul_re, intCast_re, intCast_im,
          ofReal_re, ofReal_im,
        I_re, I_im, re_ofNat, im_ofNat]; simp
    · simp only [ComplexBiZeros.center_im, add_im, mul_im, mul_re, intCast_re,
          intCast_im, ofReal_re,
        ofReal_im, I_re, I_im, re_ofNat, im_ofNat]; push_cast; ring
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Geometry of the discs `|u - u_k| ≤ 1/2`. -/
theorem ComplexBiZeros.geometric {θ : ℝ} (hθ : |θ| ≤ 1 / 4) {k : ℕ} (hk : 1 ≤ k) {u : ℂ}
    (hu : u ∈ closedBall (ComplexBiZeros.center θ k) (1 / 2)) :
    (-(3 / 4 : ℂ) * u).re < 0 ∧ -(-(3 / 4 : ℂ) * u).re < (-(3 / 4 : ℂ) * u).im ∧
      (k : ℝ) ≤ ‖-(3 / 4 : ℂ) * u‖ ∧ u.im < 0 := by
  rw [mem_closedBall, dist_eq_norm] at hu
  have h1 := (abs_le.mp ((abs_re_le_norm (u - ComplexBiZeros.center θ k)).trans hu))
  have h2 := (abs_le.mp ((abs_im_le_norm (u - ComplexBiZeros.center θ k)).trans hu))
  simp only [sub_re, sub_im, ComplexBiZeros.center_re, ComplexBiZeros.center_im] at h1 h2
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hπ := Real.pi_gt_three
  have hθ' := abs_le.mp hθ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hre : (-(3 / 4 : ℂ) * u).re = -(3 / 4) * u.re := by simp
  have him : (-(3 / 4 : ℂ) * u).im = -(3 / 4) * u.im := by simp
  rw [hre, him]
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  refine le_trans ?_ (abs_im_le_norm _)
  rw [him, abs_of_pos (by nlinarith)]
  nlinarith

/-- `e^{1/2} < 2`. -/
theorem ComplexBiZeros.exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- Zeros near the model zeros, for a function of the shape `G(W u) + c e^u G(Z u)`. -/
theorem ComplexBiZeros.zero_near {F G₁ G₂ : ℂ → ℂ} {c : ℂ} {θ : ℝ} (hθ : |θ| ≤ 1 / 4)
    (hFd : DifferentiableOn ℂ F {u | u.im < 0})
    (hG₁ : ∀ η > 0, ∃ R, ∀ w : ℂ, w ≠ 0 → |arg w| ≤ π / 2 → R ≤ ‖w‖ → ‖G₁ w - 1‖ < η)
    (hG₂ : ∀ η > 0, ∃ R, ∀ w : ℂ, w ≠ 0 → |arg w| ≤ π / 2 → R ≤ ‖w‖ → ‖G₂ w - 1‖ < η)
    (hF : ∀ u : ℂ, u ≠ 0 → 0 ≤ arg (-(3 / 4 : ℂ) * u) →
      F u = G₁ (ComplexBiZeros.rotatedInverseZeta u) + c * exp u * G₂ (ComplexBiZeros.inverseZeta
        u))
    (hc : c * exp (ComplexBiZeros.center θ 0) = -1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k → ∃ u ∈ ball (ComplexBiZeros.center θ k) (1 / 2), F u = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨R₁, hR₁⟩ := hG₁ (1 / 13) (by norm_num)
  obtain ⟨R₂, hR₂⟩ := hG₂ (1 / 13) (by norm_num)
  set R := max (max R₁ R₂) 0
  refine ⟨max 1 ⌈Real.exp (3 / 2 * R)⌉₊, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hkR : Real.exp (3 / 2 * R) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  refine Confluent.ErfZeros.exists_zero_of_expModel (A := -1) (by norm_num) le_rfl
      (by norm_num) ?_ ?_
  · refine (hFd.analyticOnNhd (isOpen_lt continuous_im continuous_const)).mono fun u hu => ?_
    exact (ComplexBiZeros.geometric hθ hk1 hu).2.2.2
  · intro u hu
    have hu' : u ∈ closedBall (ComplexBiZeros.center θ k) (1 / 2) := sphere_subset_closedBall hu
    obtain ⟨g1, g2, g3, -⟩ := ComplexBiZeros.geometric hθ hk1 hu'
    have hv0 : -(3 / 4 : ℂ) * u ≠ 0 := fun h => by simp [h] at g1
    have hu0 : u ≠ 0 := fun h => by simp [h] at hv0
    obtain ⟨a1, a2⟩ := ComplexBiZeros.arg_bounds g1 g2
    have hargZ : π / 3 < arg (ComplexBiZeros.inverseZeta u) ∧ arg (ComplexBiZeros.inverseZeta u) < π
      / 2 := by
      rw [ComplexBiZeros.arg_inverseZeta]; constructor <;> linarith
    have hargW : arg (ComplexBiZeros.rotatedInverseZeta u) = arg (ComplexBiZeros.inverseZeta u) +
      (-(2 * π / 3)) :=
      Complex.arg_mul_exp_ofReal_mul_I (ComplexBiZeros.inverseZeta_ne_zero u)
          (ComplexBiZeros.arg_rotation_bounds (by linarith)).1
        (ComplexBiZeros.arg_rotation_bounds (by linarith)).2
    have hnormZ : R ≤ ‖ComplexBiZeros.inverseZeta u‖ := by
      rw [ComplexBiZeros.norm_inverseZeta]
      have hpos : 0 < ‖-(3 / 4 : ℂ) * u‖ := norm_pos_iff.mpr hv0
      have hlog : 3 / 2 * R ≤ Real.log ‖-(3 / 4 : ℂ) * u‖ := by
        rw [Real.le_log_iff_exp_le hpos]; linarith
      have := Real.add_one_le_exp (2 / 3 * Real.log ‖-(3 / 4 : ℂ) * u‖)
      linarith
    have hnormW : ‖ComplexBiZeros.rotatedInverseZeta u‖ = ‖ComplexBiZeros.inverseZeta u‖ := by
      rw [ComplexBiZeros.rotatedInverseZeta, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    have hW0 : ComplexBiZeros.rotatedInverseZeta u ≠ 0 := mul_ne_zero
      (ComplexBiZeros.inverseZeta_ne_zero u) (exp_ne_zero _)
    have e1 := hR₁ (ComplexBiZeros.rotatedInverseZeta u) hW0
        (by rw [hargW]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [hnormW]; exact (le_max_left _ _ |>.trans (le_max_left _ _)).trans hnormZ)
    have e2 := hR₂ (ComplexBiZeros.inverseZeta u) (ComplexBiZeros.inverseZeta_ne_zero u)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
      ((le_max_right _ _ |>.trans (le_max_left _ _)).trans hnormZ)
    have hexp : c * exp u = -exp (u - ComplexBiZeros.center θ k) := by
      rw [show u = ComplexBiZeros.center θ k + (u - ComplexBiZeros.center θ k) by
          ring, exp_add, ComplexBiZeros.exp_center]
      simp only [add_sub_cancel_left]
      linear_combination exp (u - ComplexBiZeros.center θ k) * hc
    have hd : ‖exp (u - ComplexBiZeros.center θ k)‖ < 2 := by
      rw [norm_exp]
      have := (re_le_norm (u - ComplexBiZeros.center θ k)).trans
          (le_of_eq (mem_sphere_iff_norm.mp hu))
      exact (Real.exp_le_exp.mpr this).trans_lt ComplexBiZeros.exp_half_lt_two
    rw [hF u hu0 (by linarith), hexp]
    have : G₁ (ComplexBiZeros.rotatedInverseZeta u) + -exp (u - ComplexBiZeros.center θ k) *
        G₂ (ComplexBiZeros.inverseZeta u) -
        -1 * (exp (u - ComplexBiZeros.center θ k) - 1) =
        (G₁ (ComplexBiZeros.rotatedInverseZeta u) - 1) + (-exp (u - ComplexBiZeros.center θ k)) *
            (G₂ (ComplexBiZeros.inverseZeta u) - 1) := by ring
    rw [this]
    calc _ ≤ ‖G₁ (ComplexBiZeros.rotatedInverseZeta u) - 1‖ + ‖exp (u - ComplexBiZeros.center θ k)‖
      *
           ‖G₂ (ComplexBiZeros.inverseZeta u) - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_neg]
      _ < 1 / 13 + 2 * (1 / 13) := by
          gcongr
      _ < ‖(-1 : ℂ)‖ * (1 / 2) / 2 := by norm_num

/-- `u ↦ log(-(3/4) u)` is holomorphic on the lower half-plane. -/
theorem ComplexBiZeros.differentiableAt_inverseZeta {u : ℂ} (hu : u.im < 0) :
    DifferentiableAt ℂ (fun u => log (-(3 / 4 : ℂ) * u)) u := by
  have hs : -(3 / 4 : ℂ) * u ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp; linarith
  exact ((differentiableAt_id.const_mul _).clog hs)

/-- The normalized `Bi` is holomorphic on the lower half-plane. -/
theorem ComplexBiZeros.differentiableOn_normalizedBi : DifferentiableOn ℂ
    ComplexBiZeros.normalizedBi {u | u.im < 0} := by
  intro u hu
  have hL := ComplexBiZeros.differentiableAt_inverseZeta hu
  have hZ : DifferentiableAt ℂ ComplexBiZeros.inverseZeta u := (hL.const_mul _).cexp
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold ComplexBiZeros.normalizedBi
  exact ((differentiable_airyBi _).comp u hZ).mul
    (((differentiableAt_const _).mul (hL.div_const _).cexp).mul
      ((differentiableAt_id.div_const _).cexp))

/-- The normalized `Bi'` is holomorphic on the lower half-plane. -/
theorem ComplexBiZeros.differentiableOn_normalizedBiDeriv : DifferentiableOn ℂ
    ComplexBiZeros.normalizedBiDeriv {u | u.im < 0} := by
  intro u hu
  have hL := ComplexBiZeros.differentiableAt_inverseZeta hu
  have hZ : DifferentiableAt ℂ ComplexBiZeros.inverseZeta u := (hL.const_mul _).cexp
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold ComplexBiZeros.normalizedBiDeriv
  exact ((hasDerivAt_airyBiDeriv _).differentiableAt.comp u hZ).mul
    (((differentiableAt_const _).mul (hL.div_const _).neg.cexp).mul
      ((differentiableAt_id.div_const _).cexp))

/-- `Ai(w)/(leading term) → 1` uniformly as `w → ∞` in `|arg w| ≤ π/2` (quantitative form). -/
theorem ComplexBiZeros.small_ai {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ w : ℂ, w ≠ 0 → |arg w| ≤ π / 2 → R ≤ ‖w‖ →
      ‖airyAi w / airyPrefactor .ai w - 1‖ < η := by
  have h := RotatedExpansions.airyAi_expansion (δ := π / 2) (by positivity)
      (by linarith [Real.pi_pos])
  rw [show π - π / 2 = π / 2 by ring] at h
  exact ComplexBiZeros.small h (by simp [airyExpansionCoeff, RealRemainders.airyU_zero]) hη

/-- `Ai'(w)/(leading term) → 1` as `w → ∞` in `|arg w| ≤ π/2` (quantitative form). -/
theorem ComplexBiZeros.small_aiDeriv {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ w : ℂ, w ≠ 0 → |arg w| ≤ π / 2 → R ≤ ‖w‖ →
      ‖airyAiDeriv w / airyPrefactor .aiDeriv w - 1‖ < η := by
  have h := RotatedExpansions.airyAiDeriv_expansion (δ := π / 2) (by positivity)
      (by linarith [Real.pi_pos])
  rw [show π - π / 2 = π / 2 by ring] at h
  exact ComplexBiZeros.small h (by simp [airyExpansionCoeff, RealRemainders.airyV_zero]) hη

/-- From zeros near the model zeros to infinitely many zeros in the upper sector. -/
theorem ComplexBiZeros.infinite {f : ℂ → ℂ} {F : ℂ → ℂ} {θ : ℝ} (hθ : |θ| ≤ 1 / 4)
    (hfF : ∀ u, F u = 0 → f (ComplexBiZeros.inverseZeta u) = 0)
    (hK : ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k → ∃ u ∈ ball (ComplexBiZeros.center θ k) (1 / 2), F u = 0) :
    Set.Infinite (airyUpperZeroSet f) := by
  obtain ⟨K, hK1, hK⟩ := hK
  choose! g hgb hg0 using hK
  have hmem : ∀ n : ℕ, ComplexBiZeros.inverseZeta (g (n + K)) ∈ airyUpperZeroSet f := by
    intro n
    have hk : K ≤ n + K := Nat.le_add_left K n
    obtain ⟨g1, g2, -, -⟩ :=
        ComplexBiZeros.geometric hθ (hK1.trans hk) (ball_subset_closedBall (hgb _ hk))
    obtain ⟨a1, a2⟩ := ComplexBiZeros.arg_bounds g1 g2
    refine ⟨?_, ?_, hfF _ (hg0 _ hk)⟩ <;> rw [ComplexBiZeros.arg_inverseZeta] <;> linarith
  refine Set.infinite_of_injective_forall_mem (f := fun n => ComplexBiZeros.inverseZeta (g (n + K)))
    ?_ hmem
  intro m n hmn
  have hu0 : ∀ j : ℕ, g (j + K) ≠ 0 := by
    intro j h
    obtain ⟨g1, -⟩ := ComplexBiZeros.geometric hθ (hK1.trans (Nat.le_add_left K j))
      (ball_subset_closedBall (hgb _ (Nat.le_add_left K j)))
    simp [h] at g1
  have hz := congrArg airyZetaComplex hmn
  simp only [ComplexBiZeros.zeta_inverseZeta (hu0 _)] at hz
  have he : g (m + K) = g (n + K) := by linear_combination -2 * hz
  have hm := hgb _ (Nat.le_add_left K m)
  have hn := hgb _ (Nat.le_add_left K n)
  rw [he, mem_ball, dist_eq_norm] at hm
  rw [mem_ball, dist_eq_norm] at hn
  have h1 := abs_lt.mp ((abs_im_le_norm _).trans_lt hm)
  have h2 := abs_lt.mp ((abs_im_le_norm _).trans_lt hn)
  simp only [sub_im, ComplexBiZeros.center_im] at h1 h2
  have hπ := Real.pi_gt_three
  have hlt : ((m : ℝ) - n) * (2 * π) < 1 ∧ -1 < ((m : ℝ) - n) * (2 * π) := by
    push_cast at h1 h2; constructor <;> nlinarith
  have c1 : (m : ℝ) - n < 1 := by nlinarith
  have c2 : -1 < (m : ℝ) - n := by nlinarith
  have d1 : (m : ℤ) - n < 1 := by exact_mod_cast c1
  have d2 : -1 < (m : ℤ) - n := by exact_mod_cast c2
  omega

namespace ComplexBiZeros

/-- The product of three points in the upper zero sector has negative real part. -/
private lemma re_triple_mul_neg {a b c : ℂ}
    (ha : arg a ∈ Ioo (π / 3) (π / 2))
    (hb : arg b ∈ Ioo (π / 3) (π / 2))
    (hc : arg c ∈ Ioo (π / 3) (π / 2)) : (a * b * c).re < 0 := by
  have hπ := Real.pi_pos
  have hne (z : ℂ) (hz : arg z ∈ Ioo (π / 3) (π / 2)) : z ≠ 0 := by
    rintro rfl
    rw [arg_zero] at hz
    linarith [hz.1]
  have hfactor : a * b * c = ((‖a‖ * ‖b‖ * ‖c‖ : ℝ) : ℂ) *
      exp (((arg a + arg b + arg c : ℝ) : ℂ) * I) := by
    push_cast
    rw [add_mul, add_mul, exp_add, exp_add]
    calc
      _ = (‖a‖ * exp (arg a * I)) * (‖b‖ * exp (arg b * I)) *
          (‖c‖ * exp (arg c * I)) := by simp only [norm_mul_exp_arg_mul_I]
      _ = _ := by ring
  rw [hfactor, re_ofReal_mul, exp_ofReal_mul_I_re]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (norm_pos_iff.mpr (hne a ha)) (norm_pos_iff.mpr (hne b hb)))
      (norm_pos_iff.mpr (hne c hc)))
    (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [ha.1, hb.1, hc.1]) (by linarith [ha.2, hb.2, hc.2]))

/-- For a nondegenerate chord between equal-modulus points in the upper zero sector,
the coefficient of the Airy equation pulled back to the chord has positive real part. -/
private lemma re_chord_coefficient_pos {a b : ℂ}
    (ha : arg a ∈ Ioo (π / 3) (π / 2))
    (hb : arg b ∈ Ioo (π / 3) (π / 2)) (hab : a ≠ b) (hn : ‖a‖ = ‖b‖)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((b - a) ^ 2 * (a + (t : ℂ) * (b - a))).re > 0 := by
  have hπ := Real.pi_pos
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [arg_zero] at ha
    linarith [ha.1]
  let d := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have H : a * b * conj d = -d * (‖a‖ ^ 2 : ℝ) := by
    dsimp only [d]
    rw [map_sub]
    calc
      _ = a * (b * conj b) - b * (a * conj a) := by ring
      _ = _ := by rw [mul_conj', mul_conj', ← hn]; push_cast; ring
  have H' : a * b * (‖d‖ ^ 2 : ℝ) = -d ^ 2 * (‖a‖ ^ 2 : ℝ) := by
    rw [ofReal_pow, ← mul_conj']
    linear_combination d * H
  have hr : 0 < ‖d‖ ^ 2 / ‖a‖ ^ 2 := div_pos (by positivity) (by positivity)
  have hd2 : d ^ 2 = -((‖d‖ ^ 2 / ‖a‖ ^ 2 : ℝ) : ℂ) * (a * b) := by
    push_cast
    rw [← neg_div, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)))]
    push_cast at H'
    linear_combination H'
  change 0 < (d ^ 2 * (a + (t : ℂ) * d)).re
  rw [hd2, show a + (t : ℂ) * d = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b by
      dsimp only [d]; push_cast; ring]
  have hleft : (a * b * a).re < 0 := re_triple_mul_neg ha hb ha
  have hright : (a * b * b).re < 0 := re_triple_mul_neg ha hb hb
  have heq : (((a * b) * (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b))).re =
      (1 - t) * (a * b * a).re + t * (a * b * b).re := by
    simp only [mul_add, add_re, mul_left_comm (a * b), re_ofReal_mul]
  rw [mul_assoc, ← ofReal_neg, re_ofReal_mul, heq]
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos hr)
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, zero_mul, add_zero, sub_zero, one_mul]
    exact hleft
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hleft.le)
    (mul_neg_of_pos_of_neg ht0 hright)

/-- Two distinct points of the same modulus in the upper Airy zero sector cannot both
be zeros of Bi, or both zeros of Bi'. -/
private lemma norm_ne_of_ne_of_zeros {a b : ℂ}
    (ha : arg a ∈ Ioo (π / 3) (π / 2))
    (hb : arg b ∈ Ioo (π / 3) (π / 2)) (hab : a ≠ b)
    (hzero : (airyBi a = 0 ∧ airyBi b = 0) ∨
      (airyBiDeriv a = 0 ∧ airyBiDeriv b = 0)) : ‖a‖ ≠ ‖b‖ := by
  intro hn
  let d := b - a
  let path : ℝ → ℂ := fun t => a + (t : ℂ) * d
  let u : ℝ → ℂ := fun t => airyBi (path t)
  let v : ℝ → ℂ := fun t => d * airyBiDeriv (path t)
  let c : ℝ → ℂ := fun t => d ^ 2 * path t
  have hp (t : ℝ) : HasDerivAt path d t := by
    simpa only [path, one_mul, id_eq] using
      (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const d).const_add a)
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    simpa only [u, v, mul_comm, Function.comp_apply] using!
      (hasDerivAt_airyBi (path t)).comp t (hp t)
  have hv (t : ℝ) : HasDerivAt v (c t * u t) t := by
    apply (((hasDerivAt_airyBiDeriv (path t)).comp t (hp t)).const_mul d).congr_deriv
    dsimp only [c, u, pow_two]
    ring
  let energy : ℝ → ℝ := fun t => (c t).re * ‖u t‖ ^ 2 + ‖v t‖ ^ 2
  let boundary : ℝ → ℝ := fun t => (v t * conj (u t)).re
  have hD (t : ℝ) : HasDerivAt boundary (energy t) t := by
    have h := reCLM.hasFDerivAt.comp_hasDerivAt t ((hv t).mul (hu t).star)
    have he : (c t * u t * conj (u t) + v t * conj (v t)).re = energy t := by
      rw [mul_assoc, mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, add_re,
        mul_comm (c t), re_ofReal_mul, ofReal_re]
      exact congrArg (· + ‖v t‖ ^ 2) (mul_comm _ _)
    exact h.congr_deriv he
  have h0 : path 0 = a := by simp only [path, ofReal_zero, zero_mul, add_zero]
  have h1 : path 1 = b := by simp only [path, ofReal_one, one_mul, d, add_sub_cancel]
  have hend : boundary 0 = 0 ∧ boundary 1 = 0 := by
    rcases hzero with ⟨hza, hzb⟩ | ⟨hza, hzb⟩
    · simp only [boundary, u, h0, h1, hza, hzb, map_zero, mul_zero, zero_re, and_self]
    · simp only [boundary, v, h0, h1, hza, hzb, mul_zero, zero_mul, zero_re, and_self]
  have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < energy t := by
    have hcp : 0 < (c t).re := re_chord_coefficient_pos ha hb hab hn ht
    have htwo : u t ≠ 0 ∨ v t ≠ 0 := by
      by_contra! h
      have hW := wronskian_airyAi_airyBi (path t)
      have hnzero : d ≠ 0 := sub_ne_zero.mpr hab.symm
      have hderiv : airyBiDeriv (path t) = 0 := (mul_eq_zero.mp h.2).resolve_left hnzero
      have hvalue : airyBi (path t) = 0 := h.1
      rw [hvalue, hderiv, mul_zero, mul_zero, sub_self] at hW
      exact (div_ne_zero one_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) hW.symm
    rcases htwo with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hcp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hcp.le (sq_nonneg _))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  have hM : StrictMonoOn boundary (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hD t).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hD t).deriv]
        exact hpos t (interior_subset ht)
  have hlt := hM (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_lt_one
  rw [hend.1, hend.2] at hlt
  exact lt_irrefl _ hlt

/-- An infinite upper zero set of an entire function with distinct zero moduli is enumerated
by the number of strictly smaller moduli. -/
private lemma spec_and_enumeration {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf₀ : f 0 ≠ 0) (hinf : (airyUpperZeroSet f).Infinite)
    (hnorm : Set.InjOn (fun z : ℂ => ‖z‖) (airyUpperZeroSet f)) :
    (∀ k ≥ 1, airyComplexZero f k ∈ airyUpperZeroSet f) ∧
      StrictMonoOn (fun k => ‖airyComplexZero f k‖) (Ici 1) ∧
      ∀ z ∈ airyUpperZeroSet f, ∃ k : ℕ, 1 ≤ k ∧ airyComplexZero f k = z := by
  let S : Set ℂ := airyUpperZeroSet f
  let R : ℝ → Set ℂ := fun r => {w | w ∈ S ∧ ‖w‖ < r}
  let M : Set ℝ := (fun z : ℂ => ‖z‖) '' S
  have hfinite (r : ℝ) : (R r).Finite := by
    -- TauCeti's isolated-zero theorem gives finiteness on a closed ball.
    have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
    exact (ha.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
      (mem_univ (0 : ℂ)) hf₀ (isCompact_closedBall 0 r) (subset_univ _)).subset
        fun w hw => ⟨mem_closedBall_zero_iff.mpr hw.2.le, hw.1.2.2⟩
  have hM (r : ℝ) : M ∩ Iio r = (fun z : ℂ => ‖z‖) '' R r := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
      exact ⟨z, ⟨hz, hlt⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hlt⟩
  have hMinf : M.Infinite := hinf.image hnorm
  have hMfin (r : ℝ) : (M ∩ Iio r).Finite := hM r ▸ (hfinite r).image _
  have hrinj (r : ℝ) : Set.InjOn (fun z : ℂ => ‖z‖) (R r) :=
    hnorm.mono fun _ hw => hw.1
  have hrank (k : ℕ) : ∃ z ∈ S, (R ‖z‖).ncard = k := by
    obtain ⟨r, ⟨z, hz, rfl⟩, hc⟩ := ODE.exists_encard_inter_Iio_eq hMinf hMfin k
    rw [hM, (hrinj _).encard_image, ← (hfinite _).cast_ncard_eq] at hc
    exact ⟨z, hz, by exact_mod_cast hc⟩
  have hchoose (k : ℕ) :
      airyComplexZero f k ∈ S ∧ (R ‖airyComplexZero f k‖).ncard = k - 1 :=
    Classical.epsilon_spec (hrank (k - 1))
  have hlt {z w : ℂ} (hz : z ∈ S) (h : ‖z‖ < ‖w‖) : (R ‖z‖).ncard < (R ‖w‖).ncard := by
    apply Set.ncard_lt_ncard _ (hfinite _)
    exact Set.ssubset_iff_exists.mpr
      ⟨fun _ hv => ⟨hv.1, hv.2.trans h⟩, z, ⟨hz, h⟩, fun hz' => lt_irrefl _ hz'.2⟩
  refine ⟨fun k _ => (hchoose k).1, ?_, ?_⟩
  · intro k hk j hj hkj
    by_contra! hle
    have hcard : (R ‖airyComplexZero f j‖).ncard ≤ (R ‖airyComplexZero f k‖).ncard :=
      Set.ncard_le_ncard (fun _ hv => ⟨hv.1, hv.2.trans_le hle⟩) (hfinite _)
    rw [(hchoose j).2, (hchoose k).2] at hcard
    have hk' : 1 ≤ k := hk
    omega
  · intro z hz
    let k := (R ‖z‖).ncard + 1
    refine ⟨k, Nat.succ_pos _, hnorm (hchoose k).1 hz ?_⟩
    have hcard : (R ‖airyComplexZero f k‖).ncard = (R ‖z‖).ncard := by
      rw [(hchoose k).2]
      exact Nat.add_sub_cancel _ _
    rcases lt_trichotomy ‖airyComplexZero f k‖ ‖z‖ with h | h | h
    · exact False.elim ((hlt (hchoose k).1 h).ne hcard)
    · exact h
    · exact False.elim ((hlt hz h).ne hcard.symm)

end ComplexBiZeros

end UpperZeros

/-- The nonreal-zero sectors of Bi and Bi', DLMF §9.9(i). -/
theorem airyBi_complex_zeros_sector {z : ℂ} (hz : airyBi z = 0) (him : z.im ≠ 0) :
    π / 3 < |arg z| ∧ |arg z| < π / 2 := by
  exact ComplexBiZeros.zero_sector him (Or.inl hz)

/-- Infinitely many zeros in the upper sector, DLMF §9.9(i). -/
theorem airyBi_infinite_complex_zeros :
    Set.Infinite (airyUpperZeroSet airyBi) := by
  refine ComplexBiZeros.infinite (F := ComplexBiZeros.normalizedBi) (θ := -(1 / 4))
      (by norm_num [abs_of_neg]) ?_ ?_
  · intro u hu
    simp only [ComplexBiZeros.normalizedBi, mul_eq_zero, ofReal_eq_zero, exp_ne_zero,
        or_false] at hu
    rcases hu with h | h
    · exact h
    · exact absurd h (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ComplexBiZeros.zero_near (by norm_num [abs_of_neg])
      ComplexBiZeros.differentiableOn_normalizedBi
    (fun η hη => ComplexBiZeros.small_ai hη) (fun η hη => ComplexBiZeros.small_ai hη)
    (fun u hu0 hu => ComplexBiZeros.normalizedBi_eq hu0 hu) ?_
  rw [ComplexBiZeros.center, exp_sub, ← ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have : exp (((2 * π * ((0 : ℕ) + -(1 / 4)) : ℝ) : ℂ) * I) = -I := by
    rw [show (((2 * π * ((0 : ℕ) + -(1 / 4)) : ℝ) : ℂ) * I) = -((π / 2 : ℂ) * I) by push_cast; ring,
      exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [this]; field_simp; push_cast; ring_nf

/-- Upper-sector zeros of airyBi have an exhaustive increasing-modulus enumeration. -/
private lemma ComplexBiZeros.bi_spec_and_enumeration :
    (∀ k ≥ 1, airyBiComplexZero k ∈ airyUpperZeroSet airyBi) ∧
      StrictMonoOn (fun k => ‖airyBiComplexZero k‖) (Ici 1) ∧
      ∀ z ∈ airyUpperZeroSet airyBi, ∃ k : ℕ, 1 ≤ k ∧ airyBiComplexZero k = z := by
  have hpos : 0 < (airyBi 0).re := by
    simpa only [DLMF.Airy.Real.airyBi, ofReal_zero] using
      (DLMF.Airy.Real.airyBi_pos (show (0 : ℝ) ≤ 0 from le_rfl))
  have hne : airyBi 0 ≠ 0 := fun h => hpos.ne' (congrArg Complex.re h)
  apply ComplexBiZeros.spec_and_enumeration
    differentiable_airyBi hne airyBi_infinite_complex_zeros
  intro a ha b hb hn
  by_contra hab
  exact ComplexBiZeros.norm_ne_of_ne_of_zeros ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ hab
    (Or.inl ⟨ha.2.2, hb.2.2⟩) hn

/-- The upper-sector complex-zero specification, DLMF §9.9(i). -/
theorem airyBiComplexZero_spec {k : ℕ} (hk : 1 ≤ k) :
    airyBiComplexZero k ∈ airyUpperZeroSet airyBi :=
  ComplexBiZeros.bi_spec_and_enumeration.1 k hk

/-- Complex-zero enumeration in increasing modulus, DLMF §9.9(i). -/
theorem airyBiComplexZero_enumeration :
    StrictMonoOn (fun k => ‖airyBiComplexZero k‖) (Ici 1) ∧
      ∀ z ∈ airyUpperZeroSet airyBi, ∃ k : ℕ, 1 ≤ k ∧ airyBiComplexZero k = z :=
  ComplexBiZeros.bi_spec_and_enumeration.2

/-- The nonreal-zero sectors of Bi and Bi', DLMF §9.9(i). -/
theorem airyBiDeriv_complex_zeros_sector {z : ℂ} (hz : airyBiDeriv z = 0) (him : z.im ≠ 0) :
    π / 3 < |arg z| ∧ |arg z| < π / 2 := by
  exact ComplexBiZeros.zero_sector him (Or.inr hz)

/-- Infinitely many zeros in the upper sector, DLMF §9.9(i). -/
theorem airyBiDeriv_infinite_complex_zeros :
    Set.Infinite (airyUpperZeroSet airyBiDeriv) := by
  refine ComplexBiZeros.infinite (F := ComplexBiZeros.normalizedBiDeriv) (θ := 1 / 4)
      (by norm_num [abs_of_pos]) ?_ ?_
  · intro u hu
    simp only [ComplexBiZeros.normalizedBiDeriv, mul_eq_zero, ofReal_eq_zero, exp_ne_zero,
        or_false] at hu
    rcases hu with h | h
    · exact h
    · exact absurd h (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ComplexBiZeros.zero_near (c := -(I / 2)) (by norm_num [abs_of_pos])
      ComplexBiZeros.differentiableOn_normalizedBiDeriv
    (fun η hη => ComplexBiZeros.small_aiDeriv hη) (fun η hη => ComplexBiZeros.small_aiDeriv hη)
    (fun u hu0 hu => by rw [ComplexBiZeros.normalizedBiDeriv_eq hu0 hu]; ring) ?_
  rw [ComplexBiZeros.center, exp_sub, ← ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have : exp (((2 * π * ((0 : ℕ) + 1 / 4) : ℝ) : ℂ) * I) = I := by
    rw [show (((2 * π * ((0 : ℕ) + 1 / 4) : ℝ) : ℂ) * I) = ((π / 2 : ℂ) * I) by push_cast; ring,
      exp_pi_div_two_mul_I]
  rw [this]; field_simp; push_cast; ring_nf

/-- Upper-sector zeros of airyBiDeriv have an exhaustive increasing-modulus enumeration. -/
private lemma ComplexBiZeros.biDeriv_spec_and_enumeration :
    (∀ k ≥ 1, airyBiDerivComplexZero k ∈ airyUpperZeroSet airyBiDeriv) ∧
      StrictMonoOn (fun k => ‖airyBiDerivComplexZero k‖) (Ici 1) ∧
      ∀ z ∈ airyUpperZeroSet airyBiDeriv, ∃ k : ℕ, 1 ≤ k ∧ airyBiDerivComplexZero k = z := by
  have hpos : 0 < (airyBiDeriv 0).re := by
    simpa only [DLMF.Airy.Real.airyBiDeriv, ofReal_zero] using
      DLMF.Airy.Real.airyBiDeriv_zero_pos
  have hne : airyBiDeriv 0 ≠ 0 := fun h => hpos.ne' (congrArg Complex.re h)
  apply ComplexBiZeros.spec_and_enumeration
    (fun z => (hasDerivAt_airyBiDeriv z).differentiableAt) hne airyBiDeriv_infinite_complex_zeros
  intro a ha b hb hn
  by_contra hab
  exact ComplexBiZeros.norm_ne_of_ne_of_zeros ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ hab
    (Or.inr ⟨ha.2.2, hb.2.2⟩) hn

/-- The upper-sector complex-zero specification, DLMF §9.9(i). -/
theorem airyBiDerivComplexZero_spec {k : ℕ} (hk : 1 ≤ k) :
    airyBiDerivComplexZero k ∈ airyUpperZeroSet airyBiDeriv :=
  ComplexBiZeros.biDeriv_spec_and_enumeration.1 k hk

/-- Complex-zero enumeration in increasing modulus, DLMF §9.9(i). -/
theorem airyBiDerivComplexZero_enumeration :
    StrictMonoOn (fun k => ‖airyBiDerivComplexZero k‖) (Ici 1) ∧
      ∀ z ∈ airyUpperZeroSet airyBiDeriv, ∃ k : ℕ, 1 ≤ k ∧ airyBiDerivComplexZero k = z :=
  ComplexBiZeros.biDeriv_spec_and_enumeration.2

end DLMF.Airy

end
