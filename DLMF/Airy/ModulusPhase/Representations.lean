/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Framework
public import DLMF.Airy.Bessel
public import DLMF.Airy.Basic.ModulusPhase
import DLMF.Airy.Relations.BesselRepresentations
import DLMF.Airy.Relations.BesselIJRepresentations
import DLMF.Bessel.Basic.SecondKind
import DLMF.Bessel.Basic.WeberAndHankel
import DLMF.Airy.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries
import DLMF.Airy.ModulusPhase.ModulusPhaseCoefficients

/-!
# Airy modulus and phase representations

The modulus and phase of the Airy functions and their derivatives on the real line
(DLMF 9.8.7–9.8.19): Bessel-function forms, identities and differential equations.
The definitions and the real-axis calculus are in `DLMF.Airy.Basic.ModulusPhase`; the expansion
coefficients and the representations 9.8.1–9.8.6 are in
`DLMF.Airy.ModulusPhase.ModulusPhaseCoefficients`.

## Main results

* `continuous_airyPhase`, `airyPhase_zero`, `continuous_airyDerivPhase`, `airyDerivPhase_zero`:
  continuity and normalization of the phases (DLMF §9.8(i)).
* `airyDerivPhase_atan_branch`: DLMF 9.8.8.
* `airyModulus_bessel`, `airyDerivModulus_bessel`, `airyPhase_bessel_atan`,
  `airyDerivPhase_bessel_atan`: DLMF 9.8.9–9.8.12.
* `airyAiDeriv_neg_eq_besselJ_real`, `airyBiDeriv_neg_eq_besselJ_real`: `Ai'(-x)` and `Bi'(-x)`
  through `J_{±2/3}` for `x > 0` (DLMF 9.6.7, 9.6.9).
* `airy_modulus_phase_wronskian`, `airy_modulus_phase_derivatives`,
  `airy_derivModulus_identity`, `airy_modulus_identity`, `airy_phase_difference_tan`:
  DLMF 9.8.13–9.8.17.
* `airy_modulus_ode`, `airy_phase_ode`: DLMF 9.8.18, 9.8.19.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics

open scoped Real Topology

open DLMF.Bessel (besselIOnLog besselJOnLog besselKOnLog besselYOnLog hankelH1OnLog
  hankelH2OnLog besselJOnLog_eq_exp_mul_regularizedHGFun besselKOnLog_of_sin_pi_mul_ne_zero
  besselKOnLog_neg_of_sin_pi_mul_ne_zero hankelH1OnLog_of_sin_pi_mul_ne_zero
  hankelH2OnLog_of_sin_pi_mul_ne_zero besselYOnLog_of_sin_pi_mul_ne_zero)

namespace DLMF.Airy

/-- The phase is continuous, DLMF §9.8(i). -/
theorem continuous_airyPhase :
    Continuous airyPhase := by
  exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airyPhase x).continuousAt

/-- Phase normalization in DLMF §9.8(i). -/
theorem airyPhase_zero :
    airyPhase 0 = π / 6 := by
  simp [airyPhase]

/-- The arctangent formula with its continuous branch retained (DLMF 9.8.8). -/
@[dlmf 9.8.E8]
theorem airyDerivPhase_atan_branch {x : ℝ} (hb : DLMF.Airy.Real.airyBiDeriv x ≠ 0) :
    ∃ k : ℤ, airyDerivPhase x =
        Real.arctan (DLMF.Airy.Real.airyAiDeriv x / DLMF.Airy.Real.airyBiDeriv x) + k * π := by
  have hc : Real.cos (airyDerivPhase x) ≠ 0 := fun h =>
    hb (by rw [DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos, h, mul_zero])
  have hM := (airyDerivModulus_pos x).ne'
  rw [DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin, DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos,
      mul_div_mul_left _ _ hM,
    ← Real.tan_eq_sin_div_cos]
  exact exists_int_eq_arctan_tan hc

/-- The phase is continuous, DLMF §9.8(i). -/
theorem continuous_airyDerivPhase :
    Continuous airyDerivPhase := by
  exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airyDerivPhase x).continuousAt

/-- Phase normalization in DLMF §9.8(i). -/
theorem airyDerivPhase_zero :
    airyDerivPhase 0 = -π / 6 := by
  simp [airyDerivPhase]

/-- For `x < 0`, `|x|^{1/2} M²(x) = (ζ/2)(J_{1/3}²(ζ) + Y_{1/3}²(ζ))` with
`ζ = (2/3)|x|^{3/2}` (DLMF 9.8.9). -/
@[dlmf 9.8.E9]
theorem airyModulus_bessel {x : ℝ} (hx : x < 0) :
    ((|x| ^ (1 / 2 : ℝ) * airyModulus x ^ 2 : ℝ) : ℂ) =
      airyZeta |x| / 2 * (Complex.besselJ (1 / 3) (airyZeta |x|) ^ 2 +
        DLMF.Bessel.besselY (1 / 3) (airyZeta |x|) ^ 2) := by
  set y := |x| with hy
  have hy0 : 0 < y := abs_pos.mpr hx.ne
  have hxy : x = -y := by rw [hy, abs_of_neg hx]; ring
  have hA := airyAi_neg_eq_besselJ hy0
  have hB := airyBi_neg_eq_besselJ hy0
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyAi_ofReal_eq] at hA
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyBi_ofReal_eq] at hB
  have hY : DLMF.Bessel.besselY (1 / 3) (airyZeta y) =
      (Complex.besselJ (1 / 3) (airyZeta y) * (1 / 2) - Complex.besselJ (-1 / 3) (airyZeta y)) /
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [DLMF.Bessel.besselY_eq_of_not_int third_ne_int, DLMF.Bessel.besselD]
    have hc : Complex.cos (1 / 3 * π) = 1 / 2 := by
      rw [show (1 / 3 * π : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Real.cos_pi_div_three]; push_cast; ring
    have hs : Complex.sin (1 / 3 * π) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [show (1 / 3 * π : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
        Real.sin_pi_div_three]
    rw [hc, hs, show (-(1 / 3 : ℂ)) = -1 / 3 by ring]
  rw [hY, airyModulus_sq]
  have hz : airyZeta y = 2 / 3 * (Real.sqrt y * y) := by
    rw [airyZeta_eq hy0.le, show Real.sqrt y ^ 3 = Real.sqrt y * (Real.sqrt y * Real.sqrt y) by
      ring, Real.mul_self_sqrt hy0.le]
  have hsq : y ^ (1 / 2 : ℝ) = Real.sqrt y := (Real.sqrt_eq_rpow y).symm
  have h3 : Real.sqrt (y / 3) = Real.sqrt 3 * (Real.sqrt y / 3) := sqrt_div_three hy0.le
  have hs3 := Real.mul_self_sqrt zero_le_three
  have hsy := Real.mul_self_sqrt hy0.le
  have hs3' : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by exact_mod_cast hs3
  have hsy' : ((Real.sqrt y : ℝ) : ℂ) * ((Real.sqrt y : ℝ) : ℂ) = y := by exact_mod_cast hsy
  have hr0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  push_cast
  rw [hsq, hA, hB, h3]
  generalize Complex.besselJ (1 / 3) (airyZeta y) = a
  generalize Complex.besselJ (-1 / 3) (airyZeta y) = b
  rw [hz]
  push_cast
  rw [← hsy']
  field_simp
  linear_combination ((Real.sqrt y : ℂ) ^ 3 * ((2 * a * b - 2 * a ^ 2 + b ^ 2) +
    ((Real.sqrt 3 : ℂ) ^ 2 + 3) * (a ^ 2 + b ^ 2 - 2 * a * b))) * hs3'

/-- If `M > 0`, `M cos(ψ - α) = cJ` and `M sin(ψ - α) = cY` with `c, J ≠ 0`, then
`ψ = α + arctan(Y/J)` modulo `π`. -/
private lemma ModulusPhase.eq_add_arctan {M ψ α c J Y : ℝ} (hM : 0 < M) (hc0 : c ≠ 0) (hJ : J ≠ 0)
    (hc : M * Real.cos (ψ - α) = c * J) (hs : M * Real.sin (ψ - α) = c * Y) :
    ∃ k : ℤ, ψ = α + Real.arctan (Y / J) + k * π := by
  have hcos : Real.cos (ψ - α) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc
    exact mul_ne_zero hc0 hJ hc.symm
  obtain ⟨k, hk⟩ := exists_int_eq_arctan_tan hcos
  refine ⟨k, ?_⟩
  have ht : Real.tan (ψ - α) = Y / J := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left _ _ hM.ne', hs, hc,
      mul_div_mul_left _ _ hc0]
  rw [ht] at hk
  linarith

/-- For `x < 0`, `θ(x) = 2π/3 + arctan(Y_{1/3}(ζ)/J_{1/3}(ζ))` modulo `π`, with
`ζ = (2/3)|x|^{3/2}` (DLMF 9.8.11). -/
@[dlmf 9.8.E11]
theorem airyPhase_bessel_atan {x : ℝ} (hx : x < 0)
    (hJ : (Complex.besselJ (1 / 3) (airyZeta |x|)).re ≠ 0) :
    ∃ k : ℤ, airyPhase x = 2 * π / 3 +
      Real.arctan ((DLMF.Bessel.besselY (1 / 3) (airyZeta |x|)).re /
        (Complex.besselJ (1 / 3) (airyZeta |x|)).re) + k * π := by
  set y := |x| with hy
  have hy0 : 0 < y := abs_pos.mpr hx.ne
  have hxy : x = -y := by rw [hy, abs_of_neg hx]; ring
  have hA := airyAi_neg_eq_besselJ hy0
  have hB := airyBi_neg_eq_besselJ hy0
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyAi_ofReal_eq] at hA
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyBi_ofReal_eq] at hB
  have hY : DLMF.Bessel.besselY (1 / 3) (airyZeta y) =
      (Complex.besselJ (1 / 3) (airyZeta y) * (1 / 2) - Complex.besselJ (-1 / 3) (airyZeta y)) /
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [DLMF.Bessel.besselY_eq_of_not_int third_ne_int, DLMF.Bessel.besselD]
    have hc : Complex.cos (1 / 3 * π) = 1 / 2 := by
      rw [show (1 / 3 * π : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Real.cos_pi_div_three]; push_cast; ring
    have hs : Complex.sin (1 / 3 * π) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      rw [show (1 / 3 * π : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
        Real.sin_pi_div_three]
    rw [hc, hs, show (-(1 / 3 : ℂ)) = -1 / 3 by ring]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hYr : (DLMF.Bessel.besselY (1 / 3) (airyZeta y)).re =
      ((Complex.besselJ (1 / 3) (airyZeta y)).re - 2 * (Complex.besselJ (-1 / 3) (airyZeta y)).re) /
        Real.sqrt 3 := by
    rw [hY, show ((Real.sqrt 3 / 2 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) from rfl,
      Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.mul_re]
    norm_num
    field_simp
  have hAr := congrArg Complex.re hA
  have hBr := congrArg Complex.re hB
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re] at hAr hBr
  rw [hYr]
  generalize (Complex.besselJ (1 / 3) (airyZeta y)).re = J at *
  generalize (Complex.besselJ (-1 / 3) (airyZeta y)).re = K at *
  have c23 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have s23 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt (y / 3) = Real.sqrt 3 * (Real.sqrt y / 3) := sqrt_div_three hy0.le
  have h33 := Real.mul_self_sqrt zero_le_three
  have hM := airyModulus_pos x
  have hc : airyModulus x * Real.cos (airyPhase x - 2 * π / 3) = Real.sqrt y * J / Real.sqrt 3 := by
    rw [Real.cos_sub, c23, s23, mul_add, ← mul_assoc, ← mul_assoc,
        ← DLMF.Airy.Real.airyBi_eq_modulus_cos,
      ← DLMF.Airy.Real.airyAi_eq_modulus_sin, hAr, hBr, h3]
    field_simp
    linear_combination (2 * J) * h33
  have hs : airyModulus x * Real.sin (airyPhase x - 2 * π / 3) =
      Real.sqrt y * ((J - 2 * K) / Real.sqrt 3) / Real.sqrt 3 := by
    rw [Real.sin_sub, c23, s23, mul_sub, ← mul_assoc, ← mul_assoc,
        ← DLMF.Airy.Real.airyBi_eq_modulus_cos,
      ← DLMF.Airy.Real.airyAi_eq_modulus_sin, hAr, hBr, h3]
    field_simp
    linear_combination ((J - K) * (Real.sqrt 3 ^ 2 + 3) - (J + K)) * h33
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  exact ModulusPhase.eq_add_arctan (c := Real.sqrt y / Real.sqrt 3) hM (div_ne_zero hsy.ne' hs3) hJ
    (by rw [hc]; ring) (by rw [hs]; ring)

/-- On the positive real axis the log-plane `J` is the principal `J` at `ζ = (2/3)x^{3/2}`. -/
theorem besselJOnLog_airyLogZeta_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJOnLog ν (airyLogZeta x) = Complex.besselJ ν (airyZeta x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [besselJOnLog_airyLogZeta ν hx0, DLMF.Bessel.besselJ_eq_regularized,
    airyZeta_sq_div_four hx.le]
  congr 1
  have hz : 0 < airyZeta x / 2 := by have := airyZeta_pos hx; positivity
  rw [show ((airyZeta x : ℝ) : ℂ) / 2 = ((airyZeta x / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hz.ne'), ← Complex.ofReal_log hz.le,
    ← Complex.exp_add]
  congr 1
  have hl : Real.log (airyZeta x / 2) = 3 / 2 * Real.log x - Real.log 3 := by
    rw [airyZeta, show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = x ^ (3 / 2 : ℝ) / 3 by ring,
      Real.log_div (by positivity) (by norm_num), Real.log_rpow hx]
  rw [hl, ← Complex.ofReal_log hx.le]
  push_cast
  rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_log (by norm_num)]
  ring

/-- `Ai'(-x) = (x/3)(J_{2/3}(ζ) - J_{-2/3}(ζ))` for `x > 0` (DLMF 9.6.7). -/
theorem airyAiDeriv_neg_eq_besselJ_real {x : ℝ} (hx : 0 < x) :
    airyAiDeriv (-x) = (x / 3 : ℂ) *
      (Complex.besselJ (2 / 3) (airyZeta x) - Complex.besselJ (-2 / 3) (airyZeta x)) := by
  rw [airyAiDeriv_neg_eq_besselJ_complex (by exact_mod_cast hx.ne'),
    besselJOnLog_airyLogZeta_ofReal _ hx, besselJOnLog_airyLogZeta_ofReal _ hx]

/-- `Bi'(-x) = (x/√3)(J_{-2/3}(ζ) + J_{2/3}(ζ))` for `x > 0` (DLMF 9.6.9). -/
theorem airyBiDeriv_neg_eq_besselJ_real {x : ℝ} (hx : 0 < x) :
    airyBiDeriv (-x) = (x / Real.sqrt 3 : ℂ) *
      (Complex.besselJ (-2 / 3) (airyZeta x) + Complex.besselJ (2 / 3) (airyZeta x)) := by
  rw [airyBiDeriv_neg_eq_besselJ_complex (by exact_mod_cast hx.ne'),
    besselJOnLog_airyLogZeta_ofReal _ hx, besselJOnLog_airyLogZeta_ofReal _ hx,
    show (-(2 / 3 : ℂ)) = -2 / 3 by ring]

/-- `2/3` is not an integer. -/
theorem two_thirds_ne_int : ∀ k : ℤ, (2 / 3 : ℂ) ≠ k := by
  intro k hk
  have h := congrArg Complex.re hk
  norm_num [Complex.div_re, Complex.normSq] at h
  have h3 : ((3 * k : ℤ) : ℝ) = 2 := by push_cast; linarith
  have : 3 * k = 2 := by exact_mod_cast h3
  omega

/-- `Y_{2/3} = (-J_{2/3}/2 - J_{-2/3})/(√3/2)`. -/
theorem besselY_two_thirds_eq (z : ℂ) :
    DLMF.Bessel.besselY (2 / 3) z =
      (Complex.besselJ (2 / 3) z * (-1 / 2) - Complex.besselJ (-2 / 3) z) /
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  rw [DLMF.Bessel.besselY_eq_of_not_int two_thirds_ne_int, DLMF.Bessel.besselD]
  have hc : Complex.cos (2 / 3 * π) = -1 / 2 := by
    rw [mul_comm]; exact cos_pi_mul_two_thirds
  have hs : Complex.sin (2 / 3 * π) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [mul_comm]; exact sin_pi_mul_two_thirds
  rw [hc, hs, show (-(2 / 3 : ℂ)) = -2 / 3 by ring]

/-- For `x < 0`, `|x|^{-1/2} N²(x) = (ζ/2)(J_{2/3}²(ζ) + Y_{2/3}²(ζ))` with
`ζ = (2/3)|x|^{3/2}` (DLMF 9.8.10). -/
@[dlmf 9.8.E10]
theorem airyDerivModulus_bessel {x : ℝ} (hx : x < 0) :
    ((|x| ^ (-1 / 2 : ℝ) * airyDerivModulus x ^ 2 : ℝ) : ℂ) =
      airyZeta |x| / 2 * (Complex.besselJ (2 / 3) (airyZeta |x|) ^ 2 +
        DLMF.Bessel.besselY (2 / 3) (airyZeta |x|) ^ 2) := by
  set y := |x| with hy
  have hy0 : 0 < y := abs_pos.mpr hx.ne
  have hxy : x = -y := by rw [hy, abs_of_neg hx]; ring
  have hA := airyAiDeriv_neg_eq_besselJ_real hy0
  have hB := airyBiDeriv_neg_eq_besselJ_real hy0
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyAiDeriv_ofReal_eq] at hA
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyBiDeriv_ofReal_eq] at hB
  rw [besselY_two_thirds_eq, airyDerivModulus_sq]
  have hz : airyZeta y = 2 / 3 * (Real.sqrt y * y) := by
    rw [airyZeta_eq hy0.le, show Real.sqrt y ^ 3 = Real.sqrt y * (Real.sqrt y * Real.sqrt y) by
      ring, Real.mul_self_sqrt hy0.le]
  have hsq : y ^ (-1 / 2 : ℝ) = (Real.sqrt y)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hy0.le, Real.sqrt_eq_rpow]
  have hs3' : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_three
  have hsy' : ((Real.sqrt y : ℝ) : ℂ) * ((Real.sqrt y : ℝ) : ℂ) = y := by
    exact_mod_cast Real.mul_self_sqrt hy0.le
  have hr0 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hry : ((Real.sqrt y : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hy0).ne'
  push_cast
  rw [hsq, hA, hB]
  generalize Complex.besselJ (2 / 3) (airyZeta y) = a
  generalize Complex.besselJ (-2 / 3) (airyZeta y) = b
  rw [hz]
  push_cast
  rw [← hsy']
  field_simp
  linear_combination (-2 * a * b - 2 * a ^ 2 + b ^ 2) * hs3'

/-- For `x < 0`, `φ(x) = π/3 + arctan(Y_{2/3}(ζ)/J_{2/3}(ζ))` modulo `π`, with
`ζ = (2/3)|x|^{3/2}` (DLMF 9.8.12). -/
@[dlmf 9.8.E12]
theorem airyDerivPhase_bessel_atan {x : ℝ} (hx : x < 0)
    (hJ : (Complex.besselJ (2 / 3) (airyZeta |x|)).re ≠ 0) :
    ∃ k : ℤ, airyDerivPhase x = 1 * π / 3 +
      Real.arctan ((DLMF.Bessel.besselY (2 / 3) (airyZeta |x|)).re /
        (Complex.besselJ (2 / 3) (airyZeta |x|)).re) + k * π := by
  set y := |x| with hy
  have hy0 : 0 < y := abs_pos.mpr hx.ne
  have hxy : x = -y := by rw [hy, abs_of_neg hx]; ring
  have hA := airyAiDeriv_neg_eq_besselJ_real hy0
  have hB := airyBiDeriv_neg_eq_besselJ_real hy0
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyAiDeriv_ofReal_eq] at hA
  rw [show (-(y : ℂ)) = ((-y : ℝ) : ℂ) by push_cast; ring, ← hxy, airyBiDeriv_ofReal_eq] at hB
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hYr : (DLMF.Bessel.besselY (2 / 3) (airyZeta y)).re =
      -((Complex.besselJ (2 / 3) (airyZeta y)).re + 2 *
          (Complex.besselJ (-2 / 3) (airyZeta y)).re) /
        Real.sqrt 3 := by
    rw [besselY_two_thirds_eq, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.mul_re]
    norm_num
    field_simp
    ring
  have hAr := congrArg Complex.re hA
  have hBr := congrArg Complex.re hB
  rw [show ((y : ℂ) / 3) = ((y / 3 : ℝ) : ℂ) by push_cast; ring] at hAr
  rw [show ((y : ℂ) / (Real.sqrt 3 : ℂ)) = ((y / Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring] at hBr
  simp only [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re] at hAr hBr
  rw [hYr]
  generalize (Complex.besselJ (2 / 3) (airyZeta y)).re = J at *
  generalize (Complex.besselJ (-2 / 3) (airyZeta y)).re = K at *
  have hM := airyDerivModulus_pos x
  have h33 := Real.mul_self_sqrt zero_le_three
  have hc : airyDerivModulus x * Real.cos (airyDerivPhase x - 1 * π / 3) = y * J / Real.sqrt 3 := by
    rw [one_mul, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, mul_add, ← mul_assoc,
      ← mul_assoc, ← DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos,
          ← DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin, hAr, hBr]
    field_simp
    linear_combination (J - K) * h33
  have hs : airyDerivModulus x * Real.sin (airyDerivPhase x - 1 * π / 3) =
      y * (-(J + 2 * K) / Real.sqrt 3) / Real.sqrt 3 := by
    rw [one_mul, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, mul_sub, ← mul_assoc,
      ← mul_assoc, ← DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos,
          ← DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin, hAr, hBr]
    field_simp
    linear_combination (-2 * J - 4 * K) * h33
  exact ModulusPhase.eq_add_arctan (c := y / Real.sqrt 3) hM (div_ne_zero hy0.ne' hs3) hJ
    (by rw [hc]; ring) (by rw [hs]; ring)

/-- Wronskian in modulus–phase form: `M N sin(θ - φ) = 1/π` (DLMF 9.8.13). -/
@[dlmf 9.8.E13]
theorem airy_modulus_phase_wronskian {x : ℝ} :
    airyModulus x * airyDerivModulus x * Real.sin (airyPhase x - airyDerivPhase x) = 1 / π :=
  airy_modulus_phase_wronskian' x

/-- `M² θ' = -1/π`, `N² φ' = x/π` and `N N' = x M M'` (DLMF 9.8.14). -/
@[dlmf 9.8.E14]
theorem airy_modulus_phase_derivatives {x : ℝ} :
    airyModulus x ^ 2 * deriv airyPhase x = -1 / π ∧
      airyDerivModulus x ^ 2 * deriv airyDerivPhase x = x / π ∧
      airyDerivModulus x * deriv airyDerivModulus x = x * airyModulus x * deriv airyModulus x := by
  have hM := (airyModulus_pos x).ne'
  have hN := (airyDerivModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  rw [deriv_airyPhase, deriv_airyDerivPhase, deriv_airyDerivModulus, deriv_airyModulus]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- `N² = M'² + M² θ'² = M'² + 1/(π² M²)` (DLMF 9.8.15). -/
@[dlmf 9.8.E15]
theorem airy_derivModulus_identity {x : ℝ} :
    airyDerivModulus x ^ 2 = deriv airyModulus x ^ 2 + airyModulus x ^ 2 * deriv airyPhase x ^ 2 ∧
      airyDerivModulus x ^ 2 = deriv airyModulus x ^ 2 + 1 / (π ^ 2 * airyModulus x ^ 2) := by
  have hM := (airyModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hL := airy_lagrange x
  rw [deriv_airyPhase, deriv_airyModulus]
  simp only
  rw [div_pow, ← airyModulus_sq, ← airyDerivModulus_sq] at *
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination hL
  · field_simp
    linear_combination hL

/-- `x² M² = N'² + N² φ'² = N'² + x²/(π² N²)` (DLMF 9.8.16). -/
@[dlmf 9.8.E16]
theorem airy_modulus_identity {x : ℝ} :
    x ^ 2 * airyModulus x ^ 2 = deriv airyDerivModulus x ^ 2 + airyDerivModulus x ^ 2 *
        deriv airyDerivPhase x ^ 2 ∧
      x ^ 2 * airyModulus x ^ 2 = deriv airyDerivModulus x ^ 2 + x ^ 2 /
          (π ^ 2 * airyDerivModulus x ^ 2) := by
  have hN := (airyDerivModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hL := airy_lagrange x
  rw [deriv_airyDerivPhase, deriv_airyDerivModulus]
  simp only
  rw [div_pow, ← airyModulus_sq, ← airyDerivModulus_sq] at *
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination x ^ 2 * hL
  · field_simp
    linear_combination x ^ 2 * hL

/-- `tan(θ - φ) = 1/(π M M') = -M θ'/M'` (DLMF 9.8.17). -/
@[dlmf 9.8.E17]
theorem airy_phase_difference_tan {x : ℝ} :
    Real.tan (airyPhase x - airyDerivPhase x) = 1 / (π * airyModulus x * deriv airyModulus x) ∧
      Real.tan (airyPhase x - airyDerivPhase x) = -airyModulus x * deriv airyPhase x /
          deriv airyModulus x := by
  have hM := (airyModulus_pos x).ne'
  have hN := (airyDerivModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hs := airy_modulus_phase_wronskian' x
  have hc := airy_modulus_phase_cos x
  rw [deriv_airyPhase, deriv_airyModulus, Real.tan_eq_sin_div_cos]
  simp only
  set S := DLMF.Airy.Real.airyAi x * DLMF.Airy.Real.airyAiDeriv x + DLMF.Airy.Real.airyBi x *
      DLMF.Airy.Real.airyBiDeriv x
  have hsin : Real.sin (airyPhase x - airyDerivPhase x) =
      1 / (π * (airyModulus x * airyDerivModulus x)) := by
    rw [eq_div_iff (mul_ne_zero hπ (mul_ne_zero hM hN)),
      show Real.sin (airyPhase x - airyDerivPhase x) * (π * (airyModulus x * airyDerivModulus x)) =
        (airyModulus x * airyDerivModulus x *
            Real.sin (airyPhase x - airyDerivPhase x)) * π by ring,
      hs, one_div, inv_mul_cancel₀ hπ]
  have hcos : Real.cos (airyPhase x - airyDerivPhase x) = S /
      (airyModulus x * airyDerivModulus x) := by
    rw [eq_div_iff (mul_ne_zero hM hN), ← hc]; ring
  rw [hsin, hcos]
  by_cases hS : S = 0
  · simp [hS]
  · constructor <;> field_simp

/-- The modulus satisfies `M'' = x M + 1/(π² M³)`, and `M²` satisfies
`w''' - 4x w' - 2w = 0` (DLMF 9.8.18). -/
@[dlmf 9.8.E18]
theorem airy_modulus_ode {x : ℝ} :
    deriv (deriv airyModulus) x = x * airyModulus x + 1 / (π ^ 2 * airyModulus x ^ 3) ∧
      iteratedDeriv 3 (fun t => airyModulus t ^ 2) x -
        4 * x * deriv (fun t => airyModulus t ^ 2) x - 2 * airyModulus x ^ 2 = 0 := by
  constructor
  · rw [deriv_airyModulus]
    have hM := (airyModulus_pos x).ne'
    have h : HasDerivAt (fun t => (DLMF.Airy.Real.airyAi t * DLMF.Airy.Real.airyAiDeriv t +
        DLMF.Airy.Real.airyBi t * DLMF.Airy.Real.airyBiDeriv t) / airyModulus t) _ x :=
      (hasDerivAt_airyCross x).div (hasDerivAt_airyModulus x) hM
    rw [h.deriv]
    have hπ := Real.pi_ne_zero
    have hL := airy_lagrange x
    have hM2 := airyModulus_sq x
    field_simp
    linear_combination hL +
        ((DLMF.Airy.Real.airyAiDeriv x ^ 2 + DLMF.Airy.Real.airyBiDeriv x ^ 2) * π ^ 2 -
      x * airyModulus x ^ 2 * π ^ 2) * hM2
  · have d1 : deriv (fun t => airyModulus t ^ 2) = fun t =>
        2 * (DLMF.Airy.Real.airyAi t * DLMF.Airy.Real.airyAiDeriv t + DLMF.Airy.Real.airyBi t *
            DLMF.Airy.Real.airyBiDeriv t) := by
      rw [airyModulus_sq_fun]
      funext t
      exact (((DLMF.Airy.Real.hasDerivAt_airyAi t).pow 2).add
          ((DLMF.Airy.Real.hasDerivAt_airyBi t).pow 2)).deriv.trans
        (by simp; ring)
    have d2 : deriv (fun t => 2 * (DLMF.Airy.Real.airyAi t * DLMF.Airy.Real.airyAiDeriv t +
        DLMF.Airy.Real.airyBi t * DLMF.Airy.Real.airyBiDeriv t)) = fun t => 2 *
            (DLMF.Airy.Real.airyAiDeriv t ^ 2 +
          DLMF.Airy.Real.airyBiDeriv t ^ 2 + t *
              (DLMF.Airy.Real.airyAi t ^ 2 + DLMF.Airy.Real.airyBi t ^ 2)) :=
      funext fun t => ((hasDerivAt_airyCross t).const_mul 2).deriv
    have d3 : HasDerivAt
        (fun t => 2 * (DLMF.Airy.Real.airyAiDeriv t ^ 2 + DLMF.Airy.Real.airyBiDeriv t ^ 2 +
          t * (DLMF.Airy.Real.airyAi t ^ 2 + DLMF.Airy.Real.airyBi t ^ 2)))
        (2 * (2 * DLMF.Airy.Real.airyAiDeriv x * (x * DLMF.Airy.Real.airyAi x) + 2 *
            DLMF.Airy.Real.airyBiDeriv x *
            (x * DLMF.Airy.Real.airyBi x) +
          ((DLMF.Airy.Real.airyAi x ^ 2 + DLMF.Airy.Real.airyBi x ^ 2) + x *
              (2 * (DLMF.Airy.Real.airyAi x * DLMF.Airy.Real.airyAiDeriv x +
            DLMF.Airy.Real.airyBi x * DLMF.Airy.Real.airyBiDeriv x))))) x := by
      have h := (((((DLMF.Airy.Real.hasDerivAt_airyAiDeriv x).pow 2).add
        ((DLMF.Airy.Real.hasDerivAt_airyBiDeriv x).pow 2)).add ((hasDerivAt_id x).mul
          (((DLMF.Airy.Real.hasDerivAt_airyAi x).pow 2).add
              ((DLMF.Airy.Real.hasDerivAt_airyBi x).pow 2)))).const_mul 2)
      exact h.congr_deriv (by simp only [Pi.add_apply, Pi.pow_apply, id]; push_cast; ring)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [d1, d2, d3.deriv, airyModulus_sq]
    ring

/-- The phase satisfies `θ'² + θ'''/(2θ') - (3/4)(θ''/θ')² = -x` (DLMF 9.8.19). -/
@[dlmf 9.8.E19]
theorem airy_phase_ode {x : ℝ} :
    deriv airyPhase x ^ 2 + iteratedDeriv 3 airyPhase x / (2 * deriv airyPhase x) -
      3 / 4 * (iteratedDeriv 2 airyPhase x / deriv airyPhase x) ^ 2 = -x := by
  set p : ℝ → ℝ := fun t => DLMF.Airy.Real.airyAi t ^ 2 + DLMF.Airy.Real.airyBi t ^ 2 with hp
  set S : ℝ → ℝ := fun t => DLMF.Airy.Real.airyAi t * DLMF.Airy.Real.airyAiDeriv t +
      DLMF.Airy.Real.airyBi t * DLMF.Airy.Real.airyBiDeriv t
    with hS
  have hp' : ∀ t, HasDerivAt p (2 * S t) t := fun t =>
    (((DLMF.Airy.Real.hasDerivAt_airyAi t).pow 2).add
        ((DLMF.Airy.Real.hasDerivAt_airyBi t).pow 2)).congr_deriv
      (by simp only [hS]; push_cast; ring)
  have hS' : ∀ t, HasDerivAt S
      (DLMF.Airy.Real.airyAiDeriv t ^ 2 + DLMF.Airy.Real.airyBiDeriv t ^ 2 + t * p t) t :=
    hasDerivAt_airyCross
  have hpos : ∀ t, π * p t ≠ 0 := fun t => by
    have := airyModulusSq_pos t; have := Real.pi_pos; simp only [hp]; positivity
  have d1 : deriv airyPhase = fun t => -(π * p t)⁻¹ := by
    rw [deriv_airyPhase]; funext t; rw [airyModulus_sq, one_div]
  have h2 : ∀ t, HasDerivAt (fun t => -(π * p t)⁻¹) (2 * π * S t / (π * p t) ^ 2) t := fun t =>
    (((hp' t).const_mul π).inv (hpos t)).neg.congr_deriv (by ring)
  have d2 : deriv (fun t => -(π * p t)⁻¹) = fun t => 2 * π * S t / (π * p t) ^ 2 :=
    funext fun t => (h2 t).deriv
  have h3 := (((hS' x).const_mul (2 * π)).div (((hp' x).const_mul π).pow 2)
    (pow_ne_zero 2 (hpos x)))
  have h3' : HasDerivAt (fun t => 2 * π * S t / (π * p t) ^ 2) _ x := h3
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [d1, d2, h3'.deriv]
  have hL := airy_lagrange x
  have hπ := Real.pi_ne_zero
  have hp0 := airyModulusSq_pos x
  simp only [hp, hS, Pi.pow_apply] at hL ⊢
  generalize DLMF.Airy.Real.airyAi x = a at *
  generalize DLMF.Airy.Real.airyBi x = b at *
  generalize DLMF.Airy.Real.airyAiDeriv x = a' at *
  generalize DLMF.Airy.Real.airyBiDeriv x = b' at *
  push_cast
  field_simp
  linear_combination (-4 : ℝ) * hL

end DLMF.Airy
end
