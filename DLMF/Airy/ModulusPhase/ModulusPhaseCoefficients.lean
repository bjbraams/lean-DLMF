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
import DLMF.Bessel.Basic.SecondKind
import DLMF.Airy.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Coefficients and complex form of the Airy modulus–phase representation

The coefficients of the modulus and phase expansions at `-∞`, the complex form
`Bi + i Ai = M e^{iθ}` of the representation, and the modulus–phase forms of the Airy functions
and their derivatives on the negative axis (DLMF 9.8.1–9.8.6).

## Main definitions

* `airyModulusCoeff`, `airyDerivModulusCoeff`, `airyPhaseCoeff`, `airyDerivPhaseCoeff`,
  `airyReciprocalCoeff`: coefficients of the expansions at `-∞`.
* `airyModulusSum`, `airyPhaseSum`: truncated expansions.

## Main results

* `airyBi_add_I_airyAi`, `airyBiDeriv_add_I_airyAiDeriv`: the complex forms of the
  modulus–phase representations on the whole real axis.
* `tendsto_airyPhase_atBot`, `tendsto_airyDerivPhase_atBot`: the phases tend to `+∞` at `-∞`.
* `DLMF.Airy.Real.airyAi_modulus_phase`, `DLMF.Airy.Real.airyBi_modulus_phase`,
  `DLMF.Airy.Real.airyAiDeriv_modulus_phase`, `DLMF.Airy.Real.airyBiDeriv_modulus_phase`: DLMF
  9.8.1, 9.8.2, 9.8.5, 9.8.6.
* `airyPhase_atan_branch`: DLMF 9.8.4.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics

open scoped Real Topology

namespace DLMF.Airy

/-- Coefficients of M² at negative infinity. -/
@[expose]
def airyModulusCoeff (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (3 * k), (2 * (j : ℝ) + 1)) / (k.factorial * 96 ^ k)

/-- The defining equation of `airyModulusCoeff`. -/
theorem airyModulusCoeff_def (k : ℕ) :
    airyModulusCoeff k = (∏ j ∈ Finset.range (3 * k), (2 * (j : ℝ) + 1)) / (k.factorial * 96 ^ k) :=
  rfl

/-- Coefficients of N² at negative infinity. -/
@[expose]
def airyDerivModulusCoeff (k : ℕ) : ℝ :=
  airyModulusCoeff k * (1 + 6 * (k : ℝ)) / (1 - 6 * (k : ℝ))

/-- The defining equation of `airyDerivModulusCoeff`. -/
theorem airyDerivModulusCoeff_def (k : ℕ) :
    airyDerivModulusCoeff k = airyModulusCoeff k * (1 + 6 * (k : ℝ)) / (1 - 6 * (k : ℝ)) := rfl

/-- Formal reciprocal coefficients, with unit constant term. -/
@[expose]
def airyReciprocalCoeff (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -∑ j ∈ Finset.range (n + 1), c (j + 1) * airyReciprocalCoeff c (n - j)
termination_by n => n
/-- The all-order θ expansion coefficients, obtained by integrating 1/M². -/
@[expose]
def airyPhaseCoeff (k : ℕ) : ℝ := airyReciprocalCoeff airyModulusCoeff k / (1 - 2 * (k : ℝ))

/-- The defining equation of `airyPhaseCoeff`. -/
theorem airyPhaseCoeff_def (k : ℕ) :
    airyPhaseCoeff k = airyReciprocalCoeff airyModulusCoeff k / (1 - 2 * (k : ℝ)) := rfl

/-- The all-order φ expansion coefficients, obtained by integrating x/N². -/
@[expose]
def airyDerivPhaseCoeff (k : ℕ) : ℝ := airyReciprocalCoeff airyDerivModulusCoeff k /
    (1 - 2 * (k : ℝ))

/-- The defining equation of `airyDerivPhaseCoeff`. -/
theorem airyDerivPhaseCoeff_def (k : ℕ) :
    airyDerivPhaseCoeff k = airyReciprocalCoeff airyDerivModulusCoeff k / (1 - 2 * (k : ℝ)) := rfl

/-- Modulus-square truncation, before its algebraic prefactor. -/
@[expose]
def airyModulusSum (derivative : Bool) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (if derivative then airyDerivModulusCoeff k else airyModulusCoeff k) *
      x ^ (-(3 * k : ℤ))
/-- Phase truncation, before its leading algebraic prefactor. -/
@[expose]
def airyPhaseSum (derivative : Bool) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (if derivative then airyDerivPhaseCoeff k else airyPhaseCoeff k) *
      x ^ (-(3 * k : ℤ))

/-! ### Real-axis calculus for `Ai`, `Bi` -/

/-! ### The complex form of the modulus–phase representation -/

/-- `Bi(0) = √3 Ai(0)`. -/
theorem Real.airyBi_zero_eq : DLMF.Airy.Real.airyBi 0 = Real.sqrt 3 * DLMF.Airy.Real.airyAi 0 := by
  have hA := airyAi_zero
  have hB := airyBi_zero
  rw [Gamma_two_thirds_eq] at hA hB
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_div] at hA hB
  simp only [DLMF.Airy.Real.airyAi, DLMF.Airy.Real.airyBi, Complex.ofReal_zero, hA, hB,
      Complex.ofReal_re]
  have h : (3 : ℝ) ^ (2 / 3 : ℝ) = Real.sqrt 3 * 3 ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
  rw [h]
  have : 0 < (3 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have : 0 < Real.sqrt 3 := by positivity
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  field_simp

/-- `Ai(0) > 0`. -/
theorem Real.airyAi_zero_pos : 0 < DLMF.Airy.Real.airyAi 0 := by
  obtain ⟨r, hr, he⟩ := airyAi_ofReal_pos (le_refl 0)
  rw [Complex.ofReal_zero] at he
  simp [DLMF.Airy.Real.airyAi, he, hr]

/-- The complex combination `Bi + i Ai` on the real axis. -/
theorem hasDerivAt_airyBiAiComplex (t : ℝ) :
    HasDerivAt (fun s : ℝ => (DLMF.Airy.Real.airyBi s : ℂ) + I * DLMF.Airy.Real.airyAi s)
      ((DLMF.Airy.Real.airyBiDeriv t : ℂ) + I * DLMF.Airy.Real.airyAiDeriv t) t :=
  (DLMF.Airy.Real.hasDerivAt_airyBi t).ofReal_comp.add
      ((DLMF.Airy.Real.hasDerivAt_airyAi t).ofReal_comp.const_mul I)

/-- `Bi + i Ai = M e^{iθ}` on the whole real axis (DLMF 9.8.1–9.8.2 in complex form). -/
theorem airyBi_add_I_airyAi (x : ℝ) :
    (DLMF.Airy.Real.airyBi x : ℂ) + I * DLMF.Airy.Real.airyAi x = airyModulus x *
        exp (I * airyPhase x) := by
  set g : ℝ → ℂ := fun s => ((DLMF.Airy.Real.airyBi s : ℂ) + I * DLMF.Airy.Real.airyAi s) *
    exp (-(I * airyPhase s)) / airyModulus s with hg
  have hd : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hE : HasDerivAt (fun s : ℝ => exp (-(I * airyPhase s)))
        (exp (-(I * airyPhase t)) * (-(I * ((-(1 / (π * airyModulus t ^ 2)) : ℝ) : ℂ)))) t :=
      (((hasDerivAt_airyPhase t).ofReal_comp.const_mul I).neg).cexp
    have hM := (hasDerivAt_airyModulus t).ofReal_comp
    have hM0 : (airyModulus t : ℂ) ≠ 0 := by exact_mod_cast (airyModulus_pos t).ne'
    have h := ((hasDerivAt_airyBiAiComplex t).mul hE).div hM hM0
    refine h.congr_deriv ?_
    have hW := wronskian_airyReal t
    have hM2 := airyModulus_sq t
    have hMr := (airyModulus_pos t).ne'
    have hπ := Real.pi_ne_zero
    simp only [Pi.mul_apply]
    rw [div_eq_zero_iff]; left
    generalize exp (-(I * airyPhase t)) = e
    push_cast
    generalize DLMF.Airy.Real.airyAi t = a at *
    generalize DLMF.Airy.Real.airyBi t = b at *
    generalize DLMF.Airy.Real.airyAiDeriv t = a' at *
    generalize DLMF.Airy.Real.airyBiDeriv t = b' at *
    generalize airyModulus t = m at *
    have hW' : ((a : ℂ) * b' - a' * b) * π = 1 := by
      have : (a * b' - a' * b) * π = 1 := by rw [hW]; field_simp
      exact_mod_cast this
    have hM2' : (m : ℂ) ^ 2 = a ^ 2 + b ^ 2 := by exact_mod_cast hM2
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ
    field_simp
    linear_combination (e * a - e * I * b) * hW' + (e * π * (b' + I * a')) * hM2' + (e * a) * I_sq
  have hconst : g x = g 0 := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  have hg0 : g 0 = 1 := by
    have hθ0 : airyPhase 0 = π / 6 := by simp [airyPhase]
    simp only [hg, hθ0]
    rw [DLMF.Airy.Real.airyBi_zero_eq, show -(I * ((π / 6 : ℝ) : ℂ)) = -(π * I / 6) by
        push_cast; ring,
      exp_neg_pi_I_div_six]
    have hM0 : airyModulus 0 = 2 * DLMF.Airy.Real.airyAi 0 := by
      rw [airyModulus, DLMF.Airy.Real.airyBi_zero_eq, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [show DLMF.Airy.Real.airyAi 0 ^ 2 + 3 * DLMF.Airy.Real.airyAi 0 ^ 2 =
          (2 * DLMF.Airy.Real.airyAi 0) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith [DLMF.Airy.Real.airyAi_zero_pos])
    rw [hM0]
    have h0 : (DLMF.Airy.Real.airyAi 0 : ℂ) ≠ 0 := by
        exact_mod_cast DLMF.Airy.Real.airyAi_zero_pos.ne'
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := sqrt_three_sq
    push_cast
    field_simp
    linear_combination h3 - I_sq
  have hMx : (airyModulus x : ℂ) ≠ 0 := by exact_mod_cast (airyModulus_pos x).ne'
  rw [hg0] at hconst
  simp only [hg] at hconst
  rw [div_eq_one_iff_eq hMx] at hconst
  rw [← hconst, mul_assoc, ← exp_add]
  simp

/-- `Γ(1/3)` is real. -/
theorem Gamma_one_third_eq : Complex.Gamma (1 / 3) = ((Real.Gamma (1 / 3) : ℝ) : ℂ) := by
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]

/-- `Bi'(0) = -√3 Ai'(0)`. -/
theorem Real.airyBiDeriv_zero_eq : DLMF.Airy.Real.airyBiDeriv 0 =
    -(Real.sqrt 3 * DLMF.Airy.Real.airyAiDeriv 0) := by
  have hA := airyAiDeriv_zero
  have hB := airyBiDeriv_zero
  rw [Gamma_one_third_eq] at hA hB
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_neg] at hA hB
  simp only [DLMF.Airy.Real.airyAiDeriv, DLMF.Airy.Real.airyBiDeriv, Complex.ofReal_zero, hA, hB,
      Complex.ofReal_re]
  have h : (3 : ℝ) ^ (1 / 6 : ℝ) * 3 ^ (1 / 3 : ℝ) = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
  rw [← h]
  have : 0 < (3 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have : 0 < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  field_simp

/-- `Ai'(0) < 0`. -/
theorem Real.airyAiDeriv_zero_lt : DLMF.Airy.Real.airyAiDeriv 0 < 0 := by
  have h := airyAiDeriv_zero
  rw [Gamma_one_third_eq] at h
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_neg] at h
  simp only [DLMF.Airy.Real.airyAiDeriv, Complex.ofReal_zero, h, Complex.ofReal_re]
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have : 0 < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- `Bi' + i Ai' = N e^{iφ}` on the whole real axis (DLMF 9.8.5–9.8.6 in complex form). -/
theorem airyBiDeriv_add_I_airyAiDeriv (x : ℝ) :
    (DLMF.Airy.Real.airyBiDeriv x : ℂ) + I * DLMF.Airy.Real.airyAiDeriv x =
      airyDerivModulus x * exp (I * airyDerivPhase x) := by
  set g : ℝ → ℂ := fun s =>
      ((DLMF.Airy.Real.airyBiDeriv s : ℂ) + I * DLMF.Airy.Real.airyAiDeriv s) *
    exp (-(I * airyDerivPhase s)) / airyDerivModulus s with hg
  have hd : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hE : HasDerivAt (fun s : ℝ => exp (-(I * airyDerivPhase s)))
        (exp (-(I * airyDerivPhase t)) * (-(I * ((t / (π * airyDerivModulus t ^ 2) : ℝ) : ℂ)))) t :=
      (((hasDerivAt_airyDerivPhase t).ofReal_comp.const_mul I).neg).cexp
    have hM := (hasDerivAt_airyDerivModulus t).ofReal_comp
    have hM0 : (airyDerivModulus t : ℂ) ≠ 0 := by exact_mod_cast (airyDerivModulus_pos t).ne'
    have hF : HasDerivAt
        (fun s : ℝ => (DLMF.Airy.Real.airyBiDeriv s : ℂ) + I * DLMF.Airy.Real.airyAiDeriv s)
        (((t * DLMF.Airy.Real.airyBi t : ℝ) : ℂ) + I * ((t * DLMF.Airy.Real.airyAi t : ℝ) : ℂ)) t :=
      (DLMF.Airy.Real.hasDerivAt_airyBiDeriv t).ofReal_comp.add
        ((DLMF.Airy.Real.hasDerivAt_airyAiDeriv t).ofReal_comp.const_mul I)
    have h := (hF.mul hE).div hM hM0
    refine h.congr_deriv ?_
    have hW := wronskian_airyReal t
    have hM2 := airyDerivModulus_sq t
    have hMr := (airyDerivModulus_pos t).ne'
    have hπ := Real.pi_ne_zero
    simp only [Pi.mul_apply]
    rw [div_eq_zero_iff]; left
    generalize exp (-(I * airyDerivPhase t)) = e
    push_cast
    generalize DLMF.Airy.Real.airyAi t = a at *
    generalize DLMF.Airy.Real.airyBi t = b at *
    generalize DLMF.Airy.Real.airyAiDeriv t = a' at *
    generalize DLMF.Airy.Real.airyBiDeriv t = b' at *
    generalize airyDerivModulus t = m at *
    have hW' : ((a : ℂ) * b' - a' * b) * π = 1 := by
      have : (a * b' - a' * b) * π = 1 := by rw [hW]; field_simp
      exact_mod_cast this
    have hM2' : (m : ℂ) ^ 2 = a' ^ 2 + b' ^ 2 := by exact_mod_cast hM2
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ
    have key : ((t : ℂ) * b + I * (t * a)) * m ^ 2 - I * t * (b' + I * a') / π -
        t * (b' + I * a') * (a * a' + b * b') = 0 := by
      field_simp
      linear_combination (t : ℂ) * π * (b + I * a) * hM2' + t * (I * b' - a') * hW' -
        t * a' * I_sq
    linear_combination (norm := skip) (e / m) * key
    field_simp
    ring
  have hconst : g x = g 0 := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  have hg0 : g 0 = 1 := by
    have hφ0 : airyDerivPhase 0 = -π / 6 := by simp [airyDerivPhase]
    simp only [hg, hφ0]
    rw [DLMF.Airy.Real.airyBiDeriv_zero_eq, show -(I * ((-π / 6 : ℝ) : ℂ)) = π * I / 6 by
        push_cast; ring,
      exp_pi_I_div_six]
    have hM0 : airyDerivModulus 0 = -(2 * DLMF.Airy.Real.airyAiDeriv 0) := by
      rw [airyDerivModulus, DLMF.Airy.Real.airyBiDeriv_zero_eq, neg_sq, mul_pow,
          Real.sq_sqrt (by norm_num)]
      rw [show DLMF.Airy.Real.airyAiDeriv 0 ^ 2 + 3 * DLMF.Airy.Real.airyAiDeriv 0 ^ 2 =
        (-(2 * DLMF.Airy.Real.airyAiDeriv 0)) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith [DLMF.Airy.Real.airyAiDeriv_zero_lt])
    rw [hM0]
    have h0 : (DLMF.Airy.Real.airyAiDeriv 0 : ℂ) ≠ 0 := by
        exact_mod_cast DLMF.Airy.Real.airyAiDeriv_zero_lt.ne
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := sqrt_three_sq
    push_cast
    field_simp
    linear_combination h3 - I_sq
  have hMx : (airyDerivModulus x : ℂ) ≠ 0 := by exact_mod_cast (airyDerivModulus_pos x).ne'
  rw [hg0] at hconst
  simp only [hg] at hconst
  rw [div_eq_one_iff_eq hMx] at hconst
  rw [← hconst, mul_assoc, ← exp_add]
  simp

/-- `Ai = M sin θ` on the whole real axis. -/
theorem Real.airyAi_eq_modulus_sin (x : ℝ) : DLMF.Airy.Real.airyAi x = airyModulus x *
    Real.sin (airyPhase x) := by
  have h := congrArg Complex.im (airyBi_add_I_airyAi x)
  rw [show I * (airyPhase x : ℂ) = (airyPhase x : ℂ) * I by ring, exp_mul_I,
] at h
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h

/-- `Bi = M cos θ` on the whole real axis. -/
theorem Real.airyBi_eq_modulus_cos (x : ℝ) : DLMF.Airy.Real.airyBi x = airyModulus x *
    Real.cos (airyPhase x) := by
  have h := congrArg Complex.re (airyBi_add_I_airyAi x)
  rw [show I * (airyPhase x : ℂ) = (airyPhase x : ℂ) * I by ring, exp_mul_I,
] at h
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h

/-- `Ai' = N sin φ` on the whole real axis. -/
theorem Real.airyAiDeriv_eq_modulus_sin (x : ℝ) :
    DLMF.Airy.Real.airyAiDeriv x = airyDerivModulus x * Real.sin (airyDerivPhase x) := by
  have h := congrArg Complex.im (airyBiDeriv_add_I_airyAiDeriv x)
  rw [show I * (airyDerivPhase x : ℂ) = (airyDerivPhase x : ℂ) * I by ring, exp_mul_I,
] at h
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h

/-- `Bi' = N cos φ` on the whole real axis. -/
theorem Real.airyBiDeriv_eq_modulus_cos (x : ℝ) :
    DLMF.Airy.Real.airyBiDeriv x = airyDerivModulus x * Real.cos (airyDerivPhase x) := by
  have h := congrArg Complex.re (airyBiDeriv_add_I_airyAiDeriv x)
  rw [show I * (airyDerivPhase x : ℂ) = (airyDerivPhase x : ℂ) * I by ring, exp_mul_I,
] at h
  simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h

/-- A real number differs from the arctangent of its tangent by a multiple of `π`,
when its cosine does not vanish. -/
theorem exists_int_eq_arctan_tan {t : ℝ} (h : Real.cos t ≠ 0) :
    ∃ k : ℤ, t = Real.arctan (Real.tan t) + k * π := by
  set k : ℤ := ⌊t / π + 1 / 2⌋ with hk
  have hπ := Real.pi_pos
  have h1 := Int.floor_le (t / π + 1 / 2)
  have h2 := Int.lt_floor_add_one (t / π + 1 / 2)
  rw [← hk] at h1 h2
  have hlo : -(π / 2) ≤ t - k * π := by
    have := mul_le_mul_of_nonneg_right h1 hπ.le
    rw [add_mul, div_mul_cancel₀ _ hπ.ne'] at this; linarith
  have hhi : t - k * π < π / 2 := by
    have := mul_lt_mul_of_pos_right h2 hπ
    rw [add_mul, add_mul, div_mul_cancel₀ _ hπ.ne'] at this; linarith
  have hne : -(π / 2) ≠ t - k * π := by
    intro he
    apply h
    have : t = -(π / 2) + k * π := by linarith
    rw [this, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  refine ⟨k, ?_⟩
  rw [show Real.tan t = Real.tan (t - k * π) from (Real.tan_periodic.sub_int_mul_eq k).symm,
    Real.arctan_tan (lt_of_le_of_ne hlo hne) hhi]
  ring

/-- `M N sin(θ - φ) = 1/π` on the whole real axis. -/
theorem airy_modulus_phase_wronskian' (x : ℝ) :
    airyModulus x * airyDerivModulus x * Real.sin (airyPhase x - airyDerivPhase x) = 1 / π := by
  rw [Real.sin_sub, ← wronskian_airyReal x, DLMF.Airy.Real.airyAi_eq_modulus_sin,
      DLMF.Airy.Real.airyBi_eq_modulus_cos,
    DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin, DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos]
  ring

/-- `M N cos(θ - φ) = Ai Ai' + Bi Bi'` on the whole real axis. -/
theorem airy_modulus_phase_cos (x : ℝ) :
    airyModulus x * airyDerivModulus x * Real.cos (airyPhase x - airyDerivPhase x) =
      DLMF.Airy.Real.airyAi x * DLMF.Airy.Real.airyAiDeriv x + DLMF.Airy.Real.airyBi x *
          DLMF.Airy.Real.airyBiDeriv x := by
  rw [Real.cos_sub, DLMF.Airy.Real.airyAi_eq_modulus_sin, DLMF.Airy.Real.airyBi_eq_modulus_cos,
    DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin, DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos]
  ring

/-- The energy `w'²/(-x) + w²` of a real solution of Airy's equation is monotone on `(-∞, 0)`. -/
theorem airy_energy_monotoneOn {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (t * f t) t) :
    MonotoneOn (fun t => f' t ^ 2 * (-t)⁻¹ + f t ^ 2) (Iio 0) := by
  have hd : ∀ t ∈ Iio (0 : ℝ), HasDerivAt (fun t => f' t ^ 2 * (-t)⁻¹ + f t ^ 2)
      (f' t ^ 2 * (t ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : -t ≠ 0 := by rw [mem_Iio] at ht; linarith
    have h := (((hf' t).pow 2).mul ((hasDerivAt_id t).neg.inv ht0)).add ((hf t).pow 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.inv_apply, Pi.neg_apply, id]
    have ht1 : t ≠ 0 := fun h => ht0 (by rw [h, neg_zero])
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Iio 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Iio] at ht
  rw [(hd t ht).deriv]
  positivity

/-- A uniform bound for `M²` on `(-∞, -1]`. -/
theorem exists_airyModulus_sq_le :
    ∃ C > 0, ∀ x ≤ -1, airyModulus x ^ 2 ≤ C ∧ airyDerivModulus x ^ 2 ≤ -x * C := by
  have hA := airy_energy_monotoneOn DLMF.Airy.Real.hasDerivAt_airyAi
      DLMF.Airy.Real.hasDerivAt_airyAiDeriv
  have hB := airy_energy_monotoneOn DLMF.Airy.Real.hasDerivAt_airyBi
      DLMF.Airy.Real.hasDerivAt_airyBiDeriv
  set C := (DLMF.Airy.Real.airyAiDeriv (-1) ^ 2 * (-(-1 : ℝ))⁻¹ + DLMF.Airy.Real.airyAi (-1) ^ 2) +
    (DLMF.Airy.Real.airyBiDeriv (-1) ^ 2 * (-(-1 : ℝ))⁻¹ + DLMF.Airy.Real.airyBi (-1) ^ 2) with hC
  have hC0 : 0 < C := by
    have := airyModulusSq_pos (-1)
    have e : (-(-1 : ℝ))⁻¹ = 1 := by norm_num
    rw [hC, e]
    nlinarith [sq_nonneg (DLMF.Airy.Real.airyAiDeriv (-1)),
        sq_nonneg (DLMF.Airy.Real.airyBiDeriv (-1))]
  refine ⟨C, hC0, fun x hx => ?_⟩
  have hx0 : x ∈ Iio (0 : ℝ) := by rw [mem_Iio]; linarith
  have h1 : (-1 : ℝ) ∈ Iio (0 : ℝ) := by norm_num
  have ha := hA hx0 h1 hx
  have hb := hB hx0 h1 hx
  simp only at ha hb
  have hpos : 0 < -x := by linarith
  have hi : 0 ≤ (-x)⁻¹ := by positivity
  have e1 : 0 ≤ DLMF.Airy.Real.airyAiDeriv x ^ 2 * (-x)⁻¹ := by positivity
  have e2 : 0 ≤ DLMF.Airy.Real.airyBiDeriv x ^ 2 * (-x)⁻¹ := by positivity
  constructor
  · rw [airyModulus_sq]; linarith
  · rw [airyDerivModulus_sq]
    have : DLMF.Airy.Real.airyAiDeriv x ^ 2 + DLMF.Airy.Real.airyBiDeriv x ^ 2 =
        -x * (DLMF.Airy.Real.airyAiDeriv x ^ 2 * (-x)⁻¹ +
            DLMF.Airy.Real.airyBiDeriv x ^ 2 * (-x)⁻¹) := by
      rw [← add_mul, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hpos.le
    nlinarith [sq_nonneg (DLMF.Airy.Real.airyAi x), sq_nonneg (DLMF.Airy.Real.airyBi x)]

/-- The phase `θ` tends to `+∞` at `-∞`. -/
theorem tendsto_airyPhase_atBot : Tendsto airyPhase atBot atTop := by
  obtain ⟨C, hC, hb⟩ := exists_airyModulus_sq_le
  have hπ := Real.pi_pos
  set h : ℝ → ℝ := fun x => airyPhase x + x / (π * C) with hh
  have hanti : AntitoneOn h (Iic (-1)) := by
    have hd : ∀ x, HasDerivAt h (-(1 / (π * airyModulus x ^ 2)) + 1 / (π * C)) x := fun x =>
      (hasDerivAt_airyPhase x).add ((hasDerivAt_id x).div_const _) |>.congr_deriv (by simp)
    refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic, mem_Iio] at hx
    rw [(hd x).deriv]
    have hM := airyModulus_pos x
    have := (hb x hx.le).1
    have : 1 / (π * C) ≤ 1 / (π * airyModulus x ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left this hπ.le)
    linarith
  have hlow : ∀ x ≤ -1, h (-1) - x / (π * C) ≤ airyPhase x := fun x hx => by
    have := hanti (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
    simp only [hh] at this ⊢; linarith
  refine tendsto_atTop_mono' atBot (eventually_le_atBot (-1) |>.mono fun x hx => hlow x hx) ?_
  refine tendsto_atTop_add_const_left _ _ ?_
  have : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have := this.atTop_div_const (show 0 < π * C by positivity)
  refine this.congr fun x => ?_
  ring

/-- The derivative phase `φ` tends to `+∞` at `-∞`. -/
theorem tendsto_airyDerivPhase_atBot : Tendsto airyDerivPhase atBot atTop := by
  obtain ⟨C, hC, hb⟩ := exists_airyModulus_sq_le
  have hπ := Real.pi_pos
  set h : ℝ → ℝ := fun x => airyDerivPhase x + x / (π * C) with hh
  have hanti : AntitoneOn h (Iic (-1)) := by
    have hd : ∀ x, HasDerivAt h (x / (π * airyDerivModulus x ^ 2) + 1 / (π * C)) x := fun x =>
      (hasDerivAt_airyDerivPhase x).add ((hasDerivAt_id x).div_const _) |>.congr_deriv
        (by simp)
    refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Iic, mem_Iio] at hx
    rw [(hd x).deriv]
    have hN := airyDerivModulus_pos x
    have h2 := (hb x hx.le).2
    have hx0 : 0 < -x := by linarith
    have : x / (π * airyDerivModulus x ^ 2) ≤ -(1 / (π * C)) := by
      rw [div_le_iff₀ (by positivity)]
      have : -(1 / (π * C)) * (π * airyDerivModulus x ^ 2) = -(airyDerivModulus x ^ 2 / C) := by
        field_simp
      rw [this, le_neg, div_le_iff₀ hC]
      linarith
    linarith
  have hlow : ∀ x ≤ -1, h (-1) - x / (π * C) ≤ airyDerivPhase x := fun x hx => by
    have := hanti (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
    simp only [hh] at this ⊢; linarith
  refine tendsto_atTop_mono' atBot (eventually_le_atBot (-1) |>.mono fun x hx => hlow x hx) ?_
  refine tendsto_atTop_add_const_left _ _ ?_
  have : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have := this.atTop_div_const (show 0 < π * C by positivity)
  refine this.congr fun x => ?_
  ring

/-- For `x ≤ 0`, `Ai(x) = M(x) sin θ(x)` (DLMF 9.8.1). -/
@[dlmf 9.8.E1]
theorem Real.airyAi_modulus_phase {x : ℝ} :
    DLMF.Airy.Real.airyAi x = airyModulus x * Real.sin (airyPhase x) :=
  DLMF.Airy.Real.airyAi_eq_modulus_sin x

/-- For `x ≤ 0`, `Bi(x) = M(x) cos θ(x)` (DLMF 9.8.2). -/
@[dlmf 9.8.E2]
theorem Real.airyBi_modulus_phase {x : ℝ} :
    DLMF.Airy.Real.airyBi x = airyModulus x * Real.cos (airyPhase x) :=
  DLMF.Airy.Real.airyBi_eq_modulus_cos x

/-- For `x ≤ 0`, `Ai'(x) = N(x) sin φ(x)` (DLMF 9.8.5). -/
@[dlmf 9.8.E5]
theorem Real.airyAiDeriv_modulus_phase {x : ℝ} :
    DLMF.Airy.Real.airyAiDeriv x = airyDerivModulus x * Real.sin (airyDerivPhase x) :=
  DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin x

/-- For `x ≤ 0`, `Bi'(x) = N(x) cos φ(x)` (DLMF 9.8.6). -/
@[dlmf 9.8.E6]
theorem Real.airyBiDeriv_modulus_phase {x : ℝ} :
    DLMF.Airy.Real.airyBiDeriv x = airyDerivModulus x * Real.cos (airyDerivPhase x) :=
  DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos x

/-- The arctangent formula with its continuous branch retained (DLMF 9.8.4). -/
@[dlmf 9.8.E4]
theorem airyPhase_atan_branch {x : ℝ} (hb : DLMF.Airy.Real.airyBi x ≠ 0) :
    ∃ k : ℤ, airyPhase x =
        Real.arctan (DLMF.Airy.Real.airyAi x / DLMF.Airy.Real.airyBi x) + k * π := by
  have hc : Real.cos (airyPhase x) ≠ 0 := fun h =>
      hb (by rw [DLMF.Airy.Real.airyBi_eq_modulus_cos, h, mul_zero])
  have hM := (airyModulus_pos x).ne'
  rw [DLMF.Airy.Real.airyAi_eq_modulus_sin, DLMF.Airy.Real.airyBi_eq_modulus_cos,
      mul_div_mul_left _ _ hM,
    ← Real.tan_eq_sin_div_cos]
  exact exists_int_eq_arctan_tan hc

end DLMF.Airy
end
