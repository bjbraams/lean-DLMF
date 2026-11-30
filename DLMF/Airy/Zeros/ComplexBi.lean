/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Zeros.ComplexBi.Enumeration
import DLMF.Airy.ModulusPhase.ReciprocalExpansions

/-!
# Zeros of the Airy functions: phases, values and parametrizations (DLMF §9.9)

The relations between zeros, phases and moduli of DLMF 9.9.1–9.9.5 together with the common
parametrizations of the asymptotic expansions 9.9.6–9.9.13. The complex zeros of `Bi` and
`Bi'` are localized and enumerated in `DLMF.Airy.Zeros.ComplexBi.Enumeration`.

## Main results

* `airyAiZero_phase`, `airyBiZero_phase`: DLMF 9.9.1, 9.9.2.
* `airyAiZero_value`, `airyBiZero_value`, `airyAiDerivZero_value`, `airyBiDerivZero_value`:
  DLMF 9.9.3, 9.9.4.
* `airyAiZeroContinuous_derivative_value`, `airyAiDerivZeroContinuous_derivative_value`:
  DLMF 9.9.5.
* `airy_zero_common_asymptotic_coefficients`, `exists_airy_zero_parametrizations`: the
  functions `T`, `U`, `V`, `W` of DLMF 9.9.6–9.9.13.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent

open scoped Real Topology ComplexConjugate

namespace DLMF.Airy

/-- The phases at the zeros: `θ(a_k) = kπ` and `φ(a'_{k+1}) = kπ` (DLMF 9.9.1). -/
@[dlmf 9.9.E1]
theorem airyAiZero_phase {k : ℕ} (hk : 1 ≤ k) :
    airyPhase (airyAiZero k) = k * π ∧ airyDerivPhase (airyAiDerivZero (k + 1)) = k * π := by
  refine ⟨?_, ?_⟩
  · rw [airyAiZero, (phaseZeroData_airyAi.spec hk).2.2.2, zero_add]
  · rw [airyAiDerivZero, (phaseZeroData_airyAiDeriv.spec (by omega : 1 ≤ k + 1)).2.2.2]
    push_cast; ring

/-- The phases at the zeros: `θ(b_k) = (k - 1/2)π` and `φ(b'_k) = (k - 1/2)π` (DLMF 9.9.2). -/
@[dlmf 9.9.E2]
theorem airyBiZero_phase {k : ℕ} (hk : 1 ≤ k) :
    airyPhase (airyBiZero k) = ((k : ℝ) - 1 / 2) * π ∧
      airyDerivPhase (airyBiDerivZero k) = ((k : ℝ) - 1 / 2) * π := by
  refine ⟨?_, ?_⟩
  · rw [airyBiZero, (phaseZeroData_airyBi.spec hk).2.2.2]; ring
  · rw [airyBiDerivZero, (phaseZeroData_airyBiDeriv.spec hk).2.2.2]; ring

/-- `Ai'(a_k) = (-1)^{k-1}/(π M(a_k))` (DLMF 9.9.3). -/
@[dlmf 9.9.E3]
theorem airyAiZero_value {k : ℕ} (hk : 1 ≤ k) :
    airyAiDeriv (airyAiZero k) = (-1 : ℂ) ^ (k - 1) / (π * airyModulus (airyAiZero k)) := by
  obtain ⟨-, h0, -, hθ⟩ := phaseZeroData_airyAi.spec hk
  set x := airyRealZero DLMF.Airy.Real.airyAi k
  change airyAiDeriv x = _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hW := wronskian_airyReal x
  have hb := DLMF.Airy.Real.airyBi_eq_modulus_cos x
  rw [hθ, zero_add, Real.cos_nat_mul_pi] at hb
  rw [h0, hb] at hW
  have hM := (airyModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hr : DLMF.Airy.Real.airyAiDeriv x = (-1) ^ n / (π * airyModulus x) := by
    rw [eq_div_iff hπ] at hW
    rw [eq_div_iff (mul_ne_zero hπ hM)]
    linear_combination (-1 : ℝ) ^ n * hW - (DLMF.Airy.Real.airyAiDeriv x * airyModulus x * π) *
      neg_one_pow_sq_real n
  rw [airyAiDeriv_ofReal_eq, hr, Nat.add_sub_cancel]
  push_cast; rfl

/-- `Bi'(b_k) = (-1)^{k-1}/(π M(b_k))` (DLMF 9.9.3). -/
@[dlmf 9.9.E3]
theorem airyBiZero_value {k : ℕ} (hk : 1 ≤ k) :
    airyBiDeriv (airyBiZero k) = (-1 : ℂ) ^ (k - 1) / (π * airyModulus (airyBiZero k)) := by
  obtain ⟨-, h0, -, hθ⟩ := phaseZeroData_airyBi.spec hk
  set x := airyRealZero DLMF.Airy.Real.airyBi k
  change airyBiDeriv x = _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hW := wronskian_airyReal x
  have ha := DLMF.Airy.Real.airyAi_eq_modulus_sin x
  rw [hθ, show -(π / 2) + ((n + 1 : ℕ) : ℝ) * π = n * π + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at ha
  rw [h0, ha] at hW
  have hM := (airyModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hr : DLMF.Airy.Real.airyBiDeriv x = (-1) ^ n / (π * airyModulus x) := by
    rw [eq_div_iff hπ] at hW
    rw [eq_div_iff (mul_ne_zero hπ hM)]
    linear_combination (-1 : ℝ) ^ n * hW - (DLMF.Airy.Real.airyBiDeriv x * airyModulus x * π) *
      neg_one_pow_sq_real n
  rw [airyBiDeriv_ofReal_eq, hr, Nat.add_sub_cancel]
  push_cast; rfl

/-- `Ai(a'_k) = (-1)^{k-1}/(π N(a'_k))` (DLMF 9.9.4). -/
@[dlmf 9.9.E4]
theorem airyAiDerivZero_value {k : ℕ} (hk : 1 ≤ k) :
    airyAi (airyAiDerivZero k) = (-1 : ℂ) ^ (k - 1) /
        (π * airyDerivModulus (airyAiDerivZero k)) := by
  obtain ⟨-, h0, -, hθ⟩ := phaseZeroData_airyAiDeriv.spec hk
  set x := airyRealZero DLMF.Airy.Real.airyAiDeriv k
  change airyAi x = _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hW := wronskian_airyReal x
  have hb := DLMF.Airy.Real.airyBiDeriv_eq_modulus_cos x
  rw [hθ, show -π + ((n + 1 : ℕ) : ℝ) * π = n * π by push_cast; ring, Real.cos_nat_mul_pi] at hb
  rw [h0, hb] at hW
  have hM := (airyDerivModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hr : DLMF.Airy.Real.airyAi x = (-1) ^ n / (π * airyDerivModulus x) := by
    rw [eq_div_iff hπ] at hW
    rw [eq_div_iff (mul_ne_zero hπ hM)]
    linear_combination (-1 : ℝ) ^ n * hW - (DLMF.Airy.Real.airyAi x * airyDerivModulus x * π) *
      neg_one_pow_sq_real n
  rw [airyAi_ofReal_eq, hr, Nat.add_sub_cancel]
  push_cast; rfl

/-- `Bi(b'_k) = (-1)^k/(π N(b'_k))` (DLMF 9.9.4). -/
@[dlmf 9.9.E4]
theorem airyBiDerivZero_value {k : ℕ} (hk : 1 ≤ k) :
    airyBi (airyBiDerivZero k) = (-1 : ℂ) ^ (k) / (π * airyDerivModulus (airyBiDerivZero k)) := by
  obtain ⟨-, h0, -, hθ⟩ := phaseZeroData_airyBiDeriv.spec hk
  set x := airyRealZero DLMF.Airy.Real.airyBiDeriv k
  change airyBi x = _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hW := wronskian_airyReal x
  have ha := DLMF.Airy.Real.airyAiDeriv_eq_modulus_sin x
  rw [hθ, show -(π / 2) + ((n + 1 : ℕ) : ℝ) * π = n * π + π / 2 by push_cast; ring,
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at ha
  rw [h0, ha] at hW
  have hM := (airyDerivModulus_pos x).ne'
  have hπ := Real.pi_ne_zero
  have hr : DLMF.Airy.Real.airyBi x = (-1) ^ (n + 1) / (π * airyDerivModulus x) := by
    rw [eq_div_iff hπ] at hW
    rw [eq_div_iff (mul_ne_zero hπ hM)]
    linear_combination (-(-1 : ℝ) ^ n) * hW - (DLMF.Airy.Real.airyBi x * airyDerivModulus x * π) *
      neg_one_pow_sq_real n
  rw [airyBi_ofReal_eq, hr]
  push_cast; rfl

/-- Differentiability of the continuous-index level function `t ↦ g⁻¹((t + d)π)` of a
decreasing phase `g` on `(-∞, 0]`. -/
theorem hasDerivAt_phaseLevel {g : ℝ → ℝ} {g' d t₀ : ℝ} (hgc : Continuous g)
    (hanti : StrictAntiOn g (Iic 0)) (htend : Tendsto g atBot atTop)
    (ht₀ : g 0 < (t₀ + d) * π)
    (hd : HasDerivAt g g' (Classical.epsilon fun x : ℝ => x ≤ 0 ∧ g x = (t₀ + d) * π))
    (hg' : g' ≠ 0) :
    HasDerivAt (fun t : ℝ => Classical.epsilon fun x : ℝ => x ≤ 0 ∧ g x = (t + d) * π)
      (π / g') t₀ := by
  have hπ := Real.pi_pos
  set α : ℝ → ℝ := fun t => Classical.epsilon fun x : ℝ => x ≤ 0 ∧ g x = (t + d) * π with hα
  set U : Set ℝ := {t | g 0 < (t + d) * π} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const ((continuous_id.add continuous_const).mul
    continuous_const)
  have hex : ∀ t ∈ U, ∃ x ≤ 0, g x = (t + d) * π := by
    intro t ht
    obtain ⟨x0, hx0⟩ := (htend.eventually
        (eventually_ge_atTop ((t + d) * π))).exists_forall_of_atBot
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (min_le_right x0 0) hgc.continuousOn
      (mem_Icc.mpr ⟨(ht : g 0 < _).le, hx0 _ (min_le_left _ _)⟩)
    exact ⟨x, hx.2, hgx⟩
  have hspec : ∀ t ∈ U, α t ≤ 0 ∧ g (α t) = (t + d) * π := fun t ht =>
    Classical.epsilon_spec (hex t ht)
  have hneg : ∀ t ∈ U, α t < 0 := fun t ht => by
    refine lt_of_le_of_ne (hspec t ht).1 fun h0 => ?_
    have := (hspec t ht).2; rw [h0] at this; exact absurd this (ht : g 0 < _).ne
  have hmono : MonotoneOn (fun t => -α t) U := by
    intro t₁ h₁ t₂ h₂ h12
    simp only [neg_le_neg_iff]
    by_contra hn; push Not at hn
    have := hanti (mem_Iic.mpr (hspec t₁ h₁).1) (mem_Iic.mpr (hspec t₂ h₂).1) hn
    rw [(hspec t₁ h₁).2, (hspec t₂ h₂).2] at this
    nlinarith
  have himage : (fun t => -α t) '' U = Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; linarith [hneg t ht]
    · intro hy
      have hgy : g 0 < g (-y) := hanti (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl)
        (by linarith)
      set t := g (-y) / π - d
      have htU : t ∈ U := by
        show g 0 < (t + d) * π
        simp only [t]; field_simp; simpa using hgy
      refine ⟨t, htU, ?_⟩
      have h1 := hspec t htU
      have h2 : g (-y) = (t + d) * π := by simp only [t]; field_simp; ring
      have := hanti.injOn (mem_Iic.mpr h1.1) (mem_Iic.mpr (by linarith : -y ≤ 0))
        (h1.2.trans h2.symm)
      linarith
  have hcont : ContinuousAt α t₀ := by
    have h := continuousAt_of_monotoneOn_of_image_mem_nhds hmono (hUo.mem_nhds ht₀)
      (by rw [himage]; exact Ioi_mem_nhds (by linarith [hneg t₀ ht₀]))
    simpa using h.neg
  have hf : HasDerivAt (fun x => g x / π - d) (g' / π) (α t₀) := (hd.div_const π).sub_const d
  have := HasDerivAt.of_local_left_inverse hcont hf (div_ne_zero hg' hπ.ne')
    (Filter.mem_of_superset (hUo.mem_nhds ht₀) fun t ht => by
      simp only [mem_ofPred_eq, (hspec t ht).2]; field_simp; ring)
  simpa [inv_div] using this

/-- `(r²)^{-1/2} = r⁻¹` as a complex power, for `r > 0`. -/
theorem ofReal_sq_cpow_neg_half {r : ℝ} (hr : 0 < r) :
    ((r ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]
  congr 1
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hr.le]

/-- Continuous-index interpolation used in DLMF §9.9(iii). -/
theorem airyAiZeroContinuous_natCast {k : ℕ} (hk : 1 ≤ k) :
    airyAiZeroContinuous k = airyAiZero k := by
  obtain ⟨h1, -, -, hθ⟩ := phaseZeroData_airyAi.spec hk
  have hP : airyAiZero k ≤ 0 ∧ airyPhase (airyAiZero k) = k * π := ⟨h1.le, by
    rw [airyAiZero, hθ, zero_add]⟩
  have hε := Classical.epsilon_spec (p := fun x : ℝ => x ≤ 0 ∧ airyPhase x = k * π) ⟨_, hP⟩
  exact airy_phase_monotone.injOn hε.1 hP.1 (hε.2.trans hP.2.symm)

/-- `Ai'(a_k) = (-1)^{k-1} (-a'(k))^{-1/2}`, with `a(k)` the continuous zero function
(DLMF 9.9.5). -/
@[dlmf 9.9.E5]
theorem airyAiZeroContinuous_derivative_value {k : ℕ} (hk : 1 ≤ k) :
    airyAiDeriv (airyAiZero k) = (-1 : ℂ) ^ (k - 1) *
      ((-deriv airyAiZeroContinuous k : ℝ) : ℂ) ^ (-1 / 2 : ℂ) := by
  have hπ := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfun : airyAiZeroContinuous =
      fun t : ℝ => Classical.epsilon fun x : ℝ => x ≤ 0 ∧ airyPhase x = (t + 0) * π := by
    funext t; simp only [add_zero]; rfl
  have hnat := airyAiZeroContinuous_natCast hk
  have hd := hasDerivAt_phaseLevel (d := 0) (t₀ := k) airyPhase_continuous airy_phase_monotone
    tendsto_airyPhase_atBot (by simp [airyPhase]; nlinarith)
    (hasDerivAt_airyPhase _)
    (neg_ne_zero.mpr (one_div_pos.mpr (mul_pos hπ (pow_pos (airyModulus_pos _) 2))).ne')
  have hε : (Classical.epsilon fun x : ℝ => x ≤ 0 ∧ airyPhase x = ((k : ℝ) + 0) * π) =
      airyAiZero k := by rw [← hnat, hfun]
  rw [← hfun, hε] at hd
  rw [hd.deriv, airyAiZero_value hk]
  have hM := airyModulus_pos (airyAiZero k)
  rw [show -(π / -(1 / (π * airyModulus (airyAiZero k) ^ 2))) =
      (π * airyModulus (airyAiZero k)) ^ 2 by field_simp,
    ofReal_sq_cpow_neg_half (by positivity)]
  push_cast
  ring

/-- Continuous-index interpolation used in DLMF §9.9(iii). -/
theorem airyAiDerivZeroContinuous_natCast {k : ℕ} (hk : 1 ≤ k) :
    airyAiDerivZeroContinuous k = airyAiDerivZero k := by
  obtain ⟨h1, -, -, hθ⟩ := phaseZeroData_airyAiDeriv.spec hk
  have hP : airyAiDerivZero k ≤ 0 ∧ airyDerivPhase (airyAiDerivZero k) = (k - 1) * π := ⟨h1.le, by
    rw [airyAiDerivZero, hθ]; ring⟩
  have hε := Classical.epsilon_spec
    (p := fun x : ℝ => x ≤ 0 ∧ airyDerivPhase x = ((k : ℝ) - 1) * π) ⟨_, hP⟩
  exact airy_derivPhase_monotone.injOn hε.1 hP.1 (hε.2.trans hP.2.symm)

/-- `Ai(a'_k) = (-1)^{k-1} (a'_k · da'(k)/dk)^{-1/2}`, with `a'(k)` the continuous zero
function (DLMF 9.9.5). -/
@[dlmf 9.9.E5]
theorem airyAiDerivZeroContinuous_derivative_value {k : ℕ} (hk : 1 ≤ k) :
    airyAi (airyAiDerivZero k) = (-1 : ℂ) ^ (k - 1) *
      ((airyAiDerivZero k * deriv airyAiDerivZeroContinuous k : ℝ) : ℂ) ^ (-1 / 2 : ℂ) := by
  have hπ := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfun : airyAiDerivZeroContinuous =
      fun t : ℝ => Classical.epsilon fun x : ℝ => x ≤ 0 ∧ airyDerivPhase x = (t + -1) * π := by
    funext t; simp only [← sub_eq_add_neg]; rfl
  have hnat := airyAiDerivZeroContinuous_natCast hk
  have hneg := (airyAiDerivZero_spec hk).1
  have hε : (Classical.epsilon fun x : ℝ => x ≤ 0 ∧ airyDerivPhase x = ((k : ℝ) + -1) * π) =
      airyAiDerivZero k := by rw [← hnat, hfun]
  have hd := hasDerivAt_phaseLevel (d := -1) (t₀ := k) airyDerivPhase_continuous
    airy_derivPhase_monotone tendsto_airyDerivPhase_atBot
    (by simp [airyDerivPhase]; nlinarith) (hasDerivAt_airyDerivPhase _)
    (by
      rw [hε]
      have := airyDerivModulus_pos (airyAiDerivZero k)
      exact div_ne_zero hneg.ne (by positivity))
  rw [← hfun, hε] at hd
  rw [hd.deriv, airyAiDerivZero_value hk]
  have hM := airyDerivModulus_pos (airyAiDerivZero k)
  rw [show airyAiDerivZero k *
      (π / (airyAiDerivZero k / (π * airyDerivModulus (airyAiDerivZero k) ^ 2))) =
      (π * airyDerivModulus (airyAiDerivZero k)) ^ 2 by
        have := hneg.ne; field_simp,
    ofReal_sq_cpow_neg_half (by positivity)]
  push_cast
  ring

/-- The common all-order T,U,V,W expansions, including every printed coefficient and real/complex
zero family in DLMF 9.9.6–9.9.21 (DLMF 9.9.18). -/
@[dlmf 9.9.E6, dlmf 9.9.E7, dlmf 9.9.E8, dlmf 9.9.E9, dlmf 9.9.E10, dlmf 9.9.E11, dlmf 9.9.E12,
    dlmf 9.9.E13, dlmf 9.9.E14, dlmf 9.9.E15, dlmf 9.9.E16, dlmf 9.9.E17, dlmf 9.9.E18,
    dlmf 9.9.E19, dlmf 9.9.E20, dlmf 9.9.E21]
theorem airy_zero_common_asymptotic_coefficients :
    ∃ cT cU cV cW : ℕ → ℂ,
      (∀ n < 6, cT n = ([1, 5/48, -5/36, 77125/82944, -108056875/6967296,
          162375596875/334430208] : List ℂ)[n]! ∧
      ∀ n < 6, cU n = ([1, -7/48, 35/288, -181223/207360, 18683371/1244160,
          -91145884361/191102976] : List ℂ)[n]! ∧
      ∀ n < 6, cV n = ([1, 5/48, -1525/4608, 2397875/663552, -74898940625/891813888,
          144198303734375/42807066624] : List ℂ)[n]! ∧
      ∀ n < 6, cW n = ([1, -7/96, 1673/6144, -84394709/26542080, 780277135421/10192158720,
          -204449051051945/65229815808] : List ℂ)[n]!) ∧
      HasAiryZeroExpansion (2 / 3) (fun k => -(airyAiZero (k + 1) : ℂ)) (airyZeroArgument 1) cT ∧
      HasAiryZeroExpansion (2 / 3) (fun k => -(airyAiDerivZero (k + 1) : ℂ))
          (airyZeroArgument 3) cU ∧
      HasAiryZeroExpansion (2 / 3) (fun k => -(airyBiZero (k + 1) : ℂ)) (airyZeroArgument 3) cT ∧
      HasAiryZeroExpansion (2 / 3) (fun k => -(airyBiDerivZero (k + 1) : ℂ))
          (airyZeroArgument 1) cU ∧
      HasAiryZeroExpansion (1 / 6)
        (fun k => Real.sqrt π * (-1 : ℂ) ^ (k) * airyAiDeriv (airyAiZero (k + 1)))
            (airyZeroArgument 1) cV ∧
      HasAiryZeroExpansion (-1 / 6)
        (fun k => Real.sqrt π * (-1 : ℂ) ^ (k) * airyAi (airyAiDerivZero (k + 1)))
            (airyZeroArgument 3) cW ∧
      HasAiryZeroExpansion (1 / 6)
        (fun k => Real.sqrt π * (-1 : ℂ) ^ (k) * airyBiDeriv (airyBiZero (k + 1)))
            (airyZeroArgument 3) cV ∧
      HasAiryZeroExpansion (-1 / 6)
        (fun k => Real.sqrt π * (-1 : ℂ) ^ (k + 1) * airyBi (airyBiDerivZero (k + 1)))
            (airyZeroArgument 1) cW ∧
      HasAiryZeroExpansion (2 / 3)
        (fun k => exp (-π * I / 3) * airyBiComplexZero (k + 1)) (airyComplexZeroArgument 1) cT ∧
      HasAiryZeroExpansion (2 / 3)
        (fun k => exp (-π * I / 3) * airyBiDerivComplexZero (k + 1))
            (airyComplexZeroArgument 3) cU ∧
      HasAiryZeroExpansion (1 / 6)
        (fun k => Real.sqrt π / Real.sqrt 2 * (-1 : ℂ) ^ (k + 1) * exp (π * I / 6) *
          airyBiDeriv (airyBiComplexZero (k + 1))) (airyComplexZeroArgument 1) cV ∧
      HasAiryZeroExpansion (-1 / 6)
        (fun k => Real.sqrt π / Real.sqrt 2 * (-1 : ℂ) ^ (k) * exp (-π * I / 6) *
          airyBi (airyBiDerivComplexZero (k + 1))) (airyComplexZeroArgument 3) cW := by
  sorry

/-- Interpolation on three disjoint injectively parametrized families of points. -/
private lemma ZeroParametrization.exists_interpolation_three {a b c : ℕ → ℂ}
    (ha : Function.Injective a)
    (hb : Function.Injective b) (hc : Function.Injective c) (hab : ∀ k j, a k ≠ b j)
    (hac : ∀ k j, a k ≠ c j) (hbc : ∀ k j, b k ≠ c j) (fa fb fc : ℕ → ℂ) :
    ∃ F : ℂ → ℂ, ∀ k, F (a k) = fa k ∧ F (b k) = fb k ∧ F (c k) = fc k := by
  classical
  refine ⟨fun z => if h : ∃ k, a k = z then fa h.choose else if h : ∃ k, b k = z then
    fb h.choose else if h : ∃ k, c k = z then fc h.choose else 0, fun k => ⟨?_, ?_, ?_⟩⟩
  · have h : ∃ j, a j = a k := ⟨k, rfl⟩
    simp only [h, dite_true]
    rw [ha h.choose_spec]
  · have h : ∃ j, b j = b k := ⟨k, rfl⟩
    have h' : ¬ ∃ j, a j = b k := fun ⟨j, hj⟩ => hab j k hj
    simp only [h, h', dite_true, dite_false]
    rw [hb h.choose_spec]
  · have h : ∃ j, c j = c k := ⟨k, rfl⟩
    have h' : ¬ ∃ j, a j = c k := fun ⟨j, hj⟩ => hac j k hj
    have h'' : ¬ ∃ j, b j = c k := fun ⟨j, hj⟩ => hbc j k hj
    simp only [h, h', h'', dite_true, dite_false]
    rw [hc h.choose_spec]

/-- Real part of the real zero argument. -/
private lemma ZeroParametrization.re_arg (o : ℝ) (k : ℕ) :
    (airyZeroArgument o k).re = 3 * π / 8 * (4 * (k + 1 : ℝ) - o) := by
  simp [airyZeroArgument]

/-- The real zero argument is real. -/
private lemma ZeroParametrization.im_arg (o : ℝ) (k : ℕ) : (airyZeroArgument o k).im = 0 := by
  simp [airyZeroArgument]

/-- Real part of the complex argument. -/
private lemma ZeroParametrization.re_complexArg (o : ℝ) (k : ℕ) :
    (airyComplexZeroArgument o k).re = 3 * π / 8 * (4 * (k + 1 : ℝ) - o) := by
  simp [airyComplexZeroArgument, airyZeroArgument, -ofNat_log]

/-- Imaginary part of the complex zero argument. -/
private lemma ZeroParametrization.im_complexArg (o : ℝ) (k : ℕ) :
    (airyComplexZeroArgument o k).im = 3 * Real.log 2 / 4 := by
  simp [airyComplexZeroArgument, airyZeroArgument, -ofNat_log]

/-- Cancelling the common factor `3π/8`. -/
private lemma ZeroParametrization.re_injective {o o' : ℝ} {k j : ℕ}
    (h : 3 * π / 8 * (4 * (k + 1 : ℝ) - o) = 3 * π / 8 * (4 * (j + 1 : ℝ) - o')) :
    4 * (k : ℝ) - o = 4 * j - o' := by
  have hπ : (3 * π / 8 : ℝ) ≠ 0 := by positivity
  have := mul_left_cancel₀ hπ h
  linarith

/-- The real zero arguments are injective in `k`. -/
private lemma ZeroParametrization.injective (o : ℝ) : Function.Injective (airyZeroArgument o) :=
    fun k j h => by
  have := ZeroParametrization.re_injective
      (congrArg re h |>.trans (ZeroParametrization.re_arg o j) |>.symm.trans
    (ZeroParametrization.re_arg o k) |>.symm)
  exact_mod_cast (by linarith : (k : ℝ) = j)

/-- The complex zero arguments are injective in `k`. -/
private lemma ZeroParametrization.injective_complex (o : ℝ) : Function.Injective
    (airyComplexZeroArgument o) :=
  fun k j h => by
  have := ZeroParametrization.re_injective
      (congrArg re h |>.trans (ZeroParametrization.re_complexArg o j) |>.symm.trans
    (ZeroParametrization.re_complexArg o k) |>.symm)
  exact_mod_cast (by linarith : (k : ℝ) = j)

/-- The offsets `1` and `3` give disjoint real arguments. -/
private lemma ZeroParametrization.one_ne_three (k j : ℕ) : airyZeroArgument 1 k ≠
    airyZeroArgument 3 j := by
  intro h
  have := ZeroParametrization.re_injective
      (congrArg re h |>.trans (ZeroParametrization.re_arg 3 j) |>.symm.trans
    (ZeroParametrization.re_arg 1 k) |>.symm)
  have h3 : (2 * ((j : ℤ) - k) - 1 : ℤ) = 0 := by
    have : (2 * ((j : ℝ) - k) - 1) = 0 := by linarith
    exact_mod_cast this
  omega

/-- Real and complex zero arguments never coincide. -/
private lemma ZeroParametrization.real_ne_complex (o o' : ℝ) (k j : ℕ) :
    airyZeroArgument o k ≠ airyComplexZeroArgument o' j := by
  intro h
  have := congrArg im h
  rw [ZeroParametrization.im_arg, ZeroParametrization.im_complexArg] at this
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- Exact common T,U,V,W parametrizations in DLMF 9.9.6–9.9.17.
Their all-order asymptotics, with the auxiliary functions eliminated, are given by
`airy_zero_common_asymptotic_coefficients`. No analytic continuation is asserted here. -/
@[dlmf 9.9.E6, dlmf 9.9.E7, dlmf 9.9.E8, dlmf 9.9.E9, dlmf 9.9.E10, dlmf 9.9.E11,
  dlmf 9.9.E12, dlmf 9.9.E13, dlmf 9.9.E14, dlmf 9.9.E15, dlmf 9.9.E16, dlmf 9.9.E17]
theorem exists_airy_zero_parametrizations :
    ∃ T U V W : ℂ → ℂ, ∀ k : ℕ,
      (airyAiZero (k + 1) : ℂ) = -T (airyZeroArgument 1 k) ∧
      airyAiDeriv (airyAiZero (k + 1)) = (-1 : ℂ) ^ k * V (airyZeroArgument 1 k) ∧
      (airyAiDerivZero (k + 1) : ℂ) = -U (airyZeroArgument 3 k) ∧
      airyAi (airyAiDerivZero (k + 1)) = (-1 : ℂ) ^ k * W (airyZeroArgument 3 k) ∧
      (airyBiZero (k + 1) : ℂ) = -T (airyZeroArgument 3 k) ∧
      airyBiDeriv (airyBiZero (k + 1)) = (-1 : ℂ) ^ k * V (airyZeroArgument 3 k) ∧
      (airyBiDerivZero (k + 1) : ℂ) = -U (airyZeroArgument 1 k) ∧
      airyBi (airyBiDerivZero (k + 1)) = (-1 : ℂ) ^ (k + 1) * W (airyZeroArgument 1 k) ∧
      airyBiComplexZero (k + 1) = exp (π * I / 3) * T (airyComplexZeroArgument 1 k) ∧
      airyBiDeriv (airyBiComplexZero (k + 1)) =
        (-1 : ℂ) ^ (k + 1) * Real.sqrt 2 * exp (-π * I / 6) * V (airyComplexZeroArgument 1 k) ∧
      airyBiDerivComplexZero (k + 1) = exp (π * I / 3) * U (airyComplexZeroArgument 3 k) ∧
      airyBi (airyBiDerivComplexZero (k + 1)) =
        (-1 : ℂ) ^ k * Real.sqrt 2 * exp (π * I / 6) * W (airyComplexZeroArgument 3 k) := by
  have i1 := ZeroParametrization.injective 1
  have i3 := ZeroParametrization.injective 3
  have c1 := ZeroParametrization.injective_complex 1
  have c3 := ZeroParametrization.injective_complex 3
  have hsgn (k : ℕ) : ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  obtain ⟨T, hT⟩ := ZeroParametrization.exists_interpolation_three i1 i3 c1
      ZeroParametrization.one_ne_three
    (fun k j => ZeroParametrization.real_ne_complex 1 1 k j)
        (fun k j => ZeroParametrization.real_ne_complex 3 1 k j)
    (fun k => -(airyAiZero (k + 1) : ℂ)) (fun k => -(airyBiZero (k + 1) : ℂ))
    (fun k => exp (-(π * I / 3)) * airyBiComplexZero (k + 1))
  obtain ⟨U, hU⟩ := ZeroParametrization.exists_interpolation_three i3 i1 c3
      (fun k j => (ZeroParametrization.one_ne_three j k).symm)
    (fun k j => ZeroParametrization.real_ne_complex 3 3 k j)
        (fun k j => ZeroParametrization.real_ne_complex 1 3 k j)
    (fun k => -(airyAiDerivZero (k + 1) : ℂ)) (fun k => -(airyBiDerivZero (k + 1) : ℂ))
    (fun k => exp (-(π * I / 3)) * airyBiDerivComplexZero (k + 1))
  obtain ⟨V, hV⟩ := ZeroParametrization.exists_interpolation_three i1 i3 c1
      ZeroParametrization.one_ne_three
    (fun k j => ZeroParametrization.real_ne_complex 1 1 k j)
        (fun k j => ZeroParametrization.real_ne_complex 3 1 k j)
    (fun k => (-1 : ℂ) ^ k * airyAiDeriv (airyAiZero (k + 1)))
    (fun k => (-1 : ℂ) ^ k * airyBiDeriv (airyBiZero (k + 1)))
    (fun k => airyBiDeriv (airyBiComplexZero (k + 1)) /
      ((-1 : ℂ) ^ (k + 1) * Real.sqrt 2 * exp (-π * I / 6)))
  obtain ⟨W, hW⟩ := ZeroParametrization.exists_interpolation_three i3 i1 c3
      (fun k j => (ZeroParametrization.one_ne_three j k).symm)
    (fun k j => ZeroParametrization.real_ne_complex 3 3 k j)
        (fun k j => ZeroParametrization.real_ne_complex 1 3 k j)
    (fun k => (-1 : ℂ) ^ k * airyAi (airyAiDerivZero (k + 1)))
    (fun k => (-1 : ℂ) ^ (k + 1) * airyBi (airyBiDerivZero (k + 1)))
    (fun k => airyBi (airyBiDerivComplexZero (k + 1)) /
      ((-1 : ℂ) ^ k * Real.sqrt 2 * exp (π * I / 6)))
  refine ⟨T, U, V, W, fun k => ?_⟩
  obtain ⟨T1, T3, TC⟩ := hT k
  obtain ⟨U3, U1, UC⟩ := hU k
  obtain ⟨V1, V3, VC⟩ := hV k
  obtain ⟨W3, W1, WC⟩ := hW k
  rw [T1, T3, TC, U1, U3, UC, V1, V3, VC, W1, W3, WC]
  have he (z : ℂ) : exp z * (exp (-z)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hk1 : ((-1 : ℂ) ^ (k + 1)) * (-1 : ℂ) ^ (k + 1) = 1 := hsgn (k + 1)
  refine ⟨by ring, ?_, by ring, ?_, by ring, ?_, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hsgn, one_mul]
  · rw [← mul_assoc, hsgn, one_mul]
  · rw [← mul_assoc, hsgn, one_mul]
  · rw [← mul_assoc, hk1, one_mul]
  · rw [← mul_assoc, he, one_mul]
  · rw [mul_div_cancel₀]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs2) (exp_ne_zero _)
  · rw [← mul_assoc, he, one_mul]
  · rw [mul_div_cancel₀]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs2) (exp_ne_zero _)

end DLMF.Airy

end
