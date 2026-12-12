/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Generalized.Properties
import DLMF.Airy.Basic.Properties
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Generalized Airy functions: the normalizations of Olver and Smirnov (DLMF §9.13(i))

Olver's solutions `U_m`, `V̄_m`, `W_m` of `w'' = ± (m²/4) t^{m-2} w` and Smirnov's solutions
`U₁`, `U₂` of `w'' = t^α w`, defined in `DLMF.Airy.Generalized.Properties`, and their relations
to Swanson–Headley's `A_n`, `B_n`.

## Main results

* `olverAiryU_ode`, `olverAiryVBar_ode`, `olverAiryW_ode`, `olverAiry_rotated_solution`:
  DLMF 9.13.13, 9.13.17, 9.13.18.
* `olverAiry_normalization_first`, `olverAiry_even_second`: DLMF 9.13.15, 9.13.16.
* `smirnovAiryU1_ode`, `smirnovAiryU2_ode`, `smirnovAiryU1_olver`, `smirnovAiryU2_olver`:
  DLMF 9.13.19 and the Smirnov–Olver relations 9.13.23, 9.13.24.
* `smirnovAiryVariable`: the Smirnov–Olver change of variable (DLMF 9.13.22).

## Implementation notes

DLMF defines `W_m(±t)` only for even `m` (9.13.17), and `smirnovAiryU1_olver` and
`smirnovAiryU2_olver` carry an evenness hypothesis, since for odd `m` the term of order `t^m`
in `W_m(-t)` does not cancel.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics
open scoped Real Topology
namespace DLMF.Airy

/-- Scaling the variable of a solution of `w'' = s z^n w`. -/
theorem IsGeneralizedAirySolution.comp_mul {n : ℕ} {s : ℂ} {f f' : ℂ → ℂ}
    (hf : IsGeneralizedAirySolution n s f f') (c : ℂ) :
    IsGeneralizedAirySolution n (s * c ^ (n + 2)) (fun t => f (c * t))
        (fun t => c * f' (c * t)) := fun t =>
  ⟨((hf (c * t)).1.comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp; ring),
    (((hf (c * t)).2.comp t ((hasDerivAt_id t).const_mul c)).const_mul c).congr_deriv
      (by simp; ring)⟩

/-- The second derivative of a solution. -/
theorem IsGeneralizedAirySolution.deriv_deriv {n : ℕ} {s : ℂ} {f f' : ℂ → ℂ}
    (hf : IsGeneralizedAirySolution n s f f')
    (z : ℂ) : deriv (deriv f) z = s * z ^ n * f z := by
  rw [show deriv f = f' from funext fun z => (hf z).1.deriv, (hf z).2.deriv]

/-- `((m/2)^{2/m})^m = m²/4`. -/
theorem olver_scale_pow (n : ℕ) :
    (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ)))) ^ (n + 2) =
      ((n + 2 : ℕ) : ℂ) ^ 2 / 4 := by
  have hm : (((n + 2 : ℕ) : ℂ)) ≠ 0 := by norm_cast
  rw [← cpow_nat_mul, show (((n + 2 : ℕ) : ℂ)) * (2 / (((n + 2 : ℕ) : ℂ))) = (2 : ℕ) by
    field_simp; norm_num, cpow_natCast]
  ring

/-- Olver's `U_m` solves `w'' = (m²/4) t^{m-2} w`. -/
theorem isGeneralizedAirySolution_olverAiryU (n : ℕ) :
    IsGeneralizedAirySolution n (((n + 2 : ℕ) : ℂ) ^ 2 / 4) (olverAiryU (n + 2))
      (fun t => (2 * π : ℂ) ^ (1 / 2 : ℂ) * ((((n + 2 : ℕ) : ℂ)) / 2) ^
        ((((n + 2 : ℕ) : ℂ) - 1) / ((n + 2 : ℕ) : ℂ)) / sin (π / ((n + 2 : ℕ) : ℂ)) *
        (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))) *
          generalizedAiryADeriv n
              (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))) * t))) := by
  have h := ((isGeneralizedAirySolution_generalizedAiryA n).comp_mul
    (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))))).const_mul
    ((2 * π : ℂ) ^ (1 / 2 : ℂ) * ((((n + 2 : ℕ) : ℂ)) / 2) ^
        ((((n + 2 : ℕ) : ℂ) - 1) / ((n + 2 : ℕ) : ℂ)) / sin (π / ((n + 2 : ℕ) : ℂ)))
  rw [olver_scale_pow, one_mul] at h
  exact h.congr (fun t => by simp [olverAiryU]) (fun t => rfl)

/-- Olver's `V̄_m` solves `w'' = (m²/4) t^{m-2} w`. -/
theorem isGeneralizedAirySolution_olverAiryVBar (n : ℕ) :
    IsGeneralizedAirySolution n (((n + 2 : ℕ) : ℂ) ^ 2 / 4) (olverAiryVBar (n + 2))
      (fun t => (π : ℂ) ^ (1 / 2 : ℂ) * ((((n + 2 : ℕ) : ℂ)) / 2) ^
        ((((n + 2 : ℕ) : ℂ) - 2) / (2 * ((n + 2 : ℕ) : ℂ))) / sin (π / ((n + 2 : ℕ) : ℂ)) *
        (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))) *
          generalizedAiryBDeriv n
              (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))) * t))) := by
  have h := ((isGeneralizedAirySolution_generalizedAiryB n).comp_mul
    (((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ))))).const_mul
    ((π : ℂ) ^ (1 / 2 : ℂ) * ((((n + 2 : ℕ) : ℂ)) / 2) ^
        ((((n + 2 : ℕ) : ℂ) - 2) / (2 * ((n + 2 : ℕ) : ℂ))) / sin (π / ((n + 2 : ℕ) : ℂ)))
  rw [olver_scale_pow, one_mul] at h
  exact h.congr (fun t => by simp [olverAiryVBar]) (fun t => rfl)

/-- Olver's `U_m` (`V_m` for odd `m`) solves `w'' = (m²/4) t^{m-2} w` (DLMF 9.13.13). -/
@[dlmf 9.13.E13]
theorem olverAiryU_ode {m : ℕ} (hm : 3 ≤ m) (t : ℂ) :
    deriv (deriv (olverAiryU m)) t = (m : ℂ) ^ 2 / 4 * t ^ (m - 2) * olverAiryU m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [(isGeneralizedAirySolution_olverAiryU n).deriv_deriv, Nat.add_sub_cancel]

/-- Olver's second solution `V̄_m` solves `w'' = (m²/4) t^{m-2} w` (DLMF 9.13.13). -/
@[dlmf 9.13.E13]
theorem olverAiryVBar_ode {m : ℕ} (hm : 3 ≤ m) (t : ℂ) :
    deriv (deriv (olverAiryVBar m)) t = (m : ℂ) ^ 2 / 4 * t ^ (m - 2) * olverAiryVBar m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [(isGeneralizedAirySolution_olverAiryVBar n).deriv_deriv, Nat.add_sub_cancel]

/-- Olver's variable scaling `(m/2)^{2/m} (m/2)^{-2/m} z = z`. -/
theorem olver_scale_cancel (n : ℕ) (z : ℂ) :
    (((n : ℂ) + 2) / 2) ^ (2 / ((n : ℂ) + 2)) * ((((n : ℂ) + 2) / 2) ^ (-2 / ((n : ℂ) + 2)) * z)
      = z := by
  have hc : ((n : ℂ) + 2) / 2 ≠ 0 := by
    have : (n : ℂ) + 2 ≠ 0 := by norm_cast
    exact div_ne_zero this two_ne_zero
  rw [← mul_assoc, ← cpow_add _ _ hc, show 2 / ((n : ℂ) + 2) + -2 / ((n : ℂ) + 2) = 0 by ring,
    cpow_zero, one_mul]

/-- Olver's `U_m` is the rescaled Swanson–Headley `A_{m-2}`:
`(2π)^{1/2} (m/2)^{(m-1)/m} A_n(z)/sin(π/m) = U_m(t)`, `m = n + 2` (DLMF 9.13.15). -/
@[dlmf 9.13.E15]
theorem olverAiry_normalization_first {n : ℕ} (z : ℂ) :
    (2 * π : ℂ) ^ (1 / 2 : ℂ) * ((n + 2 : ℂ) / 2) ^ ((n + 1 : ℂ) / (n + 2 : ℂ)) /
      sin (π / (n + 2 : ℂ)) * generalizedAiryA n z =
          olverAiryU (n + 2) (olverAiryVariable (n + 2) z) := by
  simp only [olverAiryU, olverAiryVariable, Nat.add_sub_cancel]
  push_cast
  rw [olver_scale_cancel]
  congr 4
  ring

/-- Olver's `V̄_m` is the rescaled `B_{m-2}`:
`π^{1/2} (m/2)^{(m-2)/(2m)} B_n(z)/sin(π/m) = V̄_m(t)`, `m = n + 2` (DLMF 9.13.16). -/
@[dlmf 9.13.E16]
theorem olverAiry_normalization_second {n : ℕ} (z : ℂ) :
    (π : ℂ) ^ (1 / 2 : ℂ) * ((n + 2 : ℂ) / 2) ^ ((n : ℂ) / (2 * (n + 2 : ℂ))) /
      sin (π / (n + 2 : ℂ)) * generalizedAiryB n z =
          olverAiryVBar (n + 2) (olverAiryVariable (n + 2) z) := by
  simp only [olverAiryVBar, olverAiryVariable, Nat.add_sub_cancel]
  push_cast
  rw [olver_scale_cancel]
  congr 4
  ring

/-- For even `m`, `V̄_m(t) = U_m(-t)` (DLMF 9.13.16). -/
@[dlmf 9.13.E16]
theorem olverAiry_even_second {m : ℕ} (hm : 3 ≤ m) (heven : Even m) (t : ℂ) :
    olverAiryVBar m t = olverAiryU m (-t) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hne : Even n := by simpa [Nat.even_add] using heven
  simp only [olverAiryVBar, olverAiryU, Nat.add_sub_cancel, mul_neg,
    generalizedAiryA_neg_of_even hne]
  have hm0 : (0 : ℝ) < n + 2 := by positivity
  have e1 : ((((n + 2 : ℕ) : ℂ)) / 2) = (((n + 2 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (generalizedAiryOrder n : ℂ) = (((1 / (n + 2 : ℝ)) : ℝ) : ℂ) := by
    simp [generalizedAiryOrder]
  have e3 : (2 * π : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) := by push_cast; ring
  have hsplit : (((n + 2 : ℕ) : ℂ) - 1) / ((n + 2 : ℕ) : ℂ) =
      (((n + 2 : ℕ) : ℂ) - 2) / (2 * ((n + 2 : ℕ) : ℂ)) + 1 / 2 := by
    have : ((n + 2 : ℕ) : ℂ) ≠ 0 := by norm_cast
    field_simp; ring
  have hc : (((n + 2 : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (n + 2 : ℝ) / 2 ≠ 0 by positivity)
  rw [hsplit, e1, e2, e3, cpow_add _ _ hc, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
  have key : ((2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (((n + 2 : ℝ) / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      (((1 / (n + 2 : ℝ)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [← mul_cpow_ofReal_nonneg (by norm_num) (by positivity),
      ← Complex.ofReal_mul, ← mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      ← Complex.ofReal_mul]
    rw [show (2 * ((n + 2 : ℝ) / 2) * (1 / (n + 2 : ℝ))) = 1 by field_simp]
    simp
  linear_combination (-(((π : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (((n + 2 : ℝ) / 2 : ℝ) : ℂ) ^
    ((((n + 2 : ℕ) : ℂ) - 2) / (2 * ((n + 2 : ℕ) : ℂ))) / sin (π / ((n + 2 : ℕ) : ℂ)) *
    generalizedAiryB n ((((n + 2 : ℝ) / 2 : ℝ) : ℂ) ^ (2 / ((n + 2 : ℕ) : ℂ)) * t))) * key

/-- Olver's oscillatory `W_m` solves `w'' = -(m²/4) t^{m-2} w` (DLMF 9.13.17). -/
@[dlmf 9.13.E17]
theorem olverAiryW_ode {m : ℕ} (hm : 3 ≤ m) (t : ℂ) :
    deriv (deriv (olverAiryW m)) t = -(m : ℂ) ^ 2 / 4 * t ^ (m - 2) * olverAiryW m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set c : ℂ := ((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 / (((n + 2 : ℕ) : ℂ)))
  have hF := (isGeneralizedAirySolution_F n (-1)).comp_mul c
  have hG := (isGeneralizedAirySolution_G n (-1)).comp_mul c
  rw [olver_scale_pow, generalizedAiryOrder_cast] at hF hG
  set p : ℂ := (((n + 2 : ℕ) : ℂ))⁻¹
  have h := ((hF.const_mul (Gamma p * Gamma (1 - p))).add
    (hG.const_mul (Gamma (-p) / (((n + 2 : ℕ) : ℂ)) ^ (2 * p) * Gamma (1 + p)))).const_mul
      ((2 : ℂ) ^ ((((n + 2 : ℕ) : ℂ) + 2) / (2 * ((n + 2 : ℕ) : ℂ))) / (2 * (π : ℂ) ^ (1 / 2 : ℂ)))
  have hc : c = ((((n + 2 : ℕ) : ℂ)) / 2) ^ (2 * p) := by simp only [c, p]; ring_nf
  have harg : ∀ t : ℂ, -(c * t) ^ (n + 2) / (((n + 2 : ℕ) : ℂ)) ^ 2 =
      -1 * (c * t) ^ (n + 2) / ((n : ℂ) + 2) ^ 2 := fun t => by push_cast; ring
  have h' := h.congr (g := olverAiryW (n + 2)) (fun t => by
    simp only [olverAiryW]
    rw [← hc, harg]
    ring) (fun t => rfl)
  rw [h'.deriv_deriv, Nat.add_sub_cancel]
  ring

/-- Each rotation `t ↦ U_m(t e^{-2jπi/m})` also solves `w'' = (m²/4) t^{m-2} w`
(DLMF 9.13.18). -/
@[dlmf 9.13.E18]
theorem olverAiry_rotated_solution {m : ℕ} (hm : 3 ≤ m) (j : ℤ) (z : ℂ) :
    deriv (deriv (fun t => olverAiryU m (t * exp (-2 * j * π * I / m)))) z =
      (m : ℂ) ^ 2 / 4 * z ^ (m - 2) * olverAiryU m (z * exp (-2 * j * π * I / m)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hm : (((n + 2 : ℕ) : ℂ)) ≠ 0 := by norm_cast
  have hω : exp (-2 * j * π * I / ((n + 2 : ℕ) : ℂ)) ^ (n + 2) = 1 := by
    rw [← exp_nat_mul, show (((n + 2 : ℕ) : ℕ) : ℂ) * (-2 * j * π * I / ((n + 2 : ℕ) : ℂ)) =
      (-j : ℤ) * (2 * π * I) by
        have : (n : ℂ) + 2 ≠ 0 := by norm_cast
        push_cast; field_simp, exp_int_mul_two_pi_mul_I]
  have h := (isGeneralizedAirySolution_olverAiryU n).comp_mul
      (exp (-2 * j * π * I / ((n + 2 : ℕ) : ℂ)))
  rw [hω, mul_one] at h
  have h' := h.congr (g := fun t =>
      olverAiryU (n + 2) (t * exp (-2 * j * π * I / ((n + 2 : ℕ) : ℂ))))
    (fun t => by simp only [mul_comm]) (fun t => rfl)
  rw [h'.deriv_deriv, Nat.add_sub_cancel]

/-- The Smirnov argument `w(t) = -t^m/m²` as a complex number. -/
@[expose]
def smirnovArg (m t : ℝ) : ℂ := ((-(t ^ m / m ^ 2) : ℝ) : ℂ)

/-- The defining equation of `smirnovArg`. -/
theorem smirnovArg_def (m t : ℝ) : smirnovArg m t = ((-(t ^ m / m ^ 2) : ℝ) : ℂ) := rfl

/-- Derivative of `₀F̃₁(;c; -t^m/m²)` on `t > 0`. -/
theorem hasDerivAt_smirnovF (m : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {c} (smirnovArg m t))
      (((-(t ^ (m - 1) / m)) : ℝ) *
          regularizedHGFun (∅ : Multiset ℂ) {c + 1} (smirnovArg m t)) t := by
  have hw : HasDerivAt (fun t : ℝ => -(t ^ m / m ^ 2)) (-(m * t ^ (m - 1) / m ^ 2)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const _).neg
  have h := (DLMF.Bessel.hasDerivAt_regularized0F1 c (smirnovArg m t)).comp t hw.ofReal_comp
  refine h.congr_deriv ?_
  rw [mul_comm]
  congr 1
  push_cast
  field_simp

/-- The even Smirnov solution `₀F̃₁(;1-1/m;-t^m/m²)` of `y'' + t^{m-2} y = 0` on `t > 0`. -/
theorem smirnov_even_ode {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => regularizedHGFun (∅ : Multiset ℂ) {1 - 1 / (m : ℂ)} (smirnovArg m t))
        (((-(t ^ (m - 1) / m)) : ℝ) *
          regularizedHGFun (∅ : Multiset ℂ) {2 - 1 / (m : ℂ)} (smirnovArg m t)) t ∧
      HasDerivAt (fun t : ℝ => (((-(t ^ (m - 1) / m)) : ℝ) : ℂ) *
          regularizedHGFun (∅ : Multiset ℂ) {2 - 1 / (m : ℂ)} (smirnovArg m t))
        (-((t ^ (m - 2) : ℝ) : ℂ) *
          regularizedHGFun (∅ : Multiset ℂ) {1 - 1 / (m : ℂ)} (smirnovArg m t)) t := by
  have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  refine ⟨(hasDerivAt_smirnovF m _ ht).congr_deriv (by ring_nf), ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ (m - 1) / m)) (-((m - 1) * t ^ (m - 1 - 1) / m)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const _).neg
  have h2 := hasDerivAt_smirnovF m (2 - 1 / (m : ℂ)) ht
  refine (h1.ofReal_comp.mul h2).congr_deriv ?_
  have hc := regularizedHGFun_empty_singleton_eq_mul_add_mul (c := 1 - 1 / (m : ℂ)) (c₁ := 2 - 1 /
      (m : ℂ))
    (c₂ := 2 - 1 / (m : ℂ) + 1) (by ring) (by ring) (smirnovArg m t)
  rw [hc]
  have e1 : t ^ (m - 1) * t ^ (m - 1) = t ^ (m - 2) * t ^ m := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
  have e1c : ((t ^ (m - 1) : ℝ) : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) =
      ((t ^ (m - 2) : ℝ) : ℂ) * ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e1
  generalize regularizedHGFun (∅ : Multiset ℂ) {2 - 1 / (m : ℂ)} (smirnovArg m t) = A
  generalize regularizedHGFun (∅ : Multiset ℂ) {2 - 1 / (m : ℂ) + 1} (smirnovArg m t) = B
  simp only [smirnovArg, show m - 1 - 1 = m - 2 by ring]
  push_cast
  field_simp
  linear_combination B * e1c

/-- The odd Smirnov solution `t ₀F̃₁(;1+1/m;-t^m/m²)` of `y'' + t^{m-2} y = 0` on `t > 0`. -/
theorem smirnov_odd_ode {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) *
          regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ)} (smirnovArg m t))
        (regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ)} (smirnovArg m t) +
          (((-(t ^ m / m)) : ℝ) : ℂ) *
            regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ) + 1} (smirnovArg m t)) t ∧
      HasDerivAt (fun t : ℝ =>
          regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ)} (smirnovArg m t) +
          (((-(t ^ m / m)) : ℝ) : ℂ) *
            regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ) + 1} (smirnovArg m t))
        (-((t ^ (m - 2) : ℝ) : ℂ) * ((t : ℂ) *
          regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ)} (smirnovArg m t))) t := by
  have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hF1 := hasDerivAt_smirnovF m (1 + 1 / (m : ℂ)) ht
  have hF2 := hasDerivAt_smirnovF m (1 + 1 / (m : ℂ) + 1) ht
  have e0 : t * t ^ (m - 1) = t ^ m := by
    rw [mul_comm, ← Real.rpow_add_one ht.ne']; ring_nf
  have e0c : (t : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) = ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e0
  constructor
  · refine ((hasDerivAt_id t).ofReal_comp.mul hF1).congr_deriv ?_
    simp only [id]
    push_cast
    linear_combination (-(1 / (m : ℂ)) *
      regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ) + 1} (smirnovArg m t)) * e0c
  · have h1 : HasDerivAt (fun t : ℝ => -(t ^ m / m)) (-(m * t ^ (m - 1) / m)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const _).neg
    refine (hF1.add (h1.ofReal_comp.mul hF2)).congr_deriv ?_
    have hc := regularizedHGFun_empty_singleton_eq_mul_add_mul (c := 1 + 1 / (m : ℂ)) (c₁ := 1 + 1 /
        (m : ℂ) + 1)
      (c₂ := 1 + 1 / (m : ℂ) + 1 + 1) (by ring) (by ring) (smirnovArg m t)
    rw [hc]
    have e1 : t ^ (m - 2) * t = t ^ (m - 1) := by
      rw [← Real.rpow_add_one ht.ne']; ring_nf
    have e1c : ((t ^ (m - 2) : ℝ) : ℂ) * (t : ℂ) = ((t ^ (m - 1) : ℝ) : ℂ) := by exact_mod_cast e1
    generalize regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ) + 1} (smirnovArg m t) = A
    generalize regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ) + 1 + 1} (smirnovArg m t) = B
    simp only [smirnovArg]
    push_cast
    field_simp
    linear_combination (-(-((m : ℂ) * ((m : ℂ) + 1) * A) + ((t ^ m : ℝ) : ℂ) * B)) * e1c

/-- On `t > 0`, `t^{1/2} J_ν((2/m) t^{m/2})` is `m^{-ν} t^{1/2+mν/2} ₀F̃₁(;ν+1;-t^m/m²)`. -/
theorem cpow_half_mul_besselJ_smirnov {m : ℝ} (hm : 0 < m) (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (1 / 2 : ℂ) * besselJ (ν : ℂ) (2 / (m : ℂ) * (t : ℂ) ^ ((m : ℂ) / 2)) =
      ((m ^ (-ν) * t ^ (1 / 2 + m * ν / 2) : ℝ) : ℂ) *
        regularizedHGFun (∅ : Multiset ℂ) {(ν : ℂ) + 1} (smirnovArg m t) := by
  have hz : 2 / (m : ℂ) * (t : ℂ) ^ ((m : ℂ) / 2) = ((2 / m * t ^ (m / 2) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow ht.le]; push_cast; ring
  rw [hz, DLMF.Bessel.besselJ_eq_regularized]
  have hw : -((((2 / m * t ^ (m / 2) : ℝ) : ℂ)) ^ 2 / 4) = smirnovArg m t := by
    rw [smirnovArg]
    have : (2 / m * t ^ (m / 2)) ^ 2 / 4 = t ^ m / m ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (m / 2)), ← Real.rpow_mul ht.le]
      field_simp
      norm_num
    rw [← this]; push_cast; ring
  rw [hw]
  have h2 : ((2 / m * t ^ (m / 2) : ℝ) : ℂ) / 2 = ((t ^ (m / 2) / m : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2, ← ofReal_cpow (by positivity), show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ht.le, ← mul_assoc, ← ofReal_mul]
  congr 2
  rw [Real.div_rpow (by positivity) hm.le, ← Real.rpow_mul ht.le, Real.rpow_neg hm.le,
    Real.rpow_add ht]
  field_simp

/-- From a local representation `f = K Y` on `t > 0` with `Y'' = -t^{m-2} Y`, the ODE for `f`. -/
theorem smirnov_ode_of_eq {f Y Y' : ℝ → ℂ} {m x : ℝ} (hx : 0 < x) (K : ℂ)
    (hf : ∀ t, 0 < t → f t = K * Y t)
    (hY : ∀ t, 0 < t → HasDerivAt Y (Y' t) t ∧
      HasDerivAt Y' (-((t ^ (m - 2) : ℝ) : ℂ) * Y t) t) :
    deriv (deriv f) x + (x ^ (m - 2) : ℝ) • f x = 0 := by
  have hev2 : deriv f =ᶠ[𝓝 x] fun t => K * Y' t := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    have hev : f =ᶠ[𝓝 t] fun t => K * Y t := by
      filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u) using hf u hu
    rw [hev.deriv_eq]
    exact ((hY t ht).1.const_mul K).deriv
  rw [hev2.deriv_eq, ((hY x hx).2.const_mul K).deriv, hf x hx, Complex.real_smul]
  ring

/-- Smirnov's `U₁(x, α)` solves `w'' + x^α w = 0` on `x > 0`, for `α > -2` (DLMF 9.13.19). -/
@[dlmf 9.13.E19]
theorem smirnovAiryU1_ode {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    deriv (deriv (fun t : ℝ => smirnovAiryU1 t α)) x + (x ^ α : ℝ) • smirnovAiryU1 x α = 0 := by
  set m : ℝ := α + 2 with hmdef
  have hm : 0 < m := by linarith
  have hαm : α = m - 2 := by ring
  have hmc : (α : ℂ) + 2 = (m : ℂ) := by push_cast [hmdef]; ring
  have key := smirnov_ode_of_eq (m := m) (f := fun t : ℝ => smirnovAiryU1 t α) hx
    (((α + 2 : ℝ) : ℂ) ^ (-1 / ((α : ℂ) + 2)) * Gamma (((α : ℂ) + 1) / (α + 2)) *
      ((m ^ (-(-1 / m)) * 1 : ℝ) : ℂ))
    (Y := fun t => regularizedHGFun (∅ : Multiset ℂ) {1 - 1 / (m : ℂ)} (smirnovArg m t))
    (fun t ht => by
      have h := cpow_half_mul_besselJ_smirnov hm (-1 / m) ht
      rw [show 1 / 2 + m * (-1 / m) / 2 = 0 by field_simp; ring, Real.rpow_zero,
        show ((-1 / m : ℝ) : ℂ) + 1 = 1 - 1 / (m : ℂ) by push_cast; ring] at h
      simp only [smirnovAiryU1]
      rw [hmc, mul_assoc _ ((t : ℂ) ^ (1 / 2 : ℂ)),
        show (-1 / (m : ℂ)) = ((-1 / m : ℝ) : ℂ) by push_cast; ring, h]
      ring)
    (fun t ht => smirnov_even_ode hm ht)
  rw [← hαm] at key
  exact key

/-- Smirnov's `U₂(x, α)` solves `w'' + x^α w = 0` on `x > 0`, for `α > -2` (DLMF 9.13.19). -/
@[dlmf 9.13.E19]
theorem smirnovAiryU2_ode {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    deriv (deriv (fun t : ℝ => smirnovAiryU2 t α)) x + (x ^ α : ℝ) • smirnovAiryU2 x α = 0 := by
  set m : ℝ := α + 2 with hmdef
  have hm : 0 < m := by linarith
  have hαm : α = m - 2 := by ring
  have hmc : (α : ℂ) + 2 = (m : ℂ) := by push_cast [hmdef]; ring
  have key := smirnov_ode_of_eq (m := m) (f := fun t : ℝ => smirnovAiryU2 t α) hx
    (((α + 2 : ℝ) : ℂ) ^ (1 / ((α : ℂ) + 2)) * Gamma (((α : ℂ) + 3) / (α + 2)) *
      ((m ^ (-(1 / m)) : ℝ) : ℂ))
    (Y := fun t => (t : ℂ) * regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / (m : ℂ)} (smirnovArg m t))
    (fun t ht => by
      have h := cpow_half_mul_besselJ_smirnov hm (1 / m) ht
      rw [show 1 / 2 + m * (1 / m) / 2 = 1 by field_simp; ring, Real.rpow_one,
        show ((1 / m : ℝ) : ℂ) + 1 = 1 + 1 / (m : ℂ) by push_cast; ring] at h
      simp only [smirnovAiryU2]
      rw [hmc, mul_assoc _ ((t : ℂ) ^ (1 / 2 : ℂ)),
        show (1 / (m : ℂ)) = ((1 / m : ℝ) : ℂ) by push_cast; ring, h]
      push_cast
      ring)
    (fun t ht => smirnov_odd_ode hm ht)
  rw [← hαm] at key
  exact key

/-- Smirnov's `U₁` as a regularized `₀F₁` on `x > 0`. -/
lemma smirnovAiryU1_eq {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    smirnovAiryU1 x α = Gamma (1 - 1 / ((α + 2 : ℝ) : ℂ)) *
      regularizedHGFun (∅ : Multiset ℂ) {1 - 1 / ((α + 2 : ℝ) : ℂ)} (smirnovArg (α + 2) x) := by
  have hm : 0 < α + 2 := by linarith
  have h := cpow_half_mul_besselJ_smirnov hm (-1 / (α + 2)) hx
  rw [show 1 / 2 + (α + 2) * (-1 / (α + 2)) / 2 = 0 by field_simp; ring, Real.rpow_zero,
    show ((-1 / (α + 2) : ℝ) : ℂ) + 1 = 1 - 1 / ((α + 2 : ℝ) : ℂ) by push_cast; ring] at h
  have hmc : (α : ℂ) + 2 = ((α + 2 : ℝ) : ℂ) := by push_cast; ring
  have hm0 : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hg : ((α : ℂ) + 1) / ((α + 2 : ℝ) : ℂ) = 1 - 1 / ((α + 2 : ℝ) : ℂ) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hm0]; push_cast; ring
  simp only [smirnovAiryU1]
  rw [hmc, mul_assoc _ ((x : ℂ) ^ (1 / 2 : ℂ)),
    show (-1 / ((α + 2 : ℝ) : ℂ)) = ((-1 / (α + 2) : ℝ) : ℂ) by push_cast; ring, h,
    ← ofReal_cpow hm.le, hg]
  rw [mul_comm _ (Gamma _), mul_assoc, ← mul_assoc (((α + 2) ^ (-1 / (α + 2)) : ℝ) : ℂ),
    ← ofReal_mul, Real.rpow_neg hm.le, neg_div, Real.rpow_neg hm.le, inv_inv, mul_one,
    inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

/-- Smirnov's `U₂` as `x` times a regularized `₀F₁` on `x > 0`. -/
lemma smirnovAiryU2_eq {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    smirnovAiryU2 x α = Gamma (1 + 1 / ((α + 2 : ℝ) : ℂ)) * ((x : ℂ) *
      regularizedHGFun (∅ : Multiset ℂ) {1 + 1 / ((α + 2 : ℝ) : ℂ)} (smirnovArg (α + 2) x)) := by
  have hm : 0 < α + 2 := by linarith
  have h := cpow_half_mul_besselJ_smirnov hm (1 / (α + 2)) hx
  rw [show 1 / 2 + (α + 2) * (1 / (α + 2)) / 2 = 1 by field_simp; ring, Real.rpow_one,
    show ((1 / (α + 2) : ℝ) : ℂ) + 1 = 1 + 1 / ((α + 2 : ℝ) : ℂ) by push_cast; ring] at h
  have hmc : (α : ℂ) + 2 = ((α + 2 : ℝ) : ℂ) := by push_cast; ring
  have hm0 : ((α + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hg : ((α : ℂ) + 3) / ((α + 2 : ℝ) : ℂ) = 1 + 1 / ((α + 2 : ℝ) : ℂ) := by
    rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_one_iff_eq hm0]; push_cast; ring
  simp only [smirnovAiryU2]
  rw [hmc, mul_assoc _ ((x : ℂ) ^ (1 / 2 : ℂ)),
    show (1 / ((α + 2 : ℝ) : ℂ)) = ((1 / (α + 2) : ℝ) : ℂ) by push_cast; ring, h,
    ← ofReal_cpow hm.le, hg]
  have hr : (α + 2) ^ (1 / (α + 2)) * ((α + 2) ^ (-(1 / (α + 2))) * x) = x := by
    rw [Real.rpow_neg hm.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [mul_comm _ (Gamma _), mul_assoc, ← mul_assoc (((α + 2) ^ (1 / (α + 2)) : ℝ) : ℂ),
    ← ofReal_mul, hr]
  push_cast
  rfl

/-- For even `m`, `W_m(t) + W_m(-t)` isolates the even fundamental solution. -/
theorem olverAiryW_add_neg {m : ℕ} (hme : Even m) (t : ℂ) :
    olverAiryW m t + olverAiryW m (-t) =
      2 * ((2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) / (2 * (π : ℂ) ^ (1 / 2 : ℂ))) *
        (Gamma (m : ℂ)⁻¹ * Gamma (1 - (m : ℂ)⁻¹)) *
          regularizedHGFun ∅ {1 - (m : ℂ)⁻¹}
            (-(((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t) ^ m / (m : ℂ) ^ 2) := by
  simp only [olverAiryW]
  rw [mul_neg, hme.neg_pow]
  ring

/-- For even `m`, `W_m(t) - W_m(-t)` isolates the odd fundamental solution. -/
theorem olverAiryW_sub_neg {m : ℕ} (hme : Even m) (t : ℂ) :
    olverAiryW m t - olverAiryW m (-t) =
      2 * ((2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) / (2 * (π : ℂ) ^ (1 / 2 : ℂ))) *
        (Gamma (-(m : ℂ)⁻¹) / (m : ℂ) ^ (2 * (m : ℂ)⁻¹) * Gamma (1 + (m : ℂ)⁻¹)) *
          ((((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t) * regularizedHGFun ∅ {1 + (m : ℂ)⁻¹}
            (-(((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t) ^ m / (m : ℂ) ^ 2)) := by
  simp only [olverAiryW]
  rw [mul_neg, hme.neg_pow]
  ring

/-- The Olver variable `((m/2)^{2/m} t)` as a complex number, and its Smirnov argument. -/
theorem smirnovAiryVariable_ofReal (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ((((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t : ℝ) : ℂ) = ((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t ∧
      smirnovArg (m : ℝ) (((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t) =
        -(((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t) ^ m / (m : ℂ) ^ 2 := by
  have h1 : ((((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t : ℝ) : ℂ) =
      ((m : ℂ) / 2) ^ (2 * (m : ℂ)⁻¹) * t := by
    rw [ofReal_mul, ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  refine ⟨h1, ?_⟩
  rw [smirnovArg, ← h1, Real.rpow_natCast]
  push_cast
  ring

/-- Olver's relation for the first generalized Smirnov–Airy function (DLMF 9.13.23).
DLMF defines `W_m(±t)` for even `m` in 9.13.17. Evenness is essential: for odd `m`,
the term of order `t^m` in `W_m(-t)` does not cancel. -/
@[dlmf 9.13.E23]
theorem smirnovAiryU1_olver {m : ℕ} (hm : 3 ≤ m) (hme : Even m) {t : ℝ} (ht : 0 < t) :
    smirnovAiryU1 (((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t) (m - 2 : ℝ) =
      ((π : ℂ) ^ (1 / 2 : ℂ) / ((2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) * Gamma (1 / (m : ℂ)))) *
          (olverAiryW m t + olverAiryW m (-t)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx : 0 < ((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t := by positivity
  rw [smirnovAiryU1_eq (by linarith) hx, show (m : ℝ) - 2 + 2 = m by ring,
    (smirnovAiryVariable_ofReal m (by omega) t).2, olverAiryW_add_neg hme]
  have hmc : (((m : ℕ) : ℝ) : ℂ) = (m : ℂ) := ofReal_natCast m
  rw [hmc, one_div]
  have hG : Gamma (m : ℂ)⁻¹ ≠ 0 := by
    refine Gamma_ne_zero fun k hk => ?_
    have := congrArg Complex.re hk
    simp at this
    have : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpi : (π : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  field_simp
  exact (mul_div_cancel_right₀ _ (by rwa [one_div])).symm

/-- Olver's relation for the second generalized Smirnov–Airy function (DLMF 9.13.24).
DLMF defines `W_m(±t)` for even `m` in 9.13.17. Evenness is essential: for odd `m`,
the term of order `t^m` in `W_m(-t)` does not cancel. -/
@[dlmf 9.13.E24]
theorem smirnovAiryU2_olver {m : ℕ} (hm : 3 ≤ m) (hme : Even m) {t : ℝ} (ht : 0 < t) :
    smirnovAiryU2 (((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t) (m - 2 : ℝ) =
      ((π : ℂ) ^ (1 / 2 : ℂ) * (m : ℂ) ^ (2 / (m : ℂ)) /
          ((2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) * Gamma (-1 / (m : ℂ)))) *
          (olverAiryW m t - olverAiryW m (-t)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx : 0 < ((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t := by positivity
  rw [smirnovAiryU2_eq (by linarith) hx, show (m : ℝ) - 2 + 2 = m by ring,
    (smirnovAiryVariable_ofReal m (by omega) t).2, (smirnovAiryVariable_ofReal m (by omega) t).1,
    olverAiryW_sub_neg hme]
  have hmc : (((m : ℕ) : ℝ) : ℂ) = (m : ℂ) := ofReal_natCast m
  rw [hmc, one_div, neg_div, one_div, div_eq_mul_inv (2 : ℂ)]
  have hG : Gamma (-(m : ℂ)⁻¹) ≠ 0 := by
    refine Gamma_ne_zero fun k hk => ?_
    have := congrArg Complex.re hk
    simp at this
    have h1 : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m))
    have h0 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at this; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have h2 : (2 : ℂ) ^ (((m : ℂ) + 2) / (2 * m)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpi : (π : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hmm : (m : ℂ) ^ (2 * (m : ℂ)⁻¹) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (by omega : m ≠ 0)))
  field_simp
  exact (mul_div_cancel_right₀ _ (by rwa [one_div])).symm

/-- Smirnov/Olver variable conversion, DLMF 9.13.22. -/
@[expose,
  dlmf 9.13.E22]
def smirnovAiryVariable (m : ℕ) (t : ℝ) : ℝ := ((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t

/-- The defining equation of `smirnovAiryVariable`. -/
theorem smirnovAiryVariable_def (m : ℕ) (t : ℝ) :
    smirnovAiryVariable m t = ((m : ℝ) / 2) ^ (2 / (m : ℝ)) * t := rfl

end DLMF.Airy
