/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Heun.Basic.Equation
import DLMF.Heun.IntegralPath
import DLMF.Heun.KernelAngles
import DLMFMathlib.Analysis.Complex.BivariateCalculus
import DLMFMathlib.MeasureTheory.Integral.PathParametric
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Heun quadratures and integral equations

Hermite–Darboux quadratures and type-I integral equations follow DLMF §§31.8
and 31.10. Open-set hypotheses specify analytic branches and primitive data
for the complex integrals.

## Main results

* `heun_hermiteDarboux`.
* `heun_hermiteDarboux_example₁`.
* `heun_hermiteDarboux_example₂`.
* `heun_integral_typeI`.
* `heun_kernel_typeI_angles`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology Real
variable {a q α β γ δ ε : ℂ}

namespace DLMF.Heun

variable {a q α β γ δ ε : ℂ}

/-! ### Solutions via quadratures (§31.8) -/

/-- DLMF 31.8.1–31.8.3: for half-odd-integer exponent parameters `β - α = m₀ + 1/2`,
`γ = -m₁ + 1/2`, `δ = -m₂ + 1/2`, `ε = -m₃ + 1/2` (`m_k ∈ ℕ`), with `N = m₀ + m₁ + m₂ + m₃` and
`g = ½ max(2 max m_k, 1 + N - (1 + (-1)^N)(1/2 + min m_k))`, there are a polynomial
`Ψ(λ, z)` of degree `g` in `λ` and `N` in `z` and a spectral polynomial `P(λ)` of degree
`2g + 1` (the curve `Γ : ν² = P(λ)`) such that for every `λ = -4q`: `z ↦ Ψ(λ, z)` solves the
third-order equation for products of two solutions of Heun's equation, and for `ν² = P(λ)` the
functions `w_± = √Ψ exp(±(iν/2) ∫ t^{m₁}(t-1)^{m₂}(t-a)^{m₃}/(Ψ √(t(t-1)(t-a))) dt)` (31.8.2)
solve Heun's equation, for any analytic branches of the square roots and of the primitive on an
open set. Stated for natural indices `m_k`. -/
@[dlmf 31.8.E1, dlmf 31.8.E2, dlmf 31.8.E3]
theorem heun_hermiteDarboux (ha0 : a ≠ 0) (ha1 : a ≠ 1) (m : Fin 4 → ℕ)
    (hβα : β - α = m 0 + 1 / 2) (hγ : γ = -(m 1 : ℂ) + 1 / 2) (hδ : δ = -(m 2 : ℂ) + 1 / 2)
    (hε : ε = -(m 3 : ℂ) + 1 / 2) (hF : α + β + 1 = γ + δ + ε) :
    let N := m 0 + m 1 + m 2 + m 3
    let g := max (max (max (m 0) (m 1)) (max (m 2) (m 3)))
      (if Even N then N / 2 - min (min (m 0) (m 1)) (min (m 2) (m 3)) else (N + 1) / 2)
    ∃ (Ψ : Polynomial (Polynomial ℂ)) (P : Polynomial ℂ),
      Ψ.natDegree = N ∧ (∀ i, (Ψ.coeff i).natDegree ≤ g) ∧ P.natDegree = 2 * g + 1 ∧
      ∀ (lam : ℂ), let ψ : ℂ → ℂ := fun z => (Ψ.map (Polynomial.evalRingHom lam)).eval z
        let p := heunCoeffP a γ δ ε
        let r := heunCoeffR a (-lam / 4) α β
        (∀ z, z ≠ 0 → z ≠ 1 → z ≠ a →
          iteratedDeriv 3 ψ z + 3 * p z * iteratedDeriv 2 ψ z +
            (2 * p z ^ 2 + deriv p z + 4 * r z) * deriv ψ z +
            (4 * p z * r z + 2 * deriv r z) * ψ z = 0) ∧
        ∀ (ν : ℂ), ν ^ 2 = P.eval lam →
          ∀ (U : Set ℂ) (S R G : ℂ → ℂ), IsOpen U → (∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a) →
            (∀ z ∈ U, S z ^ 2 = ψ z ∧ R z ^ 2 = z * (z - 1) * (z - a) ∧ ψ z ≠ 0) →
            AnalyticOnNhd ℂ S U → AnalyticOnNhd ℂ R U →
            (∀ z ∈ U, HasDerivAt G (z ^ m 1 * (z - 1) ^ m 2 * (z - a) ^ m 3 / (ψ z * R z)) z) →
            IsHeunSolutionOn a (-lam / 4) α β γ δ ε (fun z => S z * cexp (I * ν / 2 * G z)) U ∧
            IsHeunSolutionOn a (-lam / 4) α β γ δ ε
                (fun z => S z * cexp (-(I * ν / 2 * G z))) U := by
  sorry

/-- Riccati form: if `w' = Λ w` and `Λ' + Λ² + pΛ + r = 0` on an open set, then `w` solves
`w'' + p w' + r w = 0` there. -/
private lemma isLinearODE2On_of_riccati {p r w Λ Λ' : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hw : ∀ z ∈ U, HasDerivAt w (Λ z * w z) z) (hΛ : ∀ z ∈ U, HasDerivAt Λ (Λ' z) z)
    (hR : ∀ z ∈ U, r z + p z * Λ z + Λ z ^ 2 + Λ' z = 0) : IsLinearODE2On p r w U := by
  have h1 : IsLinearODE2On (fun z => p z + 2 * Λ z) 0 (fun _ => (1 : ℂ)) U := by
    refine IsLinearODE2On.mk (fun z _ => differentiableAt_const _) (fun z _ => ?_)
    have : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := funext fun _ => deriv_const _ _
    rw [this]
    simpa using hasDerivAt_const z (0 : ℂ)
  have h := isLinearODE2On_gauge_mul (p := p) (r := r) hU hw hΛ (fun z _ => rfl)
    (fun z hz => by rw [Pi.zero_apply]; linear_combination -(hR z hz)) h1
  simpa using h

/-- Derivative of an analytic square root: if `S² = Ψ` near `z` and `S z ≠ 0`, then
`S' = Ψ'/(2S)`. -/
private lemma hasDerivAt_of_sq_eq {S Ψ : ℂ → ℂ} {Ψ' z : ℂ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hS : ∀ x ∈ U, S x ^ 2 = Ψ x) (hSa : AnalyticAt ℂ S z) (hΨ : HasDerivAt Ψ Ψ' z)
    (hS0 : S z ≠ 0) : HasDerivAt S (Ψ' / (2 * S z)) z := by
  have hd := hSa.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun x => S x ^ 2) (2 * S z * deriv S z) z := by
    convert hd.pow 2 using 1; ring
  have hev : (fun x => S x ^ 2) =ᶠ[𝓝 z] Ψ :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun x hx => hS x hx
  have h3 := h2.congr_of_eventuallyEq hev.symm
  have huniq := h3.unique hΨ
  convert hd using 1
  field_simp
  linear_combination -huniq

/-- DLMF 31.8.4: for `𝐦 = (1, 1, 0, 0)` (so `α = -1`, `β = 1/2`, `γ = -1/2`, `δ = ε = 1/2`),
`Ψ_{1,2} = z² + λz + a` and `ν² = (λ + a + 1)(λ² - 4a)`: the functions 31.8.2 solve Heun's
equation with `q = -λ/4`, for any analytic branches on an open set. -/
@[dlmf 31.8.E4, dlmf 31.8.E2]
theorem heun_hermiteDarboux_example₁ {lam ν : ℂ}
    (hν : ν ^ 2 = (lam + a + 1) * (lam ^ 2 - 4 * a)) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a ∧ z ^ 2 + lam * z + a ≠ 0) {S R G : ℂ → ℂ}
    (hS : ∀ z ∈ U, S z ^ 2 = z ^ 2 + lam * z + a) (hR : ∀ z ∈ U, R z ^ 2 = z * (z - 1) * (z - a))
    (hSa : AnalyticOnNhd ℂ S U) (hRa : AnalyticOnNhd ℂ R U)
    (hG : ∀ z ∈ U, HasDerivAt G (z / ((z ^ 2 + lam * z + a) * R z)) z) (s : ℂ)
    (hs : s = 1 ∨ s = -1) :
    IsHeunSolutionOn a (-lam / 4) (-1) (1 / 2) (-1 / 2) (1 / 2) (1 / 2)
      (fun z => S z * cexp (s * (I * ν / 2) * G z)) U := by
  have hc2 : (s * (I * ν / 2)) ^ 2 = -((lam + a + 1) * (lam ^ 2 - 4 * a)) / 4 := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [mul_pow, div_pow, mul_pow, hs2, I_sq, hν]; ring
  generalize s * (I * ν / 2) = c at hc2 ⊢
  have hΨd : ∀ z, HasDerivAt (fun x : ℂ => x ^ 2 + lam * x + a) (2 * z + lam) z := fun z =>
    (((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul lam)).add_const a
      |>.congr_deriv (by simp)
  have hPd : ∀ z, HasDerivAt (fun x : ℂ => x * (x - 1) * (x - a))
      (3 * z ^ 2 - 2 * (1 + a) * z + a) z := fun z =>
    ((hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)).mul ((hasDerivAt_id z).sub_const a)
      |>.congr_deriv (by simp; ring)
  have hfacts : ∀ z ∈ U, z ≠ 0 ∧ z - 1 ≠ 0 ∧ z - a ≠ 0 ∧ z ^ 2 + lam * z + a ≠ 0 ∧
      R z ≠ 0 ∧ S z ≠ 0 := by
    intro z hz
    obtain ⟨h0, h1, h2, h3⟩ := hUs z hz
    have hP0 : z * (z - 1) * (z - a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2)
    refine ⟨h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2, h3, fun h => hP0 ?_, fun h => h3 ?_⟩
    · rw [← hR z hz, h]; ring
    · rw [← hS z hz, h]; ring
  refine isLinearODE2On_of_riccati
    (Λ := fun z => (2 * z + lam) / (2 * (z ^ 2 + lam * z + a)) + c * z /
      ((z ^ 2 + lam * z + a) * R z))
    (Λ' := fun z => (2 * (z ^ 2 + lam * z + a) - (2 * z + lam) ^ 2) /
        (2 * (z ^ 2 + lam * z + a) ^ 2) + c * z / ((z ^ 2 + lam * z + a) * R z) *
      (1 / z - (2 * z + lam) / (z ^ 2 + lam * z + a) -
        (3 * z ^ 2 - 2 * (1 + a) * z + a) / (2 * (z * (z - 1) * (z - a))))) hU
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + lam) + a ≠ 0 := by convert h3 using 1; ring
    have hSd := hasDerivAt_of_sq_eq hU hz hS (hSa z hz) (hΨd z) h5
    have hEd := (((hG z hz).const_mul c)).cexp
    refine (hSd.mul hEd).congr_deriv ?_
    rw [← hS z hz]
    field_simp
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + lam) + a ≠ 0 := by convert h3 using 1; ring
    have hRd := hasDerivAt_of_sq_eq hU hz hR (hRa z hz) (hPd z) h4
    have hP0 : z * (z - 1) * (z - a) ≠ 0 := by rw [← hR z hz]; exact pow_ne_zero _ h4
    have hAd := ((((hasDerivAt_id z).const_mul 2).add_const lam).div ((hΨd z).const_mul 2)
        (mul_ne_zero two_ne_zero h3))
    have hBd := ((hasDerivAt_id z).const_mul c).div ((hΨd z).mul hRd) (mul_ne_zero h3 h4)
    refine (hAd.add hBd).congr_deriv ?_
    have hRz : R z ^ 2 = z * (z - 1) * (z - a) := hR z hz
    simp only [id, Pi.mul_apply]
    rw [← hRz]
    field_simp
    ring
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + lam) + a ≠ 0 := by convert h3 using 1; ring
    have hRz : R z ^ 2 = z * (z - 1) * (z - a) := hR z hz
    have hP0 : z * (z - 1) * (z - a) ≠ 0 := by rw [← hRz]; exact pow_ne_zero _ h4
    set B := c * z / ((z ^ 2 + lam * z + a) * R z) with hB
    have hB2 : B ^ 2 = c ^ 2 * z ^ 2 / ((z ^ 2 + lam * z + a) ^ 2 * (z * (z - 1) * (z - a))) := by
      rw [hB, div_pow, mul_pow, mul_pow (z ^ 2 + lam * z + a), hRz]
    have E1 : heunCoeffR a (-lam / 4) (-1) (1 / 2) z +
        heunCoeffP a (-1 / 2) (1 / 2) (1 / 2) z * ((2 * z + lam) / (2 * (z ^ 2 + lam * z + a))) +
        ((2 * z + lam) / (2 * (z ^ 2 + lam * z + a))) ^ 2 +
        (2 * (z ^ 2 + lam * z + a) - (2 * z + lam) ^ 2) / (2 * (z ^ 2 + lam * z + a) ^ 2) +
        c ^ 2 * z ^ 2 / ((z ^ 2 + lam * z + a) ^ 2 * (z * (z - 1) * (z - a))) = 0 := by
      rw [hc2]
      simp only [heunCoeffR, heunCoeffP]
      field_simp
      ring
    have E2 : heunCoeffP a (-1 / 2) (1 / 2) (1 / 2) z +
        2 * ((2 * z + lam) / (2 * (z ^ 2 + lam * z + a))) + 1 / z -
        (2 * z + lam) / (z ^ 2 + lam * z + a) -
        (3 * z ^ 2 - 2 * (1 + a) * z + a) / (2 * (z * (z - 1) * (z - a))) = 0 := by
      simp only [heunCoeffP]
      field_simp
      ring
    linear_combination E1 + B * E2 + hB2

/-- DLMF 31.8.5 (as corrected in DLMF 1.0.7): for `𝐦 = (1, -2, 0, 0)` (so `α = 1/2`, `β = 2`,
`γ = 5/2`, `δ = ε = 1/2`), `Ψ_{1,-1} = (z² + (λ + 3a + 3)z + a)/z³` and
`ν² = (λ + 4a + 4)((λ + 3a + 3)² - 4a)`: the functions 31.8.2 (with `t^{m₁} = t^{-2}`) solve
Heun's equation with `q = -λ/4`. -/
@[dlmf 31.8.E5, dlmf 31.8.E2]
theorem heun_hermiteDarboux_example₂ {lam ν : ℂ}
    (hν : ν ^ 2 = (lam + 4 * a + 4) * ((lam + 3 * a + 3) ^ 2 - 4 * a)) {U : Set ℂ}
    (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a ∧ z ^ 2 + (lam + 3 * a + 3) * z + a ≠ 0)
    {S R G : ℂ → ℂ} (hS : ∀ z ∈ U, S z ^ 2 = (z ^ 2 + (lam + 3 * a + 3) * z + a) / z ^ 3)
    (hR : ∀ z ∈ U, R z ^ 2 = z * (z - 1) * (z - a))
    (hSa : AnalyticOnNhd ℂ S U) (hRa : AnalyticOnNhd ℂ R U)
    (hG : ∀ z ∈ U, HasDerivAt G
      (z⁻¹ ^ 2 / ((z ^ 2 + (lam + 3 * a + 3) * z + a) / z ^ 3 * R z)) z) (s : ℂ)
    (hs : s = 1 ∨ s = -1) :
    IsHeunSolutionOn a (-lam / 4) (1 / 2) 2 (5 / 2) (1 / 2) (1 / 2)
      (fun z => S z * cexp (s * (I * ν / 2) * G z)) U := by
  have hc2 : (s * (I * ν / 2)) ^ 2 =
      -((lam + 4 * a + 4) * ((lam + 3 * a + 3) ^ 2 - 4 * a)) / 4 := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [mul_pow, div_pow, mul_pow, hs2, I_sq, hν]; ring
  generalize s * (I * ν / 2) = c at hc2 ⊢
  set μ := lam + 3 * a + 3 with hμ
  have hQd : ∀ z, HasDerivAt (fun x : ℂ => x ^ 2 + μ * x + a) (2 * z + μ) z := fun z =>
    (((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul μ)).add_const a
      |>.congr_deriv (by simp)
  have hPd : ∀ z, HasDerivAt (fun x : ℂ => x * (x - 1) * (x - a))
      (3 * z ^ 2 - 2 * (1 + a) * z + a) z := fun z =>
    ((hasDerivAt_id z).mul ((hasDerivAt_id z).sub_const 1)).mul ((hasDerivAt_id z).sub_const a)
      |>.congr_deriv (by simp; ring)
  have hfacts : ∀ z ∈ U, z ≠ 0 ∧ z - 1 ≠ 0 ∧ z - a ≠ 0 ∧ z ^ 2 + μ * z + a ≠ 0 ∧
      R z ≠ 0 ∧ S z ≠ 0 := by
    intro z hz
    obtain ⟨h0, h1, h2, h3⟩ := hUs z hz
    have hP0 : z * (z - 1) * (z - a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2)
    refine ⟨h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2, h3, fun h => hP0 ?_, fun h => ?_⟩
    · rw [← hR z hz, h]; ring
    · have := hS z hz
      rw [h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at this
      rcases this with h' | h'
      · exact h3 h'
      · exact h0 (pow_eq_zero_iff three_ne_zero |>.1 h')
  have hΨd : ∀ z, z ≠ 0 → HasDerivAt (fun x : ℂ => (x ^ 2 + μ * x + a) / x ^ 3)
      ((2 * z + μ) / z ^ 3 - 3 * (z ^ 2 + μ * z + a) / z ^ 4) z := fun z hz0 =>
    ((hQd z).div ((hasDerivAt_id z).pow 3) (pow_ne_zero 3 hz0)).congr_deriv (by
      simp only [id, Pi.pow_apply]; field_simp; ring)
  refine isLinearODE2On_of_riccati
    (Λ := fun z => ((2 * z + μ) / (2 * (z ^ 2 + μ * z + a)) - 3 / (2 * z)) + c * z /
      ((z ^ 2 + μ * z + a) * R z))
    (Λ' := fun z => ((2 * (z ^ 2 + μ * z + a) - (2 * z + μ) ^ 2) /
        (2 * (z ^ 2 + μ * z + a) ^ 2) + 3 / (2 * z ^ 2)) + c * z / ((z ^ 2 + μ * z + a) * R z) *
      (1 / z - (2 * z + μ) / (z ^ 2 + μ * z + a) -
        (3 * z ^ 2 - 2 * (1 + a) * z + a) / (2 * (z * (z - 1) * (z - a))))) hU
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + μ) + a ≠ 0 := by convert h3 using 1; ring
    have hSd := hasDerivAt_of_sq_eq hU hz hS (hSa z hz) (hΨd z h0) h5
    have hEd := (((hG z hz).const_mul c)).cexp
    refine (hSd.mul hEd).congr_deriv ?_
    have hSz := hS z hz
    have hS2 : (z ^ 2 + μ * z + a) = S z ^ 2 * z ^ 3 := by
      rw [hSz]; field_simp
    rw [hS2]
    field_simp
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + μ) + a ≠ 0 := by convert h3 using 1; ring
    have hRd := hasDerivAt_of_sq_eq hU hz hR (hRa z hz) (hPd z) h4
    have hP0 : z * (z - 1) * (z - a) ≠ 0 := by rw [← hR z hz]; exact pow_ne_zero _ h4
    have hAd := (((((hasDerivAt_id z).const_mul 2).add_const μ).div ((hQd z).const_mul 2)
        (mul_ne_zero two_ne_zero h3)).sub ((hasDerivAt_const z (3 : ℂ)).div
          ((hasDerivAt_id z).const_mul 2) (mul_ne_zero two_ne_zero h0)))
    have hBd := ((hasDerivAt_id z).const_mul c).div ((hQd z).mul hRd) (mul_ne_zero h3 h4)
    refine (hAd.add hBd).congr_deriv ?_
    have hRz : R z ^ 2 = z * (z - 1) * (z - a) := hR z hz
    simp only [id, Pi.mul_apply]
    rw [← hRz]
    field_simp
    ring
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hfacts z hz
    have h3' : z * (z + μ) + a ≠ 0 := by convert h3 using 1; ring
    have hRz : R z ^ 2 = z * (z - 1) * (z - a) := hR z hz
    have hP0 : z * (z - 1) * (z - a) ≠ 0 := by rw [← hRz]; exact pow_ne_zero _ h4
    set B := c * z / ((z ^ 2 + μ * z + a) * R z) with hB
    have hB2 : B ^ 2 = c ^ 2 * z ^ 2 / ((z ^ 2 + μ * z + a) ^ 2 * (z * (z - 1) * (z - a))) := by
      rw [hB, div_pow, mul_pow, mul_pow (z ^ 2 + μ * z + a), hRz]
    have E1 : heunCoeffR a (-lam / 4) (1 / 2) 2 z +
        heunCoeffP a (5 / 2) (1 / 2) (1 / 2) z *
          ((2 * z + μ) / (2 * (z ^ 2 + μ * z + a)) - 3 / (2 * z)) +
        ((2 * z + μ) / (2 * (z ^ 2 + μ * z + a)) - 3 / (2 * z)) ^ 2 +
        ((2 * (z ^ 2 + μ * z + a) - (2 * z + μ) ^ 2) / (2 * (z ^ 2 + μ * z + a) ^ 2) +
          3 / (2 * z ^ 2)) +
        c ^ 2 * z ^ 2 / ((z ^ 2 + μ * z + a) ^ 2 * (z * (z - 1) * (z - a))) = 0 := by
      have hlam : lam = μ - 3 * a - 3 := by rw [hμ]; ring
      have hc2' : c ^ 2 = -((μ + a + 1) * (μ ^ 2 - 4 * a)) / 4 := by
        rw [hc2, hμ]; ring
      clear_value μ
      rw [hc2', hlam]
      simp only [heunCoeffR, heunCoeffP]
      field_simp
      ring
    have E2 : heunCoeffP a (5 / 2) (1 / 2) (1 / 2) z +
        2 * ((2 * z + μ) / (2 * (z ^ 2 + μ * z + a)) - 3 / (2 * z)) + 1 / z -
        (2 * z + μ) / (z ^ 2 + μ * z + a) -
        (3 * z ^ 2 - 2 * (1 + a) * z + a) / (2 * (z * (z - 1) * (z - a))) = 0 := by
      simp only [heunCoeffP]
      field_simp
      ring
    linear_combination E1 + B * E2 + hB2

/-! ### Type I integral equations (§31.10(i)) -/

/-- DLMF 31.10.1–31.10.6: if `w` solves Heun's equation on `V`, the kernel `𝒦(z, t)` solves
`(𝒟_z - 𝒟_t)𝒦 = 0` (31.10.3, Heun's operator 31.10.4), `ρ` is a branch on `V` of the weight
`t^{γ-1}(t-1)^{δ-1}(t-a)^{ε-1}` (31.10.2, given by its logarithmic derivative), and the
contour `C` (a `C¹` path in `V`) is such that the concomitant
`p(t)(∂𝒦/∂t w(t) - 𝒦 dw/dt)`, `p(t) = t(t-1)(t-a)ρ(t)` (31.10.5–31.10.6), takes equal values at
the two ends, then `W(z) = ∫_C 𝒦(z, t) w(t) ρ(t) dt` (31.10.1) is a solution of Heun's
equation.
Stronger than DLMF: Fuchs's relation `α + β + 1 = γ + δ + ε` and the openness of `V` are not
needed. -/
@[dlmf 31.10.E1, dlmf 31.10.E2, dlmf 31.10.E3, dlmf 31.10.E5, dlmf 31.10.E6]
theorem heun_integral_typeI' {U V : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a)
    (hVs : ∀ t ∈ V, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ a) {w ρ : ℂ → ℂ} {K : ℂ → ℂ → ℂ} {C : ℝ → ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ ε w V)
    (hρ : ∀ t ∈ V, HasDerivAt ρ (ρ t * ((γ - 1) / t + (δ - 1) / (t - 1) + (ε - 1) / (t - a))) t)
    (hK : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => K x.1 x.2) (U ×ˢ V))
    (hKpde : ∀ z ∈ U, ∀ t ∈ V,
      heunOperator a α β γ δ ε (fun z' => K z' t) z = heunOperator a α β γ δ ε (K z) t)
    (hC : ContDiffOn ℝ 1 C (Icc 0 1)) (hCV : ∀ s ∈ Icc (0 : ℝ) 1, C s ∈ V)
    (hbd : ∀ z ∈ U,
      C 1 * (C 1 - 1) * (C 1 - a) * ρ (C 1) * (deriv (K z) (C 1) * w (C 1) -
          K z (C 1) * deriv w (C 1)) =
        C 0 * (C 0 - 1) * (C 0 - a) * ρ (C 0) * (deriv (K z) (C 0) * w (C 0) -
          K z (C 0) * deriv w (C 0))) :
    IsHeunSolutionOn a q α β γ δ ε
      (fun z => ∫ s in (0 : ℝ)..1, K z (C s) * w (C s) * ρ (C s) * deriv C s) U := by
  set g : ℝ → ℂ := fun s => w (C s) * ρ (C s) * deriv C s with hg
  have hfun : (fun z => ∫ s in (0 : ℝ)..1, K z (C s) * w (C s) * ρ (C s) * deriv C s) =
      fun z => ∫ s in (0 : ℝ)..1, K z (C s) * g s := by
    funext z; congr 1; funext s; simp only [hg]; ring
  rw [hfun]
  set K1 : ℂ → ℂ → ℂ := fun z t => deriv (fun z' => K z' t) z with hK1
  set K2 : ℂ → ℂ → ℂ := fun z t => deriv (fun z' => K1 z' t) z with hK2
  have hA1 : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => K1 x.1 x.2) (U ×ˢ V) := fun x hx =>
    Complex.analyticAt_deriv_fst (F := fun x : ℂ × ℂ => K x.1 x.2) (hK x hx)
  have hA2 : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => K2 x.1 x.2) (U ×ˢ V) := fun x hx =>
    Complex.analyticAt_deriv_fst (F := fun x : ℂ × ℂ => K1 x.1 x.2) (hA1 x hx)
  have hslz : ∀ {G : ℂ → ℂ → ℂ}, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => G x.1 x.2) (U ×ˢ V) →
      ∀ z ∈ U, ∀ t ∈ V, HasDerivAt (fun z' => G z' t) (deriv (fun z' => G z' t) z) z :=
    fun {G} hG z hz t ht => (AnalyticAt.comp (g := fun x : ℂ × ℂ => G x.1 x.2)
      (f := fun z' : ℂ => (z', t)) (hG (z, t) ⟨hz, ht⟩)
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hslt : ∀ z ∈ U, ∀ t ∈ V, AnalyticAt ℂ (K z) t := fun z hz t ht =>
    AnalyticAt.comp (g := fun x : ℂ × ℂ => K x.1 x.2) (f := fun t' : ℂ => (z, t'))
      (hK (z, t) ⟨hz, ht⟩) (analyticAt_const.prod analyticAt_id)
  obtain ⟨MC, hMC⟩ := hC.exists_bound_deriv_Icc_zero_one
  have hCc : ContinuousOn C (Icc 0 1) := hC.continuousOn
  have hwc : ContinuousOn w V := fun t ht =>
      (hw.differentiableAt t ht).continuousAt.continuousWithinAt
  have hρc : ContinuousOn ρ V := fun t ht => (hρ t ht).continuousAt.continuousWithinAt
  have hwρC : ContinuousOn (fun s => w (C s) * ρ (C s)) (Icc 0 1) :=
    (hwc.comp hCc hCV).mul (hρc.comp hCc hCV)
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hwρC
  have hgm : AEStronglyMeasurable g (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (ContinuousOn.aestronglyMeasurable_uIoc_zero_one hwρC).mul
      (measurable_deriv C).aestronglyMeasurable
  have hgM : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s‖ ≤ Mw * MC := fun s hs => by
    simp only [hg]; rw [norm_mul]
    exact mul_le_mul (hMw s hs) (hMC s hs) (norm_nonneg _) ((norm_nonneg _).trans (hMw s hs))
  have hint : ∀ {G : ℂ → ℂ → ℂ}, ContinuousOn (fun x : ℂ × ℂ => G x.1 x.2) (U ×ˢ V) →
      ∀ z ∈ U, IntervalIntegrable (fun s => G z (C s) * g s) volume 0 1 := by
    intro G hG z hz
    have hc : ContinuousOn (fun s => G z (C s)) (Icc 0 1) :=
      hG.comp (continuousOn_const.prodMk hCc) fun s hs => ⟨hz, hCV s hs⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine intervalIntegrable_zero_one_of_bound
      ((ContinuousOn.aestronglyMeasurable_uIoc_zero_one hc).mul hgm) (B := B * (Mw * MC))
      fun s hs => ?_
    rw [norm_mul]
    exact mul_le_mul (hB s hs) (hgM s hs) (norm_nonneg _) ((norm_nonneg _).trans (hB s hs))
  have hW1 : ∀ z ∈ U, HasDerivAt (fun z => ∫ s in (0 : ℝ)..1, K z (C s) * g s)
      (∫ s in (0 : ℝ)..1, K1 z (C s) * g s) z := fun z hz =>
    hasDerivAt_intervalIntegral_mul_comp_path hU hCc hCV hgm hgM hK.continuousOn hA1.continuousOn
      (fun z hz t ht => hslz hK z hz t ht) hz
  have hW2 : ∀ z ∈ U, HasDerivAt (fun z => ∫ s in (0 : ℝ)..1, K1 z (C s) * g s)
      (∫ s in (0 : ℝ)..1, K2 z (C s) * g s) z := fun z hz =>
    hasDerivAt_intervalIntegral_mul_comp_path hU hCc hCV hgm hgM hA1.continuousOn hA2.continuousOn
      (fun z hz t ht => hslz hA1 z hz t ht) hz
  refine IsLinearODE2On.mk (fun z hz => (hW1 z hz).differentiableAt) (fun z hz => ?_)
  have hev : deriv (fun z => ∫ s in (0 : ℝ)..1, K z (C s) * g s) =ᶠ[𝓝 z]
      fun z => ∫ s in (0 : ℝ)..1, K1 z (C s) * g s :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy => (hW1 y hy).deriv
  refine ((hW2 z hz).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hW1 z hz).deriv]
  obtain ⟨hz0, hz1, hza⟩ := hUs z hz
  have hL : ∫ s in (0 : ℝ)..1, heunOperator a α β γ δ ε (K z) (C s) * g s =
      q * ∫ s in (0 : ℝ)..1, K z (C s) * g s :=
    integral_heunOperator_comp_path hVs hw hρ (hslt z hz) hC hCV (hbd z hz)
  -- the key identity `𝒟_z W = q W`
  have key : z * (z - 1) * (z - a) * (∫ s in (0 : ℝ)..1, K2 z (C s) * g s) +
      (γ * (z - 1) * (z - a) + δ * z * (z - a) + ε * z * (z - 1)) *
        (∫ s in (0 : ℝ)..1, K1 z (C s) * g s) + α * β * z * (∫ s in (0 : ℝ)..1, K z (C s) * g s) =
      q * ∫ s in (0 : ℝ)..1, K z (C s) * g s := by
    have i0 := hint hK.continuousOn z hz
    have i1 := hint hA1.continuousOn z hz
    have i2 := hint hA2.continuousOn z hz
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i2.const_mul _)
        (i1.const_mul _), ← intervalIntegral.integral_add ((i2.const_mul _).add (i1.const_mul _))
        (i0.const_mul _), ← hL]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hpde := hKpde z hz (C s) (hCV s hs)
    simp only [heunOperator] at hpde
    simp only [heunOperator]
    linear_combination g s * hpde
  simp only [heunCoeffP, heunCoeffR]
  have h0 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have h1 : z - a ≠ 0 := sub_ne_zero.2 hza
  field_simp
  linear_combination key

/-- DLMF 31.10.1–31.10.6: if `w` solves Heun's equation on `V`, the kernel `𝒦(z, t)` solves
`(𝒟_z - 𝒟_t)𝒦 = 0` (31.10.3, Heun's operator 31.10.4), `ρ` is a branch on `V` of the weight
`t^{γ-1}(t-1)^{δ-1}(t-a)^{ε-1}` (31.10.2, given by its logarithmic derivative), and the
contour `C` (a `C¹` path in `V`) is such that the concomitant
`p(t)(∂𝒦/∂t w(t) - 𝒦 dw/dt)`, `p(t) = t(t-1)(t-a)ρ(t)` (31.10.5–31.10.6), takes equal values at
the two ends, then `W(z) = ∫_C 𝒦(z, t) w(t) ρ(t) dt` (31.10.1) is a solution of Heun's
equation. -/
@[dlmf 31.10.E1, dlmf 31.10.E2, dlmf 31.10.E3, dlmf 31.10.E5, dlmf 31.10.E6]
theorem heun_integral_typeI (_hF : α + β + 1 = γ + δ + ε) {U V : Set ℂ} (hU : IsOpen U)
    (_hV : IsOpen V) (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ a)
    (hVs : ∀ t ∈ V, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ a) {w ρ : ℂ → ℂ} {K : ℂ → ℂ → ℂ} {C : ℝ → ℂ}
    (hw : IsHeunSolutionOn a q α β γ δ ε w V)
    (hρ : ∀ t ∈ V, HasDerivAt ρ (ρ t * ((γ - 1) / t + (δ - 1) / (t - 1) + (ε - 1) / (t - a))) t)
    (hK : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => K x.1 x.2) (U ×ˢ V))
    (hKpde : ∀ z ∈ U, ∀ t ∈ V,
      heunOperator a α β γ δ ε (fun z' => K z' t) z = heunOperator a α β γ δ ε (K z) t)
    (hC : ContDiffOn ℝ 1 C (Icc 0 1)) (hCV : ∀ s ∈ Icc (0 : ℝ) 1, C s ∈ V)
    (hbd : ∀ z ∈ U,
      C 1 * (C 1 - 1) * (C 1 - a) * ρ (C 1) * (deriv (K z) (C 1) * w (C 1) -
          K z (C 1) * deriv w (C 1)) =
        C 0 * (C 0 - 1) * (C 0 - a) * ρ (C 0) * (deriv (K z) (C 0) * w (C 0) -
          K z (C 0) * deriv w (C 0))) :
    IsHeunSolutionOn a q α β γ δ ε
      (fun z => ∫ s in (0 : ℝ)..1, K z (C s) * w (C s) * ρ (C s) * deriv C s) U := by
  exact heun_integral_typeI' hU hUs hVs hw hρ hK hKpde hC hCV hbd

/-- DLMF 31.10.7–31.10.8 (**31.10.8 sign corrected**): with
`cos²θ = zt/a`, `sin²θ cos²φ = -(z-a)(t-a)/(a(1-a))`, `sin²θ sin²φ = (z-1)(t-1)/(1-a)`
(31.10.7 squared), a kernel `𝒦(z, t)` with `(𝒟_z - 𝒟_t)𝒦 = 0` satisfies, as a function of
`(θ, φ)`, `sin²θ(𝒦_θθ + ((1-2γ)tan θ + 2(δ+ε-1/2)cot θ)𝒦_θ - 4αβ𝒦) + 𝒦_φφ
+ ((2δ-1)cot φ - (2ε-1)tan φ)𝒦_φ = 0`. Stated for analytic `Z, T` of `(θ, φ)` satisfying the
relations on an open set where the change of variables is valid. -/
@[dlmf 31.10.E7, dlmf 31.10.E8]
theorem heun_kernel_typeI_angles (_hF : α + β + 1 = γ + δ + ε) (_ha0 : a ≠ 0) (_ha1 : a ≠ 1)
    {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) {Z T : ℂ → ℂ → ℂ} {K : ℂ → ℂ → ℂ}
    (hZT : AnalyticOnNhd ℂ (fun x : ℂ × ℂ => (Z x.1 x.2, T x.1 x.2)) Ω)
    (hrel : ∀ x ∈ Ω, Z x.1 x.2 * T x.1 x.2 = a * Complex.cos x.1 ^ 2 ∧
      (Z x.1 x.2 - 1) * (T x.1 x.2 - 1) = (1 - a) * Complex.sin x.1 ^ 2 * Complex.sin x.2 ^ 2 ∧
      (Z x.1 x.2 - a) * (T x.1 x.2 - a) = -(a * (1 - a)) * Complex.sin x.1 ^ 2 *
        Complex.cos x.2 ^ 2)
    (hreg : ∀ x ∈ Ω, Z x.1 x.2 ≠ T x.1 x.2 ∧ Complex.sin x.1 ≠ 0 ∧ Complex.cos x.1 ≠ 0 ∧
      Complex.sin x.2 ≠ 0 ∧ Complex.cos x.2 ≠ 0)
    (hK : AnalyticOnNhd ℂ (fun y : ℂ × ℂ => K y.1 y.2)
      ((fun x : ℂ × ℂ => (Z x.1 x.2, T x.1 x.2)) '' Ω))
    (hKpde : ∀ x ∈ Ω, heunOperator a α β γ δ ε (fun z' => K z' (T x.1 x.2)) (Z x.1 x.2) =
      heunOperator a α β γ δ ε (K (Z x.1 x.2)) (T x.1 x.2)) :
    ∀ x ∈ Ω, let 𝒦 : ℂ → ℂ → ℂ := fun θ φ => K (Z θ φ) (T θ φ)
      Complex.sin x.1 ^ 2 * (deriv (deriv fun θ => 𝒦 θ x.2) x.1 +
          ((1 - 2 * γ) * Complex.tan x.1 + 2 * (δ + ε - 1 / 2) * Complex.cot x.1) *
            deriv (fun θ => 𝒦 θ x.2) x.1 - 4 * α * β * 𝒦 x.1 x.2) +
        deriv (deriv (𝒦 x.1)) x.2 +
        ((2 * δ - 1) * Complex.cot x.2 - (2 * ε - 1) * Complex.tan x.2) * deriv (𝒦 x.1) x.2 =
        0 := by
  exact heun_kernel_typeI_angles' hΩ hZT (fun x hx => ⟨(hrel x hx).1, (hrel x hx).2.1⟩) hreg hK
    hKpde

end DLMF.Heun
