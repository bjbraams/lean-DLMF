/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Liouville–Green (WKB) approximation with error bounds (stage 2)

Following F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 6, §2 and Ch. 10, §3, we
prove that the equation

`w'' = (k² A⁻⁴ + g) w`

on `(a, ∞)` has a solution `w = A E (1 + ε)`, where `E' = -k A⁻² E` (so that, for `A = f^{-1/4}`
and `ξ' = f^{1/2}`, `A E = f^{-1/4} exp (-k ξ)` is the Liouville–Green approximation of a
solution of `w'' = (k² f + g) w`), with the error bounds

`‖ε x‖ ≤ exp (κ V x) - 1`,   `‖A(x)² ε'(x)‖ ≤ (exp (κ V x) - 1) / κ`,

where `V x = ∫_{(x,∞)} ‖A A'' - g A²‖` is the variation on `(x, ∞)` of Olver's error-control
function `F = ∫ (f^{-1/4} (f^{-1/4})'' - g f^{-1/2})`, and `κ` bounds the Volterra kernel
`(1 - E(t)²/E(x)²)/(2k)` for `x < t`. The parameter `k ∈ 𝕜` covers at once

* the exponential case (`k = u > 0` real, `E = exp (-u ξ)`, `κ = 1/(2u)`), Olver Ch. 6,
  Thm. 2.1 and Ch. 10, Thm. 3.1, and
* the oscillatory case (`k = i u`, `E = exp (-i u ξ)`, `κ = 1/|u|`), Olver Ch. 6, Thm. 2.2 and
  Ch. 10, §3.

The error is `O(1/u)` uniformly in `x` for large `u` whenever `V` is bounded. These concrete
cases are in `DLMFMathlib.Analysis.ODE.LiouvilleGreenReal`.

The proof solves the Volterra equation of `DLMFMathlib.Analysis.ODE.LiouvilleGreenVolterra` with
the rank-two kernel `(1 - E(t)²/E(x)²)/(2k)` and verifies the differential equation directly by
differentiating the tail integrals.

## Main results

* `LiouvilleGreen.exists_solution_of_kernel_bound`: the general theorem.
* `LiouvilleGreen.hasDerivAt_of_eventuallyEq_kernelCombination`,
  `LiouvilleGreen.hasDerivAt_amplitude_mul_deriv`, `LiouvilleGreen.norm_integral_inv_sq_mul_le`:
  the pointwise calculus and the final estimate shared by the Liouville–Green constructions
  (`LiouvilleGreen.hasDerivAt_of_kernelCombination` collects the pointwise calculus).
-/

public section

open Set Filter Topology MeasureTheory

namespace LiouvilleGreen

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Pointwise calculus shared by the Liouville–Green constructions

The constructions here and in `LiouvilleGreenInterval`, `LiouvilleGreenExpansion` and
`LiouvilleGreenFinite` write the error as `h = -(2k)⁻¹ I₁ + (2k)⁻¹ E⁻² I₂` with tail integrals
`I₁, I₂` and verify the differential equation pointwise. The following lemmas carry out those
pointwise derivative computations and the final integral estimate. -/

/-- If `E' = -k A⁻² E`, `I₁' = -u` and `I₂' = -E² u` at `x`, then a function equal near `x` to
`-(2k)⁻¹ I₁ + (2k)⁻¹ E⁻² I₂` has derivative `A⁻² E⁻² I₂` at `x`. -/
theorem hasDerivAt_of_eventuallyEq_kernelCombination {k u : 𝕜} {A E I₁ I₂ h : ℝ → 𝕜} {x : ℝ}
    (hk : k ≠ 0) (hA : A x ≠ 0) (hE0 : E x ≠ 0)
    (hE : HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x)
    (hI₁ : HasDerivAt I₁ (-u) x) (hI₂ : HasDerivAt I₂ (-(E x ^ 2 * u)) x)
    (hh : h =ᶠ[𝓝 x] fun y => -(2 * k)⁻¹ * I₁ y + (2 * k)⁻¹ * (E y ^ 2)⁻¹ * I₂ y) :
    HasDerivAt h ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I₂ x) x := by
  have := ((hasDerivAt_const x (-(2 * k)⁻¹)).mul hI₁).add
    (((hasDerivAt_const x (2 * k)⁻¹).mul ((hE.pow 2).inv (pow_ne_zero 2 hE0))).mul hI₂)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq hh
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  field_simp
  ring

/-- If `E' = -k A⁻² E` and `I₂' = -E² u` at `x`, then `A⁻² E⁻² I₂` has derivative
`-2 (A A' - k) (A⁻² E⁻² I₂) / A² - u / A²` at `x`. -/
theorem hasDerivAt_inv_sq_mul_inv_sq_mul {k u a' : 𝕜} {A E I₂ : ℝ → 𝕜} {x : ℝ}
    (hA : A x ≠ 0) (hE0 : E x ≠ 0) (hA' : HasDerivAt A a' x)
    (hE : HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x) (hI₂ : HasDerivAt I₂ (-(E x ^ 2 * u)) x) :
    HasDerivAt (fun y => (A y ^ 2)⁻¹ * (E y ^ 2)⁻¹ * I₂ y)
      (-(2 * (A x * a' - k)) * ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I₂ x) / A x ^ 2 - u / A x ^ 2) x := by
  refine ((((hA'.pow 2).inv (pow_ne_zero 2 hA)).mul ((hE.pow 2).inv (pow_ne_zero 2 hE0))).mul
    hI₂).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of `A E (P + ε)` when `E' = -k A⁻² E`. -/
theorem hasDerivAt_amplitude_mul {k a' p' e' : 𝕜} {A E P ε : ℝ → 𝕜} {x : ℝ} (hA : A x ≠ 0)
    (hA' : HasDerivAt A a' x) (hE : HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x)
    (hP : HasDerivAt P p' x) (hε : HasDerivAt ε e' x) :
    HasDerivAt (fun y => A y * E y * (P y + ε y))
      (E x * ((a' - k * (A x)⁻¹) * (P x + ε x) + A x * (p' + e'))) x := by
  refine ((hA'.mul hE).mul (hP.add hε)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

/-- **The transformed equation gives the Liouville–Green equation.** If `E' = -k A⁻² E` and
`ε'` satisfies `A² ε'' + 2 (A A' - k) ε' + F ε + r = 0` with `F = A A'' - g A²` and
`r = A² P'' + 2 (A A' - k) P' + F P` the residual of `P`, then the derivative of
`w' = E ((A' - k A⁻¹) (P + ε) + A (P' + ε'))` is `(k² A⁻⁴ + g) A E (P + ε)` at `x`. -/
theorem hasDerivAt_amplitude_mul_deriv {k p'' : 𝕜} {A A' A'' E g P P' ε ε' : ℝ → 𝕜} {x : ℝ}
    (hA : A x ≠ 0) (hA' : HasDerivAt A (A' x) x) (hA'' : HasDerivAt A' (A'' x) x)
    (hE : HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x) (hP : HasDerivAt P (P' x) x)
    (hP' : HasDerivAt P' p'' x) (hε : HasDerivAt ε (ε' x) x)
    (hε' : HasDerivAt ε' (-(2 * (A x * A' x - k)) * ε' x / A x ^ 2 -
      ((A x * A'' x - g x * A x ^ 2) * ε x + (A x ^ 2 * p'' + 2 * (A x * A' x - k) * P' x +
        (A x * A'' x - g x * A x ^ 2) * P x)) / A x ^ 2) x) :
    HasDerivAt (fun y => E y * ((A' y - k * (A y)⁻¹) * (P y + ε y) + A y * (P' y + ε' y)))
      ((k ^ 2 * (A x ^ 4)⁻¹ + g x) * (A x * E x * (P x + ε x))) x := by
  refine (hE.mul (((hA''.sub ((hA'.inv hA).const_mul k)).mul (hP.add hε)).add
    (hA'.mul (hP'.add hε')))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.inv_apply]
  field_simp
  ring

/-- **Pointwise verification of the Liouville–Green equation.** Suppose that at `x`,
`E' = -k A⁻² E`, `I₁' = -u` and `I₂' = -E² u`, where `u = F h + r` with `F = A A'' - g A²` and
`r = A² P'' + 2 (A A' - k) P' + F P` the residual of the approximant `P`, and that `h` agrees
near `x` with `-(2k)⁻¹ I₁ + (2k)⁻¹ E⁻² I₂`. Then `h' = A⁻² E⁻² I₂` at `x`, and `w = A E (P + h)`
has derivative `w' = E ((A' - k A⁻¹) (P + h) + A (P' + A⁻² E⁻² I₂))` with
`w'' = (k² A⁻⁴ + g) w` at `x`. -/
theorem hasDerivAt_of_kernelCombination {k u p'' : 𝕜} {A A' A'' E g P P' I₁ I₂ h : ℝ → 𝕜}
    {x : ℝ} (hk : k ≠ 0) (hA : A x ≠ 0) (hE0 : E x ≠ 0) (hA' : HasDerivAt A (A' x) x)
    (hA'' : HasDerivAt A' (A'' x) x) (hE : HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x)
    (hP : HasDerivAt P (P' x) x) (hP' : HasDerivAt P' p'' x)
    (hI₁ : HasDerivAt I₁ (-u) x) (hI₂ : HasDerivAt I₂ (-(E x ^ 2 * u)) x)
    (hu : u = (A x * A'' x - g x * A x ^ 2) * h x + (A x ^ 2 * p'' +
      2 * (A x * A' x - k) * P' x + (A x * A'' x - g x * A x ^ 2) * P x))
    (hh : h =ᶠ[𝓝 x] fun y => -(2 * k)⁻¹ * I₁ y + (2 * k)⁻¹ * (E y ^ 2)⁻¹ * I₂ y) :
    HasDerivAt h ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I₂ x) x ∧
      HasDerivAt (fun y => A y * E y * (P y + h y)) (E x * ((A' x - k * (A x)⁻¹) *
        (P x + h x) + A x * (P' x + (A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I₂ x))) x ∧
      HasDerivAt (fun y => E y * ((A' y - k * (A y)⁻¹) * (P y + h y) +
          A y * (P' y + (A y ^ 2)⁻¹ * (E y ^ 2)⁻¹ * I₂ y)))
        ((k ^ 2 * (A x ^ 4)⁻¹ + g x) * (A x * E x * (P x + h x))) x := by
  have hε := hasDerivAt_of_eventuallyEq_kernelCombination hk hA hE0 hE hI₁ hI₂ hh
  refine ⟨hε, hasDerivAt_amplitude_mul hA hA' hE hP hε, ?_⟩
  have hε' := hasDerivAt_inv_sq_mul_inv_sq_mul hA hE0 hA' hE hI₂
  subst hu
  exact hasDerivAt_amplitude_mul_deriv (ε' := fun y => (A y ^ 2)⁻¹ * (E y ^ 2)⁻¹ * I₂ y)
    hA hA' hA'' hE hP hP' hε hε'

/-- The Volterra kernel bound in the form used by the Liouville–Green constructions:
`‖(1 - E(t)²/E(x)²)/(2k)‖ ≤ κ` bounds the kernel `-(2k)⁻¹ + (2k)⁻¹ E(x)⁻² E(t)²` times `ψ`. -/
theorem norm_kernel_mul_le {k ψ : 𝕜} {κ : ℝ} {E : ℝ → 𝕜} {x t : ℝ}
    (hK : ‖(1 - E t ^ 2 / E x ^ 2) / (2 * k)‖ ≤ κ) :
    ‖(-(2 * k)⁻¹ * 1 + (2 * k)⁻¹ * (E x ^ 2)⁻¹ * E t ^ 2) * ψ‖ ≤ κ * ‖ψ‖ := by
  have heq : (-(2 * k)⁻¹ * 1 + (2 * k)⁻¹ * (E x ^ 2)⁻¹ * E t ^ 2) =
      -((1 - E t ^ 2 / E x ^ 2) / (2 * k)) := by ring
  rw [heq, norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- Integrability of `E² f` on `s` from integrability of `‖f‖`, continuity of `E² f` and the
bound `‖E t‖ ≤ ‖E c‖` on `s`. -/
theorem integrableOn_sq_mul_of_norm_le {s : Set ℝ} {c : ℝ} {E f : ℝ → 𝕜}
    (hs : MeasurableSet s) (hfi : IntegrableOn (fun t => ‖f t‖) s)
    (hc : ContinuousOn (fun t => E t ^ 2 * f t) s) (hle : ∀ t ∈ s, ‖E t‖ ≤ ‖E c‖) :
    IntegrableOn (fun t => E t ^ 2 * f t) s := by
  refine Integrable.mono' (hfi.const_mul (‖E c‖ ^ 2)) (hc.aestronglyMeasurable hs)
    (ae_restrict_of_forall_mem hs fun t ht => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact hle t ht

/-- The final error-derivative estimate of the Liouville–Green construction: if
`‖I x‖ = ‖∫_s E² F' (1 + h)‖`, `‖E t‖ ≤ ‖E x‖` and `‖1 + h t‖ ≤ exp (R t)` on `s`, and
`∫_s κ ‖F'‖ exp R = exp (R x) - 1`, then `‖A(x)² A(x)⁻² E(x)⁻² I x‖ ≤ (exp (R x) - 1) / κ`. -/
theorem norm_sq_mul_kernelTail_le {s : Set ℝ} {κ : ℝ} {A E F' h I : ℝ → 𝕜} {R : ℝ → ℝ}
    {x : ℝ} (hs : MeasurableSet s) (hκ : 0 < κ) (hA : A x ≠ 0) (hE0 : E x ≠ 0)
    (hI : ‖I x‖ = ‖∫ t in s, E t ^ 2 * F' t * (1 + h t)‖)
    (hEle : ∀ t ∈ s, ‖E t‖ ≤ ‖E x‖) (hub : ∀ t ∈ s, ‖1 + h t‖ ≤ Real.exp (R t))
    (hint : IntegrableOn (fun t => κ * ‖F' t‖ * Real.exp (R t)) s)
    (hval : ∫ t in s, κ * ‖F' t‖ * Real.exp (R t) = Real.exp (R x) - 1) :
    ‖A x ^ 2 * ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I x)‖ ≤ (Real.exp (R x) - 1) / κ := by
  have he : A x ^ 2 * ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I x) = (E x ^ 2)⁻¹ * I x := by field_simp
  rw [he, norm_mul, hI, ← norm_mul, ← integral_const_mul]
  calc ‖∫ t in s, (E x ^ 2)⁻¹ * (E t ^ 2 * F' t * (1 + h t))‖
      ≤ ∫ t in s, κ⁻¹ * (κ * ‖F' t‖ * Real.exp (R t)) := by
        refine norm_integral_le_of_norm_le (hint.const_mul κ⁻¹)
          (ae_restrict_of_forall_mem hs fun t ht => ?_)
        have hle : ‖E t‖ ^ 2 ≤ ‖E x‖ ^ 2 := by
          have := hEle t ht
          gcongr
        rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow]
        calc (‖E x‖ ^ 2)⁻¹ * (‖E t‖ ^ 2 * ‖F' t‖ * ‖1 + h t‖)
            ≤ (‖E x‖ ^ 2)⁻¹ * (‖E x‖ ^ 2 * ‖F' t‖ * Real.exp (R t)) := by
              gcongr
              exact hub t ht
          _ = κ⁻¹ * (κ * ‖F' t‖ * Real.exp (R t)) := by
              have : ‖E x‖ ≠ 0 := norm_ne_zero_iff.2 hE0
              field_simp
    _ = (Real.exp (R x) - 1) / κ := by
        rw [integral_const_mul, hval, div_eq_inv_mul]

/-- The final error-derivative estimate of the Liouville–Green construction with an
approximant: if `‖I x‖ = ‖∫_s E² (F' h + r)‖`, `‖E t‖ ≤ ‖E x‖` and `‖h t‖ ≤ B exp (R t)` on `s`,
`∫_s κ ‖F'‖ exp R = exp (R x) - 1` and `∫_s ‖r‖ = κ⁻¹ B`, then
`‖A(x)² A(x)⁻² E(x)⁻² I x‖ ≤ (∫_s ‖r‖) exp (R x)`. -/
theorem norm_sq_mul_approxTail_le {s : Set ℝ} {κ B : ℝ} {A E F' h r I : ℝ → 𝕜} {R : ℝ → ℝ}
    {x : ℝ} (hs : MeasurableSet s) (hκ : 0 < κ) (hA : A x ≠ 0) (hE0 : E x ≠ 0)
    (hI : ‖I x‖ = ‖∫ t in s, E t ^ 2 * (F' t * h t + r t)‖)
    (hEle : ∀ t ∈ s, ‖E t‖ ≤ ‖E x‖) (hht : ∀ t ∈ s, ‖h t‖ ≤ B * Real.exp (R t))
    (hrn : IntegrableOn (fun t => ‖r t‖) s)
    (hint : IntegrableOn (fun t => κ * ‖F' t‖ * Real.exp (R t)) s)
    (hval : ∫ t in s, κ * ‖F' t‖ * Real.exp (R t) = Real.exp (R x) - 1)
    (hW : ∫ t in s, ‖r t‖ = κ⁻¹ * B) :
    ‖A x ^ 2 * ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I x)‖ ≤ (∫ t in s, ‖r t‖) * Real.exp (R x) := by
  have he : A x ^ 2 * ((A x ^ 2)⁻¹ * (E x ^ 2)⁻¹ * I x) = (E x ^ 2)⁻¹ * I x := by field_simp
  rw [he, norm_mul, hI, ← norm_mul, ← integral_const_mul]
  have hbint : IntegrableOn (fun t => κ⁻¹ * B * (κ * ‖F' t‖ * Real.exp (R t)) + ‖r t‖) s :=
    (hint.const_mul _).add hrn
  calc ‖∫ t in s, (E x ^ 2)⁻¹ * (E t ^ 2 * (F' t * h t + r t))‖
      ≤ ∫ t in s, (κ⁻¹ * B * (κ * ‖F' t‖ * Real.exp (R t)) + ‖r t‖) := by
        refine norm_integral_le_of_norm_le hbint (ae_restrict_of_forall_mem hs fun t ht => ?_)
        have hle : ‖E t‖ ^ 2 ≤ ‖E x‖ ^ 2 := by
          have := hEle t ht
          gcongr
        have hhtB := hht t ht
        rw [norm_mul, norm_inv, norm_mul, norm_pow, norm_pow]
        calc (‖E x‖ ^ 2)⁻¹ * (‖E t‖ ^ 2 * ‖F' t * h t + r t‖)
            ≤ (‖E x‖ ^ 2)⁻¹ * (‖E x‖ ^ 2 * (‖F' t‖ * (B * Real.exp (R t)) + ‖r t‖)) := by
              gcongr
              refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
              rw [norm_mul]
              gcongr
          _ = κ⁻¹ * B * (κ * ‖F' t‖ * Real.exp (R t)) + ‖r t‖ := by
              have : ‖E x‖ ≠ 0 := norm_ne_zero_iff.2 hE0
              field_simp
    _ = (∫ t in s, ‖r t‖) * Real.exp (R x) := by
        rw [integral_add (hint.const_mul _) hrn, integral_const_mul, hval, hW]
        have := hκ.ne'
        field_simp
        ring

/-- **Liouville–Green approximation with error bounds**, general form.
Let `A ≠ 0` be twice differentiable on `(a, ∞)` and let `E` solve `E' = -k A⁻² E`, so that
`A E` is the Liouville–Green approximation `f^{-1/4} exp (-k ∫ f^{1/2})` with `f = A⁻⁴`.
Put `F' = A A'' - g A²` (the derivative of Olver's error-control function). If `‖E‖` is
nonincreasing, `‖(1 - E(t)²/E(x)²)/(2k)‖ ≤ κ` for `a < x < t` and `‖F'‖` is integrable at
infinity, then `w'' = (k² A⁻⁴ + g) w` has a solution `w = A E (1 + ε)` on `(a, ∞)` with
`‖ε x‖ ≤ exp (κ V x) - 1` and `‖A² ε'‖ ≤ (exp (κ V x) - 1)/κ`, where
`V x = ∫_{(x,∞)} ‖F'‖` is the variation of the error-control function on `(x, ∞)`
(Olver, *Asymptotics and Special Functions*, Ch. 6, Thm. 2.1 and Ch. 10, Thm. 3.1). -/
theorem exists_solution_of_kernel_bound {a κ : ℝ} {k : 𝕜} {A A' A'' E g : ℝ → 𝕜}
    (hk : k ≠ 0) (hκ : 0 < κ)
    (hA : ∀ x, a < x → A x ≠ 0)
    (hA' : ∀ x, a < x → HasDerivAt A (A' x) x)
    (hA'' : ∀ x, a < x → HasDerivAt A' (A'' x) x)
    (hA''c : ContinuousOn A'' (Ioi a)) (hgc : ContinuousOn g (Ioi a))
    (hE0 : ∀ x, a < x → E x ≠ 0)
    (hE : ∀ x, a < x → HasDerivAt E (-(k * (A x ^ 2)⁻¹ * E x)) x)
    (hEle : ∀ x t, a < x → x < t → ‖E t‖ ≤ ‖E x‖)
    (hK : ∀ x t, a < x → x < t → ‖(1 - E t ^ 2 / E x ^ 2) / (2 * k)‖ ≤ κ)
    (hFi : ∀ c, a < c → IntegrableOn (fun t => ‖A t * A'' t - g t * A t ^ 2‖) (Ioi c)) :
    ∃ ε ε' w' : ℝ → 𝕜, ∀ x, a < x →
      HasDerivAt ε (ε' x) x ∧
      HasDerivAt (fun y => A y * E y * (1 + ε y)) (w' x) x ∧
      HasDerivAt w' ((k ^ 2 * (A x ^ 4)⁻¹ + g x) * (A x * E x * (1 + ε x))) x ∧
      ‖ε x‖ ≤ Real.exp (κ * ∫ t in Ioi x, ‖A t * A'' t - g t * A t ^ 2‖) - 1 ∧
      ‖A x ^ 2 * ε' x‖ ≤
        (Real.exp (κ * ∫ t in Ioi x, ‖A t * A'' t - g t * A t ^ 2‖) - 1) / κ := by
  set F' : ℝ → 𝕜 := fun t => A t * A'' t - g t * A t ^ 2 with hF'
  have hAc : ContinuousOn A (Ioi a) := fun x hx =>
    (hA' x hx).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Ioi a) := fun x hx =>
    (hE x hx).continuousAt.continuousWithinAt
  have hF'c : ContinuousOn F' (Ioi a) := (hAc.mul hA''c).sub (hgc.mul (hAc.pow 2))
  have hF'i : ∀ c, a < c → IntegrableOn F' (Ioi c) := fun c hc =>
    (integrable_norm_iff ((hF'c.mono (Ioi_subset_Ioi hc.le)).aestronglyMeasurable
      measurableSet_Ioi)).1 (hFi c hc)
  set ρ : ℝ → ℝ := fun t => κ * ‖F' t‖
  have hρc : ContinuousOn ρ (Ioi a) := continuousOn_const.mul hF'c.norm
  have hρi : ∀ c, a < c → IntegrableOn ρ (Ioi c) := fun c hc => (hFi c hc).const_mul κ
  have hρ0 : ∀ t, a < t → 0 ≤ ρ t := fun t _ => by positivity
  have hq₂ : ∀ c, a < c → IntegrableOn (fun t => E t ^ 2 * F' t) (Ioi c) := fun c hc =>
    integrableOn_sq_mul_of_norm_le measurableSet_Ioi (hFi c hc)
      (((hEc.pow 2).mul hF'c).mono (Ioi_subset_Ioi hc.le)) (fun t ht => hEle c t hc ht)
  have hp₂c : ContinuousOn (fun x => (2 * k)⁻¹ * (E x ^ 2)⁻¹) (Ioi a) :=
    continuousOn_const.mul ((hEc.pow 2).inv₀ fun x hx => pow_ne_zero 2 (hE0 x hx))
  obtain ⟨h, hhm, hhb, hheq⟩ := exists_volterra_solution (𝕜 := 𝕜)
    (p₁ := fun _ => -(2 * k)⁻¹) (q₁ := fun _ => 1)
    (p₂ := fun x => (2 * k)⁻¹ * (E x ^ 2)⁻¹) (q₂ := fun t => E t ^ 2) (ψ := F')
    (J := fun _ => 1) (ρ := ρ) (a := a)
    aestronglyMeasurable_const (hp₂c.aestronglyMeasurable measurableSet_Ioi)
    (fun c hc => by simpa using hF'i c hc) hq₂ aestronglyMeasurable_const
    (fun _ _ => by simp) hρc hρi (fun x t hx hxt => norm_kernel_mul_le (hK x t hx hxt))
  set R : ℝ → ℝ := fun t => ∫ s in Ioi t, ρ s
  have hRx : ∀ x, R x = κ * ∫ t in Ioi x, ‖F' t‖ := fun x => integral_const_mul _ _
  have hub : ∀ t, a < t → ‖1 + h t‖ ≤ Real.exp (R t) := fun t ht =>
    (norm_add_le _ _).trans (by have := hhb t ht; simp only [norm_one]; linarith)
  have hum : AEStronglyMeasurable (fun t => 1 + h t) (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_const.add hhm
  have hub' : ∀ x, a < x → ∀ t ∈ Ioi x, ‖1 + h t‖ ≤ Real.exp (R x) := fun x hx t ht =>
    (hub t (hx.trans ht)).trans (Real.exp_le_exp.2 (tail_anti hρ0 hρi hx (le_of_lt ht)))
  have hmulb : ∀ {q : ℝ → 𝕜}, (∀ c, a < c → IntegrableOn (fun t => q t * F' t) (Ioi c)) →
      ∀ c, a < c → IntegrableOn (fun t => q t * F' t * (1 + h t)) (Ioi c) := by
    intro q hq c hc
    exact (hq c hc).mul_bdd (hum.mono_measure (Measure.restrict_mono
      (Ioi_subset_Ioi hc.le) le_rfl)) (ae_restrict_of_forall_mem measurableSet_Ioi (hub' c hc))
  have hI₁i := hmulb (q := fun _ => 1) (fun c hc => by simpa using hF'i c hc)
  have hI₂i := hmulb hq₂
  set I₁ : ℝ → 𝕜 := fun x => ∫ t in Ioi x, 1 * F' t * (1 + h t)
  set I₂ : ℝ → 𝕜 := fun x => ∫ t in Ioi x, E t ^ 2 * F' t * (1 + h t)
  have hheq' : ∀ x, a < x → h x = -(2 * k)⁻¹ * I₁ x + (2 * k)⁻¹ * (E x ^ 2)⁻¹ * I₂ x :=
    fun x hx => hheq x hx
  have hhc : ContinuousOn h (Ioi a) :=
    ((continuousOn_const.mul (continuousOn_integral_Ioi hI₁i)).add
      (hp₂c.mul (continuousOn_integral_Ioi hI₂i))).congr fun x hx => hheq' x hx
  have hI₁d : ∀ x, a < x → HasDerivAt I₁ (-(1 * F' x * (1 + h x))) x := fun x hx =>
    hasDerivAt_integral_Ioi hI₁i hx ((continuousOn_const.mul hF'c).mul
      (continuousOn_const.add hhc) |>.continuousAt (Ioi_mem_nhds hx))
  have hI₂d : ∀ x, a < x → HasDerivAt I₂ (-(E x ^ 2 * F' x * (1 + h x))) x := fun x hx =>
    hasDerivAt_integral_Ioi hI₂i hx (((hEc.pow 2).mul hF'c).mul
      (continuousOn_const.add hhc) |>.continuousAt (Ioi_mem_nhds hx))
  refine ⟨h, fun y => (A y ^ 2)⁻¹ * (E y ^ 2)⁻¹ * I₂ y, fun y => E y * ((A' y - k * (A y)⁻¹) *
    (1 + h y) + A y * (0 + (A y ^ 2)⁻¹ * (E y ^ 2)⁻¹ * I₂ y)), fun x hx => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hasDerivAt_of_kernelCombination (P := fun _ => 1) (P' := fun _ => 0)
    (u := F' x * (1 + h x)) (h := h) (g := g) hk (hA x hx) (hE0 x hx) (hA' x hx) (hA'' x hx)
    (hE x hx) (hasDerivAt_const x 1) (hasDerivAt_const x 0) ((hI₁d x hx).congr_deriv (by ring))
    ((hI₂d x hx).congr_deriv (by ring)) (by simp only [hF']; ring)
    (by filter_upwards [Ioi_mem_nhds hx] with y hy using hheq' y hy)
  have hexpt := integral_Ioi_mul_exp_tail hρc hρ0 hρi hx
  refine ⟨h₁, h₂, h₃, by rw [← hRx]; exact hhb x hx, ?_⟩
  rw [← hRx]
  exact norm_sq_mul_kernelTail_le measurableSet_Ioi hκ (hA x hx) (hE0 x hx) rfl
    (fun t ht => hEle x t hx ht) (fun t ht => hub t (hx.trans ht)) hexpt.1 hexpt.2

end LiouvilleGreen
