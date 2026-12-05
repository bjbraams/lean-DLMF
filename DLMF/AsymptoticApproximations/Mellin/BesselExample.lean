/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.AsymptoticApproximations.Mellin.Basic
import DLMF.AsymptoticApproximations.Mellin.Residues
public import DLMF.AlgebraicAnalytic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.CStarAlgebra.Classes

import DLMF.Bessel.BookIntegralTransforms
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import DLMF.Gamma.MellinBarnes
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Gamma.VerticalStrips
import DLMF.Gamma.VerticalBounds
import DLMF.AsymptoticApproximations.Mellin.Convolution
import DLMFMathlib.Analysis.MellinConvolution
import DLMF.Bessel.Basic.WeberAndHankel

/-!
# The Mellin-transform example of DLMF §2.5(i): `∫₀^∞ J_ν²(xt)/(1 + t) dt`

For `ν > -½` and `x > 0` let `I(x) = ∫₀^∞ J_ν²(xt)/(1 + t) dt` (2.5.8), a Mellin convolution
with `f(t) = 1/(1 + t)` and `h(t) = J_ν²(t)`, with `A = besselSqMellinKernel ν`, `aₙ = A(n)` and
`bₙ = -A'(n)` (`Mellin.Basic`).

## Main results

* `mellin_inv_one_add_one_sub`: `𝓜f(1 - z) = π/sin(πz)` (DLMF 2.5.9).
* `mellin_besselJ_sq`, `mellin_besselJ_sq_eq_kernel`: `𝓜h(z) = A(z) π/sin(πz)` (DLMF 2.5.10).
* `residueAt_besselSq`: residues at the double poles `z = n` (DLMF 2.5.11, corrected sign).
* `besselSqMellinB_eq_digamma`: DLMF 2.5.13 in DLMF's form.
* `besselSqMellinA_two_mul`, `besselSqMellinB_two_mul`: `aₛ = bₛ = 0` for even `s ≥ 2`.
* `norm_Gamma_vertical_atTop`, `norm_Gamma_vertical_atBot`, `norm_Gamma_vertical_uniform`:
  `|Γ(x + iy)| ∼ √(2π) e^{-π|y|/2} |y|^{x-1/2}` (DLMF 2.5.14, from 5.11.9).
* `besselSq_integral_expansion`, `besselSq_integral_expansion_odd`: the expansion of `I(x)` as
  `x → ∞` (DLMF 2.5.15–2.5.16, corrected sign).

## Implementation notes

`mellin_besselJ_sq` uses the equivalent form
`2^{z-1}Γ(ν + z/2)Γ(1 - z)/(Γ²(1 - z/2)Γ(1 + ν - z/2))`, valid also at `z = 0`, where the
printed form is `0 · ∞` (the DLMF form is derived for `sin(πz) ≠ 0`).
The Mellin integral is an equal-order specialization of the Weber–Schafheitlin product.

**Erratum (signs in 2.5.11, 2.5.15, 2.5.16).** The residue of
`x^{-z} 𝓜f(1 - z) 𝓜h(z) = x^{-z} A(z) π²/sin²(πz)` at `z = n` is
`d/dz[x^{-z} A(z)]_{z=n} = -(aₙ ln x + bₙ) x^{-n}`, not `+(aₙ ln x + bₙ) x^{-n}` as printed in
2.5.11. Shifting the contour to the right (2.5.35) then gives
`I(x) = +∑_{s=1}^{2n} (aₛ ln x + bₛ) x^{-s} + O(x^{-2n-1+ε})`, and in 2.5.16 `cₛ = a_{2s+1}`,
`dₛ = b_{2s+1}`. Numerical check (`ν = 0`, `x = 20`): `I(x) = 0.089945`, while
`(a₁ ln x + b₁)/x = (ln 20 + 3 ln 2 + γ)/(20π) = 0.089961`; the printed sign gives `-0.089961`.
The sum in 2.5.15 is taken over `1 ≤ s ≤ 2n` here: the term `s = 0` of DLMF lies outside the
strip crossed by the contour (and `b₀ = -A'(0)` is not zero in general; it is `-1/(2ν)` for
`ν > 0`).
-/

public noncomputable section

open MeasureTheory Set Filter Finset Asymptotics Complex Metric
open scoped Topology Real

namespace DLMF.AsymptoticApproximations

/-- DLMF 2.5.9: for `f(t) = 1/(1 + t)`, `𝓜f(1 - z) = π/sin(πz)`, `0 < ℜz < 1`. -/
@[dlmf 2.5.E9]
theorem mellin_inv_one_add_one_sub {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    mellin (fun t : ℝ => (((1 + t : ℝ)) : ℂ)⁻¹) (1 - z) = π / Complex.sin (π * z) := by
  have hs : 0 < (1 - z).re := by simp; linarith
  have hsa : (1 - z).re < (1 : ℂ).re := by simp; linarith
  have h := DLMF.Gamma.mellin_one_add_cpow_neg hs hsa
  simp only [cpow_neg_one, Complex.Gamma_one, div_one, sub_sub_cancel] at h
  rw [h, mul_comm (Complex.Gamma (1 - z)), Complex.Gamma_mul_Gamma_one_sub]

-- The original order bound follows from the strict inequalities for the Mellin strip.
-- `_hν` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 2.5.10: for `ν > -½` and `-2ν < ℜz < 1`, the Mellin transform of `h(t) = J_ν²(t)` is
`2^{z-1}Γ(ν + z/2)Γ(1 - z)/(Γ²(1 - z/2)Γ(1 + ν - z/2))`. This equals DLMF's
`2^{z-1}Γ(ν + z/2)/(Γ²(1 - z/2)Γ(1 + ν - z/2)Γ(z)) · π/sin(πz)` where `sin(πz) ≠ 0`
(`mellin_besselJ_sq_eq_kernel`) and is the continuous extension of it to `z = 0`. -/
@[dlmf 2.5.E10]
theorem mellin_besselJ_sq {ν : ℝ} (_hν : -1 / 2 < ν) {z : ℂ} (h0 : -2 * ν < z.re)
    (h1 : z.re < 1) :
    mellin (fun t : ℝ => Complex.besselJ ν t ^ 2) z =
      2 ^ (z - 1) * Complex.Gamma (ν + z / 2) * Complex.Gamma (1 - z) /
        (Complex.Gamma (1 - z / 2) ^ 2 * Complex.Gamma (1 + ν - z / 2)) := by
  have h0' : (1 - z).re < ((ν : ℂ) + ν + 1).re := by
    simp only [sub_re, add_re, ofReal_re, one_re]
    linarith
  have h1' : 0 < (1 - z).re := by
    simpa only [sub_re, one_re, sub_pos] using h1
  have h := (DLMF.Bessel.integral_besselJ_mul_besselJ_cpow h1' h0').2
  have hIntegral :
      mellin (fun t : ℝ => Complex.besselJ ν t ^ 2) z =
        ∫ t in Ioi (0 : ℝ), Complex.besselJ ν t * Complex.besselJ ν t * (t : ℂ) ^ (-(1 - z)) := by
    unfold mellin
    simp only [smul_eq_mul, neg_sub, pow_two, mul_comm]
  rw [hIntegral, h]
  rw [show ((ν : ℂ) + ν - (1 - z) + 1) / 2 = ν + z / 2 by ring,
    show (-(ν : ℂ) + ν + (1 - z) + 1) / 2 = 1 - z / 2 by ring,
    show ((ν : ℂ) + ν + (1 - z) + 1) / 2 = 1 + ν - z / 2 by ring,
    show ((ν : ℂ) - ν + (1 - z) + 1) / 2 = 1 - z / 2 by ring,
    show z - 1 = -(1 - z) by ring, cpow_neg]
  ring

/-- DLMF 2.5.10 in the printed form: `𝓜h(z) = A(z) π/sin(πz)` for `-2ν < ℜz < 1`,
`sin(πz) ≠ 0`, with `A = besselSqMellinKernel ν`. -/
@[dlmf 2.5.E10]
theorem mellin_besselJ_sq_eq_kernel {ν : ℝ} (hν : -1 / 2 < ν) {z : ℂ} (h0 : -2 * ν < z.re)
    (h1 : z.re < 1) (hs : Complex.sin (π * z) ≠ 0) :
    mellin (fun t : ℝ => Complex.besselJ ν t ^ 2) z =
      besselSqMellinKernel ν z * (π / Complex.sin (π * z)) := by
  have hpi : (π : ℂ) / Complex.sin (π * z) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hs
  have hG : Complex.Gamma z ≠ 0 := fun h => by
    have := Complex.Gamma_mul_Gamma_one_sub z
    rw [h, zero_mul] at this
    exact hpi this.symm
  have hΓ1 : Complex.Gamma (1 - z) = π / Complex.sin (π * z) / Complex.Gamma z := by
    rw [← Complex.Gamma_mul_Gamma_one_sub z]
    field_simp
  rw [mellin_besselJ_sq hν h0 h1, hΓ1, besselSqMellinKernel]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- The kernel `A(z)` is holomorphic where `ℜ(ν + z/2) > 0`. -/
private lemma besselSqMellinKernel_differentiableAt (ν : ℝ) {z : ℂ}
    (hz : 0 < (ν + z / 2 : ℂ).re) : DifferentiableAt ℂ (besselSqMellinKernel ν) z := by
  unfold besselSqMellinKernel
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Gamma (ν + z / 2)) z :=
    (Complex.differentiableAt_Gamma _ (Complex.ne_neg_natCast_of_re_pos hz)).comp z
      (by fun_prop)
  have hi : ∀ w : ℂ → ℂ, DifferentiableAt ℂ w z →
      DifferentiableAt ℂ (fun z => (Gamma (w z))⁻¹) z := fun w hw =>
    (differentiable_one_div_Gamma (w z)).comp z hw |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by simp)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (z - 1)) z :=
    ((differentiableAt_id.sub_const 1).const_cpow (Or.inl (by norm_num)))
  exact (((h2.mul h1).mul ((hi _ (by fun_prop)).pow 2)).mul (hi _ (by fun_prop))).mul
    (hi _ differentiableAt_id)

/-- DLMF 2.5.11 (corrected sign; see the module docstring): for `ν > -½`, `x > 0` and
`n ≥ 1`, the residue of `x^{-z} 𝓜f(1 - z) 𝓜h(z) = x^{-z} (π/sin(πz)) A(z) (π/sin(πz))` at the
double pole `z = n` is `-(aₙ ln x + bₙ) x^{-n}`; DLMF prints `+(aₙ ln x + bₙ) x^{-n}`. -/
@[dlmf 2.5.E11]
theorem residueAt_besselSq {ν : ℝ} (hν : -1 / 2 < ν) {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : 1 ≤ n) :
    DLMF.AlgebraicAnalytic.residueAt (fun z => (x : ℂ) ^ (-z) *
        ((π / Complex.sin (π * z)) * (besselSqMellinKernel ν z * (π / Complex.sin (π * z))))) n =
      -(besselSqMellinA ν n * Real.log x + besselSqMellinB ν n) * ((x : ℂ) ^ n)⁻¹ := by
  set R : ℝ := ν + 1 / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hA : ∀ z ∈ ball ((n : ℤ) : ℂ) R, DifferentiableAt ℂ (besselSqMellinKernel ν) z := by
    intro z hz
    apply besselSqMellinKernel_differentiableAt
    rw [mem_ball, dist_eq_norm] at hz
    have hre : |(z - ((n : ℤ) : ℂ)).re| < R := (abs_re_le_norm _).trans_lt hz
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [add_re, ofReal_re, div_ofNat_re]
    simp only [sub_re, Int.cast_natCast, natCast_re] at hre
    rw [abs_lt] at hre
    linarith
  have hu : DifferentiableOn ℂ (fun z => (x : ℂ) ^ (-z) * besselSqMellinKernel ν z)
      (ball ((n : ℤ) : ℂ) R) := fun z hz =>
    ((differentiableAt_id.neg.const_cpow (Or.inl hxne)).mul (hA z hz)).differentiableWithinAt
  have h := residueAt_mul_pi_div_sin_sq_add (f := fun z => (x : ℂ) ^ (-z) *
        ((π / Complex.sin (π * z)) * (besselSqMellinKernel ν z * (π / Complex.sin (π * z)))))
    (v := fun _ => 0) hR0 hu (differentiableOn_const 0) fun z _ _ => by
      simp only [zero_div, add_zero]; ring
  simp only [Int.cast_natCast, add_zero] at h
  rw [h]
  have hAn := hA _ (mem_ball_self hR0)
  simp only [Int.cast_natCast] at hAn
  have hd : HasDerivAt (fun z => (x : ℂ) ^ (-z) * besselSqMellinKernel ν z)
      ((x : ℂ) ^ (-(n : ℂ)) * Complex.log x * (-1) * besselSqMellinKernel ν n +
        (x : ℂ) ^ (-(n : ℂ)) * deriv (besselSqMellinKernel ν) n) n :=
    ((hasDerivAt_neg' (n : ℂ)).const_cpow (Or.inl hxne)).mul hAn.hasDerivAt
  rw [hd.deriv, besselSqMellinA, besselSqMellinB, ← ofReal_log hx.le, cpow_neg, cpow_natCast]
  ring

/-- Differentiating the Mellin kernel away from Gamma poles gives its value times
the sum of the logarithmic derivatives of its five factors. -/
lemma hasDerivAt_besselSqMellinKernel (ν : ℝ) {z : ℂ}
    (h₁ : ∀ m : ℕ, (ν + z / 2 : ℂ) ≠ -m)
    (h₂ : ∀ m : ℕ, (1 - z / 2 : ℂ) ≠ -m)
    (h₃ : ∀ m : ℕ, (1 + ν - z / 2 : ℂ) ≠ -m)
    (h₄ : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt (besselSqMellinKernel ν)
      (besselSqMellinKernel ν z * ((Real.log 2 : ℂ) + digamma (ν + z / 2) / 2 +
        digamma (1 - z / 2) + digamma (1 + ν - z / 2) / 2 - digamma z)) z := by
  have hd := (hasDerivAt_id z).div_const (2 : ℂ)
  have hG₁ := (Complex.differentiableAt_Gamma _ h₁).hasDerivAt.comp z
    (hd.const_add (ν : ℂ))
  have hG₂ := (Complex.differentiableAt_Gamma _ h₂).hasDerivAt.comp z
    ((hasDerivAt_const z (1 : ℂ)).sub hd)
  have hG₃ := (Complex.differentiableAt_Gamma _ h₃).hasDerivAt.comp z
    ((hasDerivAt_const z (1 + ν : ℂ)).sub hd)
  have hp := ((hasDerivAt_id z).sub_const 1).const_cpow (c := (2 : ℂ))
    (Or.inl (by norm_num))
  have hΓ₂ := Complex.Gamma_ne_zero h₂
  have hΓ₃ := Complex.Gamma_ne_zero h₃
  have hΓ₄ := Complex.Gamma_ne_zero h₄
  have hD := (((hp.mul hG₁).mul ((hG₂.inv hΓ₂).pow 2)).mul (hG₃.inv hΓ₃)).mul
    ((Complex.differentiableAt_Gamma _ h₄).hasDerivAt.inv hΓ₄)
  apply hD.congr_deriv
  dsimp only [besselSqMellinKernel, Function.comp_def, id_eq, Pi.mul_apply,
    Pi.inv_apply, Pi.pow_apply, Pi.sub_apply]
  simp only [Complex.digamma_def, logDeriv_apply, inv_eq_one_div]
  rw [show Complex.log 2 = (Real.log 2 : ℂ) from (Complex.ofReal_log (by norm_num)).symm]
  have hΓ₁ := Complex.Gamma_ne_zero h₁
  generalize Gamma (ν + z / 2) = A at hΓ₁ ⊢
  generalize Gamma (1 - z / 2) = B at hΓ₂ ⊢
  generalize Gamma (1 + ν - z / 2) = C at hΓ₃ ⊢
  generalize Gamma z = D at hΓ₄ ⊢
  field_simp
  ring_nf
  field_simp
  ring

/-- DLMF 2.5.13 in DLMF's form: if `n` is odd and `1 + ν - n/2` is not a pole of `Γ`, then
`bₙ = -aₙ(ln 2 + ½ψ(ν + n/2) + ψ(1 - n/2) + ½ψ(1 + ν - n/2) - ψ(n))`. -/
@[dlmf 2.5.E13]
theorem besselSqMellinB_eq_digamma {ν : ℝ} (hν : -1 / 2 < ν) {n : ℕ} (hn : Odd n)
    (hpole : ∀ m : ℕ, (1 + ν - n / 2 : ℂ) ≠ -m) :
    besselSqMellinB ν n = -besselSqMellinA ν n * (Real.log 2 + digamma (ν + n / 2) / 2 +
      digamma (1 - n / 2) + digamma (1 + ν - n / 2) / 2 - digamma n) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn.pos
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn.pos
  have hreg (z : ℂ) (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
    intro m hm
    have he := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at he
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have h₁ : ∀ m : ℕ, (ν + n / 2 : ℂ) ≠ -m := hreg _ (by
    norm_num
    linarith)
  have h₂ : ∀ m : ℕ, (1 - n / 2 : ℂ) ≠ -m := by
    intro m hm
    have he := congrArg Complex.re hm
    norm_num at he
    have hn2 : n = 2 + 2 * m := by
      exact_mod_cast (show (n : ℝ) = 2 + 2 * m by linarith)
    obtain ⟨k, hk⟩ := hn
    omega
  have h₄ : ∀ m : ℕ, (n : ℂ) ≠ -m := hreg _ (by simpa using hn0)
  rw [besselSqMellinB, (hasDerivAt_besselSqMellinKernel ν h₁ h₂ hpole h₄).deriv,
    besselSqMellinA]
  ring

/-- DLMF §2.5(i), after 2.5.15: `aₛ = 0` for even `s` (`1/Γ(1 - s/2) = 0` for even `s ≥ 2` and
`1/Γ(s) = 0` for `s = 0`). -/
@[dlmf 2.5.E12, dlmf 2.5.i]
theorem besselSqMellinA_two_mul (ν : ℝ) (k : ℕ) : besselSqMellinA ν (2 * k) = 0 := by
  unfold besselSqMellinA besselSqMellinKernel
  rcases k with _ | k
  · simp [Complex.Gamma_zero]
  · have h : (1 : ℂ) - ((2 * (k + 1) : ℕ) : ℂ) / 2 = -(k : ℂ) := by push_cast; ring
    rw [h, Complex.Gamma_neg_nat_eq_zero]
    simp

/-- Helper: `z ↦ 1/Γ(w(z))` is differentiable when `w` is. -/
private lemma differentiable_inv_Gamma_comp {w : ℂ → ℂ} (hw : Differentiable ℂ w) :
    Differentiable ℂ fun z => (Complex.Gamma (w z))⁻¹ :=
  Complex.differentiable_one_div_Gamma.comp hw

/-- DLMF §2.5(i), after 2.5.15: `bₛ = -A'(s) = 0` for even `s ≥ 2`, since `A` has the factor
`(1/Γ(1 - z/2))²` with a double zero at `z = s`. -/
@[dlmf 2.5.E13, dlmf 2.5.i]
theorem besselSqMellinB_two_mul {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) :
    besselSqMellinB ν (2 * (k + 1)) = 0 := by
  set p : ℂ := ((2 * (k + 1) : ℕ) : ℂ) with hp
  set u : ℂ → ℂ := fun z => (Complex.Gamma (1 - z / 2))⁻¹ with hu
  set G : ℂ → ℂ := fun z => (2 : ℂ) ^ (z - 1) * Complex.Gamma (ν + z / 2) *
    (Complex.Gamma (1 + ν - z / 2))⁻¹ * (Complex.Gamma z)⁻¹ with hGdef
  have hk : besselSqMellinKernel ν = fun z => u z ^ 2 * G z := by
    funext z
    simp only [besselSqMellinKernel, hu, hGdef]
    ring
  have hu0 : u p = 0 := by
    have h : (1 : ℂ) - p / 2 = -(k : ℂ) := by rw [hp]; push_cast; ring
    simp only [hu, h, Complex.Gamma_neg_nat_eq_zero, inv_zero]
  have hud : DifferentiableAt ℂ u p :=
    (differentiable_inv_Gamma_comp (by fun_prop)) p
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (ν + z / 2)) p := by
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp p (by fun_prop)
    have hre := congrArg Complex.re hm
    simp [hp] at hre
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hGd : DifferentiableAt ℂ G p := by
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (z - 1)) p :=
      (differentiableAt_id.sub_const 1).const_cpow (Or.inl two_ne_zero)
    exact ((h2.mul hΓ).mul ((differentiable_inv_Gamma_comp (by fun_prop)) p)).mul
      ((differentiable_inv_Gamma_comp differentiable_id) p)
  have hd := ((hud.hasDerivAt.pow 2).mul hGd.hasDerivAt).deriv
  unfold besselSqMellinB
  rw [hk]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hd ⊢
  rw [show ((2 : ℂ) * ((k + 1 : ℕ) : ℂ)) = p by rw [hp]; push_cast; ring,
    show (fun z => u z ^ 2 * G z) = u ^ 2 * G from rfl, hd]
  simp [Pi.pow_apply, hu0]

/-- DLMF 2.5.14 as `y → +∞` (pointwise in `x`): `|Γ(x + iy)| ∼ √(2π) |y|^{x-1/2} e^{-π|y|/2}`;
this is DLMF 5.11.9 (`DLMF.Gamma.norm_Gamma_imag_large`). -/
@[dlmf 2.5.E14]
theorem norm_Gamma_vertical_atTop (x : ℝ) :
    (fun y : ℝ => ‖Complex.Gamma (x + I * y)‖) ~[atTop]
      fun y => Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2) :=
  DLMF.Gamma.norm_Gamma_imag_large

/-- DLMF 2.5.14 as `y → -∞` (pointwise in `x`), from the case `y → +∞` and
`Γ(z̄) = conj Γ(z)`. -/
@[dlmf 2.5.E14]
theorem norm_Gamma_vertical_atBot (x : ℝ) :
    (fun y : ℝ => ‖Complex.Gamma (x + I * y)‖) ~[atBot]
      fun y => Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2) := by
  have h := (norm_Gamma_vertical_atTop x).comp_tendsto tendsto_neg_atBot_atTop
  refine (h.congr_left (Eventually.of_forall fun y => ?_)).congr_right
    (Eventually.of_forall fun y => ?_)
  · simp only [Function.comp_apply]
    rw [show (x : ℂ) + I * ((-y : ℝ) : ℂ) = (starRingEnd ℂ) ((x : ℂ) + I * y) by
      apply Complex.ext <;> simp, Complex.Gamma_conj, Complex.norm_conj]
  · simp [abs_neg]

/-- DLMF 2.5.14 (uniform form): `|Γ(x + iy)| = √(2π) e^{-π|y|/2} |y|^{x-1/2}(1 + o(1))` as
`y → ±∞`, uniformly for `x` in a bounded interval `[a, b]`. This follows from the uniform
vertical Stirling bound `TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le` (DLMF 5.11.9) by
exponentiating. -/
@[dlmf 2.5.E14]
theorem norm_Gamma_vertical_uniform (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in cocompact ℝ, ∀ x ∈ Icc a b,
      |‖Complex.Gamma (x + I * y)‖ /
        (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2)) - 1| < ε := by
  obtain ⟨C, T, h⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le a b
  set δ : ℝ := min 1 (ε / 3) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hnorm := tendsto_norm_cocompact_atTop (E := ℝ)
  filter_upwards [hnorm.eventually_ge_atTop (max T 1), hnorm.eventually_gt_atTop (|C| / δ)]
    with y hyT hyC x hx
  rw [Real.norm_eq_abs] at hyT hyC
  have hy0 : 0 < |y| := lt_of_lt_of_le one_pos (le_trans (le_max_right T 1) hyT)
  set s : ℂ := x + I * y with hs
  have hre : s.re = x := by simp [hs]
  have him : s.im = y := by simp [hs]
  have hΓ : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.2 <| Complex.Gamma_ne_zero fun m hm => by
    have := congrArg Complex.im hm
    rw [him] at this
    simp only [neg_im, natCast_im, neg_zero] at this
    exact hy0.ne' (by rw [this, abs_zero])
  set D : ℝ := Real.log ‖Complex.Gamma s‖ -
    ((x - 1 / 2) * Real.log |y| - π * |y| / 2 + Real.log (2 * π) / 2) with hD
  have hDb : |D| < δ := by
    have h1 := h s (by rw [hre]; exact hx) (by rw [him]; exact le_trans (le_max_left T 1) hyT)
    rw [hre, him] at h1
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hy0]
    calc C ≤ |C| := le_abs_self C
      _ < δ * |y| := by rwa [div_lt_iff₀ hδ, mul_comm] at hyC
  have hratio : ‖Complex.Gamma s‖ /
      (Real.sqrt (2 * π) * |y| ^ (x - 1 / 2) * Real.exp (-π * |y| / 2)) = Real.exp D := by
    rw [hD, Real.exp_sub, Real.exp_log hΓ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0,
      Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [hratio]
  calc |Real.exp D - 1| ≤ 2 * |D| := Real.abs_exp_sub_one_le (hDb.le.trans (min_le_left _ _))
    _ < 2 * δ := by linarith
    _ ≤ 2 * (ε / 3) := by gcongr; exact min_le_right _ _
    _ < ε := by linarith

/-! ### Proof of DLMF 2.5.15 -/

/-- The inversion integrand for `I(x)` without the factor `x^{-z}`:
`(π/sin πz) A(z) (π/sin πz)`. -/
private def besselSqIntegrand (ν : ℝ) (z : ℂ) : ℂ :=
  (π / Complex.sin (π * z)) * (besselSqMellinKernel ν z * (π / Complex.sin (π * z)))

/-- The factor `F` with `besselSqIntegrand ν z = Γ(1-z) F(z)` off the integers. -/
private def besselSqCofactor (ν : ℝ) (z : ℂ) : ℂ :=
  Gamma z * Gamma (1 - z) * (2 : ℂ) ^ (z - 1) * Gamma (ν + z / 2) *
    (Gamma (1 - z / 2))⁻¹ ^ 2 * (Gamma (1 + ν - z / 2))⁻¹

/-- `sin(πz) = 0` only at integers. -/
private lemma exists_int_eq_of_sin_pi_mul_eq_zero {z : ℂ} (h : Complex.sin (π * z) = 0) :
    ∃ k : ℤ, z = k := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine ⟨k, mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_⟩
  rw [hk]; ring

/-- Off the integers the integrand factors as `Γ(1-z) F(z)`. -/
private lemma besselSqIntegrand_eq (ν : ℝ) {z : ℂ} (hs : Complex.sin (π * z) ≠ 0) :
    besselSqIntegrand ν z = Gamma (1 - z) * besselSqCofactor ν z := by
  have hr := Complex.Gamma_mul_Gamma_one_sub z
  have hG : Gamma z ≠ 0 := fun h => by
    rw [h, zero_mul] at hr
    exact div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hs hr.symm
  unfold besselSqIntegrand besselSqCofactor besselSqMellinKernel
  rw [← hr]
  field_simp

/-- Polynomial-exponential bound for the cofactor at large height in a vertical strip. -/
private lemma exists_norm_besselSqCofactor_le (ν a b : ℝ) :
    ∃ K : ℝ, ∃ M : ℕ, ∀ z : ℂ, z.re ∈ Icc a b → 2 ≤ |z.im| →
      ‖besselSqCofactor ν z‖ ≤ K * (1 + |z.im|) ^ M * Real.exp (-(π * |z.im|) / 2) := by
  obtain ⟨C1, hC1, K1, h1⟩ := DLMF.Gamma.exists_norm_Gamma_le_strip_of_one_le_abs_im
    (u := a) (v := b)
  obtain ⟨C2, hC2, K2, h2⟩ := DLMF.Gamma.exists_norm_Gamma_le_strip_of_one_le_abs_im
    (u := 1 - b) (v := 1 - a)
  obtain ⟨C3, hC3, K3, h3⟩ := DLMF.Gamma.exists_norm_Gamma_le_strip_of_one_le_abs_im
    (u := ν + a / 2) (v := ν + b / 2)
  obtain ⟨C4, K4, h4⟩ := DLMF.Gamma.exists_norm_recip_Gamma_le (|ν| + |a| + |b| + 2)
  refine ⟨C1 * C2 * 2 ^ b * C3 * |C4| ^ 3, K1 + K2 + K3 + 3 * K4, fun z hz hy => ?_⟩
  set y := z.im
  set r := |y|
  have hy2 : |y / 2| = r / 2 := by rw [abs_div, abs_two]
  have hz1 : z = ((z.re : ℝ) : ℂ) + I * ((y : ℝ) : ℂ) := by apply Complex.ext <;> simp [y]
  have hz2 : 1 - z = ((1 - z.re : ℝ) : ℂ) + I * ((-y : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [y]
  have hz3 : (ν : ℂ) + z / 2 = ((ν + z.re / 2 : ℝ) : ℂ) + I * ((y / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [y]
  have hz4 : 1 - z / 2 = ((1 - z.re / 2 : ℝ) : ℂ) + I * ((-(y / 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [y]
  have hz5 : 1 + (ν : ℂ) - z / 2 = ((1 + ν - z.re / 2 : ℝ) : ℂ) + I * ((-(y / 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [y]
  have hX : ∀ x : ℝ, |x| ≤ |ν| + |a| + |b| + 2 → x ∈ Icc (-(|ν| + |a| + |b| + 2))
      (|ν| + |a| + |b| + 2) := fun x hx => abs_le.1 hx
  have hpoly : 1 + r / 2 ≤ 1 + r := by linarith
  have g1 := h1 z.re hz (y) (by linarith)
  have g2 := h2 (1 - z.re) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (-y)
    (by rw [abs_neg]; linarith)
  have g3 := h3 (ν + z.re / 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩ (y / 2)
    (by rw [hy2]; linarith)
  have g4 := h4 (1 - z.re / 2) (hX _ (by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2, abs_nonneg ν, le_abs_self a,
      neg_abs_le a, le_abs_self b, neg_abs_le b])) (-(y / 2))
  have g5 := h4 (1 + ν - z.re / 2) (hX _ (by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2, le_abs_self ν, neg_abs_le ν,
      le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b])) (-(y / 2))
  rw [← hz1] at g1
  rw [← hz2, abs_neg] at g2
  rw [← hz3, hy2] at g3
  rw [← hz4, abs_neg, hy2] at g4
  rw [← hz5, abs_neg, hy2] at g5
  have g6 : ‖(2 : ℂ) ^ (z - 1)‖ ≤ 2 ^ b := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simp; linarith [hz.2])
  have g4' : ‖(Gamma (1 - z / 2))⁻¹‖ ≤ |C4| * (1 + r) ^ K4 * Real.exp (π * r / 4) :=
    g4.trans (by
      rw [show π * (r / 2) / 2 = π * r / 4 by ring]
      gcongr
      exact le_abs_self _)
  have g5' : ‖(Gamma (1 + ν - z / 2))⁻¹‖ ≤ |C4| * (1 + r) ^ K4 * Real.exp (π * r / 4) :=
    g5.trans (by
      rw [show π * (r / 2) / 2 = π * r / 4 by ring]
      gcongr
      exact le_abs_self _)
  have g3' : ‖Gamma (ν + z / 2)‖ ≤ C3 * (1 + r) ^ K3 * Real.exp (-(π * r) / 4) :=
    g3.trans (by rw [show -(π * (r / 2)) / 2 = -(π * r) / 4 by ring]; gcongr)
  unfold besselSqCofactor
  simp only [norm_mul, norm_pow]
  calc ‖Gamma z‖ * ‖Gamma (1 - z)‖ * ‖(2 : ℂ) ^ (z - 1)‖ * ‖Gamma (ν + z / 2)‖ *
        ‖(Gamma (1 - z / 2))⁻¹‖ ^ 2 * ‖(Gamma (1 + ν - z / 2))⁻¹‖
      ≤ (C1 * (1 + r) ^ K1 * Real.exp (-(π * r) / 2)) *
        (C2 * (1 + r) ^ K2 * Real.exp (-(π * r) / 2)) * 2 ^ b *
        (C3 * (1 + r) ^ K3 * Real.exp (-(π * r) / 4)) *
        (|C4| * (1 + r) ^ K4 * Real.exp (π * r / 4)) ^ 2 *
        (|C4| * (1 + r) ^ K4 * Real.exp (π * r / 4)) := by gcongr
    _ = C1 * C2 * 2 ^ b * C3 * |C4| ^ 3 * (1 + r) ^ (K1 + K2 + K3 + 3 * K4) *
        Real.exp (-(π * r) / 2) := by
      have e1 : Real.exp (-(π * r) / 2) = Real.exp (-(π * r) / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Real.exp (π * r / 4) * Real.exp (-(π * r) / 4) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      rw [e1]
      linear_combination (C1 * C2 * 2 ^ b * C3 * |C4| ^ 3 * (1 + r) ^ (K1 + K2 + K3 + 3 * K4) *
        Real.exp (-(π * r) / 4) ^ 2 * ((Real.exp (π * r / 4) * Real.exp (-(π * r) / 4)) ^ 2 +
          Real.exp (π * r / 4) * Real.exp (-(π * r) / 4) + 1)) * e2

/-- The cofactor is bounded at large height in a vertical strip. -/
private lemma exists_bound_besselSqCofactor (ν a b : ℝ) :
    ∃ B Y : ℝ, ∀ z : ℂ, z.re ∈ Icc a b → Y ≤ |z.im| → ‖besselSqCofactor ν z‖ ≤ B := by
  obtain ⟨K, M, hK⟩ := exists_norm_besselSqCofactor_le ν a b
  have ht : Tendsto (fun r : ℝ => K * (1 + r) ^ M * Real.exp (-(π * r) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M : ℝ) (π / 2)
      (by positivity)).comp h1).const_mul (K * Real.exp (π / 2))
    rw [mul_zero] at hlim
    refine hlim.congr fun r => ?_
    simp only [Function.comp_def, Real.rpow_natCast]
    have he : Real.exp (π / 2) * Real.exp (-(π / 2) * (1 + r)) = Real.exp (-(π * r) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← he]; ring
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (eventually_le_nhds one_pos))
  exact ⟨1, max R 2, fun z hz hy => (hK z hz ((le_max_right _ _).trans hy)).trans
    (hR _ ((le_max_left _ _).trans hy))⟩

/-- `sin(πz) ≠ 0` off the real axis. -/
private lemma sin_pi_mul_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sin (π * z) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := exists_int_eq_of_sin_pi_mul_eq_zero h
  exact hz (by rw [hk]; simp)

/-- `sin(πz) ≠ 0` at non-integers. -/
private lemma sin_pi_mul_ne_zero {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) : Complex.sin (π * z) ≠ 0 :=
  fun h => by
    obtain ⟨k, hk⟩ := exists_int_eq_of_sin_pi_mul_eq_zero h
    exact hz k hk

/-- The integrand is holomorphic at non-integers to the right of `-2ν`. -/
private lemma differentiableAt_besselSqIntegrand (ν : ℝ) {z : ℂ} (hz : ∀ k : ℤ, z ≠ k)
    (hre : -2 * ν < z.re) : DifferentiableAt ℂ (besselSqIntegrand ν) z := by
  have hs := sin_pi_mul_ne_zero hz
  have hsin : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) / Complex.sin (π * z)) z :=
    (differentiableAt_const _).div ((Complex.differentiable_sin _).comp z (by fun_prop)) hs
  have hA := besselSqMellinKernel_differentiableAt ν (z := z) (by simp; linarith)
  exact hsin.mul (hA.mul hsin)

/-- Uniform decay of the integrand on vertical strips. -/
private lemma tendsto_iSup_norm_besselSqIntegrand (ν : ℝ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun y : ℝ => ⨆ σ : Icc a b, ‖besselSqIntegrand ν (σ + y * I)‖)
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨B, Y, hB⟩ := exists_bound_besselSqCofactor ν a b
  refine (DLMF.Gamma.tendsto_iSup_norm_Gamma_one_sub_mul hab hB).congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with y hy
  refine iSup_congr fun σ => ?_
  rw [besselSqIntegrand_eq ν (sin_pi_mul_ne_zero_of_im_ne_zero (by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero]
    exact norm_pos_iff.1 hy))]

/-- The integrand is integrable along vertical lines through non-integers right of `-2ν`. -/
private lemma verticalIntegrable_besselSqIntegrand (ν : ℝ) {σ : ℝ} (hσ : ∀ k : ℤ, σ ≠ k)
    (hν : -2 * ν < σ) : VerticalIntegrable (besselSqIntegrand ν) σ := by
  have hnot : ∀ y : ℝ, ∀ k : ℤ, (σ : ℂ) + y * I ≠ k := fun y k h => hσ k (by
    have := congrArg Complex.re h; simpa using this)
  have heq : (fun y : ℝ => besselSqIntegrand ν (σ + y * I)) =
      fun y : ℝ => Gamma (1 - (σ + y * I)) * besselSqCofactor ν (σ + y * I) :=
    funext fun y => besselSqIntegrand_eq ν (sin_pi_mul_ne_zero (hnot y))
  have hσ' : ∀ n : ℕ, 1 - σ ≠ -n := fun n h => hσ (1 + n) (by push_cast; linarith)
  have hcont : Continuous fun y : ℝ => besselSqIntegrand ν (σ + y * I) :=
    continuous_iff_continuousAt.2 fun y =>
      (differentiableAt_besselSqIntegrand ν (hnot y) (by simpa using hν)).continuousAt.comp
        (f := fun y : ℝ => (σ : ℂ) + y * I) (by fun_prop)
  obtain ⟨B, Y, hB⟩ := exists_bound_besselSqCofactor ν σ σ
  have hF := DLMF.Gamma.continuous_vertical_of_Gamma_one_sub_mul (F := besselSqCofactor ν) hσ'
    (by rw [← heq]; exact hcont)
  have h := DLMF.Gamma.verticalIntegrable_Gamma_one_sub_mul hσ' hF fun y hy =>
    hB _ (by simp) (by simpa using hy)
  unfold VerticalIntegrable at h ⊢
  rw [heq]
  exact h

/-- A real number strictly between consecutive integers is not an integer. -/
private lemma ne_intCast_of_mem_Ioo {σ : ℝ} {m : ℤ} (h0 : (m : ℝ) < σ) (h1 : σ < m + 1) :
    ∀ k : ℤ, σ ≠ k := by
  rintro k rfl
  have : m < k := by exact_mod_cast h0
  have : k < m + 1 := by exact_mod_cast h1
  omega

/-- `J_ν²` is Mellin convergent on `-2ν < ℜz < 1`. -/
private lemma mellinConvergent_besselJ_sq {ν : ℝ} {z : ℂ} (h0 : -2 * ν < z.re) (h1 : z.re < 1) :
    MellinConvergent (fun t : ℝ => Complex.besselJ ν t ^ 2) z := by
  have h := (DLMF.Bessel.integral_besselJ_mul_besselJ_cpow (μ := ν) (ν := ν) (lam := 1 - z)
    (by simpa using h1) (by simp; linarith)).1
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, neg_sub, sq]
  ring

/-- `1/(1+t)` is Mellin convergent on `0 < ℜs < 1`. -/
private lemma mellinConvergent_inv_one_add {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    MellinConvergent (fun t : ℝ => ((1 + t : ℝ) : ℂ)⁻¹) s := by
  have h := DLMF.Gamma.mellinConvergent_one_add_cpow_neg (a := 1) h0 (by simpa using h1)
  simp only [cpow_neg_one] at h
  exact h.of_re_eq (by simp)

/-- `(1+u)⁻¹ ≤ u^{-σ}` for `u > 0` and `0 ≤ σ ≤ 1`. -/
private lemma inv_one_add_le_rpow_neg {u σ : ℝ} (hu : 0 < u) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (1 + u)⁻¹ ≤ u ^ (-σ) := by
  rcases le_total u 1 with h | h
  · exact (inv_le_one_of_one_le₀ (by linarith)).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h (by linarith))
  · calc (1 + u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu (by linarith)
      _ = u ^ (-1 : ℝ) := (Real.rpow_neg_one u).symm
      _ ≤ u ^ (-σ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)

/-- `I(x) = ∫₀^∞ J_ν²(u)/(x + u) du` for `x > 0`. -/
private lemma besselSq_integral_eq {ν x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, ((1 + t : ℝ) : ℂ)⁻¹ * Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2) =
      ∫ u : ℝ in Ioi 0, Complex.besselJ ν (u : ℂ) ^ 2 / ((x : ℂ) + u) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ => (x : ℂ) * (Complex.besselJ ν (u : ℂ) ^ 2 / ((x : ℂ) + u))) 0 hx
  rw [mul_zero] at h
  have he : ∀ t ∈ Ioi (0 : ℝ), ((1 + t : ℝ) : ℂ)⁻¹ * Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 =
      (x : ℂ) * (Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 / ((x : ℂ) + ((x * t : ℝ) : ℂ))) := by
    intro t ht
    have h1 : ((1 + t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [mem_Ioi.1 ht])
    have h2 : (x : ℂ) + ((x * t : ℝ) : ℂ) = x * ((1 + t : ℝ) : ℂ) := by push_cast; ring
    rw [h2]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi he, h, integral_const_mul, Complex.real_smul,
    ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hx.ne', ofReal_one, one_mul]

/-- `I(x)` is continuous at every `x₀ > 0`. -/
private lemma continuousAt_besselSq_integral {ν : ℝ} (hν : -1 / 2 < ν) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (fun x : ℝ => ∫ t in Ioi 0, ((1 + t : ℝ) : ℂ)⁻¹ *
      Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2) x₀ := by
  set J : ℝ → ℂ := fun u => Complex.besselJ ν (u : ℂ)
  set σ : ℝ := min (1 / 2) ((1 + 2 * ν) / 2)
  have hσ0 : 0 < σ := lt_min one_half_pos (by linarith)
  have hσ1 : σ ≤ 1 / 2 := min_le_left _ _
  have hσν : σ < 1 + 2 * ν := (min_le_right _ _).trans_lt (by linarith)
  set M : ℝ := max 1 (2 / x₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMx : 2 ≤ M * x₀ := by
    calc (2 : ℝ) = 2 / x₀ * x₀ := by field_simp
      _ ≤ M * x₀ := by gcongr; exact le_max_right _ _
  have hJc : ContinuousOn J (Ioi 0) :=
    DLMF.Bessel.continuousOn_besselJ.comp (f := fun u : ℝ => ((ν : ℂ), (u : ℂ)))
      (by fun_prop : Continuous _).continuousOn
      (fun u hu => ⟨mem_univ _, ofReal_mem_slitPlane.2 hu⟩)
  have hint : Integrable (fun u => M * (u ^ (-σ) * ‖J u ^ 2‖)) (volume.restrict (Ioi 0)) := by
    have h : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (((1 - σ : ℝ) : ℂ) - 1) • J u ^ 2‖) (Ioi 0) :=
      Integrable.norm (mellinConvergent_besselJ_sq (ν := ν)
      (z := ((1 - σ : ℝ) : ℂ)) (by simp; linarith) (by simp; linarith))
    refine (h.congr_fun (fun u hu => ?_) measurableSet_Ioi).const_mul M
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.1 hu)]
    simp [J]
  have hK : ContinuousAt (fun x : ℝ => ∫ u in Ioi 0, J u ^ 2 / ((x : ℂ) + u)) x₀ := by
    refine continuousAt_of_dominated (bound := fun u => M * (u ^ (-σ) * ‖J u ^ 2‖)) ?_ ?_
      hint ?_
    · filter_upwards [Ioi_mem_nhds hx₀] with x hx
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hJc.pow 2).div (by fun_prop : Continuous fun u : ℝ => (x : ℂ) + u).continuousOn
        fun u hu => ?_
      rw [← ofReal_add]
      exact ofReal_ne_zero.2 (by linarith [mem_Ioi.1 hx, mem_Ioi.1 hu])
    · filter_upwards [Ioi_mem_nhds (half_lt_self hx₀)] with x hx
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u (hu : 0 < u) => ?_
      have hx' : x₀ / 2 < x := hx
      have hxu : (x : ℂ) + u = ((x + u : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, hxu, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_inv_mul,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : (x + u)⁻¹ ≤ M * (1 + u)⁻¹ := by
        rw [show M * (1 + u)⁻¹ = M / (1 + u) by ring, inv_eq_one_div,
          div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hM1) hu.le,
          mul_nonneg (by linarith : (0 : ℝ) ≤ M) (sub_nonneg.2 hx'.le)]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (inv_one_add_le_rpow_neg hu hσ0.le (by linarith)) (by linarith))
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u (hu : 0 < u) => ?_
      refine continuousAt_const.div (by fun_prop) ?_
      rw [← ofReal_add]
      exact ofReal_ne_zero.2 (by linarith)
  refine hK.congr ?_
  filter_upwards [Ioi_mem_nhds hx₀] with x hx
  exact (besselSq_integral_eq hx).symm

/-- The inversion formula `I(x) = (2πi)⁻¹ ∫_{(c)} x^{-z} (π/sin πz) A(z) (π/sin πz) dz` on a
line `max(0, -2ν) < c < 1`. -/
private lemma besselSq_integral_eq_mellinInv {ν : ℝ} (hν : -1 / 2 < ν) {c : ℝ} (hc0 : 0 < c)
    (hcν : -2 * ν < c) (hc1 : c < 1) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 / ((1 + t : ℝ) : ℂ)) =
      mellinInv c (besselSqIntegrand ν) x := by
  set G := besselSqIntegrand ν
  have hcZ : ∀ k : ℤ, c ≠ k := ne_intCast_of_mem_Ioo (m := 0) (by simpa using hc0)
    (by simpa using hc1)
  have hline : ∀ y : ℝ, mellin (fun t : ℝ => ((1 + t : ℝ) : ℂ)⁻¹) (1 - (c + y * I)) *
      mellin (fun t : ℝ => Complex.besselJ ν t ^ 2) (c + y * I) = G (c + y * I) := by
    intro y
    have hs : Complex.sin (π * (c + y * I)) ≠ 0 := sin_pi_mul_ne_zero fun k hk =>
      hcZ k (by simpa using congrArg Complex.re hk)
    rw [mellin_inv_one_add_one_sub (by simpa using hc0) (by simpa using hc1),
      mellin_besselJ_sq_eq_kernel hν (by simpa using hcν) (by simpa using hc1) hs]
    rfl
  have h := mellin_convolution_eq_mellinInv (f := fun t : ℝ => ((1 + t : ℝ) : ℂ)⁻¹)
    (h := fun t : ℝ => Complex.besselJ ν t ^ 2) (c := c) hx
    (fun z hz => ⟨mellinConvergent_inv_one_add (by simp [hz]; linarith)
      (by simp [hz]; linarith), mellinConvergent_besselJ_sq (by linarith) (by linarith)⟩)
    (by
      unfold VerticalIntegrable
      simp only [hline]
      exact verticalIntegrable_besselSqIntegrand ν hcZ hcν)
    (continuousAt_besselSq_integral hν hx)
  have hinv : mellinInv c (fun z => mellin (fun t : ℝ => ((1 + t : ℝ) : ℂ)⁻¹) (1 - z) *
      mellin (fun t : ℝ => Complex.besselJ ν t ^ 2) z) x = mellinInv c G x := by
    unfold mellinInv
    simp only [hline]
  rw [← hinv, ← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
    simp only [div_eq_mul_inv]; ring

/-- The contour shift of 2.5.15: moving the inversion line from `c` to `D = 2n + 1 - ε`
crosses the double poles `z = 1, …, 2n`, with the residues of `residueAt_besselSq`. -/
private lemma besselSq_mellinInv_shift {ν : ℝ} (hν : -1 / 2 < ν) {n : ℕ} (hn : 0 < n) {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc0 : 0 < c) (hcν : -2 * ν < c) (hc1 : c < 1) {x : ℝ}
    (hx : 0 < x) :
    mellinInv (2 * n + 1 - ε) (besselSqIntegrand ν) x = -∑ s ∈ range (2 * n),
      (besselSqMellinA ν (s + 1) * Real.log x + besselSqMellinB ν (s + 1)) *
        ((x : ℂ) ^ (s + 1))⁻¹ + mellinInv c (besselSqIntegrand ν) x := by
  classical
  set G := besselSqIntegrand ν
  have hcZ : ∀ k : ℤ, c ≠ k := ne_intCast_of_mem_Ioo (m := 0) (by simpa using hc0)
    (by simpa using hc1)
  set D : ℝ := 2 * n + 1 - ε
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcD : c < D := by linarith
  have hDZ : ∀ k : ℤ, D ≠ k := ne_intCast_of_mem_Ioo (m := 2 * n)
    (by push_cast; linarith) (by push_cast; linarith)
  set P : Finset ℂ := (range (2 * n)).image fun s : ℕ => ((s + 1 : ℕ) : ℂ)
  have hP : ∀ p ∈ P, c < p.re ∧ p.re < D := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hp
    have hs' : (s : ℝ) + 1 ≤ 2 * n := by exact_mod_cast (mem_range.1 hs)
    simp only [Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
    constructor <;> linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hG : DifferentiableOn ℂ G ({z : ℂ | c ≤ z.re ∧ z.re ≤ D} \ (P : Set ℂ)) := by
    rintro z ⟨⟨h1, h2⟩, hzP⟩
    refine (differentiableAt_besselSqIntegrand ν (fun k hk => hzP ?_)
      (by linarith)).differentiableWithinAt
    subst hk
    simp only [intCast_re] at h1 h2
    have hk1 : 0 < k := by exact_mod_cast hc0.trans_le h1
    have hk2 : k < 2 * n + 1 := by
      have : (k : ℝ) < 2 * n + 1 := by linarith
      exact_mod_cast this
    simp only [P, coe_image, Set.mem_image, mem_coe, Finset.mem_range]
    refine ⟨k.toNat - 1, by omega, ?_⟩
    have hk : ((k.toNat - 1 + 1 : ℕ) : ℤ) = k := by omega
    rw [← hk]
    push_cast
    rfl
  rw [mellinInv_shift hcD hx P hP hG (tendsto_iSup_norm_besselSqIntegrand ν hcD.le)
    (verticalIntegrable_besselSqIntegrand ν hDZ (by linarith))
    (verticalIntegrable_besselSqIntegrand ν hcZ hcν), ← sum_neg_distrib]
  congr 1
  rw [sum_image fun a _ b _ hab => Nat.succ_injective (Nat.cast_injective hab)]
  refine sum_congr rfl fun s _ => ?_
  have h := residueAt_besselSq hν hx (n := s + 1) (by omega)
  rw [neg_mul] at h
  exact h

/-- DLMF 2.5.8 and 2.5.15 (corrected sign; see the module docstring): for `ν > -½`,
`I(x) = ∫₀^∞ J_ν²(xt)/(1 + t) dt` satisfies, for `n = 0, 1, 2, …` and `0 < ε < 1`,
`I(x) = ∑_{s=1}^{2n} (aₛ ln x + bₛ) x^{-s} + O(x^{-2n-1+ε})` as `x → ∞`. -/
@[dlmf 2.5.E8, dlmf 2.5.E15]
theorem besselSq_integral_expansion {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    (fun x : ℝ => (∫ t in Ioi 0, Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 / ((1 + t : ℝ) : ℂ)) -
        ∑ s ∈ range (2 * n), (besselSqMellinA ν (s + 1) * Real.log x +
          besselSqMellinB ν (s + 1)) * ((x : ℂ) ^ (s + 1))⁻¹)
      =O[atTop] fun x => x ^ (-(2 * n + 1 : ℝ) + ε) := by
  set G := besselSqIntegrand ν
  obtain ⟨m, hmν, hmε, hm1⟩ : ∃ m : ℝ, -2 * ν ≤ m ∧ 1 - ε ≤ m ∧ m < 1 :=
    ⟨max (max 0 (-2 * ν)) (1 - ε), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
      max_lt (max_lt one_pos (by linarith)) (by linarith)⟩
  obtain ⟨c, hc0, hcν, hc1, hcε⟩ : ∃ c : ℝ, 0 < c ∧ -2 * ν < c ∧ c < 1 ∧ 1 - ε < c :=
    ⟨(m + 1) / 2, by linarith, by linarith, by linarith, by linarith⟩
  have hI : ∀ x : ℝ, 0 < x →
      (∫ t in Ioi 0, Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 / ((1 + t : ℝ) : ℂ)) =
        mellinInv c G x := fun x hx => besselSq_integral_eq_mellinInv hν hc0 hcν hc1 hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hO := (isLittleO_ofReal_right.1 (mellinInv_isLittleO G c)).isBigO
    refine IsBigO.trans ?_ (hO.trans (IsBigO.of_bound 1 ?_))
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hI x hx]
      simp
    · filter_upwards [eventually_ge_atTop 1] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  set D : ℝ := 2 * n + 1 - ε
  have hshift : ∀ x : ℝ, 0 < x → mellinInv D G x = -∑ s ∈ range (2 * n),
      (besselSqMellinA ν (s + 1) * Real.log x + besselSqMellinB ν (s + 1)) *
        ((x : ℂ) ^ (s + 1))⁻¹ + mellinInv c G x := fun x hx =>
    besselSq_mellinInv_shift hν hn hε0 hε1 hc0 hcν hc1 hx
  have hO := (isLittleO_ofReal_right.1 (mellinInv_isLittleO G D)).isBigO
  refine IsBigO.trans ?_ (hO.trans (IsBigO.of_bound 1 ?_))
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hI x hx, hshift x hx, one_mul]
    apply le_of_eq
    congr 1
    ring
  · filter_upwards [eventually_ge_atTop 1] with x _
    rw [one_mul]
    apply le_of_eq
    congr 2
    ring

/-- Helper for 2.5.16: a sum over `1 ≤ s ≤ 2n` whose even terms vanish is a sum over the odd
indices. -/
private lemma sum_range_two_mul_eq_sum_odd (g : ℕ → ℂ) (hg : ∀ k : ℕ, g (2 * k + 2) = 0) (n : ℕ) :
    ∑ s ∈ range (2 * n), g (s + 1) = ∑ j ∈ range n, g (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h0 : g (2 * n + 1 + 1) = 0 := hg n
    rw [h0, add_zero]

/-- DLMF 2.5.16 (corrected sign): since `aₛ = bₛ = 0` for even `s ≥ 2`,
`I(x) = ∑_{s=0}^{n-1} (cₛ ln x + dₛ) x^{-2s-1} + O(x^{-2n-1+ε})` with `cₛ = a_{2s+1}`,
`dₛ = b_{2s+1}` (DLMF prints `cₛ = -a_{2s+1}`, `dₛ = -b_{2s+1}`). -/
@[dlmf 2.5.E16]
theorem besselSq_integral_expansion_odd {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (fun x : ℝ => (∫ t in Ioi 0, Complex.besselJ ν ((x * t : ℝ) : ℂ) ^ 2 / ((1 + t : ℝ) : ℂ)) -
        ∑ s ∈ range n, (besselSqMellinA ν (2 * s + 1) * Real.log x +
          besselSqMellinB ν (2 * s + 1)) * ((x : ℂ) ^ (2 * s + 1))⁻¹)
      =O[atTop] fun x => x ^ (-(2 * n + 1 : ℝ) + ε) := by
  refine (besselSq_integral_expansion hν n hε0 hε1).congr_left fun x => ?_
  congr 1
  refine sum_range_two_mul_eq_sum_odd (fun s => (besselSqMellinA ν s * Real.log x +
    besselSqMellinB ν s) * ((x : ℂ) ^ s)⁻¹) (fun k => ?_) n
  have ha := besselSqMellinA_two_mul ν (k + 1)
  have hb := besselSqMellinB_two_mul hν k
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, ha, hb]
  simp

end DLMF.AsymptoticApproximations
