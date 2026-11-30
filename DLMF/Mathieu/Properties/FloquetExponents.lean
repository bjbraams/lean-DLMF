/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.EquationAndSolutions
public import DLMF.Elementary.Basic.InverseTrigonometric
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Complex.Sqrt

import DLMF.Mathieu.Basic.Floquet
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import DLMF.Elementary.Trigonometric.InverseBranches
import SeveralComplexVariables.SeparateAnalytic
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Characteristic exponents of Mathieu's equation

Characteristic exponents of Mathieu's equation (DLMF §28.2(iii)) and Ince's uniqueness theorem
for Floquet solutions (DLMF §28.2(iv)). The Fourier series of Floquet solutions are in
`DLMF.Mathieu.Properties.Floquet`.

## Main results

* `exists_entire_mathieuWI_pi`: `cos πν` is an entire function of `a` and `q²`
  (DLMF §28.2(iii)).
* `isMathieuCharExp_iff`, `re_arccosPrincipal_mathieuWI_div_pi_mem`: the principal
  characteristic exponent `ν̂ = π⁻¹ arccos w_I(π; a, q)`, with `0 ≤ ℜν̂ ≤ 1`.
* `isMathieuCharExp_double_iff`: double roots of the characteristic equation.
* `IsFloquetSolution.unique`: Ince's theorem, uniqueness of the Floquet solution for `q ≠ 0`
  (DLMF §28.2(iv)).

## Implementation notes

The principal characteristic exponent uses the principal arccosine
`DLMF.Elementary.arccosPrincipal` (DLMF 4.23.16); no new definition is made. Ince's theorem is
proved with the Casoratian of the recurrences for the Fourier coefficients (no coexistence of
two periodic solutions for `q ≠ 0`).

## Upstream results

The bound `0 ≤ ℜ arccos c / π` uses `Complex.sqrt_re_nonneg` from
`TauCeti.Analysis.Complex.Sqrt`.

-/

public noncomputable section

open Complex Set Filter ComplexConjugate

open scoped Topology Real

namespace DLMF.Mathieu

/-! ### Floquet theory (§28.2(iii)–(iv)) -/

/-- If `g` is entire and even, `s ↦ g(√s)` is entire. -/
private lemma differentiable_comp_cpow_inv_two_of_even {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hev : ∀ w, g (-w) = g w) : Differentiable ℂ (fun s => g (s ^ (2⁻¹ : ℂ))) := by
  have key : ∀ s w : ℂ, w ^ 2 = s → g (s ^ (2⁻¹ : ℂ)) = g w := by
    intro s w hw
    have : w ^ 2 = (s ^ (2⁻¹ : ℂ)) ^ 2 := by rw [hw, Complex.cpow_ofNat_inv_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · rw [h]
    · rw [h, hev]
  have hne : ∀ s₀ : ℂ, s₀ ≠ 0 → DifferentiableAt ℂ (fun s => g (s ^ (2⁻¹ : ℂ))) s₀ := by
    intro s₀ hs₀
    by_cases hsl : s₀ ∈ Complex.slitPlane
    · exact (hg _).comp s₀ (differentiableAt_id.cpow_const hsl)
    · have hsl' : -s₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hsl ⊢
        push Not at hsl
        left
        have hre : s₀.re ≠ 0 := fun h => hs₀ (Complex.ext h hsl.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne hsl.1 hre)
      have e : (fun s => g (s ^ (2⁻¹ : ℂ))) = fun s => g (I * (-s) ^ (2⁻¹ : ℂ)) := by
        funext s
        apply key
        rw [mul_pow, Complex.cpow_ofNat_inv_pow, I_sq]; ring
      rw [e]
      exact (hg _).comp s₀ (differentiableAt_const _ |>.mul
        ((differentiableAt_id.neg).cpow_const hsl'))
  have hc : ContinuousAt (fun s => g (s ^ (2⁻¹ : ℂ))) 0 :=
    (hg _).continuousAt.comp (continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num))
  intro s₀
  rcases eq_or_ne s₀ 0 with rfl | hs₀
  · have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (f := fun s => g (s ^ (2⁻¹ : ℂ))) (s := univ) (c := 0) univ_mem).1
      ⟨fun s hs => (hne s hs.2).differentiableWithinAt, hc⟩
    exact this.differentiableAt univ_mem
  · exact hne s₀ hs₀

/-- Hartogs for two variables on `ℂ × ℂ`. -/
private lemma differentiable_of_separately₂ {f : ℂ × ℂ → ℂ}
    (h1 : ∀ b, Differentiable ℂ (fun x => f (x, b)))
    (h2 : ∀ x, Differentiable ℂ (fun b => f (x, b))) : Differentiable ℂ f := by
  let g : (Fin 2 → ℂ) → ℂ := fun v => f (v 0, v 1)
  have hg : AnalyticOnNhd ℂ g univ := by
    refine SeveralComplexVariables.analyticOnNhd_of_separately_analytic isOpen_univ ?_
    intro v _ i
    fin_cases i
    · have := (h1 (v 1)).analyticAt (v 0)
      simpa [g, Function.update] using this
    · have := (h2 (v 0)).analyticAt (v 1)
      simpa [g, Function.update] using this
  have hL : Differentiable ℂ (fun p : ℂ × ℂ => (![p.1, p.2] : Fin 2 → ℂ)) := by
    refine differentiable_pi.2 fun i => ?_
    fin_cases i <;> simp
  exact (differentiableOn_univ.1 hg.differentiableOn).comp hL

/-- `cos πν` is an entire function of `a` and `q²` (DLMF §28.2(iii)): there is an entire
function `F` on `ℂ²` with `w_I(π; a, q) = F(a, q²)`. -/
@[dlmf 28.2.iii]
theorem exists_entire_mathieuWI_pi :
    ∃ F : ℂ × ℂ → ℂ, Differentiable ℂ F ∧ ∀ a q, mathieuWI a q π = F (a, q ^ 2) := by
  have hI := differentiable_family_in_a (W := mathieuWI) isMathieuSolution_mathieuWI
    (fun a q => (mathieuWI_spec a q).2.1) (fun a q => (mathieuWI_spec a q).2.2)
  have hI' := differentiable_family_in_q (W := mathieuWI) isMathieuSolution_mathieuWI
    (fun a q => (mathieuWI_spec a q).2.1) (fun a q => (mathieuWI_spec a q).2.2)
  have hev : ∀ a q : ℂ, mathieuWI a (-q) π = mathieuWI a q π := fun a q =>
    (mathieuWI_pi_neg_q a q).symm
  refine ⟨fun p => mathieuWI p.1 (p.2 ^ (2⁻¹ : ℂ)) π, ?_, fun a q => ?_⟩
  · exact differentiable_of_separately₂ (fun s => (hI (s ^ (2⁻¹ : ℂ)) π).1)
      (fun a => differentiable_comp_cpow_inv_two_of_even (g := fun q => mathieuWI a q π) (hI' a _).1
        (hev a))
  · have : q ^ 2 = ((q ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 := by rw [Complex.cpow_ofNat_inv_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · simp only; rw [← h]
    · show mathieuWI a q π = mathieuWI a ((q ^ 2) ^ (2⁻¹ : ℂ)) π
      rw [← hev a ((q ^ 2) ^ (2⁻¹ : ℂ)), ← h]

/-- **Principal characteristic exponent** (DLMF §28.2(iii)): `ν̂ = π⁻¹ arccos w_I(π; a, q)`
(principal branch, §4.23(ii)) is a characteristic exponent, and the general solution of 28.2.16
is `ν = ±ν̂ + 2n`, `n ∈ ℤ`. -/
@[dlmf 28.2.iii]
theorem isMathieuCharExp_iff (a q ν : ℂ) :
    IsMathieuCharExp a q ν ↔ ∃ n : ℤ,
      ν = DLMF.Elementary.arccosPrincipal (mathieuWI a q π) / π + 2 * n ∨
        ν = -(DLMF.Elementary.arccosPrincipal (mathieuWI a q π) / π) + 2 * n := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key : IsMathieuCharExp a q ν ↔ Complex.cos (DLMF.Elementary.arccosPrincipal
      (mathieuWI a q π)) = Complex.cos (π * ν) := by
    rw [DLMF.Elementary.cos_arccos_principal, IsMathieuCharExp, eq_comm]
  rw [key, Complex.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · refine ⟨k, Or.inl ?_⟩
      field_simp
      linear_combination hk
    · refine ⟨k, Or.inr ?_⟩
      field_simp
      linear_combination hk
  · rintro ⟨k, hk | hk⟩
    · refine ⟨k, Or.inl ?_⟩
      rw [hk]; field_simp; ring
    · refine ⟨k, Or.inr ?_⟩
      rw [hk]; field_simp; ring

/-- `0 ≤ ℜ(arccos c / π) ≤ 1` for the principal arccosine. -/
private lemma re_arccosPrincipal_div_pi_mem_Icc (c : ℂ) :
    0 ≤ (DLMF.Elementary.arccosPrincipal c / π).re ∧
      (DLMF.Elementary.arccosPrincipal c / π).re ≤ 1 := by
  set s := Complex.sqrt (1 - c ^ 2)
  set w := s + I * c
  have hs : s ^ 2 = 1 - c ^ 2 := Complex.sq_sqrt _
  have hprod : w * (s - I * c) = 1 := by
    simp only [w]; linear_combination hs - c ^ 2 * Complex.I_sq
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hre : 0 ≤ w.re := by
    have hinv : s - I * c = w⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have h2 : w.re + (w⁻¹).re = 2 * s.re := by
      rw [← hinv]; simp only [w, Complex.add_re, Complex.sub_re]; ring
    rw [Complex.inv_re] at h2
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
    have hsr := Complex.sqrt_re_nonneg (1 - c ^ 2)
    by_contra hneg
    rw [not_le] at hneg
    have : w.re / Complex.normSq w < 0 := div_neg_of_neg_of_pos hneg hn
    linarith
  have harg := (Complex.abs_arg_le_pi_div_two_iff).mpr hre
  rw [abs_le] at harg
  have e : (DLMF.Elementary.arccosPrincipal c / π).re = (π / 2 - Complex.arg w) / π := by
    rw [Complex.div_ofReal_re]
    congr 1
    simp [DLMF.Elementary.arccosPrincipal, DLMF.Elementary.arcsinPrincipal, Complex.log_im, w, s]
    ring
  rw [e]
  constructor
  · apply div_nonneg _ Real.pi_pos.le; linarith
  · rw [div_le_one Real.pi_pos]; linarith [Real.pi_pos]

/-- The principal exponent satisfies `0 ≤ ℜν̂ ≤ 1` (DLMF §28.2(iii)). -/
@[dlmf 28.2.iii]
theorem re_arccosPrincipal_mathieuWI_div_pi_mem (a q : ℂ) :
    0 ≤ (DLMF.Elementary.arccosPrincipal (mathieuWI a q π) / π).re ∧
      (DLMF.Elementary.arccosPrincipal (mathieuWI a q π) / π).re ≤ 1 :=
  re_arccosPrincipal_div_pi_mem_Icc _

/-- **Double roots** (DLMF §28.2(iii)): `ν` is a double root of the characteristic equation
(the derivative `-π sin πν` of `cos πν - w_I(π)` also vanishes) iff `ν` is an integer. -/
@[dlmf 28.2.iii]
theorem isMathieuCharExp_double_iff (a q ν : ℂ) (h : IsMathieuCharExp a q ν) :
    Complex.sin (π * ν) = 0 ↔ ∃ n : ℤ, ν = n := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [mul_comm] at hk; exact mul_right_cancel₀ hπ hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Derivative periodicity from periodicity. -/
private lemma deriv_add_of_periodic {f : ℂ → ℂ} {T : ℂ} (hf : ∀ z, f (z + T) = f z) (z : ℂ) :
    deriv f (z + T) = deriv f z := by
  have : (fun z => f (z + T)) = f := funext hf
  have h := deriv_comp_add_const (f := f) (a := T) (x := z)
  rw [this] at h
  exact h.symm

/-- Integration-by-parts identity behind the recurrences 28.4.5–28.4.8 (cosine form). -/
theorem integral_mul_cos_rec {a q : ℂ} {f : ℂ → ℂ} (hf : IsMathieuSolution a q f)
    (hper : ∀ z, f (z + 2 * π) = f z) (k : ℤ) :
    (a - (k : ℂ) ^ 2) * ∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (k * x) =
      q * ((∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (((k - 2 : ℤ) : ℂ) * x)) +
        ∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (((k + 2 : ℤ) : ℂ) * x)) := by
  set K : ℂ := (k : ℂ)
  let g : ℝ → ℂ := fun x => deriv f x * Complex.cos (K * x) + K * f x * Complex.sin (K * x)
  have hg : ∀ x : ℝ, HasDerivAt g
      ((2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.cos (K * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => deriv f x)
        ((2 * q * Complex.cos (2 * x) - a) * f x) x := (hf.hasDerivAt_deriv x).comp_ofReal
    have h0 : HasDerivAt (fun x : ℝ => f x) (deriv f x) x :=
      (hf.differentiable x).hasDerivAt.comp_ofReal
    have hl : HasDerivAt (fun x : ℝ => K * (x : ℂ)) K x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul K).comp_ofReal
    have hc : HasDerivAt (fun x : ℝ => Complex.cos (K * x)) (-Complex.sin (K * x) * K) x :=
      (Complex.hasDerivAt_cos _).comp x hl
    have hs : HasDerivAt (fun x : ℝ => Complex.sin (K * x)) (Complex.cos (K * x) * K) x :=
      (Complex.hasDerivAt_sin _).comp x hl
    convert (h1.mul hc).add ((h0.const_mul K).mul hs) using 1
    ring
  have hcont : Continuous fun x : ℝ =>
      (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.cos (K * x)) := by
    have := hf.differentiable.continuous
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun x _ => hg x) (hcont.intervalIntegrable _ _)
  have hK1 : Complex.cos (K * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show K * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π) by push_cast; ring]
    exact Complex.cos_int_mul_two_pi k
  have hK2 : Complex.sin (K * ((2 * π : ℝ) : ℂ)) = 0 := by
    rw [show K * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π) by push_cast; ring]
    exact Complex.sin_int_mul_pi (2 * k) |>.symm ▸ by push_cast; ring_nf
  have hper' := deriv_add_of_periodic hper 0
  rw [zero_add] at hper'
  have h0 : ∫ x in (0 : ℝ)..2 * π,
      (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.cos (K * x)) = 0 := by
    rw [hint]
    simp only [g, hK1, hK2]
    push_cast
    rw [hper', show f (2 * π) = f 0 by simpa using hper 0]
    simp
  have hpt : ∀ x : ℝ, (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.cos (K * x)) =
      q * (f x * Complex.cos (((k - 2 : ℤ) : ℂ) * x)) +
        q * (f x * Complex.cos (((k + 2 : ℤ) : ℂ) * x)) +
        (K ^ 2 - a) * (f x * Complex.cos (K * x)) := by
    intro x
    push_cast
    rw [show (K - 2) * (x : ℂ) = K * x - 2 * x by ring,
      show (K + 2) * (x : ℂ) = K * x + 2 * x by ring, Complex.cos_sub, Complex.cos_add]
    ring
  have hc : ∀ j : ℤ, Continuous fun x : ℝ => f x * Complex.cos ((j : ℂ) * x) := by
    intro j
    have := hf.differentiable.continuous
    fun_prop
  simp_rw [hpt] at h0
  rw [intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _ |>.add
      (((hc _).intervalIntegrable _ _).const_mul _)) (((hc k).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _)
      (((hc _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h0
  linear_combination -h0

/-- Integration-by-parts identity behind the recurrences 28.4.5–28.4.8 (sine form). -/
theorem integral_mul_sin_rec {a q : ℂ} {f : ℂ → ℂ} (hf : IsMathieuSolution a q f)
    (hper : ∀ z, f (z + 2 * π) = f z) (k : ℤ) :
    (a - (k : ℂ) ^ 2) * ∫ x in (0 : ℝ)..2 * π, f x * Complex.sin (k * x) =
      q * ((∫ x in (0 : ℝ)..2 * π, f x * Complex.sin (((k - 2 : ℤ) : ℂ) * x)) +
        ∫ x in (0 : ℝ)..2 * π, f x * Complex.sin (((k + 2 : ℤ) : ℂ) * x)) := by
  set K : ℂ := (k : ℂ)
  let g : ℝ → ℂ := fun x => deriv f x * Complex.sin (K * x) - K * f x * Complex.cos (K * x)
  have hg : ∀ x : ℝ, HasDerivAt g
      ((2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.sin (K * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => deriv f x)
        ((2 * q * Complex.cos (2 * x) - a) * f x) x := (hf.hasDerivAt_deriv x).comp_ofReal
    have h0 : HasDerivAt (fun x : ℝ => f x) (deriv f x) x :=
      (hf.differentiable x).hasDerivAt.comp_ofReal
    have hl : HasDerivAt (fun x : ℝ => K * (x : ℂ)) K x := by
      simpa using ((hasDerivAt_id (x : ℂ)).const_mul K).comp_ofReal
    have hc : HasDerivAt (fun x : ℝ => Complex.cos (K * x)) (-Complex.sin (K * x) * K) x :=
      (Complex.hasDerivAt_cos _).comp x hl
    have hs : HasDerivAt (fun x : ℝ => Complex.sin (K * x)) (Complex.cos (K * x) * K) x :=
      (Complex.hasDerivAt_sin _).comp x hl
    convert (h1.mul hs).sub ((h0.const_mul K).mul hc) using 1
    ring
  have hcont : Continuous fun x : ℝ =>
      (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.sin (K * x)) := by
    have := hf.differentiable.continuous
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun x _ => hg x) (hcont.intervalIntegrable _ _)
  have hK1 : Complex.cos (K * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show K * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π) by push_cast; ring]
    exact Complex.cos_int_mul_two_pi k
  have hK2 : Complex.sin (K * ((2 * π : ℝ) : ℂ)) = 0 := by
    rw [show K * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π) by push_cast; ring]
    exact Complex.sin_int_mul_pi (2 * k) |>.symm ▸ by push_cast; ring_nf
  have h0 : ∫ x in (0 : ℝ)..2 * π,
      (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.sin (K * x)) = 0 := by
    rw [hint]
    simp only [g, hK1, hK2]
    push_cast
    rw [show f (2 * π) = f 0 by simpa using hper 0]
    simp
  have hpt : ∀ x : ℝ, (2 * q * Complex.cos (2 * x) - a + K ^ 2) * (f x * Complex.sin (K * x)) =
      q * (f x * Complex.sin (((k - 2 : ℤ) : ℂ) * x)) +
        q * (f x * Complex.sin (((k + 2 : ℤ) : ℂ) * x)) +
        (K ^ 2 - a) * (f x * Complex.sin (K * x)) := by
    intro x
    push_cast
    rw [show (K - 2) * (x : ℂ) = K * x - 2 * x by ring,
      show (K + 2) * (x : ℂ) = K * x + 2 * x by ring, Complex.sin_sub, Complex.sin_add]
    ring
  have hc : ∀ j : ℤ, Continuous fun x : ℝ => f x * Complex.sin ((j : ℂ) * x) := by
    intro j
    have := hf.differentiable.continuous
    fun_prop
  simp_rw [hpt] at h0
  rw [intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _ |>.add
      (((hc _).intervalIntegrable _ _).const_mul _)) (((hc k).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_add (((hc _).intervalIntegrable _ _).const_mul _)
      (((hc _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h0
  linear_combination -h0

/-- Exponential decay of the cosine integrals of an even entire `2π`-periodic function. -/
theorem norm_integral_mul_cos_le_exp {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ z, F (z + 2 * π) = F z) (hev : ∀ z, F (-z) = F z) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℕ,
      ‖∫ x in (0 : ℝ)..2 * π, F x * Complex.cos (m * x)‖ ≤ C * Real.exp (-(R * m)) := by
  have hc := hF.continuous
  obtain ⟨C, hC0, hC⟩ := fourierIntegral_periodic_decay hF hper R
  refine ⟨C, hC0, fun m => ?_⟩
  have hs0 : ∫ x in (0 : ℝ)..2 * π, F x * Complex.sin (((m : ℤ) : ℂ) * x) = 0 := by
    apply intervalIntegral_eq_zero_of_periodic_odd (periodic_mul_sin_int_mul hper m)
    intro x
    push_cast
    rw [hev, show (m : ℂ) * -x = -(m * x) by ring, Complex.sin_neg]; ring
  have h := hC m
  rw [fourierIntegral_eq_cos_sub_I_mul_sin hc, hs0, mul_zero, sub_zero] at h
  push_cast at h
  simpa using h

/-- Exponential decay of the sine integrals of an odd entire `2π`-periodic function. -/
theorem norm_integral_mul_sin_le_exp {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ z, F (z + 2 * π) = F z) (hodd : ∀ z, F (-z) = -F z) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℕ,
      ‖∫ x in (0 : ℝ)..2 * π, F x * Complex.sin (m * x)‖ ≤ C * Real.exp (-(R * m)) := by
  have hc := hF.continuous
  obtain ⟨C, hC0, hC⟩ := fourierIntegral_periodic_decay hF hper R
  refine ⟨C, hC0, fun m => ?_⟩
  have hc0 : ∫ x in (0 : ℝ)..2 * π, F x * Complex.cos (((m : ℤ) : ℂ) * x) = 0 := by
    apply intervalIntegral_eq_zero_of_periodic_odd (periodic_mul_cos_int_mul hper m)
    intro x
    push_cast
    rw [hodd, show (m : ℂ) * -x = -(m * x) by ring, Complex.cos_neg]; ring
  have h := hC m
  rw [fourierIntegral_eq_cos_sub_I_mul_sin hc, hc0, zero_sub, norm_neg, norm_mul,
      Complex.norm_I, one_mul] at h
  push_cast at h
  simpa using h

/-- A sequence satisfying a three-term recurrence with `q ≠ 0` and two vanishing initial
values vanishes. -/
private lemma eq_zero_of_three_term_rec {q : ℂ} (hq : q ≠ 0) {b x : ℕ → ℂ}
    (hrec : ∀ j, b j * x (j + 1) = q * (x j + x (j + 2))) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    ∀ j, x j = 0 := by
  have : ∀ j, x j = 0 ∧ x (j + 1) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec j
      rw [ih.1, ih.2, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hq
  exact fun j => (this j).1

/-- The Casoratian of two solutions of the same three-term recurrence is constant. -/
private lemma casoratian_eq_of_three_term_rec {q : ℂ} (hq : q ≠ 0) {b x y : ℕ → ℂ}
    (hx : ∀ j, b j * x (j + 1) = q * (x j + x (j + 2)))
    (hy : ∀ j, b j * y (j + 1) = q * (y j + y (j + 2))) (j : ℕ) :
    x j * y (j + 1) - x (j + 1) * y j = x 0 * y 1 - x 1 * y 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    have h : q * ((x (j + 1) * y (j + 1 + 1) - x (j + 1 + 1) * y (j + 1)) -
        (x j * y (j + 1) - x (j + 1) * y j)) = 0 := by
      linear_combination y (j + 1) * hx j - x (j + 1) * hy j
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hq)

/-- The casoratian of two decaying solutions of the same three-term recurrence vanishes. -/
private lemma casoratian_eq_zero_of_tendsto {q : ℂ} (hq : q ≠ 0) {b x y : ℕ → ℂ}
    (hx : ∀ j, b j * x (j + 1) = q * (x j + x (j + 2)))
    (hy : ∀ j, b j * y (j + 1) = q * (y j + y (j + 2)))
    (tx : Tendsto x atTop (𝓝 0)) (ty : Tendsto y atTop (𝓝 0)) :
    x 0 * y 1 - x 1 * y 0 = 0 := by
  have hc := casoratian_eq_of_three_term_rec hq hx hy
  have ht : Tendsto (fun j : ℕ => x j * y (j + 1) - x (j + 1) * y j) atTop (𝓝 0) := by
    have h1 := tx.comp (tendsto_add_atTop_nat 1)
    have h2 := ty.comp (tendsto_add_atTop_nat 1)
    simpa using (tx.mul h2).sub (h1.mul ty)
  simp only [hc] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- A sequence bounded by `C e^{-m}` tends to zero along every progression `k₀ + 2 j`. -/
lemma tendsto_comp_add_two_mul_of_norm_le_exp {f : ℕ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, ‖f m‖ ≤ C * Real.exp (-(1 * m))) (k₀ : ℕ) :
    Tendsto (fun j : ℕ => f (k₀ + 2 * j)) atTop (𝓝 0) := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun j => ?_) hlim
  simp only [Function.comp_apply]
  refine (hC (k₀ + 2 * j)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
  push_cast; linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The signs of `cos m(x + π)` and `sin m(x + π)`. -/
lemma cos_sin_natCast_mul_add_pi (m : ℕ) (x : ℂ) :
    Complex.cos (m * (x + π)) = (-1) ^ m * Complex.cos (m * x) ∧
      Complex.sin (m * (x + π)) = (-1) ^ m * Complex.sin (m * x) := by
  have hc : Complex.cos (m * π) = (-1) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => push_cast; rw [add_mul, one_mul, Complex.cos_add_pi, ih]; ring
  rw [show (m : ℂ) * (x + π) = m * x + m * π by ring, Complex.cos_add, Complex.sin_add,
    hc, Complex.sin_nat_mul_pi]
  constructor <;> ring

/-- For `μ = ±1`-(anti)periodic solutions, the Fourier coefficients of the wrong parity
vanish. -/
private lemma mathieu_integral_eq_zero_of_wrong_parity {a q μ : ℂ} {F G : ℂ → ℂ}
    (hF : IsMathieuSolution a q F) (hG : IsMathieuSolution a q G)
    (hFp : ∀ z, F (z + π) = μ * F z) (hGp : ∀ z, G (z + π) = μ * G z) (m : ℕ)
    (hm : (-1 : ℂ) ^ m * μ = -1) :
    (∫ x in (0 : ℝ)..2 * π, F x * Complex.cos (m * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * π, G x * Complex.sin (m * x)) = 0 := by
  have hFc := hF.differentiable.continuous
  have hGc := hG.differentiable.continuous
  constructor
  · apply intervalIntegral_eq_zero_of_antiperiodic (by fun_prop)
    intro x; push_cast
    rw [hFp, (cos_sin_natCast_mul_add_pi m x).1]
    linear_combination (F x * Complex.cos (m * x)) * hm
  · apply intervalIntegral_eq_zero_of_antiperiodic (by fun_prop)
    intro x; push_cast
    rw [hGp, (cos_sin_natCast_mul_add_pi m x).2]
    linear_combination (G x * Complex.sin (m * x)) * hm

/-- A coefficient sequence whose right-parity chain `k₀ + 2 j` solves a three-term recurrence
with two vanishing initial values, and whose wrong-parity terms vanish, is identically zero. -/
private lemma mathieu_chain_eq_zero {q μ : ℂ} (hq : q ≠ 0) (hμ : μ = 1 ∨ μ = -1)
    {b c : ℕ → ℂ} {k₀ : ℕ}
    (hrec : ∀ j, b j * c (k₀ + 2 * (j + 1)) = q * (c (k₀ + 2 * j) + c (k₀ + 2 * (j + 2))))
    (hk₀ : ∀ m : ℕ, (-1 : ℂ) ^ m * μ = 1 → ∃ j, m = k₀ + 2 * j)
    (hwrong : ∀ m : ℕ, (-1 : ℂ) ^ m * μ = -1 → c m = 0)
    (h0 : c k₀ = 0) (h1 : c (k₀ + 2) = 0) : ∀ m, c m = 0 := by
  have hall := eq_zero_of_three_term_rec hq (x := fun j => c (k₀ + 2 * j)) (b := b) hrec
    (by simpa using h0) (by simpa using h1)
  have hsign : ∀ m : ℕ, (-1 : ℂ) ^ m * μ = 1 ∨ (-1 : ℂ) ^ m * μ = -1 := by
    intro m
    rcases neg_one_pow_eq_or ℂ m with h | h <;> rcases hμ with rfl | rfl <;> simp [h]
  intro m
  rcases hsign m with h | h
  · obtain ⟨j, rfl⟩ := hk₀ m h
    exact hall j
  · exact hwrong m h

/-- The three-term recurrence on `ℤ` restricted to the chain `k₀ + 2 j`. -/
private lemma mathieu_chain_rec {a q : ℂ} {α : ℤ → ℂ}
    (rec : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * α k = q * (α (k - 2) + α (k + 2))) (k₀ j : ℕ) :
    (a - (((k₀ + 2 * (j + 1) : ℕ) : ℤ) : ℂ) ^ 2) * α ((k₀ + 2 * (j + 1) : ℕ) : ℤ) =
      q * (α ((k₀ + 2 * j : ℕ) : ℤ) + α ((k₀ + 2 * (j + 2) : ℕ) : ℤ)) := by
  rw [rec]
  congr 3; push_cast; ring

/-- The even chain of the `π`-periodic case: from the casoratian at `0`, either the even or the
odd chain has two vanishing initial values. -/
private lemma mathieu_coexist_even_chain {a q : ℂ} (hq : q ≠ 0) {α β : ℤ → ℂ}
    (recα : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * α k = q * (α (k - 2) + α (k + 2)))
    (αneg : ∀ k : ℤ, α (-k) = α k) (β0 : β 0 = 0) (hD : α 0 * β 2 - α 2 * β 0 = 0) :
    (α 0 = 0 ∧ α 2 = 0) ∨ (β 0 = 0 ∧ β 2 = 0) := by
  rw [β0, mul_zero, sub_zero] at hD
  rcases mul_eq_zero.1 hD with h | h
  · left
    refine ⟨h, ?_⟩
    have h0 := recα 0
    rw [show (0 : ℤ) - 2 = -2 by ring, zero_add, αneg, h] at h0
    simp only [Int.cast_zero] at h0
    have : q * (2 * α 2) = 0 := by linear_combination -h0
    simpa [hq] using this
  · exact Or.inr ⟨β0, h⟩

/-- The odd chains of the `π`-antiperiodic case: from the casoratian at `1`, either the cosine
or the sine chain has two vanishing initial values. -/
private lemma mathieu_coexist_odd_chain {a q : ℂ} (hq : q ≠ 0) {α β : ℤ → ℂ}
    (recα : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * α k = q * (α (k - 2) + α (k + 2)))
    (recβ : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * β k = q * (β (k - 2) + β (k + 2)))
    (αneg : ∀ k : ℤ, α (-k) = α k) (βneg : ∀ k : ℤ, β (-k) = -β k)
    (hD : α 1 * β 3 - α 3 * β 1 = 0) :
    (α 1 = 0 ∧ α 3 = 0) ∨ (β 1 = 0 ∧ β 3 = 0) := by
  have hα1 := recα 1
  have hβ1 := recβ 1
  rw [show (1 : ℤ) - 2 = -1 by ring, αneg] at hα1
  rw [show (1 : ℤ) - 2 = -1 by ring, βneg] at hβ1
  norm_num at hα1 hβ1
  have h2 : q * (2 * (α 1 * β 1)) = 0 := by
    linear_combination q * hD - β 1 * hα1 + α 1 * hβ1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hq)).resolve_left
    two_ne_zero) with h | h
  · left
    refine ⟨h, ?_⟩
    have : q * α 3 = 0 := by linear_combination -hα1 + (a - 1 - q) * h
    simpa [hq] using this
  · right
    refine ⟨h, ?_⟩
    have : q * β 3 = 0 := by linear_combination -hβ1 + (a - 1 + q) * h
    simpa [hq] using this

/-- **Coexistence is impossible** (Ince): for `q ≠ 0` an even and an odd solution of Mathieu's
equation cannot both be `π`-periodic, or both `π`-antiperiodic. -/
private lemma eq_zero_or_eq_zero_of_coexist {a q μ : ℂ} (hq : q ≠ 0)
    (hμ : μ = 1 ∨ μ = -1) {F G : ℂ → ℂ}
    (hF : IsMathieuSolution a q F) (hG : IsMathieuSolution a q G) (hFe : ∀ z, F (-z) = F z)
    (hGo : ∀ z, G (-z) = -G z) (hFp : ∀ z, F (z + π) = μ * F z)
    (hGp : ∀ z, G (z + π) = μ * G z) : F = 0 ∨ G = 0 := by
  have hμ2 : μ * μ = 1 := by rcases hμ with rfl | rfl <;> norm_num
  have hF2 : ∀ z, F (z + 2 * π) = F z := fun z => by
    rw [show z + 2 * π = z + π + π by ring, hFp, hFp, ← mul_assoc, hμ2, one_mul]
  have hG2 : ∀ z, G (z + 2 * π) = G z := fun z => by
    rw [show z + 2 * π = z + π + π by ring, hGp, hGp, ← mul_assoc, hμ2, one_mul]
  set α : ℤ → ℂ := fun k => ∫ x in (0 : ℝ)..2 * π, F x * Complex.cos (k * x)
  set β : ℤ → ℂ := fun k => ∫ x in (0 : ℝ)..2 * π, G x * Complex.sin (k * x)
  have recα : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * α k = q * (α (k - 2) + α (k + 2)) :=
    integral_mul_cos_rec hF hF2
  have recβ : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * β k = q * (β (k - 2) + β (k + 2)) :=
    integral_mul_sin_rec hG hG2
  have αneg : ∀ k : ℤ, α (-k) = α k := fun k => by
    simp only [α]; congr 1; funext x; push_cast; rw [neg_mul, Complex.cos_neg]
  have βneg : ∀ k : ℤ, β (-k) = -β k := fun k => by
    simp only [β]; rw [← intervalIntegral.integral_neg]; congr 1; funext x; push_cast
    rw [neg_mul, Complex.sin_neg]; ring
  have β0 : β 0 = 0 := by simp [β]
  -- wrong parity coefficients vanish
  have hwrong : ∀ m : ℕ, (-1 : ℂ) ^ m * μ = -1 → α m = 0 ∧ β m = 0 := fun m hm => by
    simp only [α, β, Int.cast_natCast]
    exact mathieu_integral_eq_zero_of_wrong_parity hF hG hFp hGp m hm
  -- decay of the coefficients
  obtain ⟨Cα, hCα0, hCα⟩ := norm_integral_mul_cos_le_exp hF.differentiable hF2 hFe 1
  obtain ⟨Cβ, hCβ0, hCβ⟩ := norm_integral_mul_sin_le_exp hG.differentiable hG2 hGo 1
  have tα : ∀ k₀ : ℕ, Tendsto (fun j : ℕ => α ((k₀ + 2 * j : ℕ) : ℤ)) atTop (𝓝 0) :=
    fun k₀ => by
      simp only [α, Int.cast_natCast]
      exact tendsto_comp_add_two_mul_of_norm_le_exp hCα0 hCα k₀
  have tβ : ∀ k₀ : ℕ, Tendsto (fun j : ℕ => β ((k₀ + 2 * j : ℕ) : ℤ)) atTop (𝓝 0) :=
    fun k₀ => by
      simp only [β, Int.cast_natCast]
      exact tendsto_comp_add_two_mul_of_norm_le_exp hCβ0 hCβ k₀
  -- the chains of coefficients of the right parity
  have hx := mathieu_chain_rec recα
  have hy := mathieu_chain_rec recβ
  have hD : ∀ k₀ : ℕ, α ((k₀ : ℕ) : ℤ) * β ((k₀ + 2 : ℕ) : ℤ) -
      α ((k₀ + 2 : ℕ) : ℤ) * β ((k₀ : ℕ) : ℤ) = 0 := fun k₀ => by
    simpa using casoratian_eq_zero_of_tendsto hq (x := fun j => α ((k₀ + 2 * j : ℕ) : ℤ))
      (y := fun j => β ((k₀ + 2 * j : ℕ) : ℤ))
      (b := fun j => a - (((k₀ + 2 * (j + 1) : ℕ) : ℤ) : ℂ) ^ 2) (hx k₀) (hy k₀) (tα k₀) (tβ k₀)
  have hzero : ∀ k₀ : ℕ, (∀ m : ℕ, (-1 : ℂ) ^ m * μ = 1 → ∃ j, m = k₀ + 2 * j) →
      ((α ((k₀ : ℕ) : ℤ) = 0 ∧ α ((k₀ + 2 : ℕ) : ℤ) = 0) → F = 0) ∧
      ((β ((k₀ : ℕ) : ℤ) = 0 ∧ β ((k₀ + 2 : ℕ) : ℤ) = 0) → G = 0) := by
    intro k₀ hk₀
    constructor
    · rintro ⟨h0, h1⟩
      have hm := mathieu_chain_eq_zero hq hμ (c := fun m : ℕ => α m)
        (b := fun j => a - (((k₀ + 2 * (j + 1) : ℕ) : ℤ) : ℂ) ^ 2) (hx k₀) hk₀
        (fun m h => (hwrong m h).1) h0 h1
      funext z
      have := hasSum_cos_of_differentiable_periodic_even hF.differentiable hF2 hFe z
      have e : ∀ m : ℕ, (∫ x in (0 : ℝ)..2 * π, F x * Complex.cos (m * x)) = 0 := fun m => by
        simpa [α] using hm m
      simp only [e, mul_zero, zero_mul] at this
      exact this.unique hasSum_zero
    · rintro ⟨h0, h1⟩
      have hm := mathieu_chain_eq_zero hq hμ (c := fun m : ℕ => β m)
        (b := fun j => a - (((k₀ + 2 * (j + 1) : ℕ) : ℤ) : ℂ) ^ 2) (hy k₀) hk₀
        (fun m h => (hwrong m h).2) h0 h1
      funext z
      have := hasSum_sin_of_differentiable_periodic_odd hG.differentiable hG2 hGo z
      have e : ∀ m : ℕ, (∫ x in (0 : ℝ)..2 * π, G x * Complex.sin (m * x)) = 0 := fun m => by
        simpa [β] using hm m
      simp only [e, mul_zero, zero_mul] at this
      exact this.unique hasSum_zero
  rcases hμ with rfl | rfl
  · -- `π`-periodic case: the even chain
    obtain ⟨hzF, hzG⟩ := hzero 0 (fun m hm => by
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · exact ⟨j, by ring⟩
      · simp [pow_succ, pow_mul] at hm; norm_num at hm)
    have hD0 : α 0 * β 2 - α 2 * β 0 = 0 := by simpa using hD 0
    rcases mathieu_coexist_even_chain hq recα αneg β0 hD0 with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · exact Or.inl (hzF ⟨by simpa using h0, by simpa using h2⟩)
    · exact Or.inr (hzG ⟨by simpa using h0, by simpa using h2⟩)
  · -- `π`-antiperiodic case: the odd chain
    obtain ⟨hzF, hzG⟩ := hzero 1 (fun m hm => by
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · simp [pow_mul] at hm; norm_num at hm
      · exact ⟨j, by ring⟩)
    have hD1 : α 1 * β 3 - α 3 * β 1 = 0 := by simpa using hD 1
    rcases mathieu_coexist_odd_chain hq recα recβ αneg βneg hD1 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl (hzF ⟨by simpa using h1, by simpa using h3⟩)
    · exact Or.inr (hzG ⟨by simpa using h1, by simpa using h3⟩)

/-- **Theorem of Ince** (DLMF §28.2(iv)): for `q ≠ 0` the Floquet solution with respect to a
given `ν` is unique up to a constant factor. -/
@[dlmf 28.2.iv]
theorem IsFloquetSolution.unique {a q ν : ℂ} (hq : q ≠ 0) {w v : ℂ → ℂ}
    (hw : IsFloquetSolution a q ν w) (hv : IsFloquetSolution a q ν v) :
    ∃ c : ℂ, v = fun z => c * w z := by
  obtain ⟨hws, hw0, hwf⟩ := hw
  obtain ⟨hvs, -, hvf⟩ := hv
  set μ := Complex.exp (π * I * ν)
  have ew := hws.eq_combination
  have ev := hvs.eq_combination
  set w0 := w 0
  set w1 := deriv w 0
  set v0 := v 0
  set v1 := deriv v 0
  by_cases hdet : w0 * v1 - w1 * v0 = 0
  · by_cases h0 : w0 = 0
    · have h1 : w1 ≠ 0 := by
        intro h1
        apply hw0
        rw [ew]; funext z; simp [h0, h1]
      have hv0 : v0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.1 hdet).resolve_left h1
      refine ⟨v1 / w1, ?_⟩
      rw [ev]; funext z
      rw [congrFun ew z, h0, hv0]
      field_simp
      ring
    · refine ⟨v0 / w0, ?_⟩
      rw [ev]; funext z
      rw [congrFun ew z, div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination (mathieuWII a q z) * hdet
  · exfalso
    have hI : ∀ z, mathieuWI a q z = (v1 * w z - w1 * v z) / (w0 * v1 - w1 * v0) := by
      intro z
      rw [eq_div_iff hdet, congrFun ew z, congrFun ev z]
      ring
    have hII : ∀ z, mathieuWII a q z = (w0 * v z - v0 * w z) / (w0 * v1 - w1 * v0) := by
      intro z
      rw [eq_div_iff hdet, congrFun ew z, congrFun ev z]
      ring
    have hIp : ∀ z, mathieuWI a q (z + π) = μ * mathieuWI a q z := by
      intro z; rw [hI, hI, hwf, hvf]; ring
    have hIIp : ∀ z, mathieuWII a q (z + π) = μ * mathieuWII a q z := by
      intro z; rw [hII, hII, hwf, hvf]; ring
    have hμ : μ * μ = 1 := by
      have h1 := hIp (-π)
      rw [neg_add_cancel, (mathieuWI_spec a q).2.1, mathieuWI_neg] at h1
      have h2 := hIp 0
      rw [zero_add, (mathieuWI_spec a q).2.1, mul_one] at h2
      rw [h2] at h1
      exact h1.symm
    have hμ' : μ = 1 ∨ μ = -1 := mul_self_eq_one_iff.1 hμ
    rcases eq_zero_or_eq_zero_of_coexist hq hμ' (isMathieuSolution_mathieuWI a q)
      (isMathieuSolution_mathieuWII a q) (mathieuWI_neg a q) (mathieuWII_neg a q) hIp hIIp
      with h | h
    · have := (mathieuWI_spec a q).2.1
      rw [h] at this
      simp at this
    · have := (mathieuWII_spec a q).2.2
      rw [h] at this
      simp at this

end DLMF.Mathieu
end
