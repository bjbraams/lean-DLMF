/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Polynomial square roots and phase paths

A complex polynomial evaluated on the real axis has a continuous square root.
Completing the square then gives constant-real-part paths for phases quadratic in one variable.
-/

public noncomputable section

open Set

namespace Complex

private theorem continuous_sqrt_ofReal_sub (z : ℂ) :
    Continuous (fun t : ℝ => Complex.sqrt ((t : ℂ) - z)) := by
  by_cases hz : z.im = 0
  · have he (t : ℝ) : Complex.sqrt ((t : ℂ) - z) =
        ((Real.sqrt ((‖(t : ℂ) - z‖ + ((t : ℂ) - z).re) / 2) : ℝ) : ℂ) +
          ((Real.sqrt ((‖(t : ℂ) - z‖ - ((t : ℂ) - z).re) / 2) : ℝ) : ℂ) * I := by
      simp [Complex.sqrt_eq_real_add_ite, Complex.sub_im, hz]
    simp_rw [he]
    fun_prop
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.continuousAt_sqrt (Or.inr _)).comp (f := fun t : ℝ => (t : ℂ) - z)
      ((continuous_ofReal.sub continuous_const).continuousAt)
    simpa [Complex.sub_im] using hz

private theorem sq_sqrt_of_complex (z : ℂ) : (Complex.sqrt z) ^ (2 : ℕ) = z := by
  simpa only [Complex.sqrt, Nat.cast_ofNat] using Complex.cpow_nat_inv_pow z (n := 2) (by decide)

/-- A complex polynomial on the real line admits a continuous square root. -/
theorem exists_continuous_sq_eq_polynomial_eval (p : Polynomial ℂ) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t : ℝ, g t ^ 2 = p.eval (t : ℂ) := by
  open Polynomial in
  have h (s : Multiset ℂ) :
      ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t : ℝ, g t ^ 2 = ((s.map (X - C ·)).prod).eval t := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨fun _ => 1, continuous_const, by simp⟩
    | cons z s ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨fun t => Complex.sqrt ((t : ℂ) - z) * g t, (continuous_sqrt_ofReal_sub z).mul hg,
        fun t => ?_⟩
      rw [mul_pow, sq_sqrt_of_complex, he]
      simp
  obtain ⟨g, hg, he⟩ := h p.roots
  refine ⟨fun t => Complex.sqrt p.leadingCoeff * g t, continuous_const.mul hg, fun t => ?_⟩
  rw [mul_pow, sq_sqrt_of_complex, he]
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  simp

/-- A constant-real-part path for a phase quadratic in its second variable, with the
coefficient of the square proportional to the first variable. The two endpoints are
stationary in the second coordinate. -/
theorem exists_phasePath_of_polynomial_quadratic (P : Polynomial ℂ) {a b k e : ℂ}
    (hk : k ≠ 0) (hne : ∀ t ∈ Icc (0 : ℝ) 1, a + (b - a) * (t : ℂ) ≠ 0)
    (hlevel : (P.eval a - e ^ 2 / (4 * k * a)).re = (P.eval b - e ^ 2 / (4 * k * b)).re) :
    ∃ γ : ℝ → ℂ × ℂ, ContinuousOn γ (Icc 0 1) ∧
      γ 0 = (a, -e / (2 * k * a)) ∧ γ 1 = (b, -e / (2 * k * b)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (P.eval (γ t).1 + k * (γ t).1 * (γ t).2 ^ 2 + e * (γ t).2).re =
        (P.eval a - e ^ 2 / (4 * k * a)).re := by
  let pa := P.eval a - e ^ 2 / (4 * k * a)
  let pb := P.eval b - e ^ 2 / (4 * k * b)
  let A : Polynomial ℂ := Polynomial.C a + Polynomial.C (b - a) * Polynomial.X
  let L : Polynomial ℂ := Polynomial.C pa + Polynomial.C (pb - pa) * Polynomial.X
  let Q : Polynomial ℂ := Polynomial.C k⁻¹ *
    ((L - P.comp A) * A + Polynomial.C (e ^ 2 / (4 * k)))
  obtain ⟨g, hg, heg⟩ := Complex.exists_continuous_sq_eq_polynomial_eval Q
  let q (t : ℝ) := a + (b - a) * (t : ℂ)
  let ℓ (t : ℝ) := pa + (pb - pa) * (t : ℂ)
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hq₀ : q 0 = a := by simp [q]
  have hq₁ : q 1 = b := by simp [q]
  have hℓ₀ : ℓ 0 = pa := by simp [ℓ]
  have hℓ₁ : ℓ 1 = pb := by simp [ℓ]
  have hgs (t : ℝ) : g t ^ 2 = k⁻¹ * ((ℓ t - P.eval (q t)) * q t + e ^ 2 / (4 * k)) := by
    rw [heg]
    simp [Q, A, L, ℓ, q, Polynomial.eval_comp]
  have hgzero (t : ℝ) (ht : q t ≠ 0) (hℓ : ℓ t = P.eval (q t) - e ^ 2 / (4 * k * q t)) :
      g t = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [hgs, hℓ]
    field_simp
    ring
  let γ (t : ℝ) := (q t, -e / (2 * k * q t) + g t / q t)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · exact hqc.continuousOn.prodMk
      ((continuousOn_const.div (continuousOn_const.mul hqc.continuousOn)
        (fun t ht => mul_ne_zero (mul_ne_zero (by norm_num) hk) (hne t ht))).add
          (hg.continuousOn.div hqc.continuousOn hne))
  · have hh := hgzero 0 (hne 0 (by norm_num)) (by rw [hq₀, hℓ₀])
    simp only [γ, hq₀, hh, zero_div, add_zero]
  · have hh := hgzero 1 (hne 1 (by norm_num)) (by rw [hq₁, hℓ₁])
    simp only [γ, hq₁, hh, zero_div, add_zero]
  · intro t ht
    have htne : q t ≠ 0 := hne t ht
    have hP : P.eval (γ t).1 + k * (γ t).1 * (γ t).2 ^ 2 + e * (γ t).2 = ℓ t := by
      dsimp only [γ]
      calc
        _ = P.eval (q t) - e ^ 2 / (4 * k * q t) + k * (g t ^ 2) / q t := by
          field_simp
          ring
        _ = _ := by
          rw [hgs]
          field_simp [htne]
          ring
    rw [hP]
    have he : pb.re = pa.re := hlevel.symm
    simp only [ℓ, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, he, sub_self, zero_mul, mul_zero, add_zero, pa, Complex.sub_re]

end Complex
