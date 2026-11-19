/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner

/-!
# Wilson and continuous Hahn squared norms

Andrews, Askey and Roy, *Special Functions*, Theorem 3.8.2 and §6.10.
The Wilson constant polynomial gives Wilson's beta integral. The degree-zero
continuous Hahn norm cancels the removable factor `(A−1)Γ(A−1)` first.
-/

public section

open Complex MeasureTheory Filter DLMF.Hypergeometric

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- Wilson's full orthogonality norm on the positive real axis.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.8.2
(synopsis AAR-3.6.1–3.8.2); degree zero is Theorem 3.6.2. -/
theorem wilson_integral_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (m n : ℕ) :
    (∫ x : ℝ in Set.Ioi 0,
      wilson a b c d m ((x : ℂ) ^ 2) * wilson a b c d n ((x : ℂ) ^ 2) *
        (‖Complex.Gamma (a + Complex.I * x) * Complex.Gamma (b + Complex.I * x) *
          Complex.Gamma (c + Complex.I * x) * Complex.Gamma (d + Complex.I * x) /
          Complex.Gamma (2 * Complex.I * x)‖ ^ 2 : ℝ)) =
      if m = n then
        2 * Real.pi * n.factorial * pochhammer (n + (a : ℂ) + b + c + d - 1) n *
          Complex.Gamma (n + (a : ℂ) + b) * Complex.Gamma (n + (a : ℂ) + c) *
          Complex.Gamma (n + (a : ℂ) + d) * Complex.Gamma (n + (b : ℂ) + c) *
          Complex.Gamma (n + (b : ℂ) + d) * Complex.Gamma (n + (c : ℂ) + d) /
          Complex.Gamma ((a : ℂ) + b + c + d + 2 * n)
      else 0 := by
  sorry

/-- Wilson polynomials are invariant under every parameter permutation on the finite
regular domain. Andrews–Askey–Roy, *Special Functions*, Definition 3.8.1
(synopsis AAR-3.6.1–3.8.2). -/
theorem wilson_parameter_permutation (u : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) (x : ℂ)
    (hreg : ∀ i j : Fin 4, i ≠ j → ∀ k ≤ n, pochhammer (u i + u j) k ≠ 0) :
    wilson (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) n x =
      wilson (u 0) (u 1) (u 2) (u 3) n x := by
  sorry

/-- The full continuous Hahn orthogonality norm, with its degree-zero Gamma quotient
canceled at the exceptional value A=1. Andrews–Askey–Roy, *Special Functions*,
§6.10 (synopsis AAR-6.10–6.11). -/
theorem continuousHahn_integral_mul {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (m n : ℕ) :
    (∫ x : ℝ, continuousHahn a b (star a) (star b) m x *
      continuousHahn a b (star a) (star b) n x * continuousHahnWeight a b x) =
      if m = n then
        2 * Real.pi * Complex.Gamma (n + a + star a) *
          Complex.Gamma (n + a + star b) * Complex.Gamma (n + b + star a) *
          Complex.Gamma (n + b + star b) /
          (if n = 0 then Complex.Gamma (a + b + star a + star b) else
            (2 * n + a + b + star a + star b - 1) * n.factorial *
              Complex.Gamma (n + a + b + star a + star b - 1))
      else 0 := by
  classical
  by_cases hmn : m = n
  · subst m
    rw [ite_eq_left rfl]
    have hc : 0 < (star a).re := by simpa using ha
    have hd : 0 < (star b).re := by simpa using hb
    let C (k : ℕ) := I ^ k * pochhammer (a + star a) k * pochhammer (a + star b) k / k.factorial
    have he (x : ℝ) : continuousHahn a b (star a) (star b) n x *
        continuousHahn a b (star a) (star b) n x * continuousHahnWeight a b x =
        (C n * C n) * (HahnMoments.hahnSum a b (star a) (star b) n x *
          HahnMoments.hahnSum a b (star a) (star b) n x *
            HahnMoments.weight a b (star a) (star b) x) := by
      rw [continuousHahn_eq_hahnSum]
      dsimp only [C, continuousHahnWeight, HahnMoments.weight]
      ring
    have hAc : pochhammer (a + star a) n ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp; linarith) n
    have hAd : pochhammer (a + star b) n ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp; linarith) n
    have hF : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hΓ : Gamma (a + b + star a + star b + n + n) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hphase : (I ^ n * I ^ n) * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow, ← mul_pow, ← sq, I_sq]
      norm_num
    have hC2 : C n * C n * (-1 : ℂ) ^ n =
        (pochhammer (a + star a) n * pochhammer (a + star b) n) ^ 2 / (n.factorial : ℂ) ^ 2 := by
      dsimp only [C]
      field_simp
      linear_combination hphase
    have hraw : (∫ x : ℝ, continuousHahn a b (star a) (star b) n x *
        continuousHahn a b (star a) (star b) n x * continuousHahnWeight a b x) =
        2 * Real.pi * pochhammer (n + a + b + star a + star b - 1) n *
          Gamma (n + a + star a) * Gamma (n + a + star b) *
          Gamma (n + b + star a) * Gamma (n + b + star b) /
            (n.factorial * Gamma (a + b + star a + star b + n + n)) := by
      rw [integral_congr_ae (Eventually.of_forall he), integral_const_mul,
        HahnMoments.integral_hahnSum_mul_self ha hb hc hd n]
      calc C n * C n *
          ((-1 : ℂ) ^ n * (2 * Real.pi) * n.factorial *
            pochhammer (n + a + b + star a + star b - 1) n *
            Gamma (n + a + star a) * Gamma (n + a + star b) *
            Gamma (n + b + star a) * Gamma (n + b + star b) /
              (pochhammer (a + star a) n ^ 2 * pochhammer (a + star b) n ^ 2 *
                Gamma (a + b + star a + star b + n + n))) =
          (C n * C n * (-1 : ℂ) ^ n) *
            ((2 * Real.pi) * n.factorial * pochhammer (n + a + b + star a + star b - 1) n *
              Gamma (n + a + star a) * Gamma (n + a + star b) *
              Gamma (n + b + star a) * Gamma (n + b + star b)) /
                (pochhammer (a + star a) n ^ 2 * pochhammer (a + star b) n ^ 2 *
                  Gamma (a + b + star a + star b + n + n)) := by ring
        _ = _ := by
          rw [hC2]
          field_simp
    rw [hraw]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [pochhammer_zero]
    rw [ite_eq_right (Nat.ne_of_gt hn)]
    let z := (n : ℂ) + a + b + star a + star b - 1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hz : 0 < z.re := by dsimp only [z]; simp; linarith
    have hzn : 0 < (z + n).re := by simp only [add_re, natCast_re]; positivity
    have hP : pochhammer z n ≠ 0 := pochhammer_ne_zero_of_re_pos hz n
    have hG : Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
    have hG2 : Gamma (a + b + star a + star b + n + n) =
        (2 * n + a + b + star a + star b - 1) * pochhammer z n * Gamma z := by
      rw [show a + b + star a + star b + n + n = (z + n) + 1 by dsimp only [z]; ring,
        Complex.Gamma_add_one _ (Complex.ne_zero_of_re_pos hzn),
        Gamma_add_nat_eq_pochhammer_mul_Gamma hz]
      dsimp only [z]
      ring
    rw [hG2]
    dsimp only [z] at hP hG ⊢
    field_simp
  · rw [ite_eq_right hmn]
    exact continuousHahn_orthogonal ha hb hmn

end DLMF.OrthogonalPolynomials
