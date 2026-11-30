/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
import DLMF.OrthogonalPolynomials.Hahn.HahnAndMeixner
import DLMF.OrthogonalPolynomials.WilsonMoments
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Wilson and continuous Hahn squared norms, and Wilson parameter symmetry

Andrews, Askey and Roy, *Special Functions*, Theorem 3.8.2 and §6.10.
The Wilson constant polynomial gives Wilson's beta integral. The degree-zero
continuous Hahn norm cancels the removable factor `(A−1)Γ(A−1)` first.
The denominator-free Wilson sum continues parameter permutation invariance
from positive real parts to the finite regular domain.
-/

public section

open Complex MeasureTheory Filter DLMF.Hypergeometric
open scoped Topology

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- Wilson's full orthogonality norm on the positive real axis.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.8.2; degree zero is Theorem 3.6.2. -/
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
  simpa only [WilsonOrthogonality.verticalWeight_eq_norm_sq] using
    WilsonOrthogonality.integral_Ioi_wilson_mul_verticalWeight
      (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ)) (d := (d : ℂ))
      (by simpa only [ofReal_re] using ha) (by simpa only [ofReal_re] using hb)
      (by simpa only [ofReal_re] using hc) (by simpa only [ofReal_re] using hd) m n

/-- Wilson's finite sum with the Pochhammer quotients expanded into polynomial factors. -/
private def wilsonClearedSum (u : Fin 4 → ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    pochhammer (u 0 + u 1 + k) (n - k) * pochhammer (u 0 + u 2 + k) (n - k) *
      pochhammer (u 0 + u 3 + k) (n - k) *
        (pochhammer (-(n : ℂ)) k * pochhammer (n + u 0 + u 1 + u 2 + u 3 - 1) k / k.factorial) *
        ∏ j ∈ Finset.range k, ((u 0 + j) ^ 2 + x)

/-- Clearing the summand's Pochhammer quotients preserves the Wilson polynomial on the finite
regular domain. -/
private theorem wilsonClearedSum_eq {u : Fin 4 → ℂ} {n : ℕ}
    (hreg : ∀ i j : Fin 4, i ≠ j → ∀ k ≤ n, pochhammer (u i + u j) k ≠ 0) (x : ℂ) :
    wilsonClearedSum u n x = wilson (u 0) (u 1) (u 2) (u 3) n x := by
  unfold wilsonClearedSum wilson
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit (t : ℂ) :
      pochhammer t n = pochhammer t k * pochhammer (t + k) (n - k) := by
    rw [← pochhammer_add, Nat.add_sub_cancel' hkn]
  rw [hsplit (u 0 + u 1), hsplit (u 0 + u 2), hsplit (u 0 + u 3)]
  field_simp [hreg 0 1 (by decide) k hkn, hreg 0 2 (by decide) k hkn,
    hreg 0 3 (by decide) k hkn, Nat.cast_ne_zero.mpr k.factorial_ne_zero]

/-- Substituting entire functions for the parameters into the denominator-free Wilson sum
gives an entire function. -/
private theorem differentiable_wilsonClearedSum {u : ℂ → Fin 4 → ℂ}
    (hu : ∀ i, Differentiable ℂ fun t => u t i) (n : ℕ) (x : ℂ) :
    Differentiable ℂ (fun t => wilsonClearedSum (u t) n x) := by
  have hpoch {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) :
      Differentiable ℂ (fun t => pochhammer (g t) k) :=
    ((ascPochhammer ℂ k).differentiable).comp hg
  simp only [wilsonClearedSum]
  apply Differentiable.fun_sum
  intro k _
  have hpar (i : Fin 4) :
      Differentiable ℂ (fun t => pochhammer (u t 0 + u t i + k) (n - k)) :=
    hpoch (((hu 0).add (hu i)).add_const _) _
  have hmid : Differentiable ℂ (fun t => pochhammer (-(n : ℂ)) k *
      pochhammer ((n : ℂ) + u t 0 + u t 1 + u t 2 + u t 3 - 1) k / k.factorial) := by
    have h : Differentiable ℂ (fun t => (n : ℂ) + u t 0 + u t 1 + u t 2 + u t 3 - 1) := by
      fun_prop
    exact ((differentiable_const _).mul (hpoch h k)).div_const _
  refine ((((hpar 1).mul (hpar 2)).mul (hpar 3)).mul hmid).mul ?_
  apply Differentiable.fun_finsetProd
  intro j _
  exact (((hu 0).add_const _).pow 2).add_const x

/-- If all four parameters have positive real part, then every Pochhammer symbol
`(u i + u j)_k` is nonzero, so the denominators in the Wilson sum are nonzero. -/
private theorem wilson_regular_of_re_pos {u : Fin 4 → ℂ}
    (hu : ∀ i, 0 < (u i).re) (i j : Fin 4) (k : ℕ) : pochhammer (u i + u j) k ≠ 0 := by
  refine pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos ?_) k
  rw [add_re]
  exact add_pos (hu i) (hu j)

/-- Wilson polynomials are invariant under every parameter permutation on the finite
regular domain. Andrews–Askey–Roy, *Special Functions*, Definition 3.8.1. -/
theorem wilson_parameter_permutation (u : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) (x : ℂ)
    (hreg : ∀ i j : Fin 4, i ≠ j → ∀ k ≤ n, pochhammer (u i + u j) k ≠ 0) :
    wilson (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) n x =
      wilson (u 0) (u 1) (u 2) (u 3) n x := by
  let p (t : ℂ) (i : Fin 4) := 1 + t * (u i - 1)
  let F (t : ℂ) := wilsonClearedSum (p t ∘ σ) n x
  let G (t : ℂ) := wilsonClearedSum (p t) n x
  have hp (i : Fin 4) : Differentiable ℂ (fun t => p t i) := by
    dsimp only [p]
    fun_prop
  have hF : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_wilsonClearedSum (fun i => hp (σ i)) n x)
  have hG : AnalyticOnNhd ℂ G Set.univ := analyticOnNhd_univ_iff_differentiable.mpr
    (differentiable_wilsonClearedSum hp n x)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, 0 < (p t i).re := by
    rw [Filter.eventually_all]
    intro i
    have hpos₀ : 0 < (p 0 i).re := by simp [p]
    exact ((continuous_re.comp (hp i).continuous).tendsto 0).eventually (Ioi_mem_nhds hpos₀)
  have hnear : F =ᶠ[𝓝 (0 : ℂ)] G := by
    filter_upwards [hpos] with t ht
    change wilsonClearedSum (p t ∘ σ) n x = wilsonClearedSum (p t) n x
    have hreg' : ∀ i j : Fin 4, i ≠ j → ∀ k ≤ n, pochhammer ((p t ∘ σ) i + (p t ∘ σ) j) k ≠ 0 :=
      fun i j _ k _ => wilson_regular_of_re_pos (u := p t ∘ σ) (fun i => ht (σ i)) i j k
    rw [wilsonClearedSum_eq hreg',
      wilsonClearedSum_eq (fun i j _ k _ => wilson_regular_of_re_pos ht i j k)]
    exact WilsonOrthogonality.wilson_parameter_permutation_of_re_pos (p t) σ ht n x
  have h := hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_univ
    (Set.mem_univ 0) hnear (Set.mem_univ 1)
  have he : p 1 = u := by funext i; simp [p]
  have hperm (i j : Fin 4) (hij : i ≠ j) (k : ℕ) (hk : k ≤ n) :
      pochhammer ((u ∘ σ) i + (u ∘ σ) j) k ≠ 0 :=
    hreg (σ i) (σ j) (fun e => hij (σ.injective e)) k hk
  change wilsonClearedSum (p 1 ∘ σ) n x = wilsonClearedSum (p 1) n x at h
  rw [he, wilsonClearedSum_eq hperm, wilsonClearedSum_eq hreg] at h
  exact h

/-- The full continuous Hahn orthogonality norm, with its degree-zero Gamma quotient
canceled at the exceptional value A=1. Andrews–Askey–Roy, *Special Functions*,
§6.10. -/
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
