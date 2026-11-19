/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.PositiveZeroSequence
public import DLMF.Bessel.Basic.SecondKind

/-!
# Consecutive-zero gaps and McMahon expansions

Temme, *Special Functions* (1996), Theorem 9.3, (9.57)–(9.59), and Exercise 9.5,
pp. 242–243, 250, synopses TEM-09-12/14. Enumerations are complete and increasing,
so their indexing cannot be shifted by omitting finitely many zeros.
-/

public noncomputable section
open Complex Filter Asymptotics Set
open scoped Real Topology Nat
namespace DLMF.Bessel

/-- Sharp comparison of consecutive `J`-zero gaps with `π`, Temme Theorem 9.3,
(9.58)–(9.59), synopsis TEM-09-12. -/
theorem Real.besselJ_consecutive_zero_gap {ν a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hJa : besselJ ν a = 0) (hJb : besselJ ν b = 0)
    (hnext : ∀ x ∈ Set.Ioo a b, besselJ ν x ≠ 0) :
    (|ν| < 1 / 2 → b - a < Real.pi) ∧
      (|ν| = 1 / 2 → b - a = Real.pi) ∧
      (1 / 2 < |ν| → Real.pi < b - a) := by
  constructor
  · intro hν
    have hνsq : ν ^ 2 < 1 / 4 := by nlinarith [sq_abs ν,abs_nonneg ν]
    by_contra hnot
    have hle : a + Real.pi ≤ b := by linarith
    obtain ⟨x,hx,hzero⟩ := besselJ_exists_zero_Ioo hνsq ha
    exact hnext x ⟨hx.1,hx.2.trans_le hle⟩ hzero
  constructor
  · intro hν
    have hνsq : ν ^ 2 = 1 / 4 := by nlinarith [sq_abs ν]
    let y : ℝ → ℝ := fun x => (besselJ ν x).re
    let y' : ℝ → ℝ := fun x => (deriv (besselJ ν) x).re
    let U : ℝ → ℝ := fun x => Real.sqrt x * y x
    let D : ℝ → ℝ := besselNormalDeriv y y'
    have hy := isRealBesselSolution_besselJ ν
    have hyb : y b = 0 := by dsimp only [y]; rw [hJb,zero_re]
    have hD (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun t => 1 * D t) (-(1 * U x)) x := by
      simpa only [D,U,besselNormalCoeff,hνsq,sub_self,zero_div,sub_zero] using
        hy.hasDerivAt_normalDeriv hx
    have hW (t : ℝ) (ht : a ≤ t) :
        ODE.sturmWronskian (fun _ => 1) U D (fun x => Real.sin (x - a))
          (fun x => Real.cos (x - a)) t = 0 := by
      have he := ODE.sturmWronskian_eq_left (p := fun _ => 1) (q := fun _ => 1)
        (a := a) (b := t)
        (fun x hx => hy.hasDerivAt_normal (ha.trans_le hx.1))
        (fun x hx => hD x (ha.trans_le hx.1))
        (fun x _ => by simpa using ((hasDerivAt_id x).sub_const a).sin)
        (fun x _ => by simpa using ((hasDerivAt_id x).sub_const a).cos)
        t (right_mem_Icc.mpr ht)
      rw [he]
      simp only [ODE.sturmWronskian,hJa,zero_re,mul_zero,sub_self,Real.sin_zero,
        Real.cos_zero,mul_one]
    have hc : 0 < a + Real.pi := ha.trans (lt_add_of_pos_right a Real.pi_pos)
    have hUc : U (a + Real.pi) = 0 := by
      have he := hW (a + Real.pi) (le_add_of_nonneg_right Real.pi_pos.le)
      simpa only [ODE.sturmWronskian,add_sub_cancel_left,Real.sin_pi,Real.cos_pi,
        mul_zero,mul_neg_one,zero_sub,neg_neg,one_mul] using he
    have hJc : besselJ ν (a + Real.pi : ℝ) = 0 :=
      (besselJ_eq_zero_iff_re hc).mpr (eq_zero_of_sqrt_mul_eq_zero hc hUc)
    have hbc : b ≤ a + Real.pi := by
      by_contra hnot
      exact hnext _ ⟨lt_add_of_pos_right a Real.pi_pos,lt_of_not_ge hnot⟩ hJc
    have hcb : a + Real.pi ≤ b := by
      by_contra hnot
      have hlt : b - a < Real.pi := by linarith [lt_of_not_ge hnot]
      have hsin : 0 < Real.sin (b - a) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hlt
      have hDb : D b ≠ 0 := by
        have hbpos := ha.trans hab
        have hder := deriv_re_besselJ_ne_zero_of_eq_zero ν hbpos hJb
        have hreal := (hy b hbpos).1.deriv
        have hny' : y' b ≠ 0 := by
          dsimp only [y']
          dsimp only at hreal
          rw [← hreal]
          exact hder
        dsimp only [D,besselNormalDeriv]
        rw [hyb,zero_div,zero_add]
        exact mul_ne_zero (Real.sqrt_pos.mpr hbpos).ne' hny'
      have he := hW b hab.le
      dsimp only [ODE.sturmWronskian,U] at he
      rw [hyb,mul_zero,zero_mul,sub_zero,one_mul] at he
      exact (mul_ne_zero hDb hsin.ne') he
    linarith
  · intro hν
    have hνsq : 1 / 4 < ν ^ 2 := by nlinarith [sq_abs ν,abs_nonneg ν]
    exact besselJ_pi_lt_sub hνsq ha hab hJa hJb hnext


/-- McMahon's first two corrections for every complete increasing `J`-zero sequence,
Temme (9.57), synopsis TEM-09-14. Index zero denotes the first positive zero. -/
theorem Real.besselJ_positive_zeros_mcmahon {ν : ℝ} (hν : -1 < ν) (j : ℕ → ℝ)
    (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x))
    (hjlim : Tendsto j atTop atTop) :
    let μ := 4 * ν ^ 2
    let β : ℕ → ℝ := fun n => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
    (fun n : ℕ => j n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
  sorry

/-- McMahon's second-kind zero expansion, Temme Exercise 9.5,
p. 250, synopsis TEM-09-14. -/
theorem Real.besselY_positive_zeros_mcmahon {ν : ℝ} (hν : 0 ≤ ν) (y : ℕ → ℝ)
    (hypos : ∀ n, 0 < y n) (hymono : StrictMono y)
    (hyrange : ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x))
    (hylim : Tendsto y atTop atTop) :
    let μ := 4 * ν ^ 2
    let β : ℕ → ℝ := fun n => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
    (fun n : ℕ => y n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
  sorry

end DLMF.Bessel
