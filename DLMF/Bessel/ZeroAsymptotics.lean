/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.PositiveZeroSequence
import DLMF.Bessel.SturmZeros
import DLMF.Bessel.CompleteZeroExpansions
import DLMFMathlib.Analysis.ODE.SturmComparison
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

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
(9.58)–(9.59). -/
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

/-- Extract the first three McMahon terms from the full inverse-phase series. -/
private theorem mcMahon_three_terms_of_series (ν : ℝ) (z β : ℕ → ℝ)
    (hβ : ∀ n : ℕ, π * (n : ℝ) ≤ β n)
    (h : HasAsymptoticPowerSeries atTop (fun n => (β n : ℂ)⁻¹)
      (besselZeroCorrectionSeries ν) (fun n => (↑(z n - β n : ℝ) : ℂ))) :
    let μ := 4 * ν ^ 2
    (fun n : ℕ => z n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
  intro μ
  have hs : (fun n : ℕ => ((β n : ℂ)⁻¹) ^ (5 : ℕ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
    refine IsBigO.of_bound (π⁻¹ ^ (5 : ℕ)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hπn := mul_pos Real.pi_pos hn0
    have hb := hβ n
    have hb0 := hπn.trans_le hb
    rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hb0.le, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hn0.le _),
      show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hn0.le, Real.rpow_natCast, ← inv_pow]
    calc
      _ ≤ ((π * (n : ℝ))⁻¹) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (inv_nonneg.mpr hb0.le)
          (by simpa only [one_div] using one_div_le_one_div_of_le hπn hb) _
      _ = _ := by rw [mul_inv, mul_pow]
  let R (n : ℕ) : ℝ := z n - β n + (μ - 1) / (8 * β n) +
    4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3)
  have hc := coeff_besselZeroCorrectionSeries_le_three (ν : ℂ)
  have h0 : PowerSeries.coeff 0 (besselZeroCorrectionSeries ν) = 0 := by
    simpa using congrFun hc (0 : Fin 4)
  have h1 : PowerSeries.coeff 1 (besselZeroCorrectionSeries ν) = -(4 * (ν : ℂ) ^ 2 - 1) / 8 := by
    simpa using congrFun hc (1 : Fin 4)
  have h2 : PowerSeries.coeff 2 (besselZeroCorrectionSeries ν) = 0 := by
    simpa using congrFun hc (2 : Fin 4)
  have h3 : PowerSeries.coeff 3 (besselZeroCorrectionSeries ν) =
      -4 * (4 * (ν : ℂ) ^ 2 - 1) * (28 * (ν : ℂ) ^ 2 - 31) / (3 * 8 ^ 3) := by
    simpa using congrFun hc (3 : Fin 4)
  have h4 := coeff_four_besselZeroCorrectionSeries ν
  have hO : (fun n => (R n : ℂ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
    refine ((h 5).trans hs).congr_left fun n => ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h0, h1, h2, h3, h4,
      smul_eq_mul, mul_zero, add_zero, zero_add, pow_one]
    dsimp only [R, μ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
    ring
  obtain ⟨C, hC⟩ := hO.bound
  refine IsBigO.of_bound C ?_
  simpa only [norm_real, R] using hC

/-- McMahon's expansion of the positive zeros of `J_ν` (Temme (9.57), DLMF 10.21.19) to three
terms, stronger than DLMF, which assumes `ν ≥ 0`: for `ν > -1` and the complete increasing
enumeration `j 0 < j 1 < ⋯` of the positive zeros, with `β_n = (n + 1 + ν/2 - 1/4)π` and
`μ = 4ν²`, `j n = β_n - (μ - 1)/(8β_n) - 4(μ - 1)(7μ - 31)/(3(8β_n)³) + O(n^{-5})`.
Index `0` is the first positive zero, DLMF's `m = 1`. -/
@[dlmf 10.21.E19 "stronger than DLMF: -1 < ν in place of 0 ≤ ν; three terms with O(m^{-5}) error"]
theorem Real.besselJ_positive_zeros_mcmahon' {ν : ℝ} (hν : -1 < ν) (j : ℕ → ℝ)
    (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x))
    (hjlim : Tendsto j atTop atTop) :
    let μ := 4 * ν ^ 2
    let β : ℕ → ℝ := fun n => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
    (fun n : ℕ => j n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
  let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
  have hβ (n : ℕ) : π * (n : ℝ) ≤ β n := by
    dsimp only [β]
    nlinarith [mul_pos (by linarith : 0 < 1 + ν / 2 - 1 / 4) Real.pi_pos]
  exact mcMahon_three_terms_of_series ν j β hβ
    (Real.hasAsymptoticPowerSeries_besselJ_positive_zeros hν j hjpos hjmono hjrange hjlim)

/-- McMahon's expansion of the positive zeros of `J_ν` (DLMF 10.21.19, Temme (9.57)) to three
terms, for `ν ≥ 0` as in DLMF: with `β_n = (n + 1 + ν/2 - 1/4)π` and `μ = 4ν²`,
`j n = β_n - (μ - 1)/(8β_n) - 4(μ - 1)(7μ - 31)/(3(8β_n)³) + O(n^{-5})` for the complete
increasing enumeration of the positive zeros. -/
@[dlmf 10.21.E19 "special case: j_{ν,m}, three terms with O(m^{-5}) error"]
theorem Real.besselJ_positive_zeros_mcmahon {ν : ℝ} (hν : 0 ≤ ν) (j : ℕ → ℝ)
    (hjpos : ∀ n, 0 < j n) (hjmono : StrictMono j)
    (hjrange : ∀ x : ℝ, 0 < x → (besselJ ν x = 0 ↔ ∃ n, j n = x))
    (hjlim : Tendsto j atTop atTop) :
    let μ := 4 * ν ^ 2
    let β : ℕ → ℝ := fun n => ((n : ℝ) + 1 + ν / 2 - 1 / 4) * Real.pi
    (fun n : ℕ => j n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) :=
  Real.besselJ_positive_zeros_mcmahon' (by linarith) j hjpos hjmono hjrange hjlim

/-- McMahon's expansion of the positive zeros of `Y_ν` (DLMF 10.21.19, Temme Exercise 9.5,
p. 250) to three terms, for `ν ≥ 0`: with `β_n = (n + 1 + ν/2 - 3/4)π` and `μ = 4ν²`,
`y n = β_n - (μ - 1)/(8β_n) - 4(μ - 1)(7μ - 31)/(3(8β_n)³) + O(n^{-5})` for the complete
increasing enumeration of the positive zeros. -/
@[dlmf 10.21.E19 "special case: y_{ν,m}, three terms with O(m^{-5}) error"]
theorem Real.besselY_positive_zeros_mcmahon {ν : ℝ} (hν : 0 ≤ ν) (y : ℕ → ℝ)
    (hypos : ∀ n, 0 < y n) (hymono : StrictMono y)
    (hyrange : ∀ x : ℝ, 0 < x → (besselY ν x = 0 ↔ ∃ n, y n = x))
    (hylim : Tendsto y atTop atTop) :
    let μ := 4 * ν ^ 2
    let β : ℕ → ℝ := fun n => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
    (fun n : ℕ => y n - β n + (μ - 1) / (8 * β n) +
      4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * β n) ^ 3))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-5 : ℝ)) := by
  let β := fun n : ℕ => ((n : ℝ) + 1 + ν / 2 - 3 / 4) * Real.pi
  have hβ (n : ℕ) : π * (n : ℝ) ≤ β n := by
    dsimp only [β]
    nlinarith [mul_pos (by linarith : 0 < 1 + ν / 2 - 3 / 4) Real.pi_pos]
  exact mcMahon_three_terms_of_series ν y β hβ
    (Real.hasAsymptoticPowerSeries_besselY_positive_zeros (by linarith)
      y hypos hymono hyrange hylim)

end DLMF.Bessel
