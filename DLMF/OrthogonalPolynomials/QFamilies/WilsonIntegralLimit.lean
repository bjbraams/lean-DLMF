/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.PairedShiftedFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.OrthogonalPolynomials.QFamilies.AskeyWilsonIntegral
import DLMF.Gamma.Integrals.FourierAndTrigamma
import DLMF.Gamma.QGamma
import DLMF.QSeries.Basic.PochhammerProperties

/-!
# The Wilson limit of the Askey–Wilson integral

Andrews, Askey and Roy, *Special Functions*, §10.8, pp. 513–520, and §3.6. The normalization is
explicit and the limit is the actual Wilson half-line Gamma integral, rather than only a formal
replacement of shifted factorials by Gamma factors. At `a_j = q^{a_j}` the Askey–Wilson integral
is an exact quotient of `q`-Gamma values; the `q`-Gamma limit and the de Branges–Wilson integral
give the limit.
-/

public section

open Complex Filter MeasureTheory DLMF.QSeries Set
open scoped Topology

namespace DLMF.QHypergeometric

/-- The Wilson integrand is even. -/
private theorem wilsonIntegrand_neg (a : Fin 4 → ℝ) (x : ℝ) :
    (∏ j : Fin 4, (Gamma (a j + I * ((-x : ℝ) : ℂ)) * Gamma (a j - I * ((-x : ℝ) : ℂ)))) /
        (Gamma (2 * I * ((-x : ℝ) : ℂ)) * Gamma (-2 * I * ((-x : ℝ) : ℂ))) =
      (∏ j : Fin 4, (Gamma (a j + I * x) * Gamma (a j - I * x))) /
        (Gamma (2 * I * x) * Gamma (-2 * I * x)) := by
  push_cast
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 2 <;> ring
  · rw [mul_comm]
    congr 1 <;> ring_nf

/-- The half-line Wilson integral, from the full-line de Branges–Wilson integral. -/
private theorem integral_Ioi_wilson (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) :
    (∫ x : ℝ in Ioi 0,
        (∏ j : Fin 4, (Gamma (a j + I * x) * Gamma (a j - I * x))) /
          (Gamma (2 * I * x) * Gamma (-2 * I * x))) =
      2 * Real.pi * ((Gamma (a 0 + a 1) * Gamma (a 0 + a 2) * Gamma (a 0 + a 3) *
        Gamma (a 1 + a 2) * Gamma (a 1 + a 3) * Gamma (a 2 + a 3)) /
          Gamma (a 0 + a 1 + a 2 + a 3)) := by
  set f : ℝ → ℂ := fun x => (∏ j : Fin 4, (Gamma (a j + I * x) * Gamma (a j - I * x))) /
    (Gamma (2 * I * x) * Gamma (-2 * I * x)) with hf
  have hMB := DLMF.Gamma.mellin_barnes_selberg (a := fun k => (a k : ℂ))
    (fun k => by simpa using ha k)
  set P : ℂ := (Gamma (a 0 + a 1) * Gamma (a 0 + a 2) * Gamma (a 0 + a 3) *
        Gamma (a 1 + a 2) * Gamma (a 1 + a 3) * Gamma (a 2 + a 3)) /
          Gamma (a 0 + a 1 + a 2 + a 3) with hP
  have hprod : (∏ j : Fin 4, ∏ k : Fin 4, if j.val < k.val then
      Complex.Gamma ((a j : ℂ) + a k) else 1) / Complex.Gamma (∑ k : Fin 4, (a k : ℂ)) = P := by
    simp [Fin.prod_univ_four, Fin.sum_univ_four, hP]
    ring
  rw [hprod] at hMB
  have hpos (x : ℝ) (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
  have hP0 : P ≠ 0 := by
    rw [hP]
    refine div_ne_zero ?_ ?_
    · have := ha 0; have := ha 1; have := ha 2; have := ha 3
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
      all_goals
        first
        | exact_mod_cast hpos _ (by linarith)
    · have := ha 0; have := ha 1; have := ha 2; have := ha 3
      exact_mod_cast hpos _ (by linarith)
  have hint : Integrable f := by
    by_contra h
    have h0 : (∫ t : ℝ, f t) = 0 := integral_undef h
    simp only [hf] at h0
    rw [h0, mul_zero] at hMB
    exact hP0 hMB.symm
  have hfull : (∫ t : ℝ, f t) = 4 * Real.pi * P := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [hf]
    rw [← hMB]
    generalize (∫ t : ℝ, (∏ k : Fin 4, Gamma (↑(a k) + I * ↑t) * Gamma (↑(a k) - I * ↑t)) /
      (Gamma (2 * I * ↑t) * Gamma (-2 * I * ↑t))) = J
    field_simp
  have hneg : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← neg_zero, ← integral_comp_neg_Ioi]
    simp only [neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    exact wilsonIntegrand_neg a x
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn
  rw [hneg, hfull] at hsplit
  linear_combination hsplit / 2

/-- For `0 < q < 1` and real `x`, the `q`-Gamma function in terms of real powers. -/
private theorem qGamma_ofReal_eq {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    qGamma q x = qPochhammerInf q q / qPochhammerInf ((q ^ x : ℝ) : ℂ) q *
      (((1 - q) ^ (1 - x) : ℝ) : ℂ) := by
  rw [qGamma_def, Complex.ofReal_cpow hq.1.le, Complex.ofReal_cpow (by linarith [hq.2])]
  push_cast
  rfl

/-- The infinite product `(q^x; q)_∞` does not vanish for `0 < q < 1` and `x > 0`. -/
private theorem qPochhammerInf_rpow_ne_zero {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : 0 < x) :
    qPochhammerInf ((q ^ x : ℝ) : ℂ) q ≠ 0 := by
  have hqn : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2
  refine qPochhammerInf_ne_zero_of_norm_lt_one ?_ hqn
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.1.le x)]
  exact Real.rpow_lt_one hq.1.le hq.2 hx

/-- The normalized Askey–Wilson integral at `q^{a_j}` as a quotient of `q`-Gamma values. -/
private theorem askeyWilson_normalized_eq (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    qPochhammerInf (q : ℂ) q ^ 6 * (1 - q : ℂ) ^ ((5 - 2 * ∑ j, a j : ℝ) : ℂ) *
        ∫ θ : ℝ in Set.Ioo 0 Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
          (∏ j : Fin 4, pairedShiftedFactorial ((q ^ a j : ℝ) : ℂ) q θ) =
      2 * Real.pi * (qGamma q (a 0 + a 1) * qGamma q (a 0 + a 2) * qGamma q (a 0 + a 3) *
        qGamma q (a 1 + a 2) * qGamma q (a 1 + a 3) * qGamma q (a 2 + a 3) /
          qGamma q (a 0 + a 1 + a 2 + a 3)) := by
  have hqn : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2
  have hn (j : Fin 4) : ‖((q ^ a j : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.1.le _)]
    exact Real.rpow_lt_one hq.1.le hq.2 (ha j)
  have hAW := DLMF.OrthogonalPolynomials.integral_askeyWilson_weight hqn (hn 0) (hn 1) (hn 2)
    (hn 3)
  set α : Fin 4 → ℂ := fun j => ((q ^ a j : ℝ) : ℂ) with hα
  have hI : (∫ θ : ℝ in Set.Ioo 0 Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
      (∏ j : Fin 4, pairedShiftedFactorial (α j) q θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
        (pairedShiftedFactorial (α 0) q θ * pairedShiftedFactorial (α 1) q θ *
          pairedShiftedFactorial (α 2) q θ * pairedShiftedFactorial (α 3) q θ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    simp only [Fin.prod_univ_four]
  rw [hI, hAW]
  have hq0 := hq.1
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hαα (j k : Fin 4) : α j * α k = ((q ^ (a j + a k) : ℝ) : ℂ) := by
    simp only [hα, Real.rpow_add hq0]; push_cast; ring
  have hα4 : α 0 * α 1 * α 2 * α 3 = ((q ^ (a 0 + a 1 + a 2 + a 3) : ℝ) : ℂ) := by
    simp only [hα, Real.rpow_add hq0]; push_cast; ring
  have hsum : (∑ j, a j) = a 0 + a 1 + a 2 + a 3 := Fin.sum_univ_four a
  have hcast (x y : ℝ) : (x : ℂ) + y = ((x + y : ℝ) : ℂ) := by push_cast; ring
  have hcast3 : (a 0 : ℂ) + a 1 + a 2 + a 3 = ((a 0 + a 1 + a 2 + a 3 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hα4, hαα, hαα, hαα, hαα, hαα, hαα, hcast3, hcast, hcast, hcast, hcast, hcast, hcast,
    qGamma_ofReal_eq hq, qGamma_ofReal_eq hq, qGamma_ofReal_eq hq, qGamma_ofReal_eq hq,
    qGamma_ofReal_eq hq, qGamma_ofReal_eq hq, qGamma_ofReal_eq hq, hsum,
    show (1 - (q : ℂ)) = ((1 - q : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h1q.le]
  set A := a 0 + a 1 + a 2 + a 3 with hA
  have hpow : (1 - q) ^ (5 - 2 * A) = (1 - q) ^ (1 - (a 0 + a 1)) * (1 - q) ^ (1 - (a 0 + a 2)) *
      (1 - q) ^ (1 - (a 0 + a 3)) * (1 - q) ^ (1 - (a 1 + a 2)) * (1 - q) ^ (1 - (a 1 + a 3)) *
      (1 - q) ^ (1 - (a 2 + a 3)) / (1 - q) ^ (1 - A) := by
    rw [← Real.rpow_add h1q, ← Real.rpow_add h1q, ← Real.rpow_add h1q, ← Real.rpow_add h1q,
      ← Real.rpow_add h1q, ← Real.rpow_sub h1q]
    congr 1
    rw [hA]; ring
  rw [hpow]
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2; have ha3 := ha 3
  have hQ : qPochhammerInf (q : ℂ) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn
  have hP (x : ℝ) (hx : 0 < x) := qPochhammerInf_rpow_ne_zero hq hx
  have hc (x : ℝ) : (((1 - q) ^ x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos h1q x).ne'
  have := hP (a 0 + a 1) (by linarith); have := hP (a 0 + a 2) (by linarith)
  have := hP (a 0 + a 3) (by linarith); have := hP (a 1 + a 2) (by linarith)
  have := hP (a 1 + a 3) (by linarith); have := hP (a 2 + a 3) (by linarith)
  have := hP A (by rw [hA]; linarith)
  have := hc (1 - A)
  push_cast
  field_simp

/-- The normalized Askey–Wilson angle integral tends to Wilson's Gamma integral.
Andrews–Askey–Roy, *Special Functions*, §10.8, pp. 513–520. The four positive shape parameters are
fixed and `q` approaches one from within the real open unit interval. -/
theorem tendsto_askeyWilson_integral_wilson (a : Fin 4 → ℝ) (ha : ∀ j, 0 < a j) :
    Tendsto
      (fun q : ℝ => qPochhammerInf (q : ℂ) q ^ 6 *
        (1 - q : ℂ) ^ ((5 - 2 * ∑ j, a j : ℝ) : ℂ) *
        ∫ θ : ℝ in Set.Ioo 0 Real.pi, pairedShiftedFactorial 1 q (2 * θ) /
          (∏ j : Fin 4, pairedShiftedFactorial ((q ^ a j : ℝ) : ℂ) q θ))
      (𝓝[Set.Ioo 0 1] (1 : ℝ))
      (𝓝 (∫ x : ℝ in Set.Ioi 0,
        (∏ j : Fin 4, (Gamma (a j + I * x) * Gamma (a j - I * x))) /
          (Gamma (2 * I * x) * Gamma (-2 * I * x)))) := by
  rw [integral_Ioi_wilson a ha]
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2; have ha3 := ha 3
  have hfil : 𝓝[Set.Ioo 0 1] (1 : ℝ) ≤ 𝓝[<] (1 : ℝ) := nhdsWithin_mono _ Ioo_subset_Iio_self
  have hG (x : ℝ) (hx : 0 < x) : Tendsto (fun q : ℝ => qGamma q x) (𝓝[Set.Ioo 0 1] (1 : ℝ))
      (𝓝 (Gamma (x : ℂ))) := by
    rw [Complex.Gamma_ofReal]
    exact (DLMF.Gamma.tendsto_qGamma_one hx).mono_left hfil
  have hA : 0 < a 0 + a 1 + a 2 + a 3 := by linarith
  have hGA : Gamma ((a 0 + a 1 + a 2 + a 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hA)
  have h01 := hG (a 0 + a 1) (by linarith)
  have h02 := hG (a 0 + a 2) (by linarith)
  have h03 := hG (a 0 + a 3) (by linarith)
  have h12 := hG (a 1 + a 2) (by linarith)
  have h13 := hG (a 1 + a 3) (by linarith)
  have h23 := hG (a 2 + a 3) (by linarith)
  have hlim := (((((h01.mul h02).mul h03).mul h12).mul h13).mul h23).div (hG _ hA) hGA
  have hlim' := hlim.const_mul (2 * (Real.pi : ℂ))
  simp only [Complex.ofReal_add] at hlim'
  refine Tendsto.congr' ?_ hlim'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [askeyWilson_normalized_eq a ha hq, Pi.div_apply]

end DLMF.QHypergeometric
