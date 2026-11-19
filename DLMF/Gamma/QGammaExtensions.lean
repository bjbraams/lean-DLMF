/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.QGamma
public import Mathlib.Analysis.Convex.Function

import DLMF.QSeries.RamanujanPsi
import DLMF.QSeries.Basic.Multisection
import TauCeti.Analysis.Convex.Function.Topology
import DLMFMathlib.Analysis.Convex.RecurrenceUniqueness

/-!
# Characterization, multiplication and zero lattice of q-gamma

For real bases between zero and one, the principal complex powers in the q-gamma product
use the real logarithm of the base. This module proves the q-Bohr–Mollerup characterization,
the multiplication formula at every complex parameter, positivity and logarithmic
convexity on the positive ray, and strict base comparisons above two. The references are
Andrews, Askey and Roy, *Special Functions*, §10.3, with the q-gamma normalization of
DLMF §5.18.

The reciprocal q-gamma function is entire for every nonzero complex base in the unit
disk. Its zeros follow from the infinite product and Mathlib's `Complex.exp_eq_one_iff`.
Residue-class splitting of that product proves multiplication without excluding poles.

Positive real finite products and the zero lattice give positive-ray positivity.
`TauCeti.convexOn_of_tendsto` passes convexity to their pointwise limit. Removing one
strictly convex factor before taking the limit preserves strict convexity of ordered-base
logarithmic differences. Mathlib's strict secant-slope inequality and the base-one limit
then give the comparisons above two. The q-Bohr–Mollerup characterization uses
`ConvexOn.eqOn_of_add_one_sub_eq_of_tendsto_secondDifference` and the vanishing discrete
second differences of the logarithmic q-numbers.
-/

public section

open Complex Filter Set Finset DLMF.QSeries
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-- The product of reciprocal q-gamma functions at equally spaced fractional parameters. -/
theorem prod_inv_qGamma_div_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : ℕ} (hN : 0 < N) (w : ℂ) :
    (∏ j : Fin N, (qGamma (q ^ N : ℝ) ((w + (j : ℕ)) / N))⁻¹) =
      qPochhammerInf ((q : ℂ) ^ w) q / qPochhammerInf (q ^ N : ℝ) (q ^ N : ℝ) ^ N *
        (1 - (q ^ N : ℝ) : ℂ) ^ (∑ j : Fin N, ((w + (j : ℕ)) / N - 1)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hqn : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq0.ne'
  have hb : (1 - (q ^ N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hN.ne')).ne'
  have he (j : Fin N) : ((q ^ N : ℝ) : ℂ) ^ ((w + (j : ℕ)) / N) =
      (q : ℂ) ^ w * (q : ℂ) ^ (j : ℕ) := by
    have hl : -Real.pi < (N : ℝ) * (q : ℂ).arg := by
      rw [arg_ofReal_of_nonneg hq0.le, mul_zero]
      exact neg_neg_of_pos Real.pi_pos
    have hu : (N : ℝ) * (q : ℂ).arg ≤ Real.pi := by
      rw [arg_ofReal_of_nonneg hq0.le, mul_zero]
      exact Real.pi_pos.le
    rw [ofReal_pow, ← cpow_nat_mul' hl hu]
    have hs : (N : ℂ) * ((w + (j : ℕ)) / N) = w + (j : ℕ) := by field_simp
    rw [hs, cpow_add _ _ hqn, cpow_natCast]
  simp_rw [inv_qGamma_eq_product, he]
  rw [prod_mul_distrib, prod_div_distrib]
  have hmult := qPochhammerInf_eq_prod_pow_base hqc ((q : ℂ) ^ w) hN
  have hprod : (∏ j : Fin N, qPochhammerInf
      ((q : ℂ) ^ w * (q : ℂ) ^ (j : ℕ)) (q ^ N : ℝ)) =
        qPochhammerInf ((q : ℂ) ^ w) q := by
    simpa only [ofReal_pow] using hmult.symm
  rw [hprod]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  simp only [cpow_def_of_ne_zero hb]
  rw [← exp_sum, ← mul_sum]

/-- The q-gamma multiplication formula, including totalized pole parameters.
Andrews–Askey–Roy, *Special Functions*, Theorem 10.3.5
(synopsis AAR-10.3.1–10.3.5). -/
theorem qGamma_multiplication {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {N : ℕ} (hN : 0 < N) (z : ℂ) :
    qGamma q ((N : ℂ) * z) *
        (∏ j : Fin (N - 1), qGamma (q ^ N : ℝ) (((j.val + 1 : ℕ) : ℂ) / N)) =
      (((1 - q ^ N) / (1 - q) : ℝ) : ℂ) ^ ((N : ℂ) * z - 1) *
        ∏ j : Fin N, qGamma (q ^ N : ℝ) (z + (j.val : ℂ) / N) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hm : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq₀] using hq₁
  have hr0 : 0 < q ^ (n + 1) := pow_pos hq₀ _
  have hr1 : q ^ (n + 1) < 1 := pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero _)
  have hrc : ‖((q ^ (n + 1) : ℝ) : ℂ)‖ < 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hA : qPochhammerInf (q : ℂ) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hqc hqc
  have hR : (1 - (q ^ (n + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hr1).ne'
  let F (w : ℂ) := ∏ j : Fin (n + 1), (qGamma (q ^ (n + 1) : ℝ)
    ((w + (j : ℕ)) / (n + 1)))⁻¹
  let S (w : ℂ) := ∑ j : Fin (n + 1), ((w + (j : ℕ)) / (n + 1) - 1)
  have hF (w : ℂ) : F w = qPochhammerInf ((q : ℂ) ^ w) q /
      qPochhammerInf (q ^ (n + 1) : ℝ) (q ^ (n + 1) : ℝ) ^ (n + 1) *
        (1 - (q ^ (n + 1) : ℝ) : ℂ) ^ S w :=
    by simpa only [F, S, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      prod_inv_qGamma_div_natCast hq₀ hq₁ (Nat.succ_pos n) w
  have hC : (∏ j : Fin n, (qGamma (q ^ (n + 1) : ℝ)
      (((j.val + 1 : ℕ) : ℂ) / (n + 1)))⁻¹) = F 1 := by
    dsimp only [F]
    rw [Fin.prod_univ_castSucc]
    have he : (1 + (n : ℂ)) / (n + 1) = 1 := by field_simp; ring
    simp only [Fin.val_last, he, qGamma_one hrc, inv_one, mul_one]
    apply prod_congr rfl
    intro j _
    congr 2
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hS (w : ℂ) : S w = w - 1 + S 1 := by
    dsimp only [S]
    calc
      (∑ j : Fin (n + 1), ((w + (j : ℕ)) / (n + 1) - 1)) =
          ∑ j : Fin (n + 1), ((w - 1) / (n + 1) +
            (((1 : ℂ) + (j : ℕ)) / (n + 1) - 1)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = (n + 1 : ℂ) * ((w - 1) / (n + 1)) +
          ∑ j : Fin (n + 1), (((1 : ℂ) + (j : ℕ)) / (n + 1) - 1) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
      _ = _ := by field_simp
  have hmain (w : ℂ) : (qGamma q w)⁻¹ *
      (∏ j : Fin n, (qGamma (q ^ (n + 1) : ℝ)
        (((j.val + 1 : ℕ) : ℂ) / (n + 1)))⁻¹) =
      ((((1 - q ^ (n + 1)) / (1 - q) : ℝ) : ℂ) ^ (w - 1))⁻¹ * F w := by
    have hpow : ((((1 - q ^ (n + 1)) / (1 - q) : ℝ) : ℂ) ^ (w - 1))⁻¹ =
        (1 - (q : ℂ)) ^ (w - 1) /
          (1 - (q ^ (n + 1) : ℝ) : ℂ) ^ (w - 1) := by
      rw [ofReal_div, div_cpow_ofReal_nonneg (sub_pos.mpr hr1).le
        (sub_pos.mpr hq₁).le, inv_div]
      simp only [ofReal_sub, ofReal_one]
    rw [hC, hF, hF, cpow_one, inv_qGamma_eq_product, hS w,
      cpow_add _ _ hR, hpow]
    have hpowR : (1 - (q ^ (n + 1) : ℝ) : ℂ) ^ (w - 1) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl hR)
    field_simp [hA, hpowR]
  apply inv_injective
  simp only [mul_inv_rev, ← prod_inv_distrib, Nat.succ_sub_one]
  have hargs (j : Fin (n + 1)) : z + (j.val : ℂ) / (n + 1) =
      ((n + 1 : ℂ) * z + (j : ℕ)) / (n + 1) := by field_simp [hm]
  simp only [Nat.cast_succ]
  simp_rw [hargs]
  simpa only [F, mul_comm, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
    hmain ((n + 1 : ℂ) * z)

/-- For any nonzero complex base in the unit disk, the reciprocal `q`-gamma
function is entire, using the principal complex powers in its product formula. -/
theorem differentiable_inv_qGamma' {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Differentiable ℂ (fun z : ℂ => (qGamma q z)⁻¹) := by
  have hbase : 1 - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := (sub_eq_zero.mp h).symm
    simp only [hq1, norm_one, lt_self_iff_false] at hq
  have hfun : Differentiable ℂ (fun z : ℂ =>
      qPochhammerInf (q ^ z) q / qPochhammerInf q q * (1 - q) ^ (z - 1)) :=
    (((differentiable_qPochhammerInf_left hq).comp
      (differentiable_id.const_cpow (Or.inl hq0))).div_const _).mul
      ((differentiable_id.sub_const 1).const_cpow (Or.inl hbase))
  simpa only [inv_qGamma_eq_product] using hfun

/-- The reciprocal q-gamma function is entire.
Andrews–Askey–Roy, *Special Functions*, §10.3
(synopsis AAR-10.3.1–10.3.5). -/
theorem differentiable_inv_qGamma {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Differentiable ℂ (fun z : ℂ => (qGamma q z)⁻¹) := by
  apply differentiable_inv_qGamma'
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀] using hq₁
  · exact Complex.ofReal_ne_zero.mpr hq₀.ne'

/-- The full complex zero lattice of reciprocal q-gamma.
Andrews–Askey–Roy, *Special Functions*, §10.3
(synopsis AAR-10.3.1–10.3.5). The imaginary period is `2πi/log q`. -/
theorem inv_qGamma_eq_zero_iff {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (z : ℂ) :
    (qGamma q z)⁻¹ = 0 ↔
      ∃ n : ℕ, ∃ k : ℤ,
        z = -(n : ℂ) + 2 * Real.pi * Complex.I * k / (Real.log q : ℝ) := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_pos hq₀] using hq₁
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq₀.ne'
  have hbase : (1 : ℂ) - q ≠ 0 := by exact_mod_cast (sub_pos.mpr hq₁).ne'
  have hA : qPochhammerInf (q : ℂ) q ≠ 0 := by
    apply qPochhammerInf_ne_zero hq
    intro n
    rw [← pow_succ']
    exact qPochhammerInf_pow_succ_ne_zero hq n
  have hl : (Real.log q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_neg hq₀ hq₁).ne
  rw [inv_qGamma_eq_product]
  simp only [mul_eq_zero, div_eq_zero_iff, hA, or_false,
    cpow_eq_zero_iff, hbase, false_and]
  rw [qPochhammerInf_eq_zero_iff hq]
  have hp (n : ℕ) : (q : ℂ) ^ z * (q : ℂ) ^ n =
      exp ((Real.log q : ℂ) * (z + n)) := by
    rw [← cpow_natCast, ← cpow_add _ _ hq0, cpow_def_of_ne_zero hq0,
      ← ofReal_log hq₀.le]
  simp only [hp, exp_eq_one_iff]
  constructor
  · rintro ⟨n, k, hk⟩
    refine ⟨n, k, ?_⟩
    field_simp at hk ⊢
    linear_combination hk
  · rintro ⟨n, k, rfl⟩
    refine ⟨n, k, ?_⟩
    field_simp
    ring

/-- On the positive real ray q-gamma has a positive real value for every real base in (0,1). -/
theorem qGamma_re_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    0 < (qGamma q x).re := by
  have hl := QGammaLimit.tendsto_r_complex hq0 hq1 hx
  have hr : 0 ≤ (qGamma q x).re := by
    apply ge_of_tendsto (QGammaMono.tendsto_r_re hq0 hq1 hx)
    exact Eventually.of_forall fun n => (QGammaLimit.r_pos hq0 hq1 hx n).le
  have him : (qGamma q x).im = 0 := by
    have hi := continuous_im.tendsto _ |>.comp hl
    simp only [ofReal_im, Function.comp_def] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds
  have hne : qGamma q x ≠ 0 := by
    intro hz
    obtain ⟨n, k, hk⟩ := (inv_qGamma_eq_zero_iff hq0 hq1 (x : ℂ)).mp (by rw [hz, inv_zero])
    have he := congrArg Complex.re hk
    simp only [add_re, neg_re, natCast_re, div_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, mul_im, intCast_re, intCast_im, mul_zero, add_zero, sub_zero,
      zero_div] at he
    norm_num at he
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine lt_of_le_of_ne hr ?_
  intro he
  exact hne (Complex.ext he.symm him)

/-- The logarithms of the finite defining products are convex on the positive ray. -/
theorem QGammaLimit.convexOn_log_r {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun x => QGammaLimit.logPartialSum q x N +
      (1 - x) * Real.log (1 - q)) := by
  have hs : ConcaveOn ℝ (Ioi 0)
      (fun x : ℝ => ∑ k ∈ range N, QGammaLimit.g q (x + k)) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hxk : x + (k : ℝ) ∈ Set.Ioi 0 :=
      add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg k)
    have hyk : y + (k : ℝ) ∈ Set.Ioi 0 :=
      add_pos_of_pos_of_nonneg hy (Nat.cast_nonneg k)
    have h := (QGammaLimit.concaveOn_g hq0 hq1).2 hxk hyk ha hb hab
    have he : a * (x + k) + b * (y + k) = a * x + b * y + k := by
      linear_combination (k : ℝ) * hab
    simpa only [smul_eq_mul, he] using h
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hs.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  dsimp only [QGammaLimit.logPartialSum]
  have hc : a * (∑ k ∈ range N, QGammaLimit.g q (k + 1)) +
      b * (∑ k ∈ range N, QGammaLimit.g q (k + 1)) =
        ∑ k ∈ range N, QGammaLimit.g q (k + 1) := by
    rw [← add_mul, hab, one_mul]
  have hl : (1 - (a * x + b * y)) * Real.log (1 - q) =
      a * ((1 - x) * Real.log (1 - q)) + b * ((1 - y) * Real.log (1 - q)) := by
    linear_combination -Real.log (1 - q) * hab
  linarith

/-- The q-gamma function is positive and logarithmically convex on the positive ray.
Andrews–Askey–Roy, *Special Functions*, §10.3, pp. 493–494
(synopsis AAR-10.3.1–10.3.5). -/
theorem qGamma_pos_logConvex {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    (∀ x : ℝ, 0 < x → 0 < (qGamma q x).re) ∧
      ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.log (qGamma q x).re) := by
  refine ⟨fun x hx => qGamma_re_pos hq₀ hq₁ hx, ?_⟩
  apply TauCeti.convexOn_of_tendsto (l := atTop)
    (Eventually.of_forall fun N => QGammaLimit.convexOn_log_r hq₀ hq₁ N)
  intro x hx
  have hp := qGamma_re_pos hq₀ hq₁ hx
  have hl := (Real.continuousAt_log hp.ne').tendsto.comp
    (QGammaMono.tendsto_r_re hq₀ hq₁ hx)
  simpa only [Function.comp_def, QGammaLimit.log_r hq₀ hq₁ hx] using hl

/-- The q-analogue of Bohr–Mollerup uniqueness.
Andrews–Askey–Roy, *Special Functions*, §10.3, pp. 493–494
(synopsis AAR-10.3.1–10.3.5). -/
theorem eq_qGamma_of_logConvex {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : ℝ → ℝ) (hpos : ∀ x : ℝ, 0 < x → 0 < f x) (hone : f 1 = 1)
    (hrec : ∀ x : ℝ, 0 < x → f (x + 1) = (1 - q ^ x) / (1 - q) * f x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (f x))) :
    ∀ x : ℝ, 0 < x → f x = (qGamma q x).re := by
  have hq : ‖(q : ℂ)‖ < 1 := QGammaLimit.norm_ofReal_lt_one hq₀ hq₁
  have hqn : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq₀.ne'
  have hnum (x : ℝ) (hx : 0 < x) : 0 < (1 - q ^ x) / (1 - q) :=
    div_pos (QGammaLimit.one_sub_rpow_pos hq₀ hq₁ hx) (sub_pos.mpr hq₁)
  have hgr (x : ℝ) (hx : 0 < x) : (qGamma q (x + 1 : ℝ)).re =
      (1 - q ^ x) / (1 - q) * (qGamma q x).re := by
    have hxn (n : ℕ) : (q : ℂ) ^ ((x : ℂ) + n) ≠ 1 := by
      have he : (q : ℂ) ^ ((x : ℂ) + n) = ((q ^ (x + n) : ℝ) : ℂ) := by
        rw [ofReal_cpow hq₀.le]
        push_cast
        rfl
      rw [he]
      exact_mod_cast (Real.rpow_lt_one hq₀.le hq₁
        (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n))).ne
    have hr := congrArg Complex.re (qGamma_add_one hq hqn hxn)
    have hc : (1 - (q : ℂ) ^ (x : ℂ)) / (1 - (q : ℂ)) =
        (((1 - q ^ x) / (1 - q) : ℝ) : ℂ) := by
      rw [ofReal_div, ofReal_sub, ofReal_sub, ofReal_one, ofReal_cpow hq₀.le]
    rw [hc] at hr
    simpa only [ofReal_add, ofReal_one, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] using hr
  have hlf (x : ℝ) (hx : 0 < x) : Real.log (f (x + 1)) - Real.log (f x) =
      Real.log ((1 - q ^ x) / (1 - q)) := by
    rw [hrec x hx, Real.log_mul (hnum x hx).ne' (hpos x hx).ne']
    ring
  have hlg (x : ℝ) (hx : 0 < x) : Real.log (qGamma q (x + 1 : ℝ)).re -
      Real.log (qGamma q x).re = Real.log ((1 - q ^ x) / (1 - q)) := by
    rw [hgr x hx, Real.log_mul (hnum x hx).ne' (qGamma_re_pos hq₀ hq₁ hx).ne']
    ring
  have hstep (x : ℝ) (hx : 0 < x) :
      Real.log (f (x + 1)) - Real.log (f x) =
        Real.log (qGamma q (x + 1 : ℝ)).re - Real.log (qGamma q x).re :=
    (hlf x hx).trans (hlg x hx).symm
  have hfirst : Real.log (f 1) = Real.log (qGamma q (1 : ℝ)).re := by
    rw [hone, ofReal_one, qGamma_one hq, one_re]
  have hlim : Tendsto (fun n : ℕ => Real.log (f ((n : ℝ) + 3)) -
      2 * Real.log (f ((n : ℝ) + 2)) + Real.log (f ((n : ℝ) + 1))) atTop
      (𝓝 0) := by
    have h1 := (QGammaLimit.tendsto_g_nat hq₀ hq₁).comp (tendsto_add_atTop_nat 1)
    have h2 := (QGammaLimit.tendsto_g_nat hq₀ hq₁).comp (tendsto_add_atTop_nat 2)
    have hl := h2.sub h1
    simp only [sub_zero] at hl
    refine hl.congr fun n => ?_
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < (n : ℝ) + 2 := by positivity
    have hf1 := hlf ((n : ℝ) + 1) hn1
    have hf2 := hlf ((n : ℝ) + 2) hn2
    have he1 := QGammaLimit.g_eq hq₀ hq₁ hn1
    have he2 := QGammaLimit.g_eq hq₀ hq₁ hn2
    have hp1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have hp2 : (n : ℝ) + 2 + 1 = (n : ℝ) + 3 := by ring
    rw [hp1] at hf1
    rw [hp2] at hf2
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at *
    dsimp only [QGammaLimit.qNum] at he1 he2
    linarith
  have heq := hconv.eqOn_of_add_one_sub_eq_of_tendsto_secondDifference
    (qGamma_pos_logConvex hq₀ hq₁).2 hstep hfirst hlim
  intro x hx
  exact Real.log_injOn_pos (hpos x hx) (qGamma_re_pos hq₀ hq₁ hx) (heq hx)

/-- Removing the first strictly convex factor leaves a convex finite truncation. -/
theorem QGammaMono.convexOn_logTruncDiff_add {q p : ℝ} (hq0 : 0 < q) (hqp : q < p)
    (hp1 : p < 1) (N : ℕ) : ConvexOn ℝ (Set.Ioi 0)
      (fun x => QGammaMono.logTruncDiff q p x (N + 1) +
        QGammaMono.logFactorDiff q p x) := by
  induction N with
  | zero =>
    refine ⟨convex_Ioi 0, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [Nat.zero_add, QGammaMono.logTruncDiff_one, smul_eq_mul]
    have hb : b = 1 - a := by linarith
    rw [hb]
    exact le_of_eq (by ring)
  | succ N ih =>
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hi := ih.2 hx hy ha hb hab
    have hxN : x + (N + 1 : ℕ) ∈ Set.Ioi (0 : ℝ) :=
      add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg _)
    have hyN : y + (N + 1 : ℕ) ∈ Set.Ioi (0 : ℝ) :=
      add_pos_of_pos_of_nonneg hy (Nat.cast_nonneg _)
    have hg := (QGammaMono.strictConcaveOn_logFactorDiff hq0 hqp hp1).concaveOn.2
      hxN hyN ha hb hab
    have he : a * (x + (N + 1 : ℕ)) + b * (y + (N + 1 : ℕ)) =
        a * x + b * y + (N + 1 : ℕ) := by
      linear_combination ((N + 1 : ℕ) : ℝ) * hab
    simp only [smul_eq_mul] at hi hg ⊢
    rw [he] at hg
    rw [QGammaMono.logTruncDiff_succ q p (a * x + b * y) (N + 1),
      QGammaMono.logTruncDiff_succ q p x (N + 1),
      QGammaMono.logTruncDiff_succ q p y (N + 1)]
    have hc : (a + b) * QGammaMono.logFactorDiff q p ((N + 1 : ℕ) + 1) =
        QGammaMono.logFactorDiff q p ((N + 1 : ℕ) + 1) := by rw [hab, one_mul]
    nlinarith

/-- The differences of positive-ray q-gamma logarithms retain strict convexity. -/
theorem strictConvexOn_log_qGamma_sub {q p : ℝ} (hq0 : 0 < q) (hqp : q < p)
    (hp1 : p < 1) : StrictConvexOn ℝ (Set.Ioi 0)
      (fun x : ℝ => Real.log (qGamma p x).re - Real.log (qGamma q x).re) := by
  have hp0 := hq0.trans hqp
  have hq1 := hqp.trans hp1
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ =>
      (Real.log (qGamma p x).re - Real.log (qGamma q x).re) +
        QGammaMono.logFactorDiff q p x) := by
    apply TauCeti.convexOn_of_tendsto (l := atTop)
      (Eventually.of_forall fun N => QGammaMono.convexOn_logTruncDiff_add hq0 hqp hp1 N)
    intro x hx
    have hp := qGamma_re_pos hp0 hp1 hx
    have hq := qGamma_re_pos hq0 hq1 hx
    have hl := ((Real.continuousAt_log hp.ne').tendsto.comp
      (QGammaMono.tendsto_r_re hp0 hp1 hx)).sub
      ((Real.continuousAt_log hq.ne').tendsto.comp
        (QGammaMono.tendsto_r_re hq0 hq1 hx))
    have he (N : ℕ) : Real.log (QGammaLimit.r p x N) -
        Real.log (QGammaLimit.r q x N) = QGammaMono.logTruncDiff q p x N := by
      rw [QGammaMono.r_eq hq0 hqp hp1 hx,
        Real.log_mul (QGammaLimit.r_pos hq0 hq1 hx N).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have ht := hl.comp (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun N : ℕ => QGammaMono.logTruncDiff q p x (N + 1)) atTop
        (𝓝 (Real.log (qGamma p x).re - Real.log (qGamma q x).re)) := by
      simpa only [Function.comp_def, he] using ht
    exact ht'.add_const _
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hf := hc.2 hx hy ha.le hb.le hab
  have hg := (QGammaMono.strictConcaveOn_logFactorDiff hq0 hqp hp1).2
    hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hf hg ⊢
  nlinarith

/-- Above two the q-gamma values strictly increase with the real base. -/
theorem qGamma_mono_above_two {r q x : ℝ}
    (hr : 0 < r) (hrq : r < q) (hq : q < 1) (hx : 2 < x) :
    (qGamma r x).re < (qGamma q x).re := by
  have hrc := QGammaLimit.norm_ofReal_lt_one hr (hrq.trans hq)
  have hqc := QGammaLimit.norm_ofReal_lt_one (hr.trans hrq) hq
  have hs := (strictConvexOn_log_qGamma_sub hr hrq hq).slope_strict_mono_adjacent
    (x := 1) (y := 2) (z := x) (by norm_num) (by exact hx.trans' (by norm_num))
    (by norm_num) hx
  simp only [ofReal_one, ofReal_ofNat, qGamma_one hrc, qGamma_one hqc,
    qGamma_two hrc, qGamma_two hqc, one_re, Real.log_one, sub_self, zero_div, sub_zero] at hs
  have hlog : Real.log (qGamma r x).re < Real.log (qGamma q x).re := by
    have he := (div_pos_iff.mp hs)
    rcases he with h | h
    · exact sub_pos.mp h.1
    · linarith
  exact (Real.log_lt_log_iff (qGamma_re_pos hr (hrq.trans hq) (by linarith : 0 < x))
    (qGamma_re_pos (hr.trans hrq) hq (by linarith : 0 < x))).mp hlog

/-- Base monotonicity and comparison with gamma above two. Andrews–Askey–Roy,
*Special Functions*, Theorem 10.3.3, pp. 494–495
(synopsis AAR-10.3.1–10.3.5). The endpoint `x = 2` has value one and is excluded. -/
theorem qGamma_mono_of_two_lt {r q x : ℝ}
    (hr : 0 < r) (hrq : r < q) (hq : q < 1) (hx : 2 < x) :
    (DLMF.QSeries.qGamma r x).re < (DLMF.QSeries.qGamma q x).re ∧
      (DLMF.QSeries.qGamma q x).re < Real.Gamma x := by
  have hx0 : 0 < x := by linarith
  have hle : ∀ p : ℝ, 0 < p → p < 1 → (qGamma p x).re ≤ Real.Gamma x := by
    intro p hp0 hp1
    have hl := (continuous_re.tendsto _).comp (tendsto_qGamma_one hx0)
    simp only [ofReal_re] at hl
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hp1] with s hs
    exact (qGamma_mono_above_two hp0 hs.1 hs.2 hx).le
  refine ⟨qGamma_mono_above_two hr hrq hq hx, ?_⟩
  have hqp : q < (q + 1) / 2 := by linarith
  have hp1 : (q + 1) / 2 < 1 := by linarith
  have hq0 : 0 < q := hr.trans hrq
  exact (qGamma_mono_above_two hq0 hqp hp1 hx).trans_le
    (hle _ (hq0.trans hqp) hp1)

end DLMF.Gamma
