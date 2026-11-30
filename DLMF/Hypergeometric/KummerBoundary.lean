/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import DLMF.Hypergeometric.Basic.GaussCoefficients

import DLMF.Hypergeometric.Boundary
import DLMF.Hypergeometric.Identities.CarlsonTools
import DLMF.Gamma.RationalSeries
import DLMFMathlib.Algebra.BigOperators
import DLMF.Hypergeometric.FurtherTransformations.Quadratic
import Mathlib.Analysis.Complex.AbelLimit
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.ParameterAnalyticity

/-!
# Kummer's value at minus one with ordinary boundary convergence

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§9.2, pp. 9-5–9-6. Duplication rewrites Kummer's Gamma quotient
as a product of reciprocal Gamma factors, removing the apparent singularity at
even negative upper parameters. The principal continued function and the
possibly conditional natural-order series are stated separately.

## Main results

* `regularizedGaussHypergeometric_neg_one_kummer`: Kummer's regularized principal value at minus
  one, valid for all parameters, Rao–Lakshminarayanan §9.2
* `tendsto_sum_gaussHypergeometricCoeff_neg_one_kummer`: Natural-order convergence of Kummer's
  series on its full convergence half-plane, Rao–Lakshminarayanan §9.2
-/

public noncomputable section
open Complex Filter Finset Set Asymptotics
open scoped Topology
namespace DLMF.Hypergeometric

/-- Kummer's regularized principal value at minus one, valid for all parameters,
Rao–Lakshminarayanan §9.2. The reciprocal Gamma formulation
retains the removable values of the literal Gamma quotient. -/
theorem regularizedGaussHypergeometric_neg_one_kummer (a b : ℂ) :
    regularizedGaussHypergeometric a b (1 + a - b) (-1) =
      Real.sqrt Real.pi * (2 : ℂ) ^ (-a) /
        (Gamma ((1 + a) / 2) * Gamma (1 + a / 2 - b)) := by
  let c := 1 + a - b
  let u (x : ℝ) := -4 * x / (1 - x) ^ 2
  let l := 𝓝[>] (-1 : ℝ)
  have hu : Tendsto u l (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt u (-1) :=
        ((continuousAt_const.mul continuousAt_id).div
          ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num))
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
      norm_num [u, neg_mul] at ht ⊢
      exact ht
    · filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
      change u x < 1
      dsimp only [u]
      rw [div_lt_one (by nlinarith [hx.2])]
      nlinarith [hx.1, hx.2]
  have hgap : c - a / 2 - (a / 2 - b + 1 / 2) = 1 / 2 := by dsimp only [c]; ring
  have hlimit := (tendsto_regularizedGaussHypergeometric_left_one
    (a := a / 2) (b := a / 2 - b + 1 / 2) (c := c) (by rw [hgap]; norm_num)).comp hu
  have hpow : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-a)) l (𝓝 ((2 : ℂ) ^ (-a))) := by
    have h := ((show Continuous (fun x : ℝ => (1 : ℂ) - x) by fun_prop).tendsto
      (-1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    rw [show (1 : ℂ) - ((-1 : ℝ) : ℂ) = 2 by norm_num] at h
    exact (continuousAt_cpow_const (b := -a) (by simp : (2 : ℂ) ∈ slitPlane)).tendsto.comp h
  have hlhs : Tendsto (fun x : ℝ => regularizedGaussHypergeometric a b c x) l
      (𝓝 (regularizedGaussHypergeometric a b c (-1))) := by
    have hcut : (-1 : ℂ) ∈ cutPlane := by
      refine mem_slitPlane_iff.mpr (Or.inl ?_)
      norm_num
    have hcont : ContinuousAt (regularizedGaussHypergeometric a b c)
        (((-1 : ℝ) : ℂ)) := by
      simpa only [ofReal_neg, ofReal_one] using
        (analyticAt_regularizedGaussHypergeometric a b c hcut).continuousAt
    simpa only [Function.comp_def, ofReal_neg, ofReal_one] using
      (hcont.comp (continuous_ofReal.continuousAt (x := (-1 : ℝ)))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
  have heq : ∀ᶠ x : ℝ in l, regularizedGaussHypergeometric a b c x =
      (1 - (x : ℂ)) ^ (-a) * regularizedGaussHypergeometric (a / 2)
        (a / 2 - b + 1 / 2) c (u x) := by
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
    have hx' : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hx.1, hx.2.trans zero_lt_one⟩
    have hux : ‖(u x : ℂ)‖ < 1 := by
      have hd : 0 < (1 - x) ^ 2 := by nlinarith [hx.2]
      dsimp only [u]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith [hx.2]) hd), div_lt_one hd]
      nlinarith [hx.1, hx.2]
    simp only [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx',
      regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hux]
    let F (s : ℂ) := regularizedGaussHGFun a (1 + a - s) s x
    let G (s : ℂ) := (1 - (x : ℂ)) ^ (-a) *
      regularizedGaussHGFun (a / 2) (a / 2 - (1 + a - s) + 1 / 2) s (u x)
    have hF : AnalyticOnNhd ℂ F univ :=
      analyticOnNhd_regularizedGaussHypergeometricFun_comp
        (by fun_prop) (by fun_prop) differentiable_id hx'
    have hG : AnalyticOnNhd ℂ G univ := analyticOnNhd_const.mul
      (analyticOnNhd_regularizedGaussHypergeometricFun_comp
        (by fun_prop) (by fun_prop) differentiable_id hux)
    have hFG := eq_of_eqOn_not_neg_nat hF hG (fun s hs => by
      have hcs : a - (1 + a - s) + 1 = s := by ring
      have hu' : (-4 * (x : ℂ) / (1 - x) ^ 2) = (u x : ℂ) := by
        dsimp only [u]; push_cast; ring
      have hq := quadratic_well_poised_minus (a := a) (b := 1 + a - s) (z := x)
        (by simpa only [hcs] using hs) hx' (by rwa [hu'])
      rw [hcs, hu'] at hq
      dsimp only [F, G]
      rw [regularizedGaussHypergeometricFun_eq_div_Gamma hs (x : ℂ),
        regularizedGaussHypergeometricFun_eq_div_Gamma hs (u x : ℂ), hq, mul_div_assoc])
    have hc' : 1 + a - c = b := by dsimp only [c]; ring
    simpa only [F, G, hc'] using congrFun hFG c
  have h := tendsto_nhds_unique hlhs ((hpow.mul hlimit).congr' <| by
    filter_upwards [heq] with x hx
    exact hx.symm)
  rw [h, hgap, Gamma_one_half_eq, show c - a / 2 = 1 + a / 2 - b by dsimp only [c]; ring,
    show c - (a / 2 - b + 1 / 2) = (1 + a) / 2 by dsimp only [c]; ring]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow Real.pi_pos.le,
    ← Real.sqrt_eq_rpow]
  ring

/-- Natural-order convergence of Kummer's series on its full convergence half-plane,
Rao–Lakshminarayanan §9.2. This includes `1/2 ≤ Re(b) < 1`,
where absolute convergence need not hold. -/
theorem tendsto_sum_gaussHypergeometricCoeff_neg_one_kummer {a b : ℂ}
    (hc : ∀ n : ℕ, 1 + a - b ≠ -(n : ℂ)) (hb : b.re < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N,
      gaussHypergeometricCoeff a b (1 + a - b) n * (-1 : ℂ) ^ n) atTop
      (𝓝 (Gamma (1 + a - b) * Real.sqrt Real.pi * (2 : ℂ) ^ (-a) /
        (Gamma ((1 + a) / 2) * Gamma (1 + a / 2 - b)))) := by
  let c := 1 + a - b
  let C := gaussHypergeometricCoeff a b c
  let e := 2 * b.re - 2
  have hcoef : C =O[atTop] fun n : ℕ => (n : ℝ) ^ e := by
    have h := CarlsonTheorem.isBigO_gaussHypergeometricCoeff a b c hc
    rw [show (a + b - c - 1).re = e by dsimp only [c, e]; simp only [sub_re, add_re, one_re]; ring]
      at h
    exact h
  have he : e < 0 := by dsimp only [e]; linarith
  have hC : Tendsto C atTop (𝓝 0) := hcoef.trans_tendsto (by
    have hr := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, neg_neg] using hr)
  let A := 1 + c - a - b
  let B := c - a * b
  let R (n : ℕ) := (A * n + B) / (((n : ℂ) + 1) * (c + n))
  have hn_inv : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, ofReal_inv, ofReal_natCast] using
      (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hRn : Tendsto (fun n : ℕ => R n * (n : ℂ)) atTop (𝓝 A) := by
    have ht := ((hn_inv.const_mul B).const_add A).div
      ((hn_inv.const_add 1).mul ((hn_inv.const_mul c).const_add 1)) (by simp)
    simp only [mul_zero, add_zero, mul_one, div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hcn : c + (n : ℂ) ≠ 0 :=
      by simpa only [ne_eq, eq_neg_iff_add_eq_zero] using hc n
    change (A + B * (n : ℂ)⁻¹) / ((1 + (n : ℂ)⁻¹) * (1 + c * (n : ℂ)⁻¹)) =
      ((A * n + B) / (((n : ℂ) + 1) * (c + n))) * n
    rw [show 1 + (n : ℂ)⁻¹ = ((n : ℂ) + 1) / n by field_simp,
      show 1 + c * (n : ℂ)⁻¹ = (c + n) / n by field_simp; ring,
      show A + B * (n : ℂ)⁻¹ = (A * n + B) / n by field_simp]
    field_simp
  have hR : R =O[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
    have h := isBigO_of_div_tendsto_nhds
      (f := R) (g := fun n : ℕ => (n : ℂ)⁻¹)
      (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [inv_eq_zero, Nat.cast_eq_zero]
        omega)
      A (by
        change Tendsto (fun n : ℕ => R n / (n : ℂ)⁻¹) atTop (𝓝 A)
        simpa only [div_inv_eq_mul] using hRn)
    exact h.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      simp [Real.rpow_neg_one]))
  have hD (n : ℕ) : C n - C (n + 1) = C n * R n := by
    have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hcn : c + (n : ℂ) ≠ 0 := by
      simpa only [ne_eq, eq_neg_iff_add_eq_zero] using hc n
    dsimp only [R]
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hn1 hcn)]
    have hrec := gaussHypergeometricCoeff_recurrence (a := a) (b := b) hc n
    dsimp only [A, B, C]
    linear_combination -hrec
  have hsum : Summable (fun n : ℕ => C n - C (n + 1)) := by
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (show e + -1 < -1 by linarith)) ?_
    rw [funext hD]
    refine (hcoef.mul hR).trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [← Real.rpow_add hn0, one_mul, le_refl]
  let f (n : ℕ) := C n * (-1 : ℂ) ^ n
  let V := ∑' n : ℕ, (C (2 * n) - C (2 * n + 1))
  have hV0 : Tendsto (fun N : ℕ => ∑ n ∈ range (2 * N), f n) atTop (𝓝 V) := by
    refine ((hsum.comp_injective (i := fun n : ℕ => 2 * n)
      (fun n m h => by change 2 * n = 2 * m at h; omega)).hasSum.tendsto_sum_nat).congr fun N => ?_
    rw [Finset.sum_range_two_mul]
    refine sum_congr rfl fun n _ => ?_
    simp [f, pow_succ, pow_mul, sub_eq_add_neg]
  have hV1 : Tendsto (fun N : ℕ => ∑ n ∈ range (2 * N + 1), f n) atTop (𝓝 V) := by
    have htwo : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
    have ht := hV0.add (hC.comp htwo)
    rw [add_zero] at ht
    simpa [Finset.sum_range_succ, f, pow_mul, Function.comp_def] using ht
  have hV := DLMF.Gamma.tendsto_of_tendsto_even_odd
    (f := fun N => ∑ n ∈ range N, f n) hV0 hV1
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (f := f) hV
  rw [Filter.tendsto_map'_iff] at habel
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] (-1)) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change -1 < x at hx
      change -x < 1
      linarith
  have hcut : (-1 : ℂ) ∈ cutPlane := by
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    norm_num
  have hcont : ContinuousAt (regularizedGaussHypergeometric a b c) (((-1 : ℝ) : ℂ)) := by
    simpa only [ofReal_neg, ofReal_one] using
      (analyticAt_regularizedGaussHypergeometric a b c hcut).continuousAt
  have hleft : Tendsto (fun x : ℝ => Gamma c * regularizedGaussHypergeometric a b c x)
      (𝓝[>] (-1)) (𝓝 (Gamma c * regularizedGaussHypergeometric a b c (-1))) := by
    simpa only [Function.comp_def, ofReal_neg, ofReal_one] using
      ((hcont.comp (continuous_ofReal.continuousAt (x := (-1 : ℝ)))).const_mul (Gamma c)).tendsto
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi (-1 : ℝ)))
  have hright : Tendsto (fun x : ℝ => Gamma c * regularizedGaussHypergeometric a b c x)
      (𝓝[>] (-1)) (𝓝 V) := (habel.comp hneg).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num)] with x hx
    have hx' : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hx.1, hx.2.trans zero_lt_one⟩
    rw [regularizedGaussHypergeometric_eq_regularizedGaussHypergeometricFun _ _ _ hx',
      regularizedGaussHypergeometricFun_eq_div_Gamma hc (x : ℂ)]
    change (∑' n, f n * ((-x : ℝ) : ℂ) ^ n) = Gamma c * (₂F₁ a b c (x : ℂ) / Gamma c)
    have htsum : ₂F₁ a b c (x : ℂ) = ∑' n, C n * (x : ℂ) ^ n := by
      rw [ordinaryHypergeometric_eq_tsum]
      simp only [smul_eq_mul]
      congr 1
      funext n
      simp [C, gaussHypergeometricCoeff, pochhammer, div_eq_mul_inv,
        mul_assoc, mul_left_comm, mul_comm]
    rw [mul_comm (Gamma c), div_mul_cancel₀ _ (Gamma_ne_zero hc), htsum]
    apply tsum_congr
    intro n
    simp only [f, ofReal_neg]
    rw [neg_pow (x : ℂ)]
    have hn : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [mul_assoc, ← mul_assoc ((-1 : ℂ) ^ n), ← pow_two, hn, one_mul])
  have hv := tendsto_nhds_unique hright hleft
  rw [show c = 1 + a - b by rfl, regularizedGaussHypergeometric_neg_one_kummer] at hv
  rw [hv] at hV
  convert hV using 2
  ring

end DLMF.Hypergeometric
