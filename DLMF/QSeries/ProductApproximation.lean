/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Pochhammer
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Geometric errors in finite q-shifted factorial ratios

For a base inside the open unit disk and a regular lower infinite product, the two-upper,
one-lower basic hypergeometric coefficients differ from their infinite-product limit by
`O(q^k)`. Their deviations are therefore absolutely summable. Both upper parameters are
arbitrary complex numbers, including terminating parameters; the base may be zero.

The proof combines the finite/infinite product splitting identity of DLMF 17.2 with the
proved analyticity of the infinite product and Mathlib’s differentiability estimate
`DifferentiableAt.isBigO_sub`. It needs no nonzero upper-product assumptions, since their
shifted tails are nonzero eventually.
-/

public noncomputable section
open Complex Filter Asymptotics
open scoped Topology

namespace DLMF.QSeries
/-- The finite two-upper, one-lower q-hypergeometric coefficient differs from its
limiting infinite-product ratio by a geometric error. The upper parameters may terminate. -/
theorem qPochhammer_mul_div_sub_isBigO_pow {a b c q : ℂ} (hq : ‖q‖ < 1)
    (hc : qPochhammerInf c q ≠ 0) :
    (fun k : ℕ => qPochhammer a q k * qPochhammer b q k /
      (qPochhammer c q k * qPochhammer q q k) -
      qPochhammerInf a q * qPochhammerInf b q /
        (qPochhammerInf c q * qPochhammerInf q q)) =O[atTop] (fun k : ℕ => q ^ k) := by
  let K := qPochhammerInf a q * qPochhammerInf b q /
    (qPochhammerInf c q * qPochhammerInf q q)
  let H : ℂ → ℂ := fun t => K *
    (qPochhammerInf (c * t) q * qPochhammerInf (q * t) q) /
      (qPochhammerInf (a * t) q * qPochhammerInf (b * t) q)
  have hd := (differentiable_qPochhammerInf_left hq)
  have hH : DifferentiableAt ℂ H 0 := by
    dsimp only [H]
    apply DifferentiableAt.div
    · exact ((hd.differentiableAt.comp 0 (by fun_prop)).mul
        (hd.differentiableAt.comp 0 (by fun_prop))).const_mul K
    · exact (hd.differentiableAt.comp 0 (by fun_prop)).mul
        (hd.differentiableAt.comp 0 (by fun_prop))
    · simp [qPochhammerInf_zero_param]
  have hzero : H 0 = K := by simp [H, qPochhammerInf_zero_param]
  have ht : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hbound := hH.isBigO_sub.comp_tendsto ht
  simp only [hzero, sub_zero] at hbound
  apply hbound.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  have ha : ∀ᶠ k : ℕ in atTop, qPochhammerInf (a * q ^ k) q ≠ 0 := by
    have hlim := hd.continuous.continuousAt.tendsto.comp (ht.const_mul a)
    simp only [mul_zero, qPochhammerInf_zero_param] at hlim
    exact hlim.eventually_ne (by simp : (1 : ℂ) ≠ 0)
  have hb : ∀ᶠ k : ℕ in atTop, qPochhammerInf (b * q ^ k) q ≠ 0 := by
    have hlim := hd.continuous.continuousAt.tendsto.comp (ht.const_mul b)
    simp only [mul_zero, qPochhammerInf_zero_param] at hlim
    exact hlim.eventually_ne (by simp : (1 : ℂ) ≠ 0)
  have hqinf := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  filter_upwards [ha, hb] with k hak hbk
  dsimp only [Function.comp_apply, H, K]
  rw [qPochhammerInf_mul_qPochhammer hq k (a := a),
    qPochhammerInf_mul_qPochhammer hq k (a := b),
    qPochhammerInf_mul_qPochhammer hq k (a := c),
    qPochhammerInf_mul_qPochhammer hq k (a := q)]
  have hcfinite : qPochhammer c q k ≠ 0 := by
    rw [qPochhammerInf_mul_qPochhammer hq k] at hc
    exact (mul_ne_zero_iff.mp hc).1
  have hctail : qPochhammerInf (c * q ^ k) q ≠ 0 := by
    rw [qPochhammerInf_mul_qPochhammer hq k] at hc
    exact (mul_ne_zero_iff.mp hc).2
  have hqfinite : qPochhammer q q k ≠ 0 := by
    rw [qPochhammerInf_mul_qPochhammer hq k] at hqinf
    exact (mul_ne_zero_iff.mp hqinf).1
  have hqtail : qPochhammerInf (q * q ^ k) q ≠ 0 := by
    rw [qPochhammerInf_mul_qPochhammer hq k] at hqinf
    exact (mul_ne_zero_iff.mp hqinf).2
  have hbk' : qPochhammerInf (q ^ k * b) q ≠ 0 := by simpa only [mul_comm] using hbk
  have hctail' : qPochhammerInf (q ^ k * c) q ≠ 0 := by simpa only [mul_comm] using hctail
  have hqtail' : qPochhammerInf (q ^ k * q) q ≠ 0 := by simpa only [mul_comm] using hqtail
  field_simp [hbk', hctail', hqtail']
/-- The q-hypergeometric coefficients have absolutely summable deviations from their
infinite-product limit, including terminating upper parameters and the zero base. -/
theorem summable_norm_qPochhammer_mul_div_sub {a b c q : ℂ} (hq : ‖q‖ < 1)
    (hc : qPochhammerInf c q ≠ 0) :
    Summable (fun k : ℕ => ‖qPochhammer a q k * qPochhammer b q k /
      (qPochhammer c q k * qPochhammer q q k) -
      qPochhammerInf a q * qPochhammerInf b q /
        (qPochhammerInf c q * qPochhammerInf q q)‖) := by
  apply summable_of_isBigO_nat (summable_geometric_of_lt_one (norm_nonneg q) hq)
  simpa only [norm_pow] using (qPochhammer_mul_div_sub_isBigO_pow (a := a) (b := b) hq hc).norm_norm
end DLMF.QSeries
