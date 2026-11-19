/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.PochhammerProperties
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Analyticity and conjugation of infinite shifted factorials

The products `(a;q)_N` converge locally uniformly in `a` for every fixed base with
`|q| < 1`. Mathlib's compact uniform-product theorem bounds their geometric factors,
and its locally uniform differentiability theorem makes `(a;q)_∞` entire in `a`.
The product is also holomorphic in its base in the unit disk. Joint continuity follows
from geometric uniform bounds; TauCeti's Osgood theorem then gives joint analyticity in
the parameter and the base. Complex conjugation preserves the product for every complex base:
the closed-embedding
product map theorem also preserves the default value of a nonmultipliable product.

## Main results

* `analyticOnNhd_qPochhammer_uncurry`: joint entireness of each finite shifted factorial.
* `tendstoLocallyUniformly_qPochhammer`: local uniform convergence of the finite products.
* `differentiable_qPochhammerInf_left`: complex differentiability on the whole parameter plane.
* `analyticOnNhd_qPochhammerInf`: analyticity on the whole parameter plane.
* `conj_qPochhammerInf`: conjugation of both the argument and the base.
* `differentiableOn_qPochhammerInf_right`: holomorphy in the base in the unit disk.
* `continuousOn_qPochhammerInf_uncurry`, `analyticOnNhd_qPochhammerInf_uncurry`: joint
  continuity and analyticity in the parameter and the base.
-/

public noncomputable section

open Complex Finset Filter
open scoped Topology
namespace DLMF.QSeries
/-- The shifted-factorial products converge locally uniformly in their parameter.
Andrews–Askey–Roy, *Special Functions*, §10.1, pp. 481–485
(synopsis AAR-10.1–10.2.4). -/
theorem tendstoLocallyUniformly_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) :
    TendstoLocallyUniformly (fun N : ℕ => fun a : ℂ => qPochhammer a q N)
      (fun a : ℂ => qPochhammerInf a q) Filter.atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (fun a : ℂ => a) K)
  have hp := Summable.hasProdUniformlyOn_nat_one_add (f := fun (k : ℕ) (a : ℂ) => -(a * q ^ k))
    hK ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left R)
    (Filter.Eventually.of_forall fun k a ha => by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hR a ha) (pow_nonneg (norm_nonneg _) _))
    (fun k => by fun_prop)
  simpa only [qPochhammer_eq_prod, qPochhammerInf, sub_eq_add_neg] using
    hp.tendstoUniformlyOn_finsetRange
/-- For `|q| < 1` the infinite product `b ↦ (b;q)_∞` is entire. -/
theorem differentiable_qPochhammerInf_left {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun b : ℂ => qPochhammerInf b q) := by
  intro b0
  set R := ‖b0‖ + 1
  have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have h := Summable.hasProdLocallyUniformlyOn_one_add (f := fun (k : ℕ) (b : ℂ) => -(b * q ^ k))
    (u := fun k => R * ‖q‖ ^ k) hopen
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left R)
    (Filter.Eventually.of_forall fun k b hb => by
      rw [norm_neg, norm_mul, norm_pow]
      have : ‖b‖ ≤ R := by simpa using (Metric.mem_ball.mp hb).le
      exact mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg _) _))
    (fun k => by fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  have hd := h.differentiableOn (Filter.Eventually.of_forall fun s => by
    simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (u := s) (s := Metric.ball (0 : ℂ) R)
        (f := fun (i : ℕ) (b : ℂ) => 1 + -(b * q ^ i)) fun i _ => by fun_prop) hopen
  have : DifferentiableOn ℂ (fun b : ℂ => qPochhammerInf b q) (Metric.ball 0 R) :=
    hd.congr fun b _ => by simp [qPochhammerInf, sub_eq_add_neg]
  exact this.differentiableAt (hopen.mem_nhds (by simp [R]))

/-- The infinite shifted factorial is entire in its first parameter.
Andrews–Askey–Roy, *Special Functions*, §10.1, pp. 481–485
(synopsis AAR-10.1–10.2.4). -/
theorem analyticOnNhd_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun a : ℂ => qPochhammerInf a q) Set.univ := by
  intro a _
  exact (differentiable_qPochhammerInf_left hq).analyticAt a
/-- Complex conjugation preserves the shifted-factorial product for all complex arguments
and bases, including the default value of a nonmultipliable product. -/
theorem conj_qPochhammerInf (a q : ℂ) :
    (starRingEnd ℂ) (qPochhammerInf a q) =
      qPochhammerInf ((starRingEnd ℂ) a) ((starRingEnd ℂ) q) := by
  have hc : Topology.IsClosedEmbedding (starRingEnd ℂ) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding
  simpa only [qPochhammerInf, map_sub, map_one, map_mul, map_pow] using
    hc.map_tprod (fun k : ℕ => 1 - a * q ^ k)
open Set Metric

/-- The infinite shifted factorial is holomorphic in its base in the unit disk. -/
theorem differentiableOn_qPochhammerInf_right (a : ℂ) :
    DifferentiableOn ℂ (fun q : ℂ => qPochhammerInf a q) (ball 0 1) := by
  intro q hq
  have hq1 : ‖q‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hq
  obtain ⟨r, hqr, hr1⟩ := exists_between hq1
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have h := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (k : ℕ) (q : ℂ) => -(a * q ^ k))
    (u := fun k => ‖a‖ * r ^ k) isOpen_ball
    ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖a‖)
    (Filter.Eventually.of_forall fun k q hq => by
      rw [norm_neg, norm_mul, norm_pow]
      have hqr : ‖q‖ ≤ r := (mem_ball_zero_iff.mp hq).le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hqr k)
        (norm_nonneg a))
    (fun k => by fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  have hd := h.differentiableOn (Filter.Eventually.of_forall fun s => by
    simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (u := s) (s := ball (0 : ℂ) r)
        (f := fun (k : ℕ) (q : ℂ) => 1 + -(a * q ^ k)) fun k _ => by fun_prop) isOpen_ball
  have hd' : DifferentiableOn ℂ (fun q : ℂ => qPochhammerInf a q) (ball 0 r) :=
    hd.congr fun q _ => by simp [qPochhammerInf, sub_eq_add_neg]
  exact (hd'.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hqr))).differentiableWithinAt
/-- Joint continuity of the shifted-factorial parameter and its base in the unit disk. -/
theorem continuousOn_qPochhammerInf_uncurry :
    ContinuousOn (fun p : ℂ × ℂ => qPochhammerInf p.1 p.2) {p | ‖p.2‖ < 1} := by
  intro p hp
  obtain ⟨r, hpr, hr1⟩ := exists_between hp
  let R := ‖p.1‖ + 1
  let U := {w : ℂ × ℂ | ‖w.1‖ < R ∧ ‖w.2‖ < r}
  have hU : IsOpen U := by
    dsimp only [U]
    exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hr0 : 0 ≤ r := (norm_nonneg p.2).trans hpr.le
  have h := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (k : ℕ) (w : ℂ × ℂ) => -(w.1 * w.2 ^ k))
    (u := fun k => R * r ^ k) hU
    ((summable_geometric_of_lt_one hr0 hr1).mul_left R)
    (Filter.Eventually.of_forall fun k w hw => by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul hw.1.le (pow_le_pow_left₀ (norm_nonneg w.2) hw.2.le k)
        (pow_nonneg (norm_nonneg w.2) _) (by dsimp only [R]; positivity))
    (fun k => by fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  have hc := h.continuousOn (Filter.Frequently.of_forall fun s => by
    simpa [Finset.prod_fn] using
      (show ContinuousOn (fun w : ℂ × ℂ => ∏ k ∈ s, (1 + -(w.1 * w.2 ^ k))) U by
        fun_prop))
  have hc' : ContinuousOn (fun w : ℂ × ℂ => qPochhammerInf w.1 w.2) U :=
    hc.congr fun w _ => by simp [qPochhammerInf, sub_eq_add_neg]
  apply (hc'.continuousAt (hU.mem_nhds ?_)).continuousWithinAt
  exact ⟨by dsimp only [R]; linarith, hpr⟩
/-- The infinite shifted factorial is jointly analytic in its parameter and base. -/
theorem analyticOnNhd_qPochhammerInf_uncurry :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => qPochhammerInf p.1 p.2) {p | ‖p.2‖ < 1} := by
  have hc : ContinuousOn (fun v : Fin 2 → ℂ => qPochhammerInf (v 0) (v 1))
      {v | ‖v 1‖ < 1} := continuousOn_qPochhammerInf_uncurry.comp
    (f := fun v : Fin 2 → ℂ => (v 0, v 1))
    (((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))).continuousOn)
    (fun _ hv => hv)
  have hA : AnalyticOnNhd ℂ (fun v : Fin 2 → ℂ => qPochhammerInf (v 0) (v 1))
      {v | ‖v 1‖ < 1} := by
    refine hc.analyticOnNhd_of_differentiableAt_update
      (isOpen_lt (continuous_apply 1).norm continuous_const) ?_
    intro v hv i
    fin_cases i
    · simpa using (differentiable_qPochhammerInf_left hv).differentiableAt (x := v 0)
    · simpa using (differentiableOn_qPochhammerInf_right (v 0)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv))
  intro p hp
  have he : ‖((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm p) 1‖ < 1 := by
    simpa only [ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, mem_ofPred_eq] using hp
  simpa only [Function.comp_def, ContinuousLinearEquiv.finTwoArrow_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using
    (hA ((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm p) he).comp
      ((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.analyticAt p)
/-- The finite shifted factorial is jointly entire in its parameter and base. -/
theorem analyticOnNhd_qPochhammer_uncurry (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => qPochhammer p.1 p.2 n) Set.univ := by
  intro p _
  simp only [qPochhammer_eq_prod]
  apply Finset.analyticAt_fun_prod
  intro k _
  exact analyticAt_const.fun_sub (analyticAt_fst.fun_mul (analyticAt_snd.pow k))

end DLMF.QSeries
