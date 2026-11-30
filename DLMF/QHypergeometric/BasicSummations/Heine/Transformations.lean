/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QHypergeometric.Basic.Series
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.QHypergeometric.BasicSummations.OnePhiZero
import DLMF.QHypergeometric.BasicSummations.RogersFine
import DLMF.QSeries.RamanujanPsi
import DLMF.QSeries.Saalschutz
import DLMF.QHypergeometric.Transformations
import DLMF.QHypergeometric.BasicSummations.QGauss
import DLMF.QHypergeometric.BasicSummations.Heine.MixedBase
import DLMF.QHypergeometric.Integrals
import DLMF.QSeries.Heine
import DLMF.QSeries.Identities
import DLMF.QSeries.Pochhammer
import DLMF.QHypergeometric.Basic.ShiftedFactorials
import DLMF.QHypergeometric.Basic.SeriesProperties
import DLMF.QSeries.Basic.ProductAnalyticity
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Heine transformations and two-phi-one summations

Heine's three transformations, the q-Kummer sum, Fine expansions and the
connection formulas follow DLMF 17.6.5–17.6.16. Cancelled product forms retain
exceptional upper parameters whenever the left series is regular.

## Main results

* `q_bailey_daum`.
* `heine_first`.
* `heine_second`.
* `heine_third`.
* `heine_nonterminating_sum`: DLMF 17.6.13 from the two endpoint series of the Jackson
  beta integral and the q-Chu–Vandermonde sum.
* `heine_mixed_base`: DLMF 17.6.14 in bases `q` and `q²`.
-/

public noncomputable section

open Complex Filter Finset Set MeasureTheory DLMF.QSeries
open scoped Real Topology

namespace DLMF.QHypergeometric

/-- The Jackson expression in Heine's integral, kept separate from its removable parameter values.
-/
@[expose]
def qHeineJacksonValue (q : ℝ) (a b c z : ℂ) : ℂ :=
  qGamma q c/(qGamma q b*qGamma q (c-b))*
    jacksonIntegral q 1 (fun t =>
        t^(b-1)*qPochhammerOrder (t*q) q (c-b-1)/qPochhammerOrder (z*t) q a)

/-- The defining formula of `qHeineJacksonValue`. -/
theorem qHeineJacksonValue_def (q : ℝ) (a b c z : ℂ) :
    qHeineJacksonValue q a b c z = qGamma q c/(qGamma q b*qGamma q (c-b))*
        jacksonIntegral q 1 (fun t =>
            t^(b-1)*qPochhammerOrder (t*q) q (c-b-1)/qPochhammerOrder (z*t) q a) := rfl

/-- The integrand in the Mellin–Barnes representation of two-phi-one. -/
@[expose]
def qHeineBarnesKernel (a b c q z s : ℂ) : ℂ :=
  qPochhammerListInf [q^(1+s),c*q^s] q/qPochhammerListInf [a*q^s,b*q^s] q*
    π*(-z)^s/Complex.sin (π*s)

/-- The defining formula of `qHeineBarnesKernel`. -/
theorem qHeineBarnesKernel_def (a b c q z s : ℂ) :
    qHeineBarnesKernel a b c q z s =
      qPochhammerListInf [q^(1+s),c*q^s] q/qPochhammerListInf [a*q^s,b*q^s] q*
          π*(-z)^s/Complex.sin (π*s) := rfl

/-- The denominator-pole set on the logarithmic q-plane in the Barnes representation. -/
@[expose]
def qHeineBarnesLeft (a b q : ℂ) : Set ℂ :=
  {s | qPochhammerListInf [a*q^s,b*q^s] q=0}

/-- The defining formula of `qHeineBarnesLeft`. -/
theorem qHeineBarnesLeft_def (a b q : ℂ) :
    qHeineBarnesLeft a b q = {s | qPochhammerListInf [a*q^s,b*q^s] q=0} := rfl

/-- The nonnegative-integer poles belonging to the right side of the Barnes contour. -/
@[expose]
def qHeineBarnesRight : Set ℂ := Set.range (fun n : ℕ => (n:ℂ))

/-- The defining formula of `qHeineBarnesRight`. -/
theorem qHeineBarnesRight_def :
    qHeineBarnesRight = Set.range (fun n : ℕ => (n:ℂ)) := rfl

/-- `(x;q)_∞ (-x;q)_∞ = (x²;q²)_∞` for `|q| < 1`. -/
theorem qPochhammerInf_mul_qPochhammerInf_neg {x q : ℂ} (hq : ‖q‖<1) :
    qPochhammerInf x q*qPochhammerInf (-x) q = qPochhammerInf (x^2) (q^2) := by
  have hQ : ‖q^2‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine tendsto_nhds_unique ((tendsto_qPochhammer hq).mul (tendsto_qPochhammer hq)) ?_
  exact (tendsto_qPochhammer hQ).congr fun n => qPochhammer_squared x q n

/-- `(a;q)_∞ = (a;q²)_∞ (aq;q²)_∞` for `|q| < 1`. -/
theorem qPochhammerInf_split_sq {a q : ℂ} (hq : ‖q‖<1) :
    qPochhammerInf a q = qPochhammerInf a (q^2)*qPochhammerInf (a*q) (q^2) := by
  have hQ : ‖q^2‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1 : Tendsto (fun n : ℕ => qPochhammer a q (2*n)) atTop (𝓝 (qPochhammerInf a q)) :=
    (tendsto_qPochhammer hq).comp
      (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have h2 : Tendsto (fun n : ℕ => qPochhammer a q (2*n)) atTop
      (𝓝 (qPochhammerInf a (q^2)*qPochhammerInf (a*q) (q^2))) := by
    refine ((tendsto_qPochhammer hQ).mul (tendsto_qPochhammer hQ)).congr fun n => ?_
    simp [qPochhammer_even, qPochhammerList]
  exact tendsto_nhds_unique h1 h2

/-- `a ↦ (αa;q)_k` is entire. -/
private lemma differentiable_qPochhammer_mul (q α : ℂ) (k : ℕ) :
    Differentiable ℂ fun a : ℂ => qPochhammer (α*a) q k := by
  induction k with
  | zero => simp [qPochhammer_zero]
  | succ k ih =>
    simp only [qPochhammer_succ]
    exact ih.mul ((differentiable_const _).sub ((differentiable_const _).mul
      differentiable_id |>.mul (differentiable_const _)))

/-- The Bailey–Daum sum with the lower-parameter product cleared, including its zeros. -/
lemma tsum_baileyDaum_cleared {a b q : ℂ} (hq : ‖q‖ < 1) (hb : ‖q‖ < ‖b‖) :
    (∑' n : ℕ, qPochhammer a q n *
      (qPochhammer b q n / qPochhammer q q n * (-q / b) ^ n *
        qPochhammerInf (a * q / b * q ^ n) q)) =
      qPochhammerInf (-q) q * (qPochhammerInf (a * q) (q ^ 2) *
        qPochhammerInf (a * q ^ 2 / b ^ 2) (q ^ 2)) / qPochhammerInf (-q / b) q := by
  have hb0 : b≠0 := by rintro rfl; simp at hb; exact absurd hb (not_lt.mpr (norm_nonneg q))
  set r := -q/b with hr
  have hr1 : ‖r‖<1 := by
    rw [hr, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hb0)]; exact hb
  have hQ : ‖q^2‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hrI : qPochhammerInf r q≠0 := qPochhammerInf_ne_zero_of_norm_lt_one hr1 hq
  have hqb : ‖q/b‖<1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hb0)]; exact hb
  -- the cleared series and product, as functions of `a`
  set t : ℕ → ℂ := fun n => qPochhammer b q n/qPochhammer q q n*r^n
  set F : ℂ → ℂ := fun x => ∑' n, qPochhammer (1*x) q n*(t n*qPochhammerInf (x*(q/b*q^n)) q)
  set G : ℂ → ℂ := fun x => qPochhammerInf (-q) q*(qPochhammerInf (x*q) (q^2)*
    qPochhammerInf (x*q^2/b^2) (q^2))/qPochhammerInf r q
  have ht : Summable fun n => ‖t n‖ := by
    have hs := (summable_q_binomial_series (a := b) hq hr1).norm
    exact hs
  have hFd : Differentiable ℂ F := by
    intro x0
    set R := ‖x0‖+1
    have hd : DifferentiableOn ℂ F (Metric.ball 0 R) := by
      refine differentiableOn_tsum_of_summable_norm
        (u := fun n => Real.exp (R/(1-‖q‖))*(‖t n‖*Real.exp (R/(1-‖q‖))))
        ((ht.mul_right _).mul_left _) ?_ Metric.isOpen_ball ?_
      · intro n
        exact ((differentiable_qPochhammer_mul q 1 n).mul
          (((differentiable_qPochhammerInf_left hq).comp
          (differentiable_id.mul_const _)).const_mul _)).differentiableOn
      · intro n x hx
        have hxR : ‖x‖ ≤ R := by simpa using (Metric.mem_ball.mp hx).le
        rw [norm_mul, norm_mul]
        have h1 : ‖qPochhammer (1*x) q n‖ ≤ Real.exp (R/(1-‖q‖)) :=
          (norm_qPochhammer_le_exp hq n).trans (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by simpa using hxR) (by linarith [norm_nonneg q])))
        have h2 : ‖qPochhammerInf (x*(q/b*q^n)) q‖ ≤ Real.exp (R/(1-‖q‖)) := by
          refine (norm_qPochhammerInf_le_exp hq).trans (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right ?_ (by linarith [norm_nonneg q])))
          rw [norm_mul, norm_mul, norm_pow]
          calc ‖x‖*(‖q/b‖*‖q‖^n) ≤ ‖x‖*1 := by
                gcongr
                exact (mul_le_of_le_one_right (norm_nonneg _)
                  (pow_le_one₀ (norm_nonneg _) hq.le)).trans hqb.le
            _ ≤ R := by simpa using hxR
        gcongr
    exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  have hGd : Differentiable ℂ G := by
    have hP := differentiable_qPochhammerInf_left hQ
    exact ((((hP.comp (differentiable_id.mul_const _)).mul
      (hP.comp ((differentiable_id.mul_const _).div_const _))).const_mul _)).div_const _
  -- `F = (aq/b;q)_∞ · φ` wherever the lower parameter is regular
  have hFphi : ∀ x : ℂ, QDenominatorRegular [x*q/b] q →
      F x = qPochhammerInf (x*q/b) q*qPhi [x,b] [x*q/b] q r := by
    intro x hx
    rw [qPhi_eq_basicHypergeometric (by simp), basicHypergeometric, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul, t]
    have hxn := qPochhammer_ne_zero_of_qDenominatorRegular hq hx n
    have hqn := qPochhammer_self_ne_zero hq n
    rw [qPochhammerInf_mul_qPochhammer (a := x*q/b) hq n,
      show x*q/b*q^n = x*(q/b*q^n) by ring]
    field_simp
  -- the identity for `0 < |a| < 1`
  have key : ∀ x : ℂ, x ∈ Metric.ball (1/2 : ℂ) (1/2) → F x = G x := by
    intro x hx
    have hx0 : x≠0 := by rintro rfl; norm_num [Metric.mem_ball] at hx
    have hx1 : ‖x‖<1 := by
      have := norm_sub_norm_le x (1/2)
      rw [Metric.mem_ball, dist_eq_norm] at hx
      norm_num at this
      linarith
    have hxq : ‖x*q/b‖<1 := by
      rw [mul_div_assoc, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx1.le).trans_lt hqb
    have hreg : QDenominatorRegular [x*q/b] q := by
      intro y hy n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact fun h => one_sub_mul_pow_ne_zero_of_norm hxq hq n (by rw [h]; ring)
    rw [hFphi x hreg, qPhi_eq_basicHypergeometric (by simp), basicHypergeometric_swap,
      heine_transformation hq hr1 hx1 hx0 (fun k h => hreg _ (by simp) k h) (fun k h =>
        one_sub_mul_pow_ne_zero_of_norm (w := -q) (by simpa using hq) hq k
          (by rw [show -q = b*r by rw [hr]; field_simp, h]; ring))]
    rw [show b*r = -q by rw [hr]; field_simp, show x*q/b/x = q/b by field_simp]
    have hsum : basicHypergeometric [q/b, r] [-q] q x = qPochhammerInf (x*q^2/b^2) (q^2)/
        qPochhammerInf x (q^2) := by
      rw [show x*q^2/b^2 = (q/b)^2*x by ring, q_binomial_theorem hQ hx1]
      simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
      refine tsum_congr fun n => ?_
      rw [qPochhammer_squared, qPochhammer_squared, hr]
      ring_nf
    rw [hsum, qPochhammerInf_split_sq (a := x) hq]
    have h1 : qPochhammerInf x (q^2) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hx1 hQ
    have h2 : qPochhammerInf (x*q/b) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hxq hq
    simp only [G]
    field_simp
  have hev : F =ᶠ[𝓝 (1/2 : ℂ)] G := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0:ℝ)<1/2))]
      with x hx using key x hx
  have hFG := AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hFd.analyticAt x)
    (fun x _ => hGd.analyticAt x) hev
  have H := congrFun hFG a
  change (∑' n : ℕ, qPochhammer (1 * a) q n *
    (qPochhammer b q n / qPochhammer q q n * r ^ n *
      qPochhammerInf (a * (q / b * q ^ n)) q)) = G a at H
  simpa only [G, hr, one_mul, mul_div_assoc, mul_assoc] using H

/-- The Bailey–Daum q-Kummer sum `2φ1(a,b;aq/b;q,-q/b)` as a product of infinite q-shifted
factorials (DLMF 17.6.E5). -/
@[dlmf 17.6.E5]
theorem q_bailey_daum {a b q : ℂ} (hq : ‖q‖<1) (hb : ‖q‖<‖b‖)
    (hc : QDenominatorRegular [a*q/b] q) :
    qPhi [a,b] [a*q/b] q (-q/b)=qPochhammerInf (-q) q*
      qPochhammerListInf [a*q,a*q^2/b^2] (q^2)/qPochhammerListInf [-q/b,a*q/b] q := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (norm_nonneg q).not_gt (by simpa using hb)
  have hz : ‖-q / b‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hb0)]
    exact hb
  have hD : qPochhammerInf (a * q / b) q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun n h => hc _ (by simp) n (sub_eq_zero.mp h).symm
  have hZ : qPochhammerInf (-q / b) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hz hq
  have hcleared := tsum_baileyDaum_cleared (a := a) hq hb
  have hleft : (∑' n : ℕ, qPochhammer a q n *
      (qPochhammer b q n / qPochhammer q q n * (-q / b) ^ n *
        qPochhammerInf (a * q / b * q ^ n) q)) =
      qPochhammerInf (a * q / b) q * qPhi [a, b] [a * q / b] q (-q / b) := by
    rw [qPhi_eq_basicHypergeometric (by simp), basicHypergeometric, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hA := qPochhammer_ne_zero_of_qDenominatorRegular hq hc n
    have hQ := qPochhammer_self_ne_zero hq n
    rw [qPochhammerInf_mul_qPochhammer (a := a * q / b) hq n]
    field_simp
    rw [show q * a / b = a * q / b by ring, mul_div_cancel_right₀ _ hA]
  rw [hleft] at hcleared
  simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  field_simp [hZ] at hcleared ⊢
  linear_combination hcleared

/-- Heine's first transformation of `2φ1(a,b;c;q,z)` into a multiple of `2φ1(c/b,z;az;q,b)` (DLMF
17.6.E6). -/
@[dlmf 17.6.E6]
theorem heine_first {a b c q z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1) (hb : ‖b‖<1) (hb0 : b≠0)
    (hc : QDenominatorRegular [c,a*z] q) :
    qPhi [a,b] [c] q z=qPochhammerListInf [b,a*z] q/qPochhammerListInf [c,z] q*
      qPhi [c/b,z] [a*z] q b := by
  rw [qPhi_eq_basicHypergeometric (by simp),qPhi_eq_basicHypergeometric (by simp)]
  simpa [qPochhammerListInf] using DLMF.QSeries.heine_transformation hq hz hb hb0
    (hc c (by simp)) (hc (a*z) (by simp))


/-- `(q;q)_∞ ≠ 0` for `|q| < 1`. -/
private lemma qPochhammerInf_self_ne_zero' {q : ℂ} (hq : ‖q‖<1) : qPochhammerInf q q≠0 :=
  qPochhammerInf_ne_zero hq fun n => by
    simpa [pow_succ, mul_comm] using qPochhammerInf_pow_succ_ne_zero hq n

/-- Absolute convergence of `₂φ₁`-type terms with a regular lower parameter. -/
private lemma summable_norm_twoOne {α β γ q w : ℂ} (hq : ‖q‖<1) (hγ : qPochhammerInf γ q≠0)
    (hw : ‖w‖<1) :
    Summable fun k : ℕ => ‖qPochhammer α q k*qPochhammer β q k/
      (qPochhammer γ q k*qPochhammer q q k)*w^k‖ := by
  obtain ⟨C1,hC1⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq hγ
  obtain ⟨C2,hC2⟩ := RamanujanPsi.exists_norm_inv_qPochhammer_le hq
    (qPochhammerInf_self_ne_zero' hq)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left
      (Real.exp (‖α‖/(1-‖q‖))*Real.exp (‖β‖/(1-‖q‖))*C1*C2))
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp (w := α) hq k
  have h2 := norm_qPochhammer_le_exp (w := β) hq k
  have h3 := hC1 k
  have h4 := hC2 k
  have h0 : 0 ≤ C1 := (norm_nonneg _).trans h3
  rw [show ‖qPochhammer α q k‖*‖qPochhammer β q k‖*(‖(qPochhammer γ q k)⁻¹‖*
      ‖(qPochhammer q q k)⁻¹‖)*‖w‖^k = ‖qPochhammer α q k‖*‖qPochhammer β q k‖*
      ‖(qPochhammer γ q k)⁻¹‖*‖(qPochhammer q q k)⁻¹‖*‖w‖^k by ring]
  gcongr

/-- Heine's third transformation, proved by the `q`-binomial theorem, a Cauchy product and the
`q`-Pfaff–Saalschütz sum. -/
private theorem heine_third_of_ne_zero {a b c q z : ℂ} (ha : a≠0) (hb : b≠0) (hq : ‖q‖<1)
    (hz : ‖z‖<1)
    (hc0 : c≠0) (habz : ‖a*b*z‖<‖c‖) (hc : QDenominatorRegular [c] q) :
    qPhi [a,b] [c] q z=qPochhammerInf (a*b*z/c) q/qPochhammerInf z q*
      qPhi [c/a,c/b] [c] q (a*b*z/c) := by
  set x := a*b/c with hx
  have hw : ‖x*z‖<1 := by
    rw [hx, div_mul_eq_mul_div, norm_div, div_lt_one (norm_pos_iff.mpr hc0)]; exact habz
  have hcn : ∀ n, qPochhammer c q n≠0 := qPochhammer_ne_zero_of_qDenominatorRegular hq hc
  have hcI : qPochhammerInf c q≠0 :=
    qPochhammerInf_ne_zero hq fun n h => hc c (by simp) n (sub_eq_zero.mp h).symm
  rw [qPhi_eq_basicHypergeometric (by simp), qPhi_eq_basicHypergeometric (by simp)]
  simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  rw [show a*b*z/c = x*z by rw [hx]; ring, q_binomial_theorem hq hz]
  have hf := summable_norm_twoOne (α := c/a) (β := c/b) hq hcI hw
  have hg : Summable fun m : ℕ => ‖qPochhammer x q m/qPochhammer q q m*z^m‖ := by
    have := summable_norm_twoOne (α := x) (β := 0) (γ := 0) hq (by simp) hz
    refine this.congr fun m => ?_
    simp [qPochhammer_zero_param]
  rw [mul_comm, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  refine tsum_congr fun n => ?_
  have hS := sum_saalschutz_div q x (c/a) (c/b) n (fun m _ => qPochhammer_self_ne_zero hq m)
    (by rw [show x*(c/a)*(c/b) = c by rw [hx]; field_simp]; exact hcn n)
  rw [show x*(c/a)*(c/b) = c by rw [hx]; field_simp, show x*(c/a) = b by rw [hx]; field_simp,
    show x*(c/b) = a by rw [hx]; field_simp] at hS
  have hS' := congrArg (· * z^n) hS
  rw [show qPochhammer a q n*qPochhammer b q n/(qPochhammer c q n*qPochhammer q q n)*z^n =
    qPochhammer b q n*qPochhammer a q n/(qPochhammer q q n*qPochhammer c q n)*z^n by ring,
    ← hS', sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  have hz' : z^n = z^m*z^(n-m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  rw [hz', mul_pow]
  have := hcn m
  have := qPochhammer_self_ne_zero hq m
  have := qPochhammer_self_ne_zero hq (n-m)
  field_simp


/-- A series `∑ (αa;q)_k t_k` with absolutely summable `t` is entire in `a`. -/
private lemma differentiable_tsum_qPochhammer_mul {q α : ℂ} (hq : ‖q‖<1) {t : ℕ → ℂ}
    (ht : Summable fun k => ‖t k‖) :
    Differentiable ℂ fun a => ∑' k, qPochhammer (α*a) q k*t k := by
  intro a0
  set R := ‖a0‖+1
  have hd : DifferentiableOn ℂ (fun a => ∑' k, qPochhammer (α*a) q k*t k) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k => Real.exp (‖α‖*R/(1-‖q‖))*‖t k‖) (ht.mul_left _) ?_ Metric.isOpen_ball ?_
    · exact fun k => ((differentiable_qPochhammer_mul q α k).mul_const _).differentiableOn
    · intro k a ha
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_qPochhammer_le_exp hq k).trans ?_) (norm_nonneg _)
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by linarith [norm_nonneg q]))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using (Metric.mem_ball.mp ha).le) (norm_nonneg _)
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

/-- Symmetry of `₂φ₁` in its upper parameters. -/
private lemma qPhi_two_one_swap (a b c q z : ℂ) : qPhi [a,b] [c] q z=qPhi [b,a] [c] q z := by
  rw [qPhi_eq_basicHypergeometric (by simp), qPhi_eq_basicHypergeometric (by simp),
      basicHypergeometric_swap]

/-- Heine's second transformation of `2φ1(a,b;c;q,z)` into a multiple of `2φ1(abz/c,b;bz;q,c/b)`
(DLMF 17.6.E7). -/
@[dlmf 17.6.E7]
theorem heine_second {a b c q z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1) (hc0 : c≠0) (hcb : ‖c‖<‖b‖)
    (hc : QDenominatorRegular [c,b*z] q) :
    qPhi [a,b] [c] q z=qPochhammerListInf [c/b,b*z] q/qPochhammerListInf [c,z] q*
      qPhi [a*b*z/c,b] [b*z] q (c/b) := by
  have hb0 : b≠0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
  have hcb' : ‖c/b‖<1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hb0)]; exact hcb
  have hcI : qPochhammerInf c q≠0 :=
    qPochhammerInf_ne_zero hq fun n h => hc c (by simp) n (sub_eq_zero.mp h).symm
  have hbzI : qPochhammerInf (b*z) q≠0 :=
    qPochhammerInf_ne_zero hq fun n h => hc (b*z) (by simp) n (sub_eq_zero.mp h).symm
  have hcbI : qPochhammerInf (c/b) q≠0 := qPochhammerInf_ne_zero_of_norm_lt_one hcb' hq
  have hzI : qPochhammerInf z q≠0 := qPochhammerInf_ne_zero_of_norm_lt_one hz hq
  by_cases hz0 : z=0
  · subst hz0
    rw [qPhi_eq_basicHypergeometric (by simp), qPhi_eq_basicHypergeometric (by simp)]
    simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one,
      qPochhammerListInf, mul_zero, zero_div, qPochhammer_zero_param]
    have h0 : ∑' n : ℕ, qPochhammer a q n*qPochhammer b q n/(qPochhammer c q n*qPochhammer q q n)*
        (0:ℂ)^n = 1 := by
      rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp [qPochhammer_zero]
    have h1 := q_binomial_theorem (a := b) hq hcb'
    rw [show b*(c/b) = c by field_simp] at h1
    rw [h0]
    simp only [one_mul]
    rw [← h1, qPochhammerInf_zero]
    field_simp
  -- analytic continuation in `a`
  have hbz0 : b*z≠0 := mul_ne_zero hb0 hz0
  set R := ‖c‖/‖b*z‖
  have hR0 : 0<R := div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hbz0)
  set t1 : ℕ → ℂ := fun k => qPochhammer b q k/(qPochhammer c q k*qPochhammer q q k)*z^k
  set t2 : ℕ → ℂ := fun k => qPochhammer b q k/(qPochhammer (b*z) q k*qPochhammer q q k)*(c/b)^k
  have ht1 : Summable fun k => ‖t1 k‖ :=
    (summable_norm_twoOne (α := 0) (β := b) hq hcI hz).congr fun k => by
      simp [t1, qPochhammer_zero_param]
  have ht2 : Summable fun k => ‖t2 k‖ :=
    (summable_norm_twoOne (α := 0) (β := b) hq hbzI hcb').congr fun k => by
      simp [t2, qPochhammer_zero_param]
  set K := qPochhammerListInf [c/b,b*z] q/qPochhammerListInf [c,z] q
  have hF : ∀ a : ℂ, qPhi [a,b] [c] q z = ∑' k, qPochhammer (1*a) q k*t1 k := by
    intro a
    rw [qPhi_eq_basicHypergeometric (by simp)]
    simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one,
      one_mul, t1]
    exact tsum_congr fun k => by ring
  have hG : ∀ a : ℂ, K*qPhi [a*b*z/c,b] [b*z] q (c/b) =
      K*∑' k, qPochhammer ((b*z/c)*a) q k*t2 k := by
    intro a
    rw [qPhi_eq_basicHypergeometric (by simp)]
    simp only [basicHypergeometric, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, t2]
    congr 1
    exact tsum_congr fun k => by rw [show b*z/c*a = a*b*z/c by ring]; ring
  have dF := differentiable_tsum_qPochhammer_mul (α := 1) hq ht1
  have dG := (differentiable_tsum_qPochhammer_mul (α := b*z/c) hq ht2).const_mul K
  set a0 : ℂ := ((R/2 : ℝ) : ℂ)
  have key : ∀ a : ℂ, a ∈ Metric.ball a0 (R/2) →
      qPhi [a,b] [c] q z = K*qPhi [a*b*z/c,b] [b*z] q (c/b) := by
    intro a ha
    have ha0 : a≠0 := by
      rintro rfl
      simp [a0, Metric.mem_ball, abs_of_pos hR0] at ha
    have haR : ‖a‖<R := by
      have h1 := norm_sub_norm_le a a0
      have h2 : ‖a0‖ = R/2 := by simp [a0, abs_of_pos hR0]
      rw [Metric.mem_ball, dist_eq_norm] at ha
      linarith
    have habz : ‖a*b*z‖<‖c‖ := by
      rw [mul_assoc, norm_mul]
      have := (lt_div_iff₀ (norm_pos_iff.mpr hbz0)).mp haR
      exact this
    have habz' : ‖a*b*z/c‖<1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hc0)]; exact habz
    have habz0 : a*b*z/c≠0 := by simp [ha0, hb0, hz0, hc0]
    rw [heine_third_of_ne_zero ha0 hb0 hq hz hc0 habz (fun x hx => hc x (by simp_all))]
    rw [qPhi_two_one_swap (a*b*z/c) b, heine_first hq hcb' habz' habz0 (by
      intro x hx n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hc (b*z) (by simp) n
      · rw [show b*(c/b) = c by field_simp]; exact hc c (by simp) n)]
    rw [show b*z/(a*b*z/c) = c/a by field_simp, show b*(c/b) = c by field_simp]
    simp only [K, qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    field_simp
  have hev : (fun a => qPhi [a,b] [c] q z) =ᶠ[𝓝 a0]
      (fun a => K*qPhi [a*b*z/c,b] [b*z] q (c/b)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0<R/2))]
      with a ha using key a ha
  have hev' : (fun a => ∑' k, qPochhammer (1*a) q k*t1 k) =ᶠ[𝓝 a0]
      (fun a => K*∑' k, qPochhammer ((b*z/c)*a) q k*t2 k) := by
    filter_upwards [hev] with a ha
    rw [← hF, ha, hG]
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => dF.analyticAt x)
    (fun x _ => dG.analyticAt x) hev'
  rw [hF, congrFun this a, ← hG]

/-- Heine's third transformation: `2φ1(a,b;c;q,z) = (abz/c;q)_∞/(z;q)_∞ 2φ1(c/a,c/b;c;q,abz/c)`
(DLMF 17.6.E8). -/
@[dlmf 17.6.E8]
theorem heine_third {a b c q z : ℂ} (ha : a≠0) (hb : b≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hc0 : c≠0) (habz : ‖a*b*z‖<‖c‖) (hc : QDenominatorRegular [c] q) :
    qPhi [a,b] [c] q z=qPochhammerInf (a*b*z/c) q/qPochhammerInf z q*
      qPhi [c/a,c/b] [c] q (a*b*z/c) :=
  heine_third_of_ne_zero ha hb hq hz hc0 habz hc

/-- Fine's second expansion: `(1-z) 2φ1(q,aq;bq;q,z)` as a series in `(b/a;q)_n (-az)^n
q^(n(n+1)/2)` (DLMF 17.6.E10). -/
@[dlmf 17.6.E10]
theorem heine_fine_expansion_second {a b q z : ℂ} (ha : a≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [b*q] q) :
    (1-z)*qPhi [q,a*q] [b*q] q z=
      ∑' n : ℕ, qPochhammer (b/a) q n*(-a*z)^n*q^((n*(n+1))/2)/qPochhammerList [b*q,z*q] q n := by
  by_cases hq0 : q = 0
  · subst hq0
    have hL : qPhi [0,a*0] [b*0] 0 z = (1-z)⁻¹ := by
      rw [← tsum_geometric_of_norm_lt_one hz]
      refine tsum_congr fun n => ?_
      simp [qPhiTerm, qPochhammerList, qPhiExponent, qPochhammer_zero_param]
    rw [hL, mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one hz)]
    rw [tsum_eq_single 0]
    · simp [qPochhammerList]
    · intro n hn
      have : n*(n+1)/2 ≠ 0 := by
        have : 2 ≤ n*(n+1) := by nlinarith [Nat.pos_of_ne_zero hn]
        omega
      simp [zero_pow this]
  have hqz : ‖q*z‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg z]
  have hden : QDenominatorRegular [b*q, q*z, z] q := by
    intro x hx n
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hd _ (by simp) n
    · intro h
      have := norm_mul_pow_lt_one hqz hq n
      rw [h] at this; simp at this
    · intro h
      have := norm_mul_pow_lt_one hz hq n
      rw [h] at this; simp at this
  have h := two_phi_one_eq_two_phi_two' q (a*q) (b*q) q z hq (by simp [ha, hq0]) hden hz
  rw [h]
  have hzq : qProductRatioInf [z*q] [z] q = (1-z)⁻¹ := by
    have h1 := qPochhammerInf_shift (a := z) hq
    have h2 : qPochhammerInf (z*q) q ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one (by rwa [mul_comm]) hq
    have h3 : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
    simp only [qProductRatioInf, qPochhammerListInf, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [h1]; field_simp
  rw [hzq, ← mul_assoc, mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one hz), one_mul]
  unfold qPhi
  refine tsum_congr fun n => ?_
  have hqq := qPochhammer_self_ne_zero hq n
  simp only [qPhiTerm, qPochhammerList, qPhiExponent, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
  rw [show b*q/(a*q) = b/a by field_simp, show q*z = z*q by ring]
  norm_num
  have hexp : q ^ TripleProduct.tri (n:ℤ) * q^n = q^((n*(n+1))/2) := by
    rw [← zpow_natCast q n, ← zpow_natCast q (n*(n+1)/2), ← zpow_add₀ hq0]
    congr 1
    simp only [TripleProduct.tri]
    rw [Int.natCast_div]
    push_cast
    rw [show (n:ℤ)*(n+1) = n*(n-1) + n*2 by ring, Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [← hexp]
  field_simp
  ring

/-- Fine's third expansion of `(1-z)/(1-b) 2φ1(q,aq;bq;q,z)` (DLMF 17.6.E11). -/
@[dlmf 17.6.E11]
theorem heine_fine_expansion_third {a b q z : ℂ} (hb0 : b≠0) (hq : ‖q‖<1) (hz : ‖z‖<1) (hb : ‖b‖<1)
    (hd : QDenominatorRegular [b*q,a*q/b] q) :
    (1-z)/(1-b)*qPhi [q,a*q] [b*q] q z=
      (∑' n : ℕ, qPochhammer (a*q) q n*qPochhammer (a*z*q/b) q (2*n)*b^n/qPochhammerList
          [z*q, a*q/b] q n)-
      a*q*∑' n : ℕ, qPochhammer (a*q) q n*qPochhammer (a*z*q/b) q (2*n+1)*(b*q)^n/
        (qPochhammer (z*q) q n*qPochhammer (a*q/b) q (n+1)) := by
  by_cases hq0 : q = 0
  · subst q
    have hF : qPhi [0, a * 0] [b * 0] 0 z = (1 - z)⁻¹ := by
      rw [← tsum_geometric_of_norm_lt_one hz]
      refine tsum_congr fun n => ?_
      simp [qPhiTerm, qPhiExponent, qPochhammerList, qPochhammer_zero_param]
    rw [hF]
    simp only [mul_zero, zero_div, qPochhammer_zero_param, qPochhammerList,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      div_one, zero_mul, sub_zero]
    rw [tsum_geometric_of_norm_lt_one hb]
    field_simp [one_sub_ne_zero_of_norm_lt_one hz, one_sub_ne_zero_of_norm_lt_one hb]
  have hB : QDenominatorRegular [b * q] q := by
    intro x hx n
    exact hd x (by simp only [List.mem_singleton] at hx; simp [hx]) n
  have hA : QDenominatorRegular [a * q / b] q := by
    intro x hx n
    exact hd x (by simp only [List.mem_singleton] at hx; simp [hx]) n
  have H := RogersFine.OddEvenExpansion.expansion (a := a) hb0 hq0 hq hz hb hB hA
  simpa only [RogersFine.series, RogersFine.OddEvenExpansion.weight,
    qPochhammerList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    add_zero, pow_zero, pow_one, mul_one] using H

/-- Fine's fourth expansion of `(1-z) 2φ1(q,aq;bq;q,z)` as a well-poised type series (DLMF
17.6.E12). -/
@[dlmf 17.6.E12]
theorem heine_fine_expansion_fourth {a b q z : ℂ} (hb0 : b≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (hd : QDenominatorRegular [b*q] q) :
    (1-z)*qPhi [q,a*q] [b*q] q z=∑' n : ℕ,
      qPochhammerList [a*q,a*z*q/b] q n/qPochhammerList [b*q,z*q] q n*
        (1-a*z*q^(2*n+1))*(b*z)^n*q^(n*n) := by
  by_cases hq0 : q = 0
  · subst q
    have hF : qPhi [0, a * 0] [b * 0] 0 z = (1 - z)⁻¹ := by
      rw [← tsum_geometric_of_norm_lt_one hz]
      refine tsum_congr fun n => ?_
      simp [qPhiTerm, qPhiExponent, qPochhammerList, qPochhammer_zero_param]
    rw [hF, mul_inv_cancel₀ (one_sub_ne_zero_of_norm_lt_one hz), tsum_eq_single 0]
    · simp [qPochhammerList]
    · intro n hn
      simp [zero_pow (mul_ne_zero hn hn)]
  have H := RogersFine.hasSum_expansion (a := a) hb0 hq0 hq hz hd
  simp only [RogersFine.series] at H
  rw [← H.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [RogersFine.weight, qPochhammerList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  ring

/-- The endpoint series of a Jackson beta kernel is a product times a two-phi-one. -/
private lemma tsum_beta_endpoint {a b c q : ℂ} (hq : ‖q‖ < 1)
    (ha : qPochhammerInf a q ≠ 0) (hb : qPochhammerInf b q ≠ 0)
    (hc : qPochhammerInf c q ≠ 0) :
    (∑' n : ℕ, qPochhammerInf (c * q ^ n) q * qPochhammerInf (q * q ^ n) q /
      (qPochhammerInf (a * q ^ n) q * qPochhammerInf (b * q ^ n) q) * q ^ n) =
      qPochhammerInf c q * qPochhammerInf q q /
        (qPochhammerInf a q * qPochhammerInf b q) * qPhi [a, b] [c] q q := by
  have hsplit {w : ℂ} (hw : qPochhammerInf w q ≠ 0) (n : ℕ) :
      qPochhammerInf (w * q ^ n) q = qPochhammerInf w q / qPochhammer w q n := by
    have e := qPochhammerInf_mul_qPochhammer hq (a := w) n
    have hfin : qPochhammer w q n ≠ 0 := fun h => hw (by rw [e, h, zero_mul])
    apply eq_div_of_mul_eq hfin
    rw [mul_comm]
    exact e.symm
  simp only [qPhi, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hsplit ha, hsplit hb, hsplit hc, hsplit (qPochhammerInf_ne_zero_of_norm_lt_one hq hq),
    qPhiTerm_two_one]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The product in the nonterminating sum reduces to q-Chu–Vandermonde when an upper
parameter is a terminating power. -/
private lemma heine_product_of_terminating {a b c q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hc0 : c ≠ 0) (hC : QDenominatorRegular [c] q) (ha : qPochhammerInf a q = 0)
    (hA : qPochhammerInf (a * q / c) q ≠ 0) (hB : qPochhammerInf (b * q / c) q ≠ 0) :
    qPhi [a, b] [c] q q =
      qPochhammerInf (q / c) q * qPochhammerInf (a * b * q / c) q /
        (qPochhammerInf (a * q / c) q * qPochhammerInf (b * q / c) q) := by
  obtain ⟨n, hn⟩ := (qPochhammerInf_eq_zero_iff hq).mp ha
  have ha0 : a = (q ^ n)⁻¹ := eq_inv_of_mul_eq_one_left hn
  have haz : a = q ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, ha0]
  let y := q / c
  have hy : y ≠ 0 := div_ne_zero hq0 hc0
  have hz (w : ℂ) : qPochhammerInf (a * w) q =
      qPochhammer (a * w) q n * qPochhammerInf w q := by
    rw [qPochhammerInf_mul_qPochhammer hq (a := a * w) n,
      show a * w * q ^ n = w by rw [mul_right_comm, hn, one_mul]]
  have e1 : b * q / c = b * y := by rw [mul_div_assoc]
  have e2 : a * q / c = a * y := by rw [mul_div_assoc]
  have e3 : a * b * q / c = a * (b * y) := by dsimp only [y]; ring
  rw [e2] at hA
  rw [e1] at hB
  have hyInf : qPochhammerInf y q ≠ 0 := fun h => hA (by simp [hz, h])
  have hfinite (w : ℂ) :
      qPochhammer (a * (w * y)) q n * q ^ (n + 1).choose 2 =
        (-y) ^ n * ∏ j ∈ range n, (w - c * q ^ j) := by
    rw [ha0, inv_mul_eq_div, qPochhammer_div_pow_mul_pow_choose q _ hq0]
    rw [show (-y) ^ n = ∏ _j ∈ range n, -y by rw [prod_const, card_range],
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [y, pow_succ]
    field_simp
    ring
  have hfiniteC : qPochhammer (a * y) q n * q ^ (n + 1).choose 2 =
      (-y) ^ n * qPochhammer c q n := by
    simpa only [one_mul, qPochhammer_eq_prod] using hfinite 1
  have hCn : qPochhammer c q n ≠ 0 := qPochhammer_ne_zero_of_factors hq
    (fun j => sub_ne_zero.mpr (Ne.symm (hC c (by simp) j))) n
  have hAfinite : qPochhammer (a * y) q n ≠ 0 := fun h => hA (by simp [hz, h])
  calc
    qPhi [a, b] [c] q q = (∏ j ∈ range n, (b - c * q ^ j)) / qPochhammer c q n := by
      rw [haz, qPhi_two_one_comm]
      apply q_chu_vandermonde_second hq0 hq
      simpa only [QDenominatorRegularThrough, qPochhammerList, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hCn
    _ = qPochhammer (a * (b * y)) q n / qPochhammer (a * y) q n := by
      rw [← mul_div_mul_right (qPochhammer (a * (b * y)) q n) (qPochhammer (a * y) q n)
          (pow_ne_zero ((n + 1).choose 2) hq0),
        hfinite b, hfiniteC, mul_div_mul_left _ _ (pow_ne_zero n (neg_ne_zero.mpr hy))]
    _ = _ := by
      rw [e1, e2, e3, hz y, hz (b * y)]
      change _ = qPochhammerInf y q *
        (qPochhammer (a * (b * y)) q n * qPochhammerInf (b * y) q) /
        (qPochhammer (a * y) q n * qPochhammerInf y q * qPochhammerInf (b * y) q)
      field_simp

/-- The nonterminating sum on the locus of regular upper shifted factorials. -/
private lemma heine_nonterminating_sum_of_inf_ne_zero {a b c q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hc0 : c ≠ 0) (hd : QDenominatorRegular [c,q^2/c,c/q,a*q/c,b*q/c] q)
    (ha : qPochhammerInf a q ≠ 0) (hb : qPochhammerInf b q ≠ 0) :
    qPhi [a,b] [c] q q + qPochhammerListInf [q/c,a,b] q /
      qPochhammerListInf [c/q,a*q/c,b*q/c] q * qPhi [a*q/c,b*q/c] [q^2/c] q q =
      qPochhammerListInf [q/c,a*b*q/c] q / qPochhammerListInf [a*q/c,b*q/c] q := by
  let y := q / c
  let A := a * y
  let B := b * y
  have hy : y ≠ 0 := div_ne_zero hq0 hc0
  have hyc : q / y = c := by dsimp only [y]; field_simp
  have hqY : q * y = q ^ 2 / c := by dsimp only [y]; ring
  have hYo : 1 / y = c / q := by dsimp only [y]; field_simp
  have hA : a * q / c = A := by simp only [A, y, mul_div_assoc]
  have hB : b * q / c = B := by simp only [B, y, mul_div_assoc]
  have hAB : a * b * q / c = A * b := by simp only [A, y]; ring
  have hv (w : ℂ) (hw : w ∈ [c, q ^ 2 / c, c / q, a * q / c, b * q / c]) :
      qPochhammerInf w q ≠ 0 := qPochhammerInf_ne_zero hq fun n =>
    sub_ne_zero.mpr (Ne.symm (hd _ hw n))
  have hC := hv c (by simp)
  have hCY := hv (q ^ 2 / c) (by simp)
  have hOy := hv (c / q) (by simp)
  have hPA : qPochhammerInf A q ≠ 0 := hA ▸ hv (a * q / c) (by simp)
  have hPB : qPochhammerInf B q ≠ 0 := hB ▸ hv (b * q / c) (by simp)
  have hn (w : ℂ) (hw : qPochhammerInf w q ≠ 0) (n : ℕ) : w * q ^ n ≠ 1 :=
    fun hn => hw ((qPochhammerInf_eq_zero_iff hq).mpr ⟨n, hn⟩)
  have hne : 1 - 1 / y ≠ 0 := by
    rw [hYo]
    exact sub_ne_zero.mpr (Ne.symm (by simpa using hn _ hOy 0))
  have hy1 : 1 - y ≠ 0 := by
    intro h
    exact hne (by rw [(sub_eq_zero.mp h).symm]; norm_num)
  have hR : QDenominatorRegular [A,b,-b*(-y)/1,-A*1/(-y)] q := by
    have hcA : -A * 1 / (-y) = a := by dsimp only [A]; field_simp
    simp only [neg_mul_neg, div_one, hcA]
    intro w hw n
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw :
      w = A ∨ w = b ∨ w = B ∨ w = a) with rfl | rfl | rfl | rfl
    · exact hn _ hPA n
    · exact hn _ hb n
    · exact hn _ hPB n
    · exact hn _ ha n
  have hI := (jacksonBeta_integral A b (-y) 1 q hq (neg_ne_zero.mpr hy) one_ne_zero
    (by simpa only [sub_eq_add_neg, add_comm] using hy1) hR).2.2
  have hKA (n : ℕ) :
      jacksonBetaKernel A b (-y) 1 q (q ^ n) =
        qPochhammerInf (c * q ^ n) q * qPochhammerInf (q * q ^ n) q /
          (qPochhammerInf (a * q ^ n) q * qPochhammerInf (b * q ^ n) q) := by
    simp only [jacksonBetaKernel, neg_mul, div_neg, neg_div, neg_neg, div_one]
    rw [show q * q ^ n / y = q / y * q ^ n by ring, hyc,
      show A * q ^ n / y = a * q ^ n by dsimp only [A]; field_simp]
  have hKB (n : ℕ) :
      jacksonBetaKernel A b (-y) 1 q (y * q ^ n) =
        qPochhammerInf (q * q ^ n) q * qPochhammerInf (q ^ 2 / c * q ^ n) q /
          (qPochhammerInf (A * q ^ n) q * qPochhammerInf (B * q ^ n) q) := by
    simp only [jacksonBetaKernel, neg_mul, div_neg, neg_div, neg_neg, div_one]
    rw [show q * (y * q ^ n) / y = q * q ^ n by field_simp,
      show q * (y * q ^ n) = (q * y) * q ^ n by ring, hqY,
      show A * (y * q ^ n) / y = A * q ^ n by field_simp,
      show b * (y * q ^ n) = B * q ^ n by dsimp only [B]; ring]
  have eP : -A / (-y) = a := by dsimp only [A]; field_simp
  have eY : -1 / (-y) = c / q := by rw [div_neg, neg_div, neg_neg, ← hYo]
  have eQ : qPochhammerInf (c / q) q =
      (1 - 1 / y) * qPochhammerInf c q := by
    rw [← hYo, qPochhammerInf_shift hq (a := 1 / y),
      show 1 / y * q = q / y by ring, hyc]
  have eZ : qPochhammerInf y q = (1 - y) * qPochhammerInf (q ^ 2 / c) q := by
    rw [qPochhammerInf_shift hq (a := y), mul_comm y q, hqY]
  simp only [jacksonBetween, jacksonIntegral, one_mul, neg_neg, hKA, hKB, mul_one,
    div_one, neg_mul_neg, eP, eY, ← sub_eq_add_neg, add_comm (-y) 1] at hI
  have heD := tsum_beta_endpoint hq ha hb hC
  have heC := tsum_beta_endpoint hq hPA hPB hCY
  simp only [mul_comm (qPochhammerInf (q ^ 2 / c * _) q)
    (qPochhammerInf (q * _) q)] at heC
  rw [heD, heC] at hI
  simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, hA, hB, hAB]
  change qPhi [a, b] [c] q q + qPochhammerInf y q * (qPochhammerInf a q *
    qPochhammerInf b q) / (qPochhammerInf (c / q) q * (qPochhammerInf A q *
    qPochhammerInf B q)) * qPhi [A, B] [q ^ 2 / c] q q = _
  rw [eQ, eZ] at hI ⊢
  have hqP := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq1 := one_sub_ne_zero_of_norm_lt_one hq
  have hym : y - 1 ≠ 0 := fun h => hy1 (by linear_combination -h)
  have hmy : -1 + y ≠ 0 := fun h => hy1 (by linear_combination -h)
  generalize qPochhammerInf a q = Pa at ha hI ⊢
  generalize qPochhammerInf b q = Pb at hb hI ⊢
  generalize qPochhammerInf A q = PA at hPA hI ⊢
  generalize qPochhammerInf B q = PB at hPB hI ⊢
  generalize qPochhammerInf c q = Pc at hC hI ⊢
  generalize qPochhammerInf q q = Pq at hqP hI ⊢
  generalize qPochhammerInf (q ^ 2 / c) q = Py at hI ⊢
  generalize qPochhammerInf (A * b) q = Pab at hI ⊢
  generalize qPhi [a, b] [c] q q = F at hI ⊢
  generalize qPhi [A, B] [q ^ 2 / c] q q = G at hI ⊢
  linear_combination (norm := (field_simp [hym, hmy]; ring))
    (Pa * Pb / ((1 - q) * Pq * Pc)) * hI

/-- A nonterminating summation combining two `2φ1` series at argument `q` into infinite products
(DLMF 17.6.E13). -/
@[dlmf 17.6.E13]
theorem heine_nonterminating_sum {a b c q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hc0 : c≠0)
    (hd : QDenominatorRegular [c,q^2/c,c/q,a*q/c,b*q/c] q) :
    qPhi [a,b] [c] q q+qPochhammerListInf [q/c,a,b] q/qPochhammerListInf [c/q,a*q/c,b*q/c] q*
      qPhi [a*q/c, b*q/c] [q^2/c] q q=qPochhammerListInf [q/c, a*b*q/c] q/qPochhammerListInf
          [a*q/c, b*q/c] q := by
  have hC : QDenominatorRegular [c] q := fun w hw n => hd w (by simp_all) n
  have hD (w : ℂ) (hw : w ∈ [c,q^2/c,c/q,a*q/c,b*q/c]) : qPochhammerInf w q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun n => sub_ne_zero.mpr (Ne.symm (hd _ hw n))
  by_cases ha : qPochhammerInf a q = 0
  · simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ha, zero_mul, mul_zero, zero_div, add_zero]
    exact heine_product_of_terminating hq0 hq hc0 hC ha
      (hD _ (by simp)) (hD _ (by simp))
  by_cases hb : qPochhammerInf b q = 0
  · simp only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hb, zero_mul, mul_zero, zero_div, add_zero]
    rw [qPhi_two_one_comm, mul_comm a b, mul_comm (qPochhammerInf (a * q / c) q)]
    exact heine_product_of_terminating hq0 hq hc0 hC hb
      (hD _ (by simp)) (hD _ (by simp))
  exact heine_nonterminating_sum_of_inf_ne_zero hq0 hq hc0 hd ha hb

/-- A mixed-base transformation between a series in bases `q` and `q²` and a `2φ1` in base `q²`
(DLMF 17.6.E14). -/
@[dlmf 17.6.E14]
theorem heine_mixed_base {a b q z : ℂ} (hq : ‖q‖<1)
    (hd : QDenominatorRegular [a*z*b,b*z] (q^2))
    (hD : qPochhammerListInf [z,a*z*b] (q^2)≠0)
    (hL : Summable (fun n : ℕ => qPochhammer a q n*qPochhammer b (q^2) n*z^n/
      (qPochhammer q q n*qPochhammer (a*z*b) (q^2) n)))
    (hR : Summable (qPhiTerm [a,b] [b*z] (q^2) (z*q))) :
    (∑' n : ℕ, qPochhammer a q n*qPochhammer b (q^2) n*z^n/
      (qPochhammer q q n*qPochhammer (a*z*b) (q^2) n))=
      qPochhammerListInf [a*z, b*z] (q^2)/qPochhammerListInf [z, a*z*b] (q^2)*qPhi [a, b] [b*z]
          (q^2) (z*q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_pow q 2 ▸ pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hZ : qPochhammerInf z (q ^ 2) ≠ 0 := fun h => hD (by simp [qPochhammerListInf, h])
  have hv (w : ℂ) (hw : w ∈ [a * z * b, b * z]) : qPochhammerInf w (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero hQ fun n => sub_ne_zero.mpr (Ne.symm (hd _ hw n))
  have he (n : ℕ) :
      qPhiTerm [a,b] [b*z] (q^2) (z*q) n =
        qPochhammer a (q ^ 2) n * qPochhammer b (q ^ 2) n * (z * q) ^ n /
          (qPochhammer (q ^ 2) (q ^ 2) n * qPochhammer (b * z) (q ^ 2) n) := by
    rw [qPhiTerm_two_one, div_mul_eq_mul_div, mul_comm (qPochhammer (b * z) (q ^ 2) n)]
  simpa only [qPochhammerListInf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, qPhi, he] using MixedBaseHeine.tsum_eq_mul_tsum hq hZ
      (hv _ (by simp)) (hv _ (by simp)) hL (hR.congr he)

/-- The first three-term connection formula for `2φ1(a,b;c;q,z)` (DLMF 17.6.E15). -/
@[dlmf 17.6.E15]
theorem heine_connection_first {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (habcz : a*b*c*z≠0) (hbc : ‖b*q‖<‖c‖)
    (hd : QDenominatorRegular [c,c*q/(a*z),q^2/c,a*z/c,q/a,c/q,b*q/c] q) :
    qPhi [a,b] [c] q z=qPochhammerListInf [a*b*z/c,q/c] q/qPochhammerListInf [a*z/c,q/a] q*
      qPhi [c/a,c*q/(a*b*z)] [c*q/(a*z)] q (b*q/c)-
      qPochhammerListInf [b,q/c,c/a,a*z/q,q^2/(a*z)] q/
        qPochhammerListInf [c/q,b*q/c,q/a,a*z/c,c*q/(a*z)] q*qPhi [a*q/c,b*q/c] [q^2/c] q z := by
  sorry

/-- The second three-term connection formula for `2φ1(a,b;c;q,z)`, in terms of `z ↦ cq/(abz)`
(DLMF 17.6.E16). -/
@[dlmf 17.6.E16]
theorem heine_connection_second {a b c q z : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (hz : ‖z‖<1)
    (habcz : a*b*c*z≠0) (harg : ‖c*q‖<‖a*b*z‖)
    (hd : QDenominatorRegular [c,a*q/b,b*q/a,b/a,a/b,z,q/z] q) :
    qPhi [a,b] [c] q z=qPochhammerListInf [b,c/a,a*z,q/(a*z)] q/qPochhammerListInf [c,b/a,z,q/z] q*
      qPhi [a,a*q/c] [a*q/b] q (c*q/(a*b*z))+
      qPochhammerListInf [a,c/b,b*z,q/(b*z)] q/qPochhammerListInf [c,a/b,z,q/z] q*
      qPhi [b,b*q/c] [b*q/a] q (c*q/(a*b*z)) := by
  sorry

end DLMF.QHypergeometric
