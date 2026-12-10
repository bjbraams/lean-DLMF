/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Appell.Basic.EulerBranches
public import DLMF.GeneralizedHypergeometric.Appell.Basic.Series
public import DLMF.Hypergeometric.Basic.AppellF4
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import DLMF.GeneralizedHypergeometric.Appell.SeriesAndDifferentialEquations
import DLMF.GeneralizedHypergeometric.AppellContinuation
import DLMF.GeneralizedHypergeometric.Appell.Series
import DLMF.GeneralizedHypergeometric.Appell.BurchnallChaundy
import DLMF.GeneralizedHypergeometric.Appell.EulerF4
import DLMFMathlib.Analysis.Integral.WeightedSeries
import DLMF.GeneralizedHypergeometric.Appell.TriangleDirichlet
import DLMF.GeneralizedHypergeometric.Appell.ComposedF4
import DLMF.GeneralizedHypergeometric.GHATools
import DLMF.Hypergeometric.AppellF4
import DLMF.Hypergeometric.Continuation
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.Basic.GaussEquation
import DLMF.Hypergeometric.Basic.GaussSeries
import Mathlib.RingTheory.Finiteness.Prod
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv
import DLMF.GeneralizedHypergeometric.Appell.EulerIntegrability

/-!
# Euler integrals for Appell functions (DLMF §§16.15–16.16)

Analyticity of the Euler integral of `F₄` and its agreement with the double series as a germ at
the origin, and the reductions and transformations that follow from the Euler integrals. The
Euler integrals of `F₁`, `F₂`, `F₃` and the integrability for `F₄` live in
`DLMF.GeneralizedHypergeometric.Appell.EulerIntegrability`.

## Main results

* `appellF4_euler_analytic`, `appellF4_euler_germ`: the Euler integral of `F₄`, DLMF 16.15.4.
* `appellF2_reduction_gauss`, `appellF3_reduction_appellF1`, `appellF4_reduction_appellF1`:
  reductions, DLMF 16.16.2, 16.16.4, 16.16.5_5.
* `appellF4_product_germ`, `appellF4_burchnall_chaundy`: DLMF 16.16.6–16.16.7.
* `appellF1_pfaff_first`, `appellF2_pfaff`: Pfaff transformations, DLMF 16.16.8–16.16.9.
* `appellF4_infinity_connection`, `appellF4_infinity_resonance_limits`: the connection formula at
  infinity, DLMF 16.16.10, as a continued branch.

## Implementation notes

The simplex integral of `F₃` uses Dirichlet's integral on the triangle
(`DLMF.GeneralizedHypergeometric.Appell.TriangleDirichlet`). The `F₃`-to-`F₁` reduction and the
`F₁`/`F₂` Pfaff transformations use Gauss-series fiber sums and
`pfaff_transformation_of_ne_neg_nat`, retaining all regular lower parameters.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat Interval

namespace DLMF.Hypergeometric

/-- The Euler integral of `F4`, DLMF 16.15.4, is jointly analytic in `(x, y)` on the domain where
`1 - u x - v y` lies off the cut `(-∞, 0]` for all `u, v ∈ [0, 1]` (`AppellSquareSlit`), for
`0 < re a < re c` and `0 < re b < re c'`. -/
@[dlmf 16.15.E4]
theorem appellF4_euler_analytic (a b c c' : ℂ) (ha : 0<a.re) (hb : 0<b.re) (hca : a.re<c.re)
    (hcb : b.re<c'.re) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => appellF4Euler a b c c' p.1 p.2) {p | AppellSquareSlit p} := by
  have hU := isOpen_appellSquareSlit
  have hca1 : 0 < (c - a).re := by simp; linarith
  have hcb1 : 0 < (c' - b).re := by simp; linarith
  have hsq : MeasurableSet (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hd : DifferentiableOn ℂ (fun p : ℂ × ℂ =>
      ∫ q in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, appellF4EulerKernel a b c c' p.1 p.2 q)
      {p | AppellSquareSlit p} := by
    refine differentiableOn_integral_of_locally_dominated hU
      (fun p _ => (by unfold appellF4EulerKernel; fun_prop : Measurable _).aestronglyMeasurable)
      ?_ ?_
    · filter_upwards [ae_restrict_mem hsq] with q hq
      intro p hp
      have h1 := differentiableAt_inv_one_sub_mul_sub_mul_cpow (p := p) (u := q.1) (v := 0)
        (by simpa using hp q.1 hq.1 0 h0) (c + c' - a - 1)
      have h2 := differentiableAt_inv_one_sub_mul_sub_mul_cpow (p := p) (u := 0) (v := q.2)
        (by simpa using hp 0 h0 q.2 hq.2) (c + c' - b - 1)
      have h3 := differentiableAt_inv_one_sub_mul_sub_mul_cpow (p := p) (hp q.1 hq.1 q.2 hq.2)
        (a + b - c - c' + 1)
      have e : (fun p : ℂ × ℂ => appellF4EulerKernel a b c c' p.1 p.2 q) = fun p =>
          (q.1:ℂ) ^ (a - 1) * (q.2:ℂ) ^ (b - 1) * ((1 - q.1:ℝ):ℂ) ^ (c - a - 1) *
            ((1 - q.2:ℝ):ℂ) ^ (c' - b - 1) *
            ((1 - (q.1:ℂ) * p.1 - ((0:ℝ):ℂ) * p.2) ^ (c + c' - a - 1))⁻¹ *
            ((1 - ((0:ℝ):ℂ) * p.1 - (q.2:ℂ) * p.2) ^ (c + c' - b - 1))⁻¹ *
            ((1 - (q.1:ℂ) * p.1 - (q.2:ℂ) * p.2) ^ (a + b - c - c' + 1))⁻¹ := by
        funext p; simp only [appellF4EulerKernel, div_eq_mul_inv]; simp
      rw [e]
      exact ((((differentiableAt_const _).mul h1).mul h2).mul h3).differentiableWithinAt
    · intro p hp
      obtain ⟨r, hr, hs⟩ := exists_closedBall_appellSquareSlit hp
      obtain ⟨M1, hM1⟩ := exists_norm_inv_cpow_le_square
        (f := fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1:ℂ) * z.1.1)
        (by fun_prop) (fun p hp q hq => by simpa using hs p hp q.1 hq.1 0 h0) (c + c' - a - 1)
      obtain ⟨M2, hM2⟩ := exists_norm_inv_cpow_le_square
        (f := fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.2:ℂ) * z.1.2)
        (by fun_prop) (fun p hp q hq => by simpa using hs p hp 0 h0 q.2 hq.2) (c + c' - b - 1)
      obtain ⟨M3, hM3⟩ := exists_norm_inv_cpow_le_square
        (f := fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1:ℂ) * z.1.1 - (z.2.2:ℂ) * z.1.2)
        (by fun_prop) (fun p hp q hq => hs p hp q.1 hq.1 q.2 hq.2) (a + b - c - c' + 1)
      refine ⟨Metric.ball p r, Metric.ball_mem_nhds _ hr,
        fun q => ‖(q.1:ℂ)^(a-1) * (1 - (q.1:ℂ))^(c-a-1)‖ *
          ‖(q.2:ℂ)^(b-1) * (1 - (q.2:ℂ))^(c'-b-1)‖ * (M1 * M2 * M3), ?_, ?_⟩
      · exact (integrableOn_norm_betaKernel_mul_norm_betaKernel ha hca1 hb hcb1).mul_const _
      · filter_upwards [ae_restrict_mem hsq] with q hq
        intro z hz
        have hz' := Metric.ball_subset_closedBall hz
        have h1 := hM1 z hz' q hq
        have h2 := hM2 z hz' q hq
        have h3 := hM3 z hz' q hq
        have hM10 := (norm_nonneg _).trans h1
        have hM20 := (norm_nonneg _).trans h2
        have hM30 := (norm_nonneg _).trans h3
        simp only [appellF4EulerKernel, div_eq_mul_inv, norm_mul, Complex.ofReal_sub,
          Complex.ofReal_one]
        calc ‖(q.1:ℂ) ^ (a - 1)‖ * ‖(q.2:ℂ) ^ (b - 1)‖ * ‖(1 - (q.1:ℂ)) ^ (c - a - 1)‖ *
              ‖(1 - (q.2:ℂ)) ^ (c' - b - 1)‖ * ‖((1 - (q.1:ℂ) * z.1) ^ (c + c' - a - 1))⁻¹‖ *
              ‖((1 - (q.2:ℂ) * z.2) ^ (c + c' - b - 1))⁻¹‖ *
              ‖((1 - (q.1:ℂ) * z.1 - (q.2:ℂ) * z.2) ^ (a + b - c - c' + 1))⁻¹‖
            ≤ ‖(q.1:ℂ) ^ (a - 1)‖ * ‖(q.2:ℂ) ^ (b - 1)‖ * ‖(1 - (q.1:ℂ)) ^ (c - a - 1)‖ *
              ‖(1 - (q.2:ℂ)) ^ (c' - b - 1)‖ * M1 * M2 * M3 := by gcongr
          _ = _ := by ring
  have : DifferentiableOn ℂ (fun p : ℂ × ℂ => appellF4Euler a b c c' p.1 p.2)
      {p | AppellSquareSlit p} := (differentiableOn_const _).mul hd
  exact this.analyticOnNhd_of_finiteDimensional hU

/-- Euler's integral for `F4`, DLMF 16.15.4: for `0 < re a < re c` and `0 < re b < re c'`,
`F4(a, b; c, c'; x(1 - y), y(1 - x))` agrees near `(0, 0)` with the Euler integral at `(x, y)`. -/
@[dlmf 16.15.E4]
theorem appellF4_euler_germ (a b c c' : ℂ) (ha : 0<a.re) (hb : 0<b.re) (hca : a.re<c.re)
    (hcb : b.re<c'.re) :
    (fun p : ℂ × ℂ => appellF4 a b c c' (p.1*(1-p.2)) (p.2*(1-p.1)))=ᶠ[𝓝 (0, 0)]
        (fun p => appellF4Euler a b c c' p.1 p.2) := by
  exact F4EulerSeries.euler_germ a b c c' ha hb hca hcb

/-- The Gauss series in the unit disk, as a scalar `HasSum`. -/
private lemma hasSum_gaussHypergeometricCoeff_mul_pow {a b c z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => gaussHypergeometricCoeff a b c n * z ^ n) (₂F₁ a b c z) := by
  have := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum
    (y := z) (by simpa using mem_eball_one_of_norm_lt_one hz)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

/-- Reduction of `F2` with `c' = b'`, DLMF 16.16.2: for `c` and `b'` not non-positive integers,
`F2(a, b, b'; c, b'; x, y) = (1 - y)^(-a) ₂F₁(a, b; c; x/(1 - y))` near `(0, 0)`. -/
@[dlmf 16.16.E2]
theorem appellF2_reduction_gauss (a b b' c : ℂ) (hc : AppellRegular c) (hb' : AppellRegular b') :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2; appellF2 a b b' c b' x y)=ᶠ[𝓝 (0,0)]
      (fun p => let x:=p.1; let y:=p.2; (1-y)^(-a)*₂F₁ a b c (x/(1-y))) := by
  have hU : {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1} ∈ 𝓝 ((0:ℂ), (0:ℂ)) :=
    (isOpen_lt ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
      continuous_const).mem_nhds (by simp)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  simp only at hp ⊢
  have hy : ‖y‖ < 1 := by linarith [norm_nonneg x]
  have h1y : 1 - y ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hy; simp at hy
  have hny : 1 - ‖y‖ ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y; simpa using this
  have hz : ‖x / (1 - y)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]; linarith
  have hsum := hasSum_appellF2 a b b' c b' hc hb' (x := x) (y := y) hp
  have hfib : ∀ m : ℕ, HasSum (fun n => appellF2Coeff a b b' c b' m n * x ^ m * y ^ n)
      (gaussHypergeometricCoeff a b c m * x ^ m * (1 - y) ^ (-(a + m))) := by
    intro m
    have h := (hasSum_pochhammer_div_factorial (β := a + m) hy).mul_left
        (gaussHypergeometricCoeff a b c m * x ^ m)
    refine h.congr_fun fun n => ?_
    have hpb := pochhammer_ne_zero_of_not_neg_nat hb' n
    have hpc := pochhammer_ne_zero_of_not_neg_nat hc m
    have hm : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [appellF2Coeff, gaussHypergeometricCoeff, pochhammer_add a m n]
    field_simp
  have hG := hsum.prod_fiberwise hfib
  refine hG.unique ?_
  have h2 := (hasSum_gaussHypergeometricCoeff_mul_pow (a := a) (b := b) (c := c) hz).mul_left
      ((1 - y) ^ (-a))
  refine h2.congr_fun fun m => ?_
  rw [show -(a + (m : ℂ)) = -a + -(m : ℂ) by ring, cpow_add _ _ h1y, cpow_neg (1 - y) (m : ℂ),
    cpow_natCast, div_pow]
  field_simp

/-- Summing each row of the F3 double series gives a Gauss hypergeometric series. -/
lemma hasSum_appellF3_gauss_fibers (a a' b b' c : ℂ) (hc : AppellRegular c)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun m : ℕ => pochhammer a m * pochhammer b m / (pochhammer c m * m !) * x ^ m *
      ₂F₁ a' b' (c + m) y) (appellF3 a a' b b' c x y) := by
  have hs := hasSum_appellF3 a a' b b' c hc (x := x) (y := y) ⟨hx, hy⟩
  apply hs.prod_fiberwise
  intro m
  have h := (hasSum_gaussHypergeometricCoeff_mul_pow (a := a') (b := b') (c := c + m) hy).mul_left
    (pochhammer a m * pochhammer b m / (pochhammer c m * m !) * x ^ m)
  refine h.congr_fun fun n => ?_
  rw [appellF3Coeff, gaussHypergeometricCoeff, pochhammer_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Summing each row of the F1 double series gives a Gauss hypergeometric series. -/
lemma hasSum_appellF1_gauss_fibers (a b b' c : ℂ) (hc : AppellRegular c)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun m : ℕ => pochhammer a m * pochhammer b m / (pochhammer c m * m !) * x ^ m *
      ₂F₁ (a + m) b' (c + m) y) (appellF1 a b b' c x y) := by
  have hs := hasSum_appellF1 a b b' c hc (x := x) (y := y) ⟨hx, hy⟩
  apply hs.prod_fiberwise
  intro m
  have h := (hasSum_gaussHypergeometricCoeff_mul_pow (a := a + m) (b := b')
      (c := c + m) hy).mul_left
    (pochhammer a m * pochhammer b m / (pochhammer c m * m !) * x ^ m)
  refine h.congr_fun fun n => ?_
  rw [appellF1Coeff, gaussHypergeometricCoeff, pochhammer_add a, pochhammer_add c]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Complementary first upper parameters reduce Appell F3 to F1 after a fractional
linear change of its second variable, as germs at the origin (DLMF 16.16.E4). -/
@[dlmf 16.16.E4]
theorem appellF3_reduction_appellF1 (a b b' c : ℂ) (hc : AppellRegular c) :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2; appellF3 a (c-a) b b' c x y)=ᶠ[𝓝 (0,0)]
      (fun p => let x:=p.1; let y:=p.2; (1-y)^(-b')*appellF1 a b b' c x (y/(y-1))) := by
  have hU : {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 / 3} ∈ 𝓝 ((0 : ℂ),(0 : ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds (by norm_num)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  simp only at hp ⊢
  have hy : ‖y‖ < 1 := by linarith [hp.2]
  have hd : 0 < ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this
    linarith
  have hyt : ‖y / (y - 1)‖ < 1 := by
    rw [norm_div, norm_sub_rev y 1, div_lt_one hd]
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this
    linarith [hp.2]
  have hs := hasSum_appellF3_gauss_fibers a (c - a) b b' c hc hp.1 hy
  have hs' := (hasSum_appellF1_gauss_fibers a b b' c hc hp.1 hyt).mul_left ((1 - y)^ (-b'))
  apply hs.unique
  refine hs'.congr_fun fun m => ?_
  have hcm : ∀ j : ℕ, c + m ≠ -(j:ℂ) := by
    intro j he
    apply hc (m + j)
    push_cast
    linear_combination he
  rw [ordinaryHypergeometric_symm (c - a) b', pfaff_transformation_of_ne_neg_nat hcm hy hyt,
    show c+(m : ℂ)-(c - a) = a + m by ring, ordinaryHypergeometric_symm b' (a + m)]
  ring

/-- Exchanging the two separate upper parameters exchanges the F1 variables. -/
lemma appellF1_swap (a b b' c x y : ℂ) :
    appellF1 a b b' c x y = appellF1 a b' b c y x := by
  rw [appellF1, appellF1, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF1Coeff_swap a b b' c n m]
  ring

/-- Reduction of `F4` with `c' = b`, DLMF 16.16.5_5: for `c` and `b` not non-positive integers, near
`(0, 0)`, `F4(a, b; c, b; x(1 - y), y(1 - x))
= (1 - x)^(-a) (1 - y)^(-a) F1(a; c - b, a - c + 1; c; x/(x - 1), xy/((1 - x)(1 - y)))`. -/
@[dlmf 16.16.E5_5]
theorem appellF4_reduction_appellF1 (a b c : ℂ) (hc : AppellRegular c) (hb : AppellRegular b) :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2; appellF4 a b c b (x*(1-y)) (y*(1-x)))=ᶠ[𝓝 (0,0)]
      (fun p => let x:=p.1; let y:=p.2;
          (1-x)^(-a)*(1-y)^(-a)*appellF1 a (c-b) (a-c+1) c (x/(x-1)) (x*y/((1-x)*(1-y)))) := by
  obtain ⟨δ, hδ, hBC⟩ := BurchnallChaundy.hasSum_expansion a b c b hc hb
  have hδ' : 0 < min δ (1 / 8) := lt_min hδ (by norm_num)
  have hU : {p : ℂ × ℂ | ‖p.1‖ < min δ (1 / 8) ∧ ‖p.2‖ < min δ (1 / 8)} ∈
      𝓝 ((0 : ℂ),(0 : ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds
      (by simpa using And.intro hδ' hδ')
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  simp only at hp ⊢
  have hx : ‖x‖ < 1 / 8 := hp.1.trans_le (min_le_right _ _)
  have hy : ‖y‖ < 1 / 8 := hp.2.trans_le (min_le_right _ _)
  have hx1 : 1 - x ≠ 0 := by
    intro h
    have he : x = 1 := by linear_combination -h
    rw [he, norm_one] at hx
    norm_num at hx
  have hy1 : 1 - y ≠ 0 := by
    intro h
    have he : y = 1 := by linear_combination -h
    rw [he, norm_one] at hy
    norm_num at hy
  have hxden : 1 - ‖x‖ ≤ ‖1 - x‖ := by simpa using norm_sub_norm_le (1 : ℂ) x
  have hyden : 1 - ‖y‖ ≤ ‖1 - y‖ := by simpa using norm_sub_norm_le (1 : ℂ) y
  have hxden0 : 0 < ‖1 - x‖ := norm_pos_iff.mpr hx1
  have hyden0 : 0 < ‖1 - y‖ := norm_pos_iff.mpr hy1
  have htx : ‖x / (x - 1)‖ < 1 := by
    rw [norm_div, norm_sub_rev x 1, div_lt_one hxden0]
    linarith
  have huxy : ‖x * y / ((1 - x) * (1 - y))‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, div_lt_one (mul_pos hxden0 hyden0)]
    have hprod : (1 - ‖x‖) * (1 - ‖y‖) ≤ ‖1 - x‖ * ‖1 - y‖ :=
      mul_le_mul hxden hyden (by linarith) (by positivity)
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hF1 := (hasSum_appellF1_gauss_fibers a (a - c + 1) (c - b) c hc huxy htx).mul_left
    ((1 - x) ^ (-a) * (1 - y) ^ (-a))
  rw [appellF1_swap a (a - c + 1) (c - b) c] at hF1
  apply (hBC x y (hp.1.trans_le (min_le_left _ _))
    (hp.2.trans_le (min_le_left _ _))).unique
  refine hF1.congr_fun fun k => ?_
  have hck : ∀ j : ℕ, c + k ≠ -(j : ℂ) := by
    intro j h
    apply hc (k + j)
    push_cast
    linear_combination h
  have hbk : ∀ j : ℕ, (j : ℂ) ≠ -(b + k) := by
    intro j h
    apply hb (k + j)
    push_cast
    linear_combination h
  rw [ordinaryHypergeometric_eq_one_sub_neg_cpow hbk (by linarith),
    pfaff_transformation_of_ne_neg_nat hck (by linarith) htx,
    show c + k - (b + k) = c - b by ring]
  rw [show -(a + (k : ℂ)) = -a + -(k : ℂ) by ring,
    cpow_add _ _ hx1, cpow_add _ _ hy1,
    cpow_neg (1 - x) (k : ℂ), cpow_neg (1 - y) (k : ℂ), cpow_natCast, cpow_natCast,
    div_pow, mul_pow, mul_pow]
  have hbp := pochhammer_ne_zero_of_not_neg_nat hb k
  have hcp := pochhammer_ne_zero_of_not_neg_nat hc k
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [show a + b - c - b + 1 = a - c + 1 by ring]
  field_simp [hbp, hcp, hfac, hx1, hy1]

/-- Under `c + c' = a + b + 1`, summing `appellF4Family` over its first two indices gives the
product of the `(M, N)` terms of `₂F₁(a,b;c;X)` and `₂F₁(a,b;c';Y)`. -/
private lemma hasSum_appellF4Family_snd {a b c c' : ℂ} (hcc : c + c' = a + b + 1)
    (hpc : ∀ k, pochhammer c k ≠ 0) (hpc' : ∀ k, pochhammer c' k ≠ 0) (X Y : ℂ) (q : ℕ × ℕ) :
    HasSum (fun p => appellF4Family a b c c' X Y (p, q))
      (gaussHypergeometricCoeff a b c q.1 * X ^ q.1 *
          (gaussHypergeometricCoeff a b c' q.2 * Y ^ q.2)) := by
  obtain ⟨M, N⟩ := q
  have hfin := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1))
    (f := fun p => appellF4Family a b c c' X Y (p, (M, N))) (fun p hp => by
      obtain ⟨m, n⟩ := p
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      unfold appellF4Family appellF4BinomialCoeff
      simp only
      rcases hp with h | h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; simp
      · rw [ite_eq_right_of_eq_false (c := n ≤ N) _ _ (eq_false (by omega))]; simp)
  convert hfin using 1
  rw [Finset.sum_product]
  simp only
  rw [show gaussHypergeometricCoeff a b c M * X ^ M * (gaussHypergeometricCoeff a b c' N * Y ^ N) =
    (gaussHypergeometricCoeff a b c M * gaussHypergeometricCoeff a b c' N) *
        (X ^ M * Y ^ N) by ring,
    ← appellF4_coeff hcc hpc hpc' M N, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  unfold appellF4Family appellF4Term appellF4BinomialCoeff
  simp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmM), ite_eq_left_of_eq_true _ _ (eq_true hnN)]
  ring

/-- Bailey's product formula at all regular lower parameters (stronger than `appellF4_bailey`,
which assumes positive real parts). The proof is that of `appellF4_bailey` in
`DLMF.Hypergeometric.AppellF4`, with its coefficient bound replaced by
`exists_norm_appellF4Coeff_le_geom`. -/
private lemma appellF4_bailey_of_appellRegular {a b c c' : ℂ} (hcc : c + c' = a + b + 1)
    (hc : AppellRegular c)
    (hc' : AppellRegular c') : ∃ δ > 0, ∀ X Y : ℂ, ‖X‖ < δ → ‖Y‖ < δ →
      HasSum (fun p : ℕ × ℕ => appellF4Coeff a b c c' p.1 p.2 * (X * (1 - Y)) ^ p.1 *
        (Y * (1 - X)) ^ p.2) (₂F₁ a b c X * ₂F₁ a b c' Y) := by
  refine ⟨1 / 1024, by norm_num, fun X Y hX hY => ?_⟩
  have hpc : ∀ k, pochhammer c k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc
  have hpc' : ∀ k, pochhammer c' k ≠ 0 := pochhammer_ne_zero_of_not_neg_nat hc'
  have hS := (summable_appellF4Family a b c c' hc hc' hX hY).hasSum
  have hfib1 := hasSum_appellF4Family_fst a b c c' X Y
  have hF4 := hS.prod_fiberwise hfib1
  have hfib2 := hasSum_appellF4Family_snd hcc hpc hpc' X Y
  have hS' : HasSum (fun x : (ℕ × ℕ) × (ℕ × ℕ) => appellF4Family a b c c' X Y (x.2, x.1))
      (∑' p, appellF4Family a b c c' X Y p) :=
    ((Equiv.prodComm (ℕ × ℕ) (ℕ × ℕ)).hasSum_iff (f := appellF4Family a b c c' X Y)).mpr hS
  have hG := hS'.prod_fiberwise hfib2
  have hXs := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c).hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one (show ‖X‖ < 1 by linarith))
  have hYs := (hasFPowerSeriesOnBall_ordinaryHypergeometric a b c').hasSum_mul_pow
    (mem_eball_one_of_norm_lt_one (show ‖Y‖ < 1 by linarith))
  have hprod := hXs.mul hYs hG.summable
  rw [hG.unique hprod] at hF4
  exact hF4

/-- The product formula DLMF 16.16.6: for `c` and `a + b - c + 1` not non-positive integers, near
`(0, 0)`,
`F4(a, b; c, a + b - c + 1; x(1 - y), y(1 - x)) = ₂F₁(a, b; c; x) ₂F₁(a, b; a + b - c + 1; y)`. -/
@[dlmf 16.16.E6]
theorem appellF4_product_germ (a b c : ℂ) (hc : AppellRegular c) (hc' : AppellRegular (a+b-c+1)) :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2;
        appellF4 a b c (a+b-c+1) (x*(1-y)) (y*(1-x)))=ᶠ[𝓝 (0, 0)]
      (fun p => let x:=p.1; let y:=p.2; ₂F₁ a b c x*₂F₁ a b (a+b-c+1) y) := by
  obtain ⟨δ, hδ, h⟩ :=
      appellF4_bailey_of_appellRegular (a := a) (b := b) (c := c) (c' := a + b - c + 1)
    (by ring) hc hc'
  have hU : {p : ℂ × ℂ | ‖p.1‖ < δ ∧ ‖p.2‖ < δ} ∈ 𝓝 ((0:ℂ), (0:ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds
      (by simp [hδ])
  filter_upwards [hU] with p hp
  exact (h p.1 p.2 hp.1 hp.2).tsum_eq

/-- Exchanging the two pairs of upper parameters exchanges the F3 variables. -/
lemma appellF3_swap (a a' b b' c x y : ℂ) :
    appellF3 a a' b b' c x y = appellF3 a' a b' b c y x := by
  rw [appellF3, appellF3, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  apply tsum_congr
  rintro ⟨m, n⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF3Coeff_swap a a' b b' c n m]
  ring

/-- Pfaff's simultaneous fractional linear change of both Appell F1 variables,
as analytic germs at the origin (DLMF 16.16.E8). -/
@[dlmf 16.16.E8]
theorem appellF1_pfaff_first (a b b' c : ℂ) (hc : AppellRegular c) :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2; appellF1 a b b' c x y)=ᶠ[𝓝 (0,0)]
      (fun p => let x:=p.1; let y:=p.2;
          (1-x)^(-b)*(1-y)^(-b')*appellF1 (c-a) b b' c (x/(x-1)) (y/(y-1))) := by
  let T : ℂ → ℂ := fun z => z / (z-1)
  have hT : ContinuousAt T 0 := by
    dsimp [T]
    exact continuousAt_id.div (continuousAt_id.sub continuousAt_const) (by norm_num)
  have h0 : T 0 = 0 := by simp [T]
  have hC1 : Tendsto (fun p : ℂ × ℂ => (p.1, T p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa only [Function.comp_apply, h0] using continuous_fst.continuousAt.prodMk
      (hT.comp_of_eq (continuous_snd.continuousAt (x := ((0 : ℂ),(0 : ℂ)))) rfl) |>.tendsto
  have hC2 : Tendsto (fun p : ℂ × ℂ => (T p.2, p.1)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa only [Function.comp_apply, h0] using
      (hT.comp_of_eq (continuous_snd.continuousAt (x := ((0 : ℂ), (0 : ℂ)))) rfl).prodMk
      continuous_fst.continuousAt |>.tendsto
  have h1 := (appellF3_reduction_appellF1 a b b' c hc).comp_tendsto hC1
  have h2 := (appellF3_reduction_appellF1 (c - a) b' b c hc).comp_tendsto hC2
  have hU : {p : ℂ × ℂ | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} ∈ 𝓝 ((0 : ℂ),(0 : ℂ)) :=
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).mem_nhds (by norm_num)
  filter_upwards [h1, h2, hU] with p h1 h2 hp
  obtain ⟨x, y⟩ := p
  simp only [Function.comp_apply] at h1 h2 ⊢
  have hy : y - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hp
    simp at hp
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hy))
  have hinv : 1 - T y = (1 - y)⁻¹ := by dsimp [T]; field_simp [hy1, hy]; ring
  have hTT : T (T y) = y := by dsimp [T]; field_simp [hy1, hy]; ring
  have harg : (1 - y).arg ≠ Real.pi := by
    have hslit : 1 - y ∈ slitPlane := by
      left
      have := re_le_norm y
      simp only [sub_re, one_re]
      linarith [hp.2]
    exact (arg_lt_pi_iff.mpr (hslit.imp_left le_of_lt)).ne
  change appellF3 a (c - a) b b' c x (T y) = (1 - T y)^ (-b') * appellF1 a b b' c x (T (T y)) at h1
  rw [hinv, hTT, inv_cpow _ _ harg] at h1
  rw [show c - (c - a) = a by ring, ← appellF3_swap a (c - a) b b' c x (T y),
    appellF1_swap (c - a) b' b c (T y) (T x)] at h2
  rw [h2] at h1
  have hne : (1 - y)^ (-b') ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hy1)
  have hh := congrArg (fun v : ℂ => (1 - y)^ (-b') * v) h1
  rw [mul_inv_cancel_left₀ hne] at hh
  calc appellF1 a b b' c x y = _ := hh.symm
       _ = _ := by dsimp only [T]; ring

/-- Summing each column of the F2 double series gives a Gauss hypergeometric series. -/
lemma hasSum_appellF2_gauss_fibers (a b b' c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c')
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    HasSum (fun n : ℕ => pochhammer a n * pochhammer b' n / (pochhammer c' n * n !) * y ^ n *
      ₂F₁ (a + n) b c x) (appellF2 a b b' c c' x y) := by
  have hs := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_appellF2 a b b' c c' hc hc' hxy)
  apply hs.prod_fiberwise
  intro n
  have hx : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have h := (hasSum_gaussHypergeometricCoeff_mul_pow (a := a + n) (b := b) (c := c) hx).mul_left
    (pochhammer a n * pochhammer b' n / (pochhammer c' n * n !) * y ^ n)
  refine h.congr_fun fun m => ?_
  change appellF2Coeff a b b' c c' m n * x ^ m * y ^ n = _
  rw [appellF2Coeff, gaussHypergeometricCoeff, show m + n = n + m by omega, pochhammer_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Pfaff's transformation in the first F2 variable rescales the second variable,
as analytic germs at the origin (DLMF 16.16.E9). -/
@[dlmf 16.16.E9]
theorem appellF2_pfaff (a b b' c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') :
    (fun p : ℂ × ℂ => let x:=p.1; let y:=p.2; appellF2 a b b' c c' x y)=ᶠ[𝓝 (0,0)]
      (fun p => let x:=p.1; let y:=p.2;
          (1-x)^(-a)*appellF2 a (c-b) b' c c' (x/(x-1)) (y/(1-x))) := by
  have hU : {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1 / 3} ∈ 𝓝 ((0 : ℂ),(0 : ℂ)) :=
    (isOpen_lt ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
      continuous_const).mem_nhds (by norm_num)
  filter_upwards [hU] with p hp
  obtain ⟨x, y⟩ := p
  simp only at hp ⊢
  have hx : ‖x‖ < 1 := by linarith [norm_nonneg y]
  have h1x : 1 - x ≠ 0 := by
    intro he
    have : x = 1 := by linear_combination -he
    simp [this] at hx
  have hden : 1 - ‖x‖ ≤ ‖1 - x‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) x
  have hd : 0 < ‖1 - x‖ := norm_pos_iff.mpr h1x
  have ht : ‖x / (x - 1)‖ + ‖y / (1 - x)‖ < 1 := by
    rw [norm_div, norm_div, norm_sub_rev x 1, ← add_div, div_lt_one hd]
    linarith [norm_nonneg x, norm_nonneg y]
  have hxt : ‖x / (x - 1)‖ < 1 := by linarith [norm_nonneg (y / (1 - x))]
  have hs := hasSum_appellF2_gauss_fibers a b b' c c' hc hc' (x := x) (y := y) (by linarith)
  have hs' := (hasSum_appellF2_gauss_fibers a (c - b) b' c c' hc hc' ht).mul_left ((1 - x)^ (-a))
  apply hs.unique
  refine hs'.congr_fun fun n => ?_
  rw [pfaff_transformation_of_ne_neg_nat hc hx hxt]
  rw [show -(a+(n : ℂ)) = -a + -(n : ℂ) by ring, cpow_add _ _ h1x,
    cpow_neg (1 - x) (n : ℂ), cpow_natCast, div_pow]
  ring

/-- The Burchnall–Chaundy expansion DLMF 16.16.7: for `c`, `c'` not non-positive integers there is
`δ > 0` such that for `‖x‖, ‖y‖ < δ`, `F4(a, b; c, c'; x(1 - y), y(1 - x))` is the sum over `k` of
`(a)ₖ (b)ₖ (a + b - c - c' + 1)ₖ/((c)ₖ (c')ₖ k!) xᵏ yᵏ`
times `₂F₁(a + k, b + k; c + k; x) ₂F₁(a + k, b + k; c' + k; y)`. -/
@[dlmf 16.16.E7]
theorem appellF4_burchnall_chaundy (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c') :
    ∃ δ>0,∀ x y : ℂ,‖x‖<δ→‖y‖<δ→
      HasSum (fun k : ℕ => pochhammer a k*pochhammer b k*pochhammer (a+b-c-c'+1) k/
        (pochhammer c k*pochhammer c' k*k !)*x^k*y^k*₂F₁ (a+k) (b+k) (c+k) x*
          ₂F₁ (a+k) (b+k) (c'+k) y) (appellF4 a b c c' (x*(1-y)) (y*(1-x))) := by
  exact BurchnallChaundy.hasSum_expansion a b c c' hc hc'

/-- The large-variable formula is a branch reached by analytic continuation, not a divergent-series
identity. -/
@[dlmf 16.16.E10]
theorem appellF4_infinity_connection (a b c c' : ℂ) (hc : AppellRegular c) (hc' : AppellRegular c')
    (hab : ∀ k : ℤ,a-b≠k) {x y : ℂ}
    (hconv : (x/y,1/y)∈appellF4Domain) (hy : -y∈slitPlane) :
    IsAppellBranchAt (fun p : ℂ × ℂ => appellF4 a b c c' p.1 p.2) (x,y)
      (fun p => Gamma c'*Gamma (b-a)/(Gamma (c'-a)*Gamma b)*(-p.2)^(-a)*
        appellF4 a (a-c'+1) c (a-b+1) (p.1/p.2) (1/p.2)+
        Gamma c'*Gamma (a-b)/(Gamma (c'-b)*Gamma a)*(-p.2)^(-b)*
        appellF4 b (b-c'+1) c (b-a+1) (p.1/p.2) (1/p.2)) := by
  exact appellF4_infinity_connection_nonresonant a b c c' hc hc' hab ⟨hconv, hy⟩

/-- Coalescing exponent parameters require the combined connection expression limit. -/
@[dlmf 16.16.E10]
theorem appellF4_infinity_resonance_limits {a b c c' : ℂ} (hc : AppellRegular c)
    (hc' : AppellRegular c')
    (k : ℤ) (hab : a-b=k) {x y : ℂ} (hconv : (x/y,1/y)∈appellF4Domain) (hy : -y∈slitPlane) :
    ∃ L : ℂ,Tendsto (fun a' : ℂ =>
      Gamma c'*Gamma (b-a')/(Gamma (c'-a')*Gamma b)*(-y)^(-a')*
        appellF4 a' (a'-c'+1) c (a'-b+1) (x/y) (1/y)+
      Gamma c'*Gamma (a'-b)/(Gamma (c'-b)*Gamma a')*(-y)^(-b)*
        appellF4 b (b-c'+1) c (b-a'+1) (x/y) (1/y)) (𝓝[≠] a) (𝓝 L) := by
  have ha : a = b + (k : ℂ) := by linear_combination hab
  subst a
  refine ⟨appellF4InfinityBranch (b + (k : ℂ)) b c c' (x,y), ?_⟩
  exact (appellF4_infinity_parameter_limit (b + (k : ℂ)) b c c' hc hc').tendsto_at ⟨hconv, hy⟩

end DLMF.Hypergeometric

end
