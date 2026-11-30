/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Zeta.Basic.Polylog
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Zeta.Polylog.LogarithmicExpansion
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.RadialIntegrand
import TauCeti.MeasureTheory.Integral.RpowLaplace
import DLMF.Zeta.Basic.PolylogProperties
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Polylogarithm order analyticity and the combined logarithmic limit

The Mellin representation is jointly holomorphic for positive real part of the order
and principal-cut arguments. The argument derivative then lowers the order to extend
joint holomorphy to all complex orders. The combined Gamma and zeta expression
has the polylogarithm value at positive integral order. The Mellin proof uses
TauCeti's compact lower bound on the kernel denominator and finite-dimensional
holomorphy theorem. See Olver, *Asymptotics and Special Functions*, Chapter 8, §7.

## Main results

* `differentiable_polylog_order`: `Li_s(z)` is entire in `s`.
* `tendsto_polylog_logarithmic_expression_nat`: the removable value of the logarithmic
  expression at positive integer orders.

## Upstream results

The integrability of the Gamma kernel `x^{σ-1} e^{-βx}` on `(0, ∞)` is
`TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi` (`TauCeti.MeasureTheory.Integral.RpowLaplace`).
-/

public noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace DLMF.Zeta

/-- On the principal cut plane the Mellin denominator is nonzero for `0 < t`. -/
private theorem polylogMellin_denominator_ne_zero {z : ℂ} (hz : z ∈ slitOne)
    {t : ℝ} (ht : 0 < t) : 1 - z * exp (-(t : ℂ)) ≠ 0 := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    simpa [slitOne, Complex.slitPlane, sub_re, sub_im, or_comm] using hz
  have h := Complex.starConvex_one_slitPlane.add_smul_mem
    (show 1 + -z ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hslit)
    (Real.exp_pos (-t)).le (Real.exp_le_one_iff.2 (by linarith : -t ≤ 0))
  rw [Complex.real_smul, mul_neg, ← sub_eq_add_neg, mul_comm ((Real.exp (-t) : ℝ) : ℂ),
    Complex.ofReal_exp, Complex.ofReal_neg] at h
  exact Complex.slitPlane_ne_zero h

/-- The Mellin integral is jointly holomorphic in the order and the argument
in the positive-order half-plane. -/
private theorem differentiableOn_polylogMellinIntegral :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => lerchIntegral p.1 1 p.2)
      ({s : ℂ | 0 < s.re} ×ˢ slitOne) := by
  let U : Set (ℂ × ℂ) := {s : ℂ | 0 < s.re} ×ˢ slitOne
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_slitOne
  let f (p : ℂ × ℂ) (t : ℝ) := (t : ℂ) ^ (p.1 - 1) * exp (-(t : ℂ)) /
    (1 - p.2 * exp (-(t : ℂ)))
  change DifferentiableOn ℂ (fun p => lerchIntegral p.1 1 p.2) U
  have hF : (fun p : ℂ × ℂ => lerchIntegral p.1 1 p.2) =
      fun p => ∫ t in Ioi (0 : ℝ), f p t := by
    funext p
    simp only [lerchIntegral, one_mul, f]
  rw [hF]
  refine Complex.differentiableOn_integral_Ioi_of_locally_dominated hU 0 ?_ ?_ ?_
  · intro p hp
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact (((continuousAt_ofReal_cpow_const _ _
      (Or.inr (ne_of_gt ht))).mul (by fun_prop)).div (by fun_prop)
        (polylogMellin_denominator_ne_zero hp.2 ht)).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro p hp
    have hn : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
    have hpow : DifferentiableAt ℂ (fun p : ℂ × ℂ => (t : ℂ) ^ (p.1 - 1)) p :=
      (differentiableAt_fst.sub_const 1).const_cpow (Or.inl hn)
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1 - p.2 * exp (-(t : ℂ))) p :=
      (differentiableAt_const _).sub (differentiableAt_snd.mul_const _)
    have hnum : DifferentiableAt ℂ
        (fun p : ℂ × ℂ => (t : ℂ) ^ (p.1 - 1) * exp (-(t : ℂ))) p := hpow.mul_const _
    have hder : DifferentiableAt ℂ (fun q => f q t) p := by
      simpa only [f, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply] using
        hnum.mul (hd.inv (polylogMellin_denominator_ne_zero hp.2 ht))
    exact hder.differentiableWithinAt
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_slitOne p.2 hp.2
    let K := Metric.closedBall p.2 (r / 2)
    have hK : K ⊆ slitOne := (Metric.closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨c, hc, hbound⟩ := TauCeti.Polylog.exists_le_norm_one_sub_ofReal_mul
      (isCompact_closedBall p.2 (r / 2)) (fun z hz => by
        have h := hK hz
        simpa [slitOne, Complex.slitPlane, sub_re, sub_im, or_comm] using h)
    let A := p.1.re / 2
    let B := p.1.re + 1
    have hp0 : 0 < p.1.re := hp.1
    have hA : 0 < A := half_pos hp0
    have hB : 0 < B := by dsimp [B]; linarith
    let V : Set (ℂ × ℂ) := {w : ℂ | w.re ∈ Ioo A B} ×ˢ K
    refine ⟨V, ?_, (fun t => (t ^ (A - 1) * Real.exp (-t) +
        t ^ (B - 1) * Real.exp (-t)) / c), ?_, ?_⟩
    · apply prod_mem_nhds
      · have hpAB : p.1.re ∈ Ioo A B := ⟨by dsimp [A]; linarith, by simp [B]⟩
        exact Complex.continuous_re.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds hpAB)
      · exact Metric.closedBall_mem_nhds _ (half_pos hr)
    · have hA' := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hA (show 0 < (1 : ℝ) from one_pos)
      have hB' := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hB (show 0 < (1 : ℝ) from one_pos)
      simpa only [IntegrableOn, one_mul, Pi.add_apply] using (hA'.add hB').div_const c
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro w hw
      have ht01 : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩
      have hc' := hbound w.2 hw.2 _ ht01
      rw [mul_comm ((Real.exp (-t) : ℝ) : ℂ), Complex.ofReal_exp,
        Complex.ofReal_neg] at hc'
      have hpw : t ^ (w.1.re - 1) ≤ t ^ (A - 1) + t ^ (B - 1) := by
        rcases le_or_gt t 1 with h | h
        · exact (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith [hw.1.1])).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
        · exact (Real.rpow_le_rpow_of_exponent_le h.le (by linarith [hw.1.2])).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
      simp only [f, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
        norm_exp, neg_re, ofReal_re]
      rw [← add_mul]
      have hnonneg : 0 ≤ t ^ (w.1.re - 1) * Real.exp (-t) :=
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
      exact ((div_le_div_of_nonneg_left hnonneg hc hc').trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpw (Real.exp_pos _).le) hc.le))

/-- Joint analyticity of the polylogarithm on all orders is obtained by lowering
the order one unit at a time using its argument derivative. -/
private theorem analyticOnNhd_polylog_order_argument :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => polylog p.1 p.2) (univ ×ˢ slitOne) := by
  let F : ℂ × ℂ → ℂ := fun p => polylog p.1 p.2
  have h (n : ℕ) : AnalyticOnNhd ℂ F ({s : ℂ | -(n : ℝ) < s.re} ×ˢ slitOne) := by
    induction n with
    | zero =>
      have hdiff := differentiableOn_polylogMellinIntegral
      have hU : IsOpen ({s : ℂ | 0 < s.re} ×ˢ slitOne) :=
        (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_slitOne
      have hi : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => lerchIntegral p.1 1 p.2)
          ({s : ℂ | 0 < s.re} ×ˢ slitOne) := hdiff.analyticOnNhd_of_finiteDimensional hU
      intro p hp
      have hp' : p ∈ {s : ℂ | 0 < s.re} ×ˢ slitOne := by simpa using hp
      have hg := (differentiable_one_div_Gamma.analyticAt p.1).comp analyticAt_fst
      refine (analyticAt_snd.mul (hg.mul (hi p hp'))).congr ?_
      filter_upwards [hU.mem_nhds hp'] with q hq
      exact (polylog_eq_mul_lerchIntegral (Or.inl ⟨hq.1, hq.2⟩)).symm
    | succ n ih =>
      let σ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 + 1, p.2)
      have hshift : AnalyticOnNhd ℂ (F ∘ σ)
          ({s : ℂ | -((n + 1 : ℕ) : ℝ) < s.re} ×ˢ slitOne) := by
        intro p hp
        have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 + 1) p :=
          analyticAt_fst.add analyticAt_const
        have hσ : AnalyticAt ℂ σ p := ha.prod analyticAt_snd
        refine (ih (σ p) ⟨?_, hp.2⟩).comp hσ
        have hre : -((n + 1 : ℕ) : ℝ) < p.1.re := hp.1
        simp only [mem_ofPred_eq, σ, add_re, one_re]
        push_cast at hre
        linarith
      intro p hp
      have hU : IsOpen ({s : ℂ | -((n + 1 : ℕ) : ℝ) < s.re} ×ˢ slitOne) :=
        (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_slitOne
      let v : ℂ × ℂ := (0, 1)
      have hδ : AnalyticAt ℂ (fun q => fderiv ℂ (F ∘ σ) q v) p :=
        ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ (F ∘ σ) p)).comp
          (hshift p hp).fderiv
      refine (analyticAt_snd.mul hδ).congr ?_
      filter_upwards [hU.mem_nhds hp] with q hq
      have hv : HasDerivAt (fun z : ℂ => (q.1, z)) v q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
      have hder := (hshift q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hv
      change HasDerivAt (polylog (q.1 + 1)) _ q.2 at hder
      change q.2 * fderiv ℂ (F ∘ σ) q v = polylog q.1 q.2
      by_cases hq0 : q.2 = 0
      · rw [hq0, zero_mul]
        simp
      · rw [← hder.deriv, (hasDerivAt_polylog (q.1 + 1) hq.2 hq0).deriv,
          add_sub_cancel_right, mul_div_cancel₀ _ hq0]
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (-p.1.re)
  exact h n p ⟨by change -(n : ℝ) < p.1.re; linarith, hp.2⟩

/-- For every fixed principal-cut argument, the polylogarithm is entire in its
complex order. Olver, Chapter 8, §7, pp. 304–306. -/
theorem differentiable_polylog_order {z : ℂ} (hz : z ∈ slitOne) :
    Differentiable ℂ (fun s : ℂ => polylog s z) := by
  intro s
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => polylog p.1 p.2) (s, z) :=
    analyticOnNhd_polylog_order_argument (s, z) ⟨mem_univ _, hz⟩
  have hp : AnalyticAt ℂ (fun t : ℂ => (t, z)) s := by fun_prop
  have hh : AnalyticAt ℂ ((fun p : ℂ × ℂ => polylog p.1 p.2) ∘ (fun t : ℂ => (t, z))) s :=
    h.comp_of_eq hp rfl
  exact hh.differentiableAt

/-- The complete Gamma-plus-zeta logarithmic expression has the removable value
at every positive integral order. Olver, Chapter 8, §7, pp. 304–306. Neither
singular term is totalized separately before the limit. -/
theorem tendsto_polylog_logarithmic_expression_nat {z : ℂ} (hz : z ∈ slitOne)
    (hz0 : z ≠ 0) (hlog : ‖log z‖ < 2 * Real.pi) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun s : ℂ => Gamma (1 - s) * (-log z) ^ (s - 1) +
      ∑' n : ℕ, riemannZeta (s - n) * log z ^ n / n.factorial) (𝓝[≠] (m : ℂ))
      (𝓝 (polylog m z)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hcont := (differentiable_polylog_order hz ((m + 1 : ℕ) : ℂ)).continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hball : ∀ᶠ s in 𝓝[≠] ((m + 1 : ℕ) : ℂ), s ∈ Metric.ball ((m + 1 : ℕ) : ℂ) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hball] with s hs hsball
  have hs' : s ≠ ((m + 1 : ℕ) : ℂ) := hs
  have hn : ∀ n : ℕ, s ≠ (n : ℂ) + 1 := by
    intro n hn
    have hnorm : ‖(((n : ℤ) - (m : ℤ) : ℤ) : ℂ)‖ < 1 := by
      push_cast
      simpa only [Metric.mem_ball, dist_eq_norm, hn, Nat.cast_add, Nat.cast_one,
        add_sub_add_right_eq_sub] using hsball
    rw [Complex.norm_intCast, ← Int.cast_abs] at hnorm
    have hi : |(n : ℤ) - (m : ℤ)| < 1 := by exact_mod_cast hnorm
    have he : (n : ℤ) - (m : ℤ) = 0 := Int.abs_lt_one_iff.mp hi
    apply hs'
    rw [hn]
    have hnm : n = m := by exact_mod_cast (sub_eq_zero.mp he)
    simp only [Nat.cast_add, Nat.cast_one, hnm]
  rw [(PolylogLogarithmic.hasSum_regularized hn hz hz0 hlog).tsum_eq]
  ring

end DLMF.Zeta
