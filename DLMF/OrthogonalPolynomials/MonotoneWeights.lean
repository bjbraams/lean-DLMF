/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal polynomials with a monotone weight

A real polynomial orthogonal to lower-degree polynomials satisfies a weighted endpoint bound
when the weight is nonnegative, continuous and increasing from the evaluation point to the
right endpoint. This is the differentiable-weight case of Szegő, *Orthogonal Polynomials*,
Theorem 7.2, cited in DLMF §18.2(xii).
-/

public noncomputable section

open Set MeasureTheory Polynomial Filter
open scoped Topology

namespace DLMF.OrthogonalPolynomials.MonotoneWeights

/-- Monic polynomial formed from a multiset of real roots. -/
private def rootProduct (s : Multiset ℝ) : ℝ[X] :=
  (s.map fun r => X - C r).prod

/-- The squared polynomial evaluation factors over the roots. -/
private theorem eval_rootProduct_sq (s : Multiset ℝ) (x : ℝ) :
    (rootProduct s).eval x ^ 2 = (s.map fun r => (x - r) ^ 2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [rootProduct]
  | cons r s ih =>
    simp only [rootProduct, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X,
      eval_C, mul_pow]
    rw [← rootProduct, ih]

/-- Multiset addition gives multiplication of root products. -/
private theorem rootProduct_add (s t : Multiset ℝ) :
    rootProduct (s + t) = rootProduct s * rootProduct t := by
  simp only [rootProduct, Multiset.map_add, Multiset.prod_add]

/-- The product of monic linear factors is monic. -/
private theorem rootProduct_monic (s : Multiset ℝ) : (rootProduct s).Monic :=
  monic_multiset_prod_of_monic s (fun r => X - C r) (fun r _ => monic_X_sub_C r)

/-- The squared root product increases to the right of all roots. -/
private theorem monotoneOn_sq_eval_rootProduct {x : ℝ} {s : Multiset ℝ}
    (hs : ∀ r ∈ s, r ≤ x) : MonotoneOn (fun t => (rootProduct s).eval t ^ 2) (Ici x) := by
  intro u hu v _ huv
  dsimp only
  rw [eval_rootProduct_sq, eval_rootProduct_sq]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => sq_nonneg _) fun r hr => by
    have hu' : x ≤ u := hu
    have hrx := hs r hr
    exact (sq_le_sq₀ (sub_nonneg.mpr (hrx.trans hu'))
      (sub_nonneg.mpr (hrx.trans (hu'.trans huv)))).mpr (sub_le_sub_right huv r)

/-- The squared root product decreases to the left of all roots. -/
private theorem antitoneOn_sq_eval_rootProduct {x : ℝ} {s : Multiset ℝ}
    (hs : ∀ r ∈ s, x ≤ r) : AntitoneOn (fun t => (rootProduct s).eval t ^ 2) (Iic x) := by
  intro u _ v hv huv
  dsimp only
  rw [eval_rootProduct_sq, eval_rootProduct_sq]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => sq_nonneg _) fun r hr => by
    have hv' : v ≤ x := hv
    have hvr := hv'.trans (hs r hr)
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2 * r - u - v by linarith)]

/-- Sign of the evaluation times the derivative to the left of the roots. -/
private theorem eval_derivative_mul_nonpos {x t : ℝ} {s : Multiset ℝ}
    (hs : ∀ r ∈ s, x ≤ r) (ht : t < x) :
    (rootProduct s).eval t * (rootProduct s).derivative.eval t ≤ 0 := by
  let q := rootProduct s
  have hD := ((q.hasDerivAt t).pow 2).hasDerivWithinAt (s := Iic x)
  have hmono := antitoneOn_sq_eval_rootProduct hs
  have hacc : AccPt t (𝓟 (Iic x)) := by
    have hN : Iic x ∈ 𝓝 t := Iic_mem_nhds ht
    simpa [AccPt, inf_assoc, inf_eq_left.mpr ((nhdsWithin_le_nhds).trans (le_principal_iff.mpr hN))]
      using (show (𝓝[≠] t).NeBot by infer_instance)
  have hle := hD.nonpos_of_antitoneOn hacc hmono
  norm_num at hle
  change _ ≤ 0
  linarith

/-- Derivative of a weighted squared polynomial. -/
private theorem hasDerivAt_mul_eval_sq {w : ℝ → ℝ} {w' y : ℝ} (h : HasDerivAt w w' y)
    (g : ℝ[X]) : HasDerivAt (fun z => w z * g.eval z ^ 2)
      (w' * g.eval y ^ 2 + w y * (2 * g.eval y * g.derivative.eval y)) y := by
  convert h.mul ((g.hasDerivAt y).pow 2) using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]

/-- Nonnegative integral of the weighted product of a polynomial and its derivative. -/
private theorem integral_weighted_product_derivative_nonneg {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    {W : ℝ → ℝ} {q : ℝ[X]} (hW : ContinuousOn W (Icc a b))
    (hW0 : ∀ y ∈ Icc a b, 0 ≤ W y)
    (hq : ∀ y < x, q.eval y * q.derivative.eval y ≤ 0)
    (horth : (∫ y in a..b, W y * q.eval y * q.derivative.eval y) = 0) :
    0 ≤ ∫ y in x..b, W y * q.eval y * q.derivative.eval y := by
  let H := fun y => W y * q.eval y * q.derivative.eval y
  have hc : ContinuousOn H (Icc a b) := (hW.mul q.continuous.continuousOn).mul
    q.derivative.continuous.continuousOn
  have hleft : (∫ y in a..x, H y) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    change H y ≤ 0
    simpa only [H, mul_assoc] using
      mul_nonpos_of_nonneg_of_nonpos (hW0 y ⟨hy.1.le, hy.2.le.trans hxb⟩) (hq y hy.2)
  have hcancel := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right hxb)).intervalIntegrable_of_Icc hax (μ := volume))
    ((hc.mono (Icc_subset_Icc_left hax)).intervalIntegrable_of_Icc hxb (μ := volume))
  change (∫ y in a..b, H y) = 0 at horth
  linarith

/-- An integral sign condition bounds the weighted square by its endpoint value. -/
private theorem weighted_square_le_of_integral_nonneg {x b : ℝ} (hxb : x ≤ b)
    {W W' : ℝ → ℝ} {q : ℝ[X]} (hW : ContinuousOn W (Icc x b))
    (hW' : ContinuousOn W' (Icc x b))
    (hder : ∀ y ∈ Ioo x b, HasDerivAt W (W' y) y)
    (hW'_nonneg : ∀ y ∈ Ioo x b, 0 ≤ W' y)
    (hnonneg : 0 ≤ ∫ y in x..b, W y * q.eval y * q.derivative.eval y) :
    W x * q.eval x ^ 2 ≤ W b * q.eval b ^ 2 := by
  let H := fun y => W y * q.eval y * q.derivative.eval y
  have hHcont : ContinuousOn H (Icc x b) := (hW.mul q.continuous.continuousOn).mul
    q.derivative.continuous.continuousOn
  have hD (y : ℝ) (hy : y ∈ Ioo x b) :
      HasDerivAt (fun z => W z * q.eval z ^ 2) (W' y * q.eval y ^ 2 + 2 * H y) y := by
    convert hasDerivAt_mul_eval_sq (hder y hy) q using 1
    dsimp only [H]
    ring
  have hI₁ : IntervalIntegrable (fun y => W' y * q.eval y ^ 2) volume x b :=
    (hW'.mul (q.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hxb
  have hI₂ := hHcont.intervalIntegrable_of_Icc hxb (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxb
    (hW.mul (q.continuous.continuousOn.pow 2)) hD (hI₁.add (hI₂.const_mul 2))
  rw [intervalIntegral.integral_add hI₁ (hI₂.const_mul 2),
    intervalIntegral.integral_const_mul] at hFTC
  have hfirst : 0 ≤ ∫ y in x..b, W' y * q.eval y ^ 2 := by
    rw [intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    exact mul_nonneg (hW'_nonneg y hy) (sq_nonneg _)
  simp only [Pi.mul_apply, Pi.pow_apply] at hFTC
  change 0 ≤ ∫ y in x..b, H y at hnonneg
  linarith

/-- Derivative sign estimate when all roots lie to the left. -/
private theorem nonneg_two_mul_eval_derivative_of_roots_le {x y : ℝ} {s : Multiset ℝ}
    (hs : ∀ r ∈ s, r ≤ x) (hy : x < y) (c : ℝ) :
    let g := C c * rootProduct s
    0 ≤ 2 * g.eval y * g.derivative.eval y := by
  intro g
  have hgm : MonotoneOn (fun z => g.eval z ^ 2) (Ici x) := by
    intro u hu v hv huv
    dsimp only
    simp only [g, eval_mul, eval_C, mul_pow]
    exact mul_le_mul_of_nonneg_left (monotoneOn_sq_eval_rootProduct hs hu hv huv) (sq_nonneg _)
  have hder_g := ((g.hasDerivAt y).pow 2).hasDerivWithinAt (s := Ici x)
  have hacc : AccPt y (𝓟 (Ici x)) := by
    have hN : Ici x ∈ 𝓝 y := Ici_mem_nhds hy
    simpa [AccPt, inf_assoc,
      inf_eq_left.mpr ((nhdsWithin_le_nhds).trans (le_principal_iff.mpr hN))]
      using (show (𝓝[≠] y).NeBot by infer_instance)
  have hgn := hder_g.nonneg_of_monotoneOn hacc hgm
  norm_num at hgn
  exact hgn

/-- The weighted square of an orthogonal polynomial with real roots is bounded by its value at
the right endpoint if the weight has nonnegative derivative on the intervening interval.
The zeros to the left of the test point are factored into the weight before applying
orthogonality. -/
theorem weighted_sq_eval_le_at_right_of_orthogonal_of_split {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    {w w' : ℝ → ℝ} (hcont : ContinuousOn w (Icc a b))
    (hcont' : ContinuousOn w' (Icc x b)) (hw : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw' : ∀ t ∈ Ioo x b, 0 ≤ w' t) (hder : ∀ t ∈ Ioo x b, HasDerivAt w (w' t) t)
    {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (horth : ∀ q : ℝ[X], q.degree < p.degree →
      ∫ t in a..b, w t * p.eval t * q.eval t = 0) :
    w x * p.eval x ^ 2 ≤ w b * p.eval b ^ 2 := by
  let s := p.roots.filter fun r => r ≤ x
  let t := p.roots.filter fun r => ¬ r ≤ x
  let g := C p.leadingCoeff * rootProduct s
  let q := rootProduct t
  have hpq : p = g * q := by
    dsimp only [g, q]
    rw [mul_assoc, ← rootProduct_add, show s + t = p.roots from Multiset.filter_add_not _ _]
    exact hs.eq_prod_roots
  have hg : g ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
    (rootProduct_monic s).ne_zero
  have hq : q ≠ 0 := (rootProduct_monic t).ne_zero
  let W := fun y => w y * g.eval y ^ 2
  let W' := fun y => w' y * g.eval y ^ 2 + w y * (2 * g.eval y * g.derivative.eval y)
  have hW : ContinuousOn W (Icc a b) := hcont.mul (g.continuous.continuousOn.pow 2)
  have hW' : ContinuousOn W' (Icc x b) := by
    have hc := hcont.mono (Icc_subset_Icc_left hax)
    exact (hcont'.mul (g.continuous.continuousOn.pow 2)).add
      (hc.mul ((continuousOn_const.mul g.continuous.continuousOn).mul
        g.derivative.continuous.continuousOn))
  have horth' : (∫ y in a..b, W y * q.eval y * q.derivative.eval y) = 0 := by
    by_cases hqd : q.derivative = 0
    · simp [hqd]
    have hdeg : (g * q.derivative).degree < p.degree := by
      have hgd : (g * q.derivative).degree = g.degree + q.derivative.degree := degree_mul
      have hgp : p.degree = g.degree + q.degree := hpq ▸ degree_mul
      rw [hgd, hgp]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hg) (degree_derivative_lt hq)
    have heq : (fun y => W y * q.eval y * q.derivative.eval y) =
        fun y => w y * p.eval y * (g * q.derivative).eval y := by
      funext y
      simp only [W, hpq, eval_mul]
      ring
    rw [heq]
    exact horth _ hdeg
  have hI := integral_weighted_product_derivative_nonneg hax hxb hW
    (fun y hy => mul_nonneg (hw y hy) (sq_nonneg _))
    (fun _ hy => eval_derivative_mul_nonpos
      (fun r hr => (lt_of_not_ge (Multiset.mem_filter.mp hr).2).le) hy) horth'
  have hineq := weighted_square_le_of_integral_nonneg hxb (hW.mono (Icc_subset_Icc_left hax))
    hW' (fun y hy => hasDerivAt_mul_eval_sq (hder y hy) g)
    (fun y hy => add_nonneg (mul_nonneg (hw' y hy) (sq_nonneg _))
      (mul_nonneg (hw y ⟨hax.trans hy.1.le, hy.2.le⟩)
        (nonneg_two_mul_eval_derivative_of_roots_le
          (fun r hr => (Multiset.mem_filter.mp hr).2) hy.1 p.leadingCoeff))) hI
  have hprod (y : ℝ) : W y * q.eval y ^ 2 = w y * p.eval y ^ 2 := by
    simp only [W, hpq, eval_mul]
    ring
  rwa [hprod, hprod] at hineq

end DLMF.OrthogonalPolynomials.MonotoneWeights
