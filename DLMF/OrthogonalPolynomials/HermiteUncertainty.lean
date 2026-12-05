/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Function.L2Space
public import DLMF.OrthogonalPolynomials.ClassicalWeights
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis

/-!
# Hardy's and Roosenraad's Hermite uncertainty theorems

The named results in Andrews, Askey and Roy, *Special Functions*, Chapter 6,
Exercises 51–52. The generalized transform is defined by its actual spectral
series in `L²`, with the positive Fourier phase `i^j`.
-/

public section

open MeasureTheory Filter
open scoped Topology Real ContDiff Classical

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-- Roosenraad's even and odd generalized Hermite functions, with the normalization
of Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52, p. 354. The parameter range is `α
> -1`. -/
@[expose]
def generalizedHermiteFunction (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if j % 2 = 0 then
    Real.sqrt ((j / 2).factorial / Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 1)) *
      |x| ^ (α + 1 / 2) * Real.exp (-x ^ 2 / 2) *
      (laguerreExtended α (j / 2) (x ^ 2)).re
  else
    Real.sqrt ((j / 2).factorial / Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 2)) *
      |x| ^ (α + 1 / 2) * x * Real.exp (-x ^ 2 / 2) *
      (laguerreExtended (α + 1) (j / 2) (x ^ 2)).re

/-- The explicit even and odd Laguerre formulas. -/
theorem generalizedHermiteFunction_def (α : ℝ) (j : ℕ) (x : ℝ) :
    generalizedHermiteFunction α j x =
      if j % 2 = 0 then
        Real.sqrt ((j / 2).factorial / Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 1)) *
          |x| ^ (α + 1 / 2) * Real.exp (-x ^ 2 / 2) *
          (laguerreExtended α (j / 2) (x ^ 2)).re
      else
        Real.sqrt ((j / 2).factorial / Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 2)) *
          |x| ^ (α + 1 / 2) * x * Real.exp (-x ^ 2 / 2) *
          (laguerreExtended (α + 1) (j / 2) (x ^ 2)).re := rfl

/-- The canonical `L²` lift of a generalized Hermite function, totalized by zero if
it is not square integrable. Andrews–Askey–Roy, Chapter 6, Exercise 52.
The square-integrability theorem identifies the lift throughout `α > -1`. -/
@[expose]
def generalizedHermiteLp (α : ℝ) (j : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if h : MemLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ)) 2 volume then
    h.toLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ))
  else 0

/-- `generalizedHermiteLp` unfolds to its defining formula. -/
theorem generalizedHermiteLp_def (α : ℝ) (j : ℕ) :
    generalizedHermiteLp α j =
      if h : MemLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ)) 2 volume then
          h.toLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ))
        else 0 := rfl

/-- The `L²` lift agrees with `MemLp.toLp` whenever the function is square integrable. -/
theorem generalizedHermiteLp_eq_toLp (α : ℝ) (j : ℕ)
    (h : MemLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ)) 2 volume) :
    generalizedHermiteLp α j = h.toLp
      (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ)) := by
  simp [generalizedHermiteLp, h]

open Set in
/-- The even Gaussian moment function `|x|^s exp(-b x²)` is integrable for `s > -1`. -/
theorem integrable_abs_rpow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : -1 < s) :
    Integrable fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2) := by
  have hI : IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun
      (fun x hx => by simp only [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hI⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, neg_sq, abs_neg, neg_preimage, neg_Iio, neg_zero] using hI

/-- The function `|x|^t exp(-x²/2)` is square integrable for `t > -1/2`. -/
theorem memLp_two_abs_rpow_mul_exp_neg_sq_div_two {t : ℝ} (ht : -1 / 2 < t) :
    MemLp (fun x : ℝ => |x| ^ t * Real.exp (-x ^ 2 / 2)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ t * Real.exp (-x ^ 2 / 2)) volume :=
    (((continuous_abs.measurable.pow_const t).mul
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).measurable)
      ).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (integrable_abs_rpow_mul_exp_neg_mul_sq one_pos (s := 2 * t) (by linarith)).congr
    (Eventually.of_forall fun x => ?_)
  simp only
  rw [mul_pow, ← Real.rpow_natCast (|x| ^ t), ← Real.rpow_mul (abs_nonneg x), ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The function `|x|^t x^m exp(-x²/2)` is square integrable for `t > -1/2`. -/
theorem memLp_two_abs_rpow_mul_pow_mul_exp_neg_sq_div_two {t : ℝ} (ht : -1 / 2 < t) (m : ℕ) :
    MemLp (fun x : ℝ => |x| ^ t * x ^ m * Real.exp (-x ^ 2 / 2)) 2 volume := by
  refine (memLp_two_abs_rpow_mul_exp_neg_sq_div_two (t := t + m)
    (by have := Nat.cast_nonneg (α := ℝ) m; linarith)).congr_norm
    ((((continuous_abs.measurable.pow_const t).mul (measurable_id.pow_const m)).mul
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).measurable)
      ).aestronglyMeasurable
    ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx) _), abs_of_pos (Real.rpow_pos_of_pos
      (abs_pos.mpr hx) _), Real.rpow_add (abs_pos.mpr hx), Real.rpow_natCast]

/-- The generalized Hermite functions are square integrable.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. -/
theorem memLp_generalizedHermiteFunction {α : ℝ} (hα : -1 < α) (j : ℕ) :
    MemLp (fun x : ℝ => (generalizedHermiteFunction α j x : ℂ)) 2 volume := by
  have hre (β : ℂ) (n : ℕ) (x : ℝ) : (laguerreExtended β n ((x : ℂ) ^ 2)).re =
      ∑ k ∈ Finset.range (n + 1), (DLMF.Hypergeometric.pochhammer (β + k + 1) (n - k) /
        ((k.factorial : ℂ) * (n - k).factorial)).re * (-x ^ 2) ^ k := by
    rw [laguerreExtended_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (-(x : ℂ) ^ 2) ^ k = (((-x ^ 2) ^ k : ℝ) : ℂ) by push_cast; ring,
      Complex.re_mul_ofReal]
  have hS (c t : ℝ) (e n : ℕ) (a : ℕ → ℝ) (ht : -1 / 2 < t) :
      MemLp (fun x : ℝ => c * |x| ^ t * x ^ e * Real.exp (-x ^ 2 / 2) *
        ∑ k ∈ Finset.range (n + 1), a k * (-x ^ 2) ^ k) 2 volume := by
    have h : (fun x : ℝ => c * |x| ^ t * x ^ e * Real.exp (-x ^ 2 / 2) *
        ∑ k ∈ Finset.range (n + 1), a k * (-x ^ 2) ^ k) = fun x =>
        ∑ k ∈ Finset.range (n + 1), (c * a k * (-1) ^ k) *
          (|x| ^ t * x ^ (e + 2 * k) * Real.exp (-x ^ 2 / 2)) := by
      funext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h]
    exact memLp_finsetSum _ fun k _ =>
      (memLp_two_abs_rpow_mul_pow_mul_exp_neg_sq_div_two ht _).const_mul _
  refine MemLp.ofReal (f := generalizedHermiteFunction α j) ?_
  rw [show generalizedHermiteFunction α j = _ from funext (generalizedHermiteFunction_def α j)]
  split_ifs
  · simp_rw [hre]
    simpa using hS _ (α + 1 / 2) 0 _ _ (by linarith)
  · simp_rw [hre]
    simpa using hS _ (α + 1 / 2) 1 _ _ (by linarith)

section GeneralizedHermiteBasis

open Polynomial Set
open scoped Nat

/-- Orthogonality and squared norm of the real Laguerre polynomials on `(0, ∞)` for the weight
`y^β e^{-y}`: the integral is `Γ(l + β + 1)/l!` on the diagonal and `0` off it. -/
theorem integral_Ioi_laguerreReal_mul {β : ℝ} (hβ : -1 < β) (k l : ℕ) :
    (∫ y in Ioi (0 : ℝ), y ^ β * Real.exp (-y) *
      ((laguerreRealPolynomial β k).eval y * (laguerreRealPolynomial β l).eval y)) =
      if k = l then Real.Gamma (l + β + 1) / l ! else 0 := by
  have hpt : ∀ y ∈ Ioi (0 : ℝ), (((y ^ β * Real.exp (-y) *
      ((laguerreRealPolynomial β k).eval y * (laguerreRealPolynomial β l).eval y) : ℝ)) : ℂ) =
      laguerrePolynomialL β k y * laguerrePolynomialL β l y * (y : ℂ) ^ (β : ℂ) *
        Complex.exp (-(y : ℂ)) := by
    intro y hy
    push_cast
    rw [eval_laguerreRealPolynomial, eval_laguerreRealPolynomial,
      Complex.ofReal_cpow (le_of_lt hy)]
    ring
  have hc := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hpt
  rw [integral_complex_ofReal] at hc
  split_ifs with hkl
  · subst hkl
    have hn := laguerrePolynomialL_norm hβ k
    have h2 : (∫ y in Ioi (0 : ℝ), laguerrePolynomialL β k y * laguerrePolynomialL β k y *
        (y : ℂ) ^ (β : ℂ) * Complex.exp (-(y : ℂ))) =
        ∫ y in Ioi (0 : ℝ), laguerrePolynomialL β k y ^ 2 * Complex.exp (-(y : ℂ)) *
          (y : ℂ) ^ (β : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    rw [h2, hn] at hc
    have hG : Complex.Gamma (k + (β : ℂ) + 1) = ((Real.Gamma (k + β + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    rw [hG] at hc
    exact_mod_cast hc
  · rw [laguerrePolynomialL_orthogonal hβ hkl] at hc
    exact_mod_cast hc

/-- The Laguerre orthogonality relation transported to `ℝ` by `y = x²`: for the weight
`|x|^(2β+1) e^{-x²}` the polynomials `L_k^{(β)}(x²)` are orthogonal with squared norm
`Γ(k + β + 1)/k!`. -/
theorem integral_abs_rpow_laguerreReal_sq_mul {β : ℝ} (hβ : -1 < β) (k l : ℕ) :
    (∫ x : ℝ, |x| ^ (2 * β + 1) * Real.exp (-x ^ 2) *
      ((laguerreRealPolynomial β k).eval (x ^ 2) * (laguerreRealPolynomial β l).eval (x ^ 2))) =
      if k = l then Real.Gamma (l + β + 1) / l ! else 0 := by
  set F : ℝ → ℝ := fun t => t ^ (2 * β + 1) * Real.exp (-t ^ 2) *
    ((laguerreRealPolynomial β k).eval (t ^ 2) * (laguerreRealPolynomial β l).eval (t ^ 2))
  have hF : (fun x : ℝ => |x| ^ (2 * β + 1) * Real.exp (-x ^ 2) *
      ((laguerreRealPolynomial β k).eval (x ^ 2) * (laguerreRealPolynomial β l).eval (x ^ 2))) =
      fun x => F |x| := by
    funext x
    simp only [F, sq_abs]
  set g : ℝ → ℝ := fun y => (1 / 2 : ℝ) * (y ^ β * Real.exp (-y) *
      ((laguerreRealPolynomial β k).eval y * (laguerreRealPolynomial β l).eval y))
  have hsub := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) = F x := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [F, g, smul_eq_mul, Real.rpow_two]
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_add hx, Real.rpow_one]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at hsub
  rw [hF, integral_comp_abs (f := F), hsub, integral_const_mul,
    integral_Ioi_laguerreReal_mul hβ]
  split_ifs <;> ring

/-- The polynomial factor of the generalized Hermite functions. -/
noncomputable def generalizedHermitePolynomial (α : ℝ) (j : ℕ) : ℝ[X] :=
  if j % 2 = 0 then (laguerreRealPolynomial α (j / 2)).comp (X ^ 2)
  else X * (laguerreRealPolynomial (α + 1) (j / 2)).comp (X ^ 2)

/-- The squared norm of `generalizedHermitePolynomial` for the weight `|x|^(2α+1) e^{-x²}`. -/
noncomputable def generalizedHermiteNormSq (α : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 1) / (j / 2).factorial
  else Real.Gamma (((j / 2 : ℕ) : ℝ) + α + 2) / (j / 2).factorial

/-- An even and an odd generalized Hermite polynomial are orthogonal for the even weight
`|x|^(2α+1) e^{-x²}`, since the integrand is odd. -/
theorem integral_generalizedHermitePolynomial_odd {α : ℝ} {m n : ℕ} (hm : m % 2 = 0)
    (hn : n % 2 = 1) :
    (∫ x : ℝ, (generalizedHermitePolynomial α m).eval x *
      (generalizedHermitePolynomial α n).eval x * (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2))) =
      0 := by
  set g : ℝ → ℝ := fun x => (generalizedHermitePolynomial α m).eval x *
      (generalizedHermitePolynomial α n).eval x * (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2))
  have hodd : ∀ x, g (-x) = -g x := by
    intro x
    simp only [g, generalizedHermitePolynomial, hm, hn, ite_true, one_ne_zero, ite_false,
      eval_comp, eval_mul, eval_pow, eval_X, neg_sq, abs_neg]
    ring
  have h := integral_neg_eq_self g (volume : Measure ℝ)
  simp only [hodd, integral_neg] at h
  change ∫ x, g x = 0
  linarith

/-- The orthogonality relation of the generalized Hermite polynomials for the weight
`|x|^(2α+1) e^{-x²}` on `ℝ`, with squared norms `generalizedHermiteNormSq`. -/
theorem integral_generalizedHermitePolynomial_mul {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    (∫ x : ℝ, (generalizedHermitePolynomial α m).eval x *
      (generalizedHermitePolynomial α n).eval x * (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2))) =
      if m = n then generalizedHermiteNormSq α n else 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hiff : m = n ↔ m / 2 = n / 2 := by omega
    have h := integral_abs_rpow_laguerreReal_sq_mul hα (m / 2) (n / 2)
    simp only [generalizedHermitePolynomial, generalizedHermiteNormSq, hm, hn, ite_true,
      eval_comp, eval_pow, eval_X]
    rw [if_congr hiff rfl rfl, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  · rw [integral_generalizedHermitePolynomial_odd hm hn]
    simp only [show m ≠ n by omega, ↓reduceIte]
  · have h := integral_generalizedHermitePolynomial_odd (α := α) hn hm
    simp only [show m ≠ n by omega, ↓reduceIte]
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  · have hiff : m = n ↔ m / 2 = n / 2 := by omega
    have h := integral_abs_rpow_laguerreReal_sq_mul (β := α + 1) (by linarith) (m / 2) (n / 2)
    simp only [generalizedHermitePolynomial, generalizedHermiteNormSq, hm, hn, one_ne_zero,
      ite_false, eval_comp, eval_mul, eval_pow, eval_X]
    rw [if_congr hiff rfl rfl, show ((n / 2 : ℕ) : ℝ) + α + 2 = (n / 2 : ℕ) + (α + 1) + 1 by ring,
      ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx2 : x * x = |x| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs, sq]
    have habs : |x| ^ (2 * (α + 1) + 1) = |x| ^ (2 * α + 1) * |x| ^ (2 : ℝ) := by
      rw [← Real.rpow_add' (abs_nonneg x) (by linarith)]
      ring_nf
    simp only
    rw [habs, ← hx2]
    ring

/-- The `j`-th generalized Hermite polynomial has degree exactly `j`. -/
theorem degree_generalizedHermitePolynomial {α : ℝ} (hα : -1 < α) (j : ℕ) :
    (generalizedHermitePolynomial α j).degree = (j : WithBot ℕ) := by
  have hcomp (β : ℝ) (hβ : -1 < β) (k : ℕ) :
      ((laguerreRealPolynomial β k).comp (X ^ 2)).degree = ((2 * k : ℕ) : WithBot ℕ) := by
    rw [degree_comp (by rw [degree_X_pow]; norm_num), degree_X_pow,
      degree_eq_natDegree (laguerreRealPolynomial_ne_zero hβ k),
      laguerreRealPolynomial_natDegree hβ k]
    norm_cast
    ring
  unfold generalizedHermitePolynomial
  split_ifs with hj
  · rw [hcomp α hα]
    congr 1
    omega
  · rw [degree_mul, degree_X, hcomp (α + 1) (by linarith)]
    norm_cast
    omega

/-- The squared norms of the generalized Hermite polynomials are positive. -/
theorem generalizedHermiteNormSq_pos {α : ℝ} (hα : -1 < α) (j : ℕ) :
    0 < generalizedHermiteNormSq α j := by
  unfold generalizedHermiteNormSq
  have hk : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  split_ifs
  · exact div_pos (Real.Gamma_pos_of_pos (by linarith [hk])) (by positivity)
  · exact div_pos (Real.Gamma_pos_of_pos (by linarith [hk])) (by positivity)

/-- The weight `|x|^(2α+1) e^{-x²}` has a finite exponential moment, which gives the
completeness of the polynomials in the weighted `L²` space. -/
theorem integrable_exp_abs_generalizedHermiteWeight {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : ℝ => Real.exp (1 * |x|))
      (volume.withDensity fun x => ENNReal.ofReal (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2))) := by
  have hwm : Measurable fun x : ℝ => |x| ^ (2 * α + 1) * Real.exp (-x ^ 2) :=
    (continuous_abs.measurable.pow_const _).mul
      (Continuous.measurable (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)))
  rw [show (fun x : ℝ => ENNReal.ofReal (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2))) =
      fun x => ((Real.toNNReal (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2)) : NNReal) : ENNReal)
      from rfl, integrable_withDensity_iff_integrable_smul hwm.real_toNNReal]
  have hb := (integrable_abs_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := 2 * α + 1) (by linarith)).const_mul (Real.exp (1 / 2))
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (hwm.real_toNNReal.coe_nnreal_real.smul
      (Continuous.measurable (by fun_prop : Continuous fun x : ℝ => Real.exp (1 * |x|))))
      |>.aestronglyMeasurable
  · have hw0 : 0 ≤ |x| ^ (2 * α + 1) * Real.exp (-x ^ 2) := by positivity
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hw0, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have he : Real.exp (-x ^ 2) * Real.exp (1 * |x|) ≤
        Real.exp (1 / 2) * Real.exp (-(1 / 2) * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    calc |x| ^ (2 * α + 1) * Real.exp (-x ^ 2) * Real.exp (1 * |x|) =
        |x| ^ (2 * α + 1) * (Real.exp (-x ^ 2) * Real.exp (1 * |x|)) := by ring
      _ ≤ |x| ^ (2 * α + 1) * (Real.exp (1 / 2) * Real.exp (-(1 / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring

/-- The `√w`-envelope of the normalized generalized Hermite polynomial is Roosenraad's
generalized Hermite function. -/
theorem generalizedHermitePolynomial_mul_sqrt_eq {α : ℝ} (hα : -1 < α) (j : ℕ) (x : ℝ) :
    (generalizedHermitePolynomial α j).eval x *
        Real.sqrt (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2)) /
      Real.sqrt (generalizedHermiteNormSq α j) = generalizedHermiteFunction α j x := by
  have hne (β : ℝ) (hβ : -1 < β) : ∀ k : ℕ, (β : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
      Complex.natCast_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hL (β : ℝ) (hβ : -1 < β) (k : ℕ) :
      (laguerreExtended β k ((x : ℂ) ^ 2)).re = (laguerreRealPolynomial β k).eval (x ^ 2) := by
    rw [laguerreExtended_eq (hne β hβ), show ((x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ← eval_laguerreRealPolynomial, Complex.ofReal_re]
  have hsq : Real.sqrt (|x| ^ (2 * α + 1) * Real.exp (-x ^ 2)) =
      |x| ^ (α + 1 / 2) * Real.exp (-x ^ 2 / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (abs_nonneg x), ← Real.exp_mul]
    congr 2 <;> ring
  have hc (a b : ℝ) : Real.sqrt (b / a) = (Real.sqrt (a / b))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [generalizedHermiteFunction_def, hsq, generalizedHermitePolynomial, generalizedHermiteNormSq]
  split_ifs
  · rw [hL α hα, eval_comp, eval_pow, eval_X, hc (Real.Gamma _) ((j / 2).factorial : ℝ)]
    ring
  · rw [show ((α : ℂ) + 1) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl, hL (α + 1) (by linarith),
      eval_mul, eval_X, eval_comp, eval_pow, eval_X, hc (Real.Gamma _) ((j / 2).factorial : ℝ)]
    ring

end GeneralizedHermiteBasis

open Polynomial in
/-- The generalized Hermite functions form an orthonormal basis of `L²(ℝ)`.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. Completeness is stated as dense
linear span. -/
theorem orthonormal_generalizedHermiteLp {α : ℝ} (hα : -1 < α) :
    Orthonormal ℂ (generalizedHermiteLp α) ∧
      Dense (Submodule.span ℂ (Set.range (generalizedHermiteLp α)) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  set w : ℝ → ℝ := fun x => |x| ^ (2 * α + 1) * Real.exp (-x ^ 2)
  set q : ℕ → ℝ[X] := generalizedHermitePolynomial α
  set c : ℕ → ℝ := generalizedHermiteNormSq α
  have hwm : Measurable w := (continuous_abs.measurable.pow_const _).mul
    (Continuous.measurable (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2)))
  have hwpos : ∀ᵐ x : ℝ, 0 < w x := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.exp_pos _)
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|))
      (volume.withDensity fun x => ENNReal.ofReal (w x)) :=
    ⟨1, one_pos, integrable_exp_abs_generalizedHermiteWeight hα⟩
  have hmem := fun n => TauCeti.memLp_two_bareNormalized (𝕜 := ℂ) hexp q c n
  set b := TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℂ) (μ := volume)
    (fun n x => (q n).eval x) w c hwpos hwm.aemeasurable
    (generalizedHermiteNormSq_pos hα)
    (fun m n => integral_generalizedHermitePolynomial_mul hα m n) hmem
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot q w c
      (degree_generalizedHermitePolynomial hα) (generalizedHermiteNormSq_pos hα) hexp hmem)
  have hb : ⇑b = generalizedHermiteLp α := by
    funext n
    rw [generalizedHermiteLp_eq_toLp α n (memLp_generalizedHermiteFunction hα n)]
    refine Lp.ext ?_
    filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℂ) (μ := volume)
      (fun n x => (q n).eval x) w c hwpos hwm.aemeasurable
      (generalizedHermiteNormSq_pos hα)
      (fun m n => integral_generalizedHermitePolynomial_mul hα m n) hmem
      (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot q w c
        (degree_generalizedHermitePolynomial hα) (generalizedHermiteNormSq_pos hα) hexp hmem) n,
      (memLp_generalizedHermiteFunction hα n).coeFn_toLp] with x hx hx'
    rw [hx, hx', generalizedHermitePolynomial_mul_sqrt_eq hα]
    rfl
  refine ⟨hb ▸ b.orthonormal, ?_⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hb]
  exact b.dense_span

/-- Roosenraad's generalized Fourier transform as the spectral series in `L²`.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. -/
@[expose]
def roosenraadTransform (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ∑' j : ℕ, (Complex.I ^ j * inner ℂ (generalizedHermiteLp α j) f) •
    generalizedHermiteLp α j

/-- The spectral-series formula defining the transform. -/
theorem roosenraadTransform_def (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    roosenraadTransform α f =
      ∑' j : ℕ, (Complex.I ^ j * inner ℂ (generalizedHermiteLp α j) f) •
        generalizedHermiteLp α j := rfl

/-- The spectral series converges and defines the unique unitary basis action.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. -/
theorem exists_unitary_roosenraadTransform {α : ℝ} (hα : -1 < α) :
    ∃ R : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      (∀ f, R f = roosenraadTransform α f ∧
        HasSum (fun j : ℕ =>
          (Complex.I ^ j * inner ℂ (generalizedHermiteLp α j) f) •
            generalizedHermiteLp α j) (R f)) ∧
      ∀ j : ℕ, R (generalizedHermiteLp α j) = Complex.I ^ j •
        generalizedHermiteLp α j := by
  obtain ⟨hon, hdense⟩ := orthonormal_generalizedHermiteLp hα
  set v := generalizedHermiteLp α
  set w : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun j => Complex.I ^ j • v j
  have hI (j : ℕ) : ‖Complex.I ^ j‖ = 1 := by simp
  have honw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite] at hon ⊢
    intro i j
    simp only [w, inner_smul_left, inner_smul_right, hon i j]
    split_ifs with hij
    · subst hij
      rw [mul_one, RCLike.mul_conj, hI]
      simp
    · simp
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [top_le_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hdense
  have hspw : ⊤ ≤ (Submodule.span ℂ (Set.range w)).topologicalClosure := by
    refine hsp.trans (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
    rintro _ ⟨j, rfl⟩
    have hv : v j = (Complex.I ^ j)⁻¹ • w j := by
      simp only [w, smul_smul]
      rw [inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set b := HilbertBasis.mk hon hsp
  set b' := HilbertBasis.mk honw hspw
  have hb : ⇑b = v := HilbertBasis.coe_mk hon hsp
  have hb' : ⇑b' = w := HilbertBasis.coe_mk honw hspw
  refine ⟨b.repr.trans b'.repr.symm, ?_, fun j => ?_⟩
  · have hsum (f : Lp ℂ 2 (volume : Measure ℝ)) : HasSum (fun j : ℕ =>
        (Complex.I ^ j * inner ℂ (v j) f) • v j) ((b.repr.trans b'.repr.symm) f) := by
      have := b'.hasSum_repr_symm (b.repr f)
      simp only [hb', w, b.repr_apply_apply, hb, smul_smul, mul_comm (inner ℂ _ f)] at this
      exact this
    exact fun f => ⟨(hsum f).tsum_eq.symm, hsum f⟩
  · classical
    rw [LinearIsometryEquiv.trans_apply, ← hb, b.repr_self, b'.repr_symm_single, hb', hb]

/-- The Bessel-kernel representation of the generalized Fourier transform.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. Equality of `L²` representatives
holds almost everywhere. -/
theorem roosenraadTransform_eq_integral {α : ℝ} (hα : -1 < α) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hzero : (0 : ℝ) ∉ tsupport f) (hf₂ : MemLp f 2 volume) :
    ∀ᵐ t : ℝ, t ≠ 0 →
      roosenraadTransform α (hf₂.toLp f) t =
        (1 / 2 : ℂ) * ∫ x : ℝ, f x * (Real.sqrt |x * t| : ℂ) *
          (Complex.besselJ α ((|x * t| : ℝ) : ℂ) + Complex.I * ((SignType.sign (x * t) : ℝ) : ℂ) *
            Complex.besselJ (α + 1) ((|x * t| : ℝ) : ℂ)) := by
  sorry

/-- Hardy's polynomial-Gaussian uncertainty theorem. Andrews–Askey–Roy,
*Special Functions*, Chapter 6, Exercise 51.
The transform uses `exp(ixt)/sqrt(2π)`. -/
theorem exists_finite_hermite_expansion_of_gaussian_bounds (f : ℝ → ℂ)
    (hf₂ : MemLp f 2 volume) {m : ℝ} (hm : 0 ≤ m)
    (hbound : f =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ m * Real.exp (-x ^ 2 / 2)))
    (hfourier : (fun t : ℝ =>
      FourierTransform.fourierInv f (t / (2 * Real.pi)) / Real.sqrt (2 * Real.pi))
      =O[cocompact ℝ] (fun t : ℝ => |t| ^ m * Real.exp (-t ^ 2 / 2))) :
    ∃ N : ℕ, ∃ c : Fin N → ℂ, ∀ᵐ x : ℝ,
      f x = ∑ j : Fin N, c j * (Real.exp (-x ^ 2 / 2) : ℂ) *
        DLMF.Confluent.hermitePolynomialHEval j x := by
  sorry

/-- Roosenraad's polynomial-Gaussian uncertainty theorem. Andrews–Askey–Roy,
*Special Functions*, Chapter 6, Exercise 52, p. 354. -/
theorem exists_finite_generalizedHermite_expansion_of_gaussian_bounds
    {α : ℝ} (hα : -1 < α) (f : Lp ℂ 2 (volume : Measure ℝ))
    {m : ℝ} (hm : 0 < m)
    (hbound : (fun x : ℝ => f x) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (m + α + 1 / 2) * Real.exp (-x ^ 2 / 2)))
    (htransform : (fun x : ℝ => roosenraadTransform α f x) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (m + α + 1 / 2) * Real.exp (-x ^ 2 / 2))) :
    ∃ N : ℕ, ∃ c : Fin N → ℂ, f = ∑ j : Fin N, c j • generalizedHermiteLp α j := by
  sorry

end DLMF.OrthogonalPolynomials
