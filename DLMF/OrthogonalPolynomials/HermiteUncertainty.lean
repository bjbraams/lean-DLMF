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
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space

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

/-- The generalized Hermite functions form an orthonormal basis of `L²(ℝ)`.
Andrews–Askey–Roy, *Special Functions*, Chapter 6, Exercise 52. Completeness is stated as dense
linear span. -/
theorem orthonormal_generalizedHermiteLp {α : ℝ} (hα : -1 < α) :
    Orthonormal ℂ (generalizedHermiteLp α) ∧
      Dense (Submodule.span ℂ (Set.range (generalizedHermiteLp α)) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  sorry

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
