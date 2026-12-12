/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Spheroidal.Existence
import DLMF.OrthogonalPolynomials.ClassicalInstances
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Hilbert basis estimates for spheroidal expansion

A square-summable change of an orthonormal basis defines an isometry that differs from the
identity by a compact operator. The Fredholm alternative makes the isometry surjective.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace DLMF.Spheroidal

open DLMF.OrthogonalPolynomials

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal family that differs from a Hilbert basis by a square-summable sequence is
itself a Hilbert basis. -/
private theorem exists_hilbertBasis_of_summable_sq_sub [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {v : ℕ → H} (hv : Orthonormal ℝ v) (hs : Summable fun j =>
      ‖v j - b j‖ ^ 2) :
    ∃ B : HilbertBasis ℕ ℝ H, ⇑B = v := by
  let T : H →ₗᵢ[ℝ] H := hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hTv (j : ℕ) : T (b j) = v j := by
    change hv.orthogonalFamily.linearIsometry (b.repr (b j)) = _
    rw [b.repr_self, hv.orthogonalFamily.linearIsometry_apply_single,
      LinearIsometry.toSpanSingleton_apply, one_smul]
  let K : H →L[ℝ] H := 1 - T.toContinuousLinearMap
  have hk : IsCompactOperator K := by
    apply ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    rw [K.hilbertSchmidtEnergy_ne_top_iff_summable b]
    have he (j : ℕ) : K (b j) = b j - v j := by simp [K, hTv]
    simpa only [he, norm_sub_rev] using hs
  have hsurj : Function.Surjective T := by
    rcases hk.hasEigenvalue_or_mem_resolventSet (show (1 : ℝ) ≠ 0 from one_ne_zero) with he | hr
    · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
      have hx' : x - T x = x := by simpa [K] using hx.apply_eq_smul
      have hTx : T x = 0 := by
        exact sub_eq_self.mp hx'
      exact False.elim (hx.2 (T.injective (hTx.trans (map_zero T).symm)))
    · rw [spectrum.mem_resolventSet_iff, map_one, show 1 - K = T.toContinuousLinearMap by
      simp [K], ContinuousLinearMap.isUnit_iff_bijective] at hr
      exact hr.2
  let U := LinearIsometryEquiv.ofSurjective T hsurj
  let B : HilbertBasis ℕ ℝ H := ⟨U.symm.trans b.repr⟩
  refine ⟨B, funext fun j => ?_⟩
  have he : B j = U (b j) := by
    rw [← B.repr_symm_single, ← b.repr_symm_single]
    rfl
  exact he.trans (hTv j)

/-- In a real Hilbert space, a change of sign makes the diagonal inner product nonnegative. -/
private def positiveInnerSign (a : ℝ) : ℝ := if a < 0 then -1 else 1

/-- The sign choice has unit modulus even at zero. -/
private theorem abs_positiveInnerSign (a : ℝ) : |positiveInnerSign a| = 1 := by
  by_cases h : a < 0 <;> simp [positiveInnerSign, h]

/-- The sign choice makes the product nonnegative. -/
private theorem positiveInnerSign_mul (a : ℝ) : positiveInnerSign a * a = |a| := by
  by_cases h : a < 0
  · simp [positiveInnerSign, h, abs_of_neg h]
  · simp [positiveInnerSign, h, abs_of_nonneg (le_of_not_gt h)]

/-- A bound on the off-diagonal coordinates bounds the change of a normalized vector, up to sign. -/
private theorem norm_sq_positiveInnerSign_smul_sub_le (b : HilbertBasis ℕ ℝ H) (i : ℕ)
    (v w : H) (r : ℝ) (hv : ‖v‖ = 1) (hw : ‖w‖ ≤ 1)
    (hcoeff : ∀ j, j ≠ i → |⟪b j, v⟫_ℝ| ≤ r * |⟪b j, w⟫_ℝ|) :
    ‖positiveInnerSign ⟪b i, v⟫_ℝ • v - b i‖ ^ 2 ≤ 2 * r ^ 2 := by
  classical
  let c := ⟪b i, v⟫_ℝ
  let z := v - c • b i
  have hbn := b.orthonormal.1 i
  have hcoord (j : ℕ) : ⟪b j, z⟫_ℝ = if j = i then 0 else ⟪b j, v⟫_ℝ := by
    rw [show z = v - c • b i from rfl, inner_sub_right, inner_smul_right,
      (orthonormal_iff_ite.mp b.orthonormal) j i]
    split_ifs with hj
    · subst j
      dsimp only [c]
      ring
    · ring
  have hsum (x : H) : HasSum (fun j => ⟪b j, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
    simpa only [sq, real_inner_comm x, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner x x
  have hi (j : ℕ) : ⟪b j, z⟫_ℝ ^ 2 ≤ r ^ 2 * ⟪b j, w⟫_ℝ ^ 2 := by
    rw [hcoord]
    by_cases hj : j = i
    · rw [ite_eq_left hj, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    · rw [ite_eq_right hj]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hcoeff j hj) 2
      simpa only [sq_abs, mul_pow] using h
  have hzn : ‖z‖ ^ 2 ≤ r ^ 2 := by
    calc
      _ ≤ r ^ 2 * ‖w‖ ^ 2 := by
        have hwr := (hsum w).mul_left (r ^ 2)
        rw [← (hsum z).tsum_eq, ← hwr.tsum_eq]
        exact (hsum z).summable.tsum_le_tsum hi hwr.summable
      _ ≤ _ := by
        simpa only [one_pow, mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw 2) (sq_nonneg r)
  have hc : |c| ≤ 1 := by simpa only [hv, hbn, one_mul] using abs_real_inner_le_norm (b i) v
  have hz : ‖z‖ ^ 2 = 1 - c ^ 2 := by
    rw [show z = v - c • b i from rfl, norm_sub_sq_real, norm_smul, hv, hbn, mul_one,
      Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm (b i) v]
    ring
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_positiveInnerSign, hv, hbn,
    real_inner_smul_left, real_inner_comm (b i) v]
  change (1 * 1) ^ 2 - 2 * (positiveInnerSign c * c) + 1 ^ 2 ≤ _
  rw [positiveInnerSign_mul]
  rw [← sq_abs c] at hz
  nlinarith only [hc, abs_nonneg c, hz, hzn, mul_nonneg (abs_nonneg c) (sub_nonneg.mpr hc)]

section AngularMeasure

/-- Lebesgue measure on the angular interval. -/
private abbrev angularMeasure : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private instance : IsFiniteMeasure angularMeasure := by
  refine ⟨?_⟩
  rw [angularMeasure, Measure.restrict_apply_univ]
  exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top

/-- The angular weight coming from the regular exponent at each endpoint. -/
private def angularWeight (m : ℕ) (x : ℝ) : ℝ := (1 - x ^ 2) ^ ((m : ℝ) / 2)

/-- Continuity of the angular weight. -/
private theorem continuous_angularWeight (m : ℕ) : Continuous (angularWeight m) :=
  (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)

/-- Strict positivity of the weight between the endpoints. -/
private theorem angularWeight_pos (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < angularWeight m x :=
  Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _

/-- On the angular interval, squaring the regular endpoint factor gives the Green weight. -/
private theorem angularWeight_sq (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    angularWeight m x ^ 2 = (1 - x ^ 2) ^ m := by
  have hp : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [angularWeight, ← Real.rpow_mul_natCast hp, ← Real.rpow_natCast (1 - x ^ 2) m]
  congr 1
  norm_num

/-- A continuous real function lies in every Lebesgue space on the angular interval. -/
private theorem memLp_angularMeasure_of_continuous (p : ENNReal) {f : ℝ → ℝ}
    (hf : Continuous f) : MemLp f p angularMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hf.continuousOn
  refine memLp_of_bounded (a := -C) (b := C) ?_ hf.aestronglyMeasurable p
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x (Ioo_subset_Icc_self hx))

/-- Multiplication by a continuous real function preserves square integrability. -/
private theorem memLp_angularMeasure_mul_of_continuous {f g : ℝ → ℝ}
    (hf : MemLp f 2 angularMeasure) (hg : Continuous g) :
    MemLp (fun x => g x * f x) 2 angularMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hg.continuousOn
  refine hf.of_le_mul (c := C) (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

/-- The interval integral and the integral with respect to the angular measure agree. -/
private theorem integral_angularMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x, f x ∂angularMeasure) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, angularMeasure]

/-- An angular function is continuous, since its factor is entire. -/
private theorem continuous_angularSpheroidalMode (m j : ℕ) (t : ℝ) :
    Continuous (fun x => spheroidalPs (m + j) m x t) := by
  have hd := (spheroidalPsFactor_spec (Nat.le_add_right m j) t).factor.differentiable
  exact (continuous_angularWeight m).mul
    (Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal))

/-- The angular norm prescribed by the Ferrers normalization. -/
private def angularModeNormSq (m j : ℕ) : ℝ :=
  2 / (2 * ((m + j : ℕ) : ℝ) + 1) * (((m + j + m).factorial : ℝ) / (m + j - m).factorial)

/-- Angular modes have positive squared norm. -/
private theorem angularModeNormSq_pos (m j : ℕ) : 0 < angularModeNormSq m j := by
  unfold angularModeNormSq
  positivity

/-- The reciprocal of the prescribed norm is the Ferrers projection weight. -/
private lemma angularModeNormSq_inv (m j : ℕ) :
    (angularModeNormSq m j)⁻¹ =
      (((m + j : ℕ) : ℝ) + 1 / 2) *
        (((m + j - m).factorial : ℝ) / (m + j + m).factorial) := by
  unfold angularModeNormSq
  have h : (0 : ℝ) < 2 * ((m + j : ℕ) : ℝ) + 1 := by positivity
  field_simp [h.ne']

/-- Real square-integrable functions for the angular measure. -/
private abbrev AngularL2 := Lp ℝ 2 angularMeasure

/-- The normalized spheroidal mode in the angular Hilbert space. -/
private def angularMode (m : ℕ) (t : ℝ) (j : ℕ) : AngularL2 :=
  (Real.sqrt (angularModeNormSq m j))⁻¹ •
    (memLp_angularMeasure_of_continuous 2 (continuous_angularSpheroidalMode m j t)).toLp
      (fun x => spheroidalPs (m + j) m x t)

/-- Pointwise representative of the normalized angular mode almost everywhere. -/
private theorem ae_angularMode (m : ℕ) (t : ℝ) (j : ℕ) :
    ⇑(angularMode m t j) =ᵐ[angularMeasure]
      fun x => (Real.sqrt (angularModeNormSq m j))⁻¹ * spheroidalPs (m + j) m x t := by
  unfold angularMode
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (angularModeNormSq m j))⁻¹)
    ((memLp_angularMeasure_of_continuous 2 (continuous_angularSpheroidalMode m j t)).toLp
      (fun x => spheroidalPs (m + j) m x t)),
    (memLp_angularMeasure_of_continuous 2 (continuous_angularSpheroidalMode m j t)).coeFn_toLp]
    with x hx hx'
  simpa only [Pi.smul_apply, smul_eq_mul, hx'] using hx

/-- A Hilbert basis projection is the coefficient times the original Ferrers-normalized mode. -/
private theorem ae_angularMode_projection (m j : ℕ) (t : ℝ) {f : ℝ → ℝ}
    (hf : MemLp f 2 angularMeasure) :
    ⇑(⟪angularMode m t j, hf.toLp f⟫_ℝ • angularMode m t j) =ᵐ[angularMeasure]
      fun x => spheroidalExpansionCoeff m t f (m + j) * spheroidalPs (m + j) m x t := by
  let d := (Real.sqrt (angularModeNormSq m j))⁻¹
  let S (x : ℝ) := spheroidalPs (m + j) m x t
  have hI : ⟪angularMode m t j, hf.toLp f⟫_ℝ = d * ∫ x in (-1 : ℝ)..1, f x * S x := by
    rw [L2.inner_def, ← integral_angularMeasure, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_angularMode m t j, hf.coeFn_toLp] with x hx hx'
    rw [Real.inner_apply, hx, hx']
    dsimp only [d, S]
    ring
  have hsq : d * d = (angularModeNormSq m j)⁻¹ := by
    rw [← sq, show d ^ 2 = ((Real.sqrt (angularModeNormSq m j))⁻¹) ^ 2 from rfl, inv_pow,
      Real.sq_sqrt (angularModeNormSq_pos m j).le]
  have hnorm := angularModeNormSq_inv m j
  filter_upwards [Lp.coeFn_smul ⟪angularMode m t j, hf.toLp f⟫_ℝ (angularMode m t j),
    ae_angularMode m t j] with x hx hx'
  rw [hx, Pi.smul_apply, smul_eq_mul, hx', hI, spheroidalExpansionCoeff_def, ← hnorm, ← hsq]
  change d * (∫ y in (-1 : ℝ)..1, f y * S y) * (d * S x) =
    d * d * (∫ y in (-1 : ℝ)..1, f y * S y) * S x
  ring

/-- The inner product of two normalized angular modes. -/
private theorem inner_angularMode (m j k : ℕ) (s t : ℝ) :
    ⟪angularMode m s j, angularMode m t k⟫_ℝ =
      (Real.sqrt (angularModeNormSq m j))⁻¹ * (Real.sqrt (angularModeNormSq m k))⁻¹ *
        ∫ x in (-1 : ℝ)..1, spheroidalPs (m + j) m x s * spheroidalPs (m + k) m x t := by
  rw [L2.inner_def, ← integral_angularMeasure, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_angularMode m s j, ae_angularMode m t k] with x hx hx'
  rw [Real.inner_apply, hx, hx']
  ring

/-- Multiplication by `1-x²` is bounded by one on the angular Hilbert space. -/
private def angularPotentialMul (f : AngularL2) : AngularL2 :=
  (memLp_angularMeasure_mul_of_continuous (Lp.memLp f)
    (by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2)).toLp
      (fun x => (1 - x ^ 2) * f x)

/-- Potential multiplication acts almost everywhere by the factor 1 − x². -/
private theorem ae_angularPotentialMul (f : AngularL2) :
    ⇑(angularPotentialMul f) =ᵐ[angularMeasure] fun x => (1 - x ^ 2) * f x :=
  MemLp.coeFn_toLp _

/-- Potential multiplication contracts the angular norm weakly. -/
private theorem norm_angularPotentialMul_le (f : AngularL2) :
    ‖angularPotentialMul f‖ ≤ ‖f‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [ae_angularPotentialMul f,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx hx'
  rw [hx, norm_mul, Real.norm_eq_abs (1 - x ^ 2),
    abs_of_nonneg (by nlinarith [hx'.1, hx'.2])]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg x]) (norm_nonneg _)

/-- The inner product of two normalized modes with the potential on the second mode. -/
private theorem inner_angularMode_potential (m j k : ℕ) (s t : ℝ) :
    ⟪angularMode m s j, angularPotentialMul (angularMode m t k)⟫_ℝ =
      (Real.sqrt (angularModeNormSq m j))⁻¹ * (Real.sqrt (angularModeNormSq m k))⁻¹ *
        ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) *
          (spheroidalPs (m + j) m x s * spheroidalPs (m + k) m x t) := by
  rw [L2.inner_def, ← integral_angularMeasure, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_angularMode m s j, ae_angularMode m t k,
    ae_angularPotentialMul (angularMode m t k)] with x hx hx' hpot
  rw [Real.inner_apply, hx, hpot, hx']
  ring

/-- If all ultraspherical moments of the weighted function vanish, the function vanishes
almost everywhere on the angular interval. -/
private theorem ae_eq_zero_of_angular_ultraspherical_moments (m : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 angularMeasure)
    (hcoeff : ∀ j : ℕ, ∫ x in (-1 : ℝ)..1,
      (angularWeight m x * f x) * (ultrasphericalRealPolynomial ((m : ℝ) + 1 / 2) j).eval x = 0) :
    f =ᵐ[angularMeasure] 0 := by
  let G (x : ℝ) := angularWeight m x * f x
  let P := ultrasphericalRealPolynomial ((m : ℝ) + 1 / 2)
  have hG := memLp_angularMeasure_mul_of_continuous hf (continuous_angularWeight m)
  have hα : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hspan : Submodule.span ℝ (range P) = ⊤ :=
    (ultrasph_isOrthogonalPolynomials (by linarith only [hα]) hα.ne').span_range_eq_top
  have hI (p : Polynomial ℝ) : Integrable (fun x => G x * p.eval x) angularMeasure := by
    exact hG.integrable_mul (memLp_angularMeasure_of_continuous 2 p.continuous)
  have hp (p : Polynomial ℝ) : ∫ x, G x * p.eval x ∂angularMeasure = 0 := by
    have hp : p ∈ Submodule.span ℝ (range P) := by simp [hspan]
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨j, rfl⟩ := hq
      simpa only [integral_angularMeasure] using hcoeff j
    | zero => simp
    | add q r _ _ hq hr =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (hI q) (hI r), hq, hr, add_zero]
    | smul a q _ hq =>
      simp only [Polynomial.eval_smul, smul_eq_mul, mul_left_comm (G _), integral_const_mul, hq,
        mul_zero]
  have hE : Integrable (fun x : ℝ => Real.exp (1 * |x|)) angularMeasure :=
    memLp_one_iff_integrable.mp (memLp_angularMeasure_of_continuous 1 (by fun_prop))
  have hz : G =ᵐ[angularMeasure] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
      ⟨1, zero_lt_one, hE⟩ hG fun j => by simpa [mul_comm] using hp (Polynomial.X ^ j)
  filter_upwards [hz, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx hx'
  exact (mul_eq_zero.mp hx).resolve_left (angularWeight_pos m hx').ne'

end AngularMeasure

end DLMF.Spheroidal
