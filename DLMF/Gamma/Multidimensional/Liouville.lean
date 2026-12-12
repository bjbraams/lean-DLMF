/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Gamma.Multidimensional.LaguerreSelbergLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import StdSimplexMeasure.FiniteDimensionalHyperplane
import StdSimplexMeasure.PiSnoc
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weighted Dirichlet and Liouville integrals

Scaled positive power coordinates in Andrews, Askey and Roy, *Special Functions*,
§1.8, Corollaries 1.8.2–1.8.4 and Theorem 1.8.5. The simplex identities themselves
are supplied by `dirichlet_simplex` and `dirichlet_simplex_full`. The ellipsoid volume
uses Mathlib's `MeasureTheory.volume_sum_rpow_lt_one` and `Measure.addHaar_image_linearMap`
for a diagonal linear map.
-/

public section

open Finset MeasureTheory Set Complex Filter
open scoped Real Topology

noncomputable section

namespace DLMF.Gamma

/-- Simplify the power weight under the simplex substitution. -/
private theorem powerSimplex_weight {a p r y : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hy : 0 < y) (α : ℂ) :
    ((a * p⁻¹ * (r * y) ^ (p⁻¹ - 1) * r : ℝ) : ℂ) *
        ((a * (r * y) ^ p⁻¹ : ℝ) : ℂ) ^ (α - 1) =
      ((a : ℂ) ^ α * (r : ℂ) ^ (α / p) / p) * (y : ℂ) ^ (α / p - 1) := by
  have hry := mul_pos hr hy
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hry₀ : ((r * y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hry.ne'
  rw [show ((a * (r * y) ^ p⁻¹ : ℝ) : ℂ) = (a : ℂ) * ↑((r * y) ^ p⁻¹) from ofReal_mul _ _,
    mul_cpow_ofReal_nonneg ha.le (_root_.Real.rpow_nonneg hry.le _),
    ← cpow_mul_ofReal_nonneg hry.le]
  rw [show ((a * p⁻¹ * (r * y) ^ (p⁻¹ - 1) * r : ℝ) : ℂ) =
      (a : ℂ) * (p : ℂ)⁻¹ * ↑((r * y) ^ (p⁻¹ - 1)) * (r : ℂ) by push_cast; rfl,
    ofReal_cpow hry.le, ofReal_inv]
  calc
    _ = (p : ℂ)⁻¹ * (r * ((a : ℂ) * a ^ (α - 1))) *
        (((r * y : ℝ) : ℂ) ^ (↑(p⁻¹ - 1 : ℝ) : ℂ) *
          ((r * y : ℝ) : ℂ) ^ ((p : ℂ)⁻¹ * (α - 1))) := by ring
    _ = _ := by
      rw [show (a : ℂ) * a ^ (α - 1) = a ^ α by
          nth_rw 1 [← cpow_one (a : ℂ)]
          rw [← cpow_add _ _ ha₀, show 1 + (α - 1) = α by ring],
        ← cpow_add _ _ hry₀,
        show (↑(p⁻¹ - 1 : ℝ) : ℂ) + (p : ℂ)⁻¹ * (α - 1) = α / p - 1 by
          push_cast; ring,
        ofReal_mul, mul_cpow_ofReal_nonneg hr.le hy.le]
      have hR : (r : ℂ) * r ^ (α / p - 1) = r ^ (α / p) := by
        nth_rw 1 [← cpow_one (r : ℂ)]
        rw [← cpow_add _ _ hr₀, show 1 + (α / p - 1) = α / p by ring]
      linear_combination (p : ℂ)⁻¹ * (a : ℂ) ^ α * (y : ℂ) ^ (α / p - 1) * hR

/-- Coordinatewise positive powers on an arbitrary measurable range of radial sums. -/
private theorem powerSimplex_change {n : ℕ} (a p : Fin n → ℝ) (α : Fin n → ℂ)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℂ) :
    let S : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ (∑ i, y i) ∈ s}
    let T : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ (∑ i, (x i / a i) ^ p i) / r ∈ s}
    let C : ℂ := ∏ i, (a i : ℂ) ^ α i * (r : ℂ) ^ (α i / p i) / p i
    let G : (Fin n → ℝ) → ℂ := fun y =>
      (∏ i, (y i : ℂ) ^ (α i / p i - 1)) * f (r * ∑ i, y i)
    let H : (Fin n → ℝ) → ℂ := fun x =>
      (∏ i, (x i : ℂ) ^ (α i - 1)) * f (∑ i, (x i / a i) ^ p i)
    (IntegrableOn H T ↔ IntegrableOn G S) ∧
      (∫ x in T, H x) = C * ∫ y in S, G y := by
  intro S T C G H
  let F (y : Fin n → ℝ) (i : Fin n) : ℝ := a i * (r * y i) ^ (p i)⁻¹
  let J (x : Fin n → ℝ) (i : Fin n) : ℝ := (x i / a i) ^ p i / r
  let d (y : Fin n → ℝ) (i : Fin n) : ℝ :=
    a i * (p i)⁻¹ * (r * y i) ^ ((p i)⁻¹ - 1) * r
  let L (y : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => d y i • ContinuousLinearMap.proj i
  have hS : MeasurableSet S := by
    rw [show S = (Set.pi univ fun _ => Ioi (0 : ℝ)) ∩
      (fun y : Fin n → ℝ => ∑ i, y i) ⁻¹' s by ext y; simp [S]]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).inter
      (hs.preimage (by fun_prop))
  have hderiv (y : Fin n → ℝ) (hy : y ∈ S) : HasFDerivWithinAt F (L y) S y := by
    refine (hasFDerivAt_pi.mpr fun i => ?_).hasFDerivWithinAt
    have hu : 0 < r * y i := mul_pos hr (hy.1 i)
    have h := ((((hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul r).rpow_const (p := (p i)⁻¹)
      (Or.inl hu.ne')).const_mul (a i))
    convert h using 1
    ext z
    simp [d, smul_eq_mul]
    ring
  have hPow (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) (i : Fin n) :
      (F y i / a i) ^ p i = r * y i := by
    simp only [F, mul_div_cancel_left₀ _ (ha i).ne',
      ← _root_.Real.rpow_mul (mul_pos hr (hy i)).le, inv_mul_cancel₀ (hp i).ne',
      _root_.Real.rpow_one]
  have hsum (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
      (∑ i, (F y i / a i) ^ p i) = r * ∑ i, y i := by
    simp only [hPow y hy, mul_sum]
  have hJF (y : Fin n → ℝ) (hy : y ∈ S) : J (F y) = y := by
    funext i
    simp only [J, hPow y hy.1, mul_div_cancel_left₀ _ hr.ne']
  have hFJ (x : Fin n → ℝ) (hx : x ∈ T) : F (J x) = x := by
    have hxdiv (i : Fin n) := div_pos (hx.1 i) (ha i)
    funext i
    simp only [F, J, mul_div_cancel₀ _ hr.ne', ← _root_.Real.rpow_mul (hxdiv i).le,
      mul_inv_cancel₀ (hp i).ne', _root_.Real.rpow_one, mul_div_cancel₀ _ (ha i).ne']
  have hFT : F '' S = T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun i => mul_pos (ha i) (_root_.Real.rpow_pos_of_pos (mul_pos hr (hy.1 i)) _),
        by simpa only [hsum y hy.1, mul_div_cancel_left₀ _ hr.ne'] using hy.2⟩
    · intro hx
      refine ⟨J x, ⟨fun i => div_pos (_root_.Real.rpow_pos_of_pos (div_pos (hx.1 i) (ha i)) _) hr,
        ?_⟩, hFJ x hx⟩
      simpa only [J, sum_div] using hx.2
  have hinj : InjOn F S := fun y hy z hz h => by rw [← hJF y hy, ← hJF z hz, h]
  have hdet (y : Fin n → ℝ) (hy : y ∈ S) : |(L y).det| = ∏ i, d y i := by
    have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (L y).toLinearMap = Matrix.diagonal (d y) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      by_cases hj : i = j
      · subst j
        simp [L, Pi.basisFun_apply]
      · simp [L, Pi.basisFun_apply, hj]
    change |LinearMap.det (L y).toLinearMap| = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)), hm, Matrix.det_diagonal,
      abs_of_pos (prod_pos fun i _ => by
        exact mul_pos (mul_pos (mul_pos (ha i) (inv_pos.mpr (hp i)))
          (_root_.Real.rpow_pos_of_pos (mul_pos hr (hy.1 i)) _)) hr)]
  have he (y : Fin n → ℝ) (hy : y ∈ S) : |(L y).det| • H (F y) = C * G y := by
    simp only [hdet y hy, H, G, C, Complex.real_smul, ofReal_prod, hsum y hy.1]
    rw [← mul_assoc, ← prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib]
    refine congrArg (· * f (r * ∑ i, y i)) (prod_congr rfl fun i _ => ?_)
    exact powerSimplex_weight (ha i) hr (hy.1 i) (α i)
  have heq : (fun y => |(L y).det| • H (F y)) =ᵐ[volume.restrict S] fun y => C * G y :=
    (ae_restrict_iff' hS).2 (Eventually.of_forall he)
  have hC : C ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => div_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (ha i).ne'))
    · exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hr.ne'))
    · exact ofReal_ne_zero.mpr (hp i).ne'
  rw [← hFT]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hderiv hinj,
      IntegrableOn, IntegrableOn, integrable_congr heq]
    constructor
    · intro h
      simpa only [← mul_assoc, inv_mul_cancel₀ hC, one_mul] using h.const_mul C⁻¹
    · exact fun h => h.const_mul C
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hderiv hinj,
      integral_congr_ae heq, integral_const_mul]


/-- Open simplex with positive coordinates summing to less than one. -/
private def openUnitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ (∑ i, y i) < 1}

/-- Measurability of the open simplex. -/
private theorem openUnitSimplex_measurable (n : ℕ) : MeasurableSet (openUnitSimplex n) := by
  rw [show openUnitSimplex n = ((Set.pi univ fun _ => Ioi (0 : ℝ)) ∩
      {y | (∑ i, y i) < 1}) by ext y; simp [openUnitSimplex]]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioi).inter
    (measurableSet_lt (by fun_prop) measurable_const)

/-- The boundary of the unit simplex does not affect integration. -/
private theorem openUnitSimplex_ae_eq (n : ℕ) :
    openUnitSimplex n =ᵐ[volume]
      ((Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) ∩ {y : Fin n → ℝ | ∑ i, y i ≤ 1}) := by
  have hnull : ∀ᵐ (y : Fin n → ℝ) ∂volume, ∑ i, y i ≠ (1 : ℝ) := by
    cases n with
    | zero => simp
    | succ n => simpa [ae_iff] using Measure.volume_setOf_fin_sum_eq (Nat.succ_pos n) (1 : ℝ)
  filter_upwards [hnull] with y hy
  simp only [openUnitSimplex, mem_ofPred_eq, mem_inter_iff, Set.mem_pi, Set.mem_univ,
    Set.mem_Ioi, true_implies]
  exact and_congr_right (fun _ => ⟨le_of_lt, fun hy' => lt_of_le_of_ne hy' hy⟩)

/-- Integral and integrability of the power weight on the open simplex. -/
private theorem integral_and_integrable_openUnitSimplex {n : ℕ} (β : Fin n → ℂ)
    (hβ : ∀ i, 0 < (β i).re) :
    IntegrableOn (fun y : Fin n → ℝ => ∏ i, (y i : ℂ) ^ (β i - 1)) (openUnitSimplex n) ∧
    (∫ y : Fin n → ℝ in openUnitSimplex n, ∏ i, (y i : ℂ) ^ (β i - 1)) =
      (∏ i, Gamma (β i)) / Gamma (1 + ∑ i, β i) := by
  have hI := dirichlet_simplex β hβ
  rw [← setIntegral_congr_set (openUnitSimplex_ae_eq n)] at hI
  refine ⟨?_, hI⟩
  have hsum : 0 < (1 + ∑ i, β i).re := by
    simp only [add_re, one_re, re_sum]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (hβ i).le)
  have hne : (∏ i, Gamma (β i)) / Gamma (1 + ∑ i, β i) ≠ 0 :=
    div_ne_zero (prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hβ i))
      (Gamma_ne_zero_of_re_pos hsum)
  by_contra h
  rw [integral_undef h] at hI
  exact hne hI.symm

/-- The weighted power-coordinate Dirichlet integral. Andrews–Askey–Roy,
*Special Functions*, Corollaries 1.8.2–1.8.4.
All powers of positive real coordinates use the principal complex power. -/
theorem integral_power_simplex {n : ℕ} (a p : Fin n → ℝ) (α : Fin n → ℂ)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < (α i).re)
    {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, (x i : ℂ) ^ (α i - 1))
      {x | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i < h} ∧
    (∫ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i < h},
      ∏ i, (x i : ℂ) ^ (α i - 1)) =
      (h : ℂ) ^ (∑ i, α i / p i) *
        (∏ i, (a i : ℂ) ^ α i * Complex.Gamma (α i / p i) / p i) /
        Complex.Gamma (1 + ∑ i, α i / p i) := by
  let β (i : Fin n) := α i / (p i : ℂ)
  have hβ : ∀ i, 0 < (β i).re := by
    intro i
    simpa only [β, Complex.div_ofReal_re] using div_pos (hα i) (hp i)
  have hchange := powerSimplex_change a p α ha hp hh (s := Iio 1) measurableSet_Iio (fun _ => 1)
  have hT (x : Fin n → ℝ) :
      (∑ i, (x i / a i) ^ p i) / h < 1 ↔ ∑ i, (x i / a i) ^ p i < h := by
    rw [div_lt_iff₀ hh, one_mul]
  simp only [mul_one, Set.mem_Iio, hT] at hchange
  have hI := integral_and_integrable_openUnitSimplex β hβ
  refine ⟨hchange.1.mpr hI.1, ?_⟩
  have hIeq := hI.2
  simp only [openUnitSimplex, β] at hIeq
  rw [hchange.2, hIeq, ← mul_div_assoc, ← prod_mul_distrib]
  congr 1
  rw [TauCeti.cpow_sum (ofReal_ne_zero.mpr hh.ne') _ _, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  ring



/-- Full weighted integral formula on the open simplex. -/
private theorem integral_and_integrable_openUnitSimplex_full {n : ℕ} (β : Fin (n + 1) → ℂ)
    (hβ : ∀ i, 0 < (β i).re) :
    let W : (Fin n → ℝ) → ℂ := fun t =>
      (((1 : ℝ) - ∑ i, t i : ℝ) : ℂ) ^ (β (Fin.last n) - 1) *
        ∏ i : Fin n, (t i : ℂ) ^ (β i.castSucc - 1)
    IntegrableOn W (openUnitSimplex n) ∧
      (∫ t in openUnitSimplex n, W t) = (∏ i, Gamma (β i)) / Gamma (∑ i, β i) := by
  intro W
  have hI := dirichlet_simplex_full β hβ
  rw [← setIntegral_congr_set (openUnitSimplex_ae_eq n)] at hI
  have hval : (∫ t in openUnitSimplex n, W t) = (∏ i, Gamma (β i)) / Gamma (∑ i, β i) := by
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl] at hI
    simpa only [W, ofReal_sub, ofReal_sum, ofReal_one] using hI
  refine ⟨?_, hval⟩
  have hsum : 0 < (∑ i, β i).re := by
    rw [re_sum]
    exact sum_pos (fun i _ => hβ i) univ_nonempty
  have hne : (∏ i, Gamma (β i)) / Gamma (∑ i, β i) ≠ 0 :=
    div_ne_zero (prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hβ i))
      (Gamma_ne_zero_of_re_pos hsum)
  by_contra h
  rw [integral_undef h] at hval
  exact hne hval.symm

/-- Scale simplex coordinates by the final radial variable. -/
private def liouvilleRadialMap {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i : Fin n => v (Fin.last n) * v i.castSucc)
    (v (Fin.last n) * (1 - ∑ i : Fin n, v i.castSucc))

/-- Linearization of the radial simplex substitution. -/
private def liouvilleRadialDerivative {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc
    (fun i : Fin n => v (Fin.last n) • ContinuousLinearMap.proj i.castSucc +
      v i.castSucc • ContinuousLinearMap.proj (Fin.last n))
    ((1 - ∑ i : Fin n, v i.castSucc) • ContinuousLinearMap.proj (Fin.last n) -
      v (Fin.last n) • ∑ i : Fin n, ContinuousLinearMap.proj i.castSucc))

/-- The transformed coordinates sum to the radial variable. -/
private theorem sum_liouvilleRadialMap {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∑ i, liouvilleRadialMap v i = v (Fin.last n) := by
  simp only [liouvilleRadialMap, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ← mul_sum]
  ring

/-- Fréchet derivative of the radial simplex substitution. -/
private theorem hasFDerivAt_liouvilleRadialMap {n : ℕ} (v : Fin (n + 1) → ℝ) :
    HasFDerivAt liouvilleRadialMap (liouvilleRadialDerivative v) v := by
  rw [liouvilleRadialDerivative, hasFDerivAt_pi]
  intro j
  have hU := hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) v
  let A (i : Fin n) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj i.castSucc
  have hcoord (i : Fin n) : HasFDerivAt (fun w : Fin (n + 1) → ℝ => w i.castSucc) (A i) v :=
    hasFDerivAt_apply (𝕜 := ℝ) i.castSucc v
  have hS : HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ i : Fin n, w i.castSucc) (∑ i, A i) v :=
    HasFDerivAt.fun_sum (fun i _ => hcoord i)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [liouvilleRadialMap, Fin.snoc_last]
    have hOne : HasFDerivAt (𝕜 := ℝ) (fun _ : Fin (n + 1) → ℝ => (1 : ℝ)) 0 v :=
      hasFDerivAt_const _ _
    simpa only [sub_eq_add_neg, smul_neg, zero_add, add_zero, add_comm, A] using
      hU.fun_mul (hOne.fun_sub hS)
  · simp only [liouvilleRadialMap, Fin.snoc_castSucc]
    simpa only [add_comm] using hU.fun_mul (hasFDerivAt_apply (𝕜 := ℝ) i.castSucc v)

/-- Adding the other rows to the last row leaves the determinant unchanged and
exposes the radial derivative and the diagonal proportion derivatives. -/
private theorem det_liouvilleRadialDerivative {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (liouvilleRadialDerivative v).det = v (Fin.last n) ^ n := by
  let L := liouvilleRadialDerivative v
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1)))
    L.toLinearMap
  have hM (i j : Fin (n + 1)) : M i j = L (Pi.single j 1) i := by
    simp [M]
  have hS : ∑ i : Fin (n + 1), ContinuousLinearMap.proj i ∘L L =
      ContinuousLinearMap.proj (Fin.last n) := by
    have H : HasFDerivAt (fun w : Fin (n + 1) → ℝ => ∑ i, liouvilleRadialMap w i)
        (∑ i : Fin (n + 1), ContinuousLinearMap.proj i ∘L L) v :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1))))
        (A' := fun i => ContinuousLinearMap.proj i ∘L L)
        (fun i _ => by
          have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i)
            |>.hasFDerivAt (x := liouvilleRadialMap v)
          exact h.comp v (hasFDerivAt_liouvilleRadialMap v))
    simp only [sum_liouvilleRadialMap] at H
    exact H.unique (hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) v)
  let N := M.updateRow (Fin.last n) (∑ i, (1 : ℝ) • M i)
  have hN : N.det = M.det := by
    simpa only [N, one_smul] using Matrix.det_updateRow_sum M (Fin.last n) (fun _ => (1 : ℝ))
  have hN_last (j : Fin (n + 1)) :
      N (Fin.last n) j = (Pi.single j 1 : Fin (n + 1) → ℝ) (Fin.last n) := by
    dsimp only [N]
    rw [Matrix.updateRow_self]
    simp only [one_smul]
    let E : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
    have hsum : (∑ i, M i) j = ∑ i, M i j := map_sum E M Finset.univ
    rw [hsum]
    simp only [hM]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.sum_apply] using
        congrArg (fun A : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => A (Pi.single j 1)) hS
  have hN_sub : N.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.diagonal (fun _ : Fin n => v (Fin.last n)) := by
    ext i j
    simp only [Fin.succAbove_last, Matrix.submatrix_apply]
    dsimp only [N]
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i), hM]
    by_cases h : i = j
    · subst j
      simp [L, liouvilleRadialDerivative, Ne.symm (Fin.castSucc_ne_last i)]
    · simp [L, liouvilleRadialDerivative, Fin.castSucc_ne_last, h]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (n + 1))), ← hN]
  rw [Matrix.det_succ_row N (Fin.last n), sum_eq_single (Fin.last n)]
  · rw [hN_last, Pi.single_eq_same, mul_one, hN_sub, Matrix.det_diagonal]
    simp only [Fin.val_last, prod_const, card_univ, Fintype.card_fin,
      show n + n = 2 * n by omega, pow_mul]
    norm_num
  · intro j _ hj
    rw [hN_last, Pi.single_eq_of_ne hj.symm, mul_zero, zero_mul]
  · simp


/-- Split the sum of the positive coordinates from the proportions in the simplex. -/
private theorem integral_and_integrable_liouville_standard {n : ℕ} (β : Fin (n + 1) → ℂ)
    (hβ : ∀ i, 0 < (β i).re) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (f : ℝ → ℂ)
    (hf : IntegrableOn (fun u : ℝ => (u : ℂ) ^ ((∑ i, β i) - 1) * f u) (Ioo t₁ t₂)) :
    let T : Set (Fin (n + 1) → ℝ) :=
      {x | (∀ i, 0 < x i) ∧ (∑ i, x i) ∈ Ioo t₁ t₂}
    let H : (Fin (n + 1) → ℝ) → ℂ := fun x =>
      (∏ i, (x i : ℂ) ^ (β i - 1)) * f (∑ i, x i)
    IntegrableOn H T ∧
      (∫ x in T, H x) = (∏ i, Gamma (β i)) / Gamma (∑ i, β i) *
        ∫ u in Ioo t₁ t₂, (u : ℂ) ^ ((∑ i, β i) - 1) * f u := by
  intro T H
  let e := MeasurableEquiv.piFinSnoc (fun _ : Fin (n + 1) => ℝ)
  let B : Set ((Fin n → ℝ) × ℝ) := openUnitSimplex n ×ˢ Ioo t₁ t₂
  let S : Set (Fin (n + 1) → ℝ) := e '' B
  have hS : MeasurableSet S := e.measurableEmbedding.measurableSet_image.mpr
    ((openUnitSimplex_measurable n).prod measurableSet_Ioo)
  have hSchar (v : Fin (n + 1) → ℝ) :
      v ∈ S ↔ Fin.init v ∈ openUnitSimplex n ∧ v (Fin.last n) ∈ Ioo t₁ t₂ := by
    change v ∈ e.toEquiv '' B ↔ _
    rw [e.toEquiv.image_eq_preimage_symm]
    rfl
  have hSr (v : Fin (n + 1) → ℝ) (hv : v ∈ S) : 0 < v (Fin.last n) :=
    ht₁.trans_lt ((hSchar v).mp hv).2.1
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := liouvilleRadialMap
  have hFT : F '' S = T := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' := (hSchar v).mp hv
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [F, liouvilleRadialMap, Fin.snoc_last, Fin.init] using
            mul_pos (hSr v hv) (sub_pos.mpr hv'.1.2)
        · simpa only [F, liouvilleRadialMap, Fin.snoc_castSucc, Fin.init] using
            mul_pos (hSr v hv) (hv'.1.1 j)
      · simpa only [F, sum_liouvilleRadialMap] using hv'.2
    · intro hx
      let u := ∑ i, x i
      have hu : 0 < u := ht₁.trans_lt hx.2.1
      let v : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n => x i.castSucc / u) u
      have hv : v ∈ S := by
        refine (hSchar v).2 ⟨?_, by simpa only [v, Fin.snoc_last] using hx.2⟩
        refine ⟨?_, ?_⟩
        · intro i
          simpa only [v, Fin.init_snoc] using div_pos (hx.1 i.castSucc) hu
        · change (∑ i : Fin n, v i.castSucc) < 1
          simp only [v, Fin.snoc_castSucc, ← sum_div, div_lt_iff₀ hu, one_mul]
          rw [show u = (∑ i : Fin n, x i.castSucc) + x (Fin.last n) by
            simp only [u, Fin.sum_univ_castSucc]]
          exact lt_add_of_pos_right _ (hx.1 (Fin.last n))
      refine ⟨v, hv, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [F, liouvilleRadialMap, Fin.snoc_last, v, Fin.snoc_castSucc, ← sum_div]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne']
        have hsum : u = (∑ i : Fin n, x i.castSucc) + x (Fin.last n) := by
          simp only [u, Fin.sum_univ_castSucc]
        linear_combination hsum
      · simp only [F, liouvilleRadialMap, Fin.snoc_castSucc, v, Fin.snoc_last,
          mul_div_cancel₀ _ hu.ne']
  have hinj : InjOn F S := by
    intro v hv w _ he
    have hu : v (Fin.last n) = w (Fin.last n) := by
      simpa only [F, sum_liouvilleRadialMap] using congrArg (fun z : Fin (n + 1) → ℝ => ∑ i, z i) he
    funext j
    refine Fin.lastCases hu (fun i => ?_) j
    refine mul_left_cancel₀ (hSr v hv).ne' ?_
    have hi := congrFun he i.castSucc
    simpa only [F, liouvilleRadialMap, Fin.snoc_castSucc, ← hu] using hi
  let W (t : Fin n → ℝ) :=
    (((1 : ℝ) - ∑ i, t i : ℝ) : ℂ) ^ (β (Fin.last n) - 1) *
      ∏ i : Fin n, (t i : ℂ) ^ (β i.castSucc - 1)
  let V (u : ℝ) := (u : ℂ) ^ ((∑ i, β i) - 1) * f u
  let G (v : Fin (n + 1) → ℝ) := W (Fin.init v) * V (v (Fin.last n))
  have he (v : Fin (n + 1) → ℝ) (hv : v ∈ S) :
      |(liouvilleRadialDerivative v).det| • H (F v) = G v := by
    let u := v (Fin.last n)
    have hu : 0 < u := hSr v hv
    have hu₀ : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    let P : Fin (n + 1) → ℝ :=
      Fin.snoc (Fin.init v) (1 - ∑ i : Fin n, v i.castSucc)
    have hP (i : Fin (n + 1)) : 0 < P i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [P, Fin.snoc_last, Fin.init] using sub_pos.mpr ((hSchar v).mp hv).1.2
      · simpa only [P, Fin.snoc_castSucc] using ((hSchar v).mp hv).1.1 j
    have hF (i : Fin (n + 1)) : F v i = u * P i :=
      Fin.lastCases (by simp [F, liouvilleRadialMap, P, u])
        (fun j => by simp [F, liouvilleRadialMap, P, u, Fin.init]) i
    have hprod :
        (∏ i, (F v i : ℂ) ^ (β i - 1)) = (u : ℂ) ^ (∑ i, (β i - 1)) * W (Fin.init v) := by
      rw [TauCeti.cpow_sum hu₀ _ _]
      calc
        _ = ∏ i, (u : ℂ) ^ (β i - 1) * (P i : ℂ) ^ (β i - 1) := by
          refine prod_congr rfl fun i _ => ?_
          rw [hF i, ofReal_mul, mul_cpow_ofReal_nonneg hu.le (hP i).le]
        _ = _ := by
          rw [prod_mul_distrib]
          congr 1
          simp only [P, W, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
          ring
    have hExponent : ((n : ℂ) + ∑ i, (β i - 1)) = (∑ i, β i) - 1 := by
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [det_liouvilleRadialDerivative, abs_of_nonneg (pow_nonneg hu.le n), Complex.real_smul,
      ofReal_pow]
    simp only [H, G, V, show ∑ i, F v i = u from sum_liouvilleRadialMap v, hprod]
    rw [show (u : ℂ) ^ n * ((u : ℂ) ^ (∑ i, (β i - 1)) * W (Fin.init v) * f u) =
      ((u : ℂ) ^ n * (u : ℂ) ^ (∑ i, (β i - 1))) * W (Fin.init v) * f u by ring,
      ← Complex.cpow_natCast, ← cpow_add _ _ hu₀, hExponent]
    ring
  have heq : (fun v => |(liouvilleRadialDerivative v).det| • H (F v)) =ᵐ[volume.restrict S] G :=
    (ae_restrict_iff' hS).2 (Eventually.of_forall he)
  have hmp : MeasurePreserving e :=
    volume_preserving_piFinSnoc (fun _ : Fin (n + 1) => ℝ)
  have hW := integral_and_integrable_openUnitSimplex_full β hβ
  have hG : IntegrableOn G S := by
    have hInt : IntegrableOn (fun z : (Fin n → ℝ) × ℝ => W z.1 * V z.2) B
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
      dsimp only [B, IntegrableOn]
      rw [← Measure.prod_restrict]
      exact hW.1.mul_prod hf
    rw [hmp.integrableOn_image e.measurableEmbedding]
    change IntegrableOn (G ∘ e) B ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ))
    simpa only [Function.comp_def, G, e, MeasurableEquiv.piFinSnoc_apply,
      Fin.init_snoc, Fin.snoc_last] using hInt
  have hGI : (∫ v in S, G v) =
      (∏ i, Gamma (β i)) / Gamma (∑ i, β i) * ∫ u in Ioo t₁ t₂, V u := by
    rw [hmp.setIntegral_image_emb e.measurableEmbedding]
    simp only [G, e, MeasurableEquiv.piFinSnoc_apply, Fin.init_snoc, Fin.snoc_last]
    exact (setIntegral_prod_mul (μ := volume) (ν := volume) W V
      (openUnitSimplex n) (Ioo t₁ t₂)).trans (congrArg (· * ∫ u in Ioo t₁ t₂, V u) hW.2)
  have hder v (_hv : v ∈ S) := (hasFDerivAt_liouvilleRadialMap v).hasFDerivWithinAt (s := S)
  rw [← hFT]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hder hinj,
      IntegrableOn, integrable_congr heq]
    exact hG
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hder hinj,
      integral_congr_ae heq, hGI]

/-- Radial reduction of the multidimensional Liouville integral. -/
private theorem integral_liouville_core {n : ℕ} (hn : 0 < n)
    (a p : Fin n → ℝ) (α : Fin n → ℂ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < (α i).re)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (f : ℝ → ℂ)
    (hint : IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ ((∑ i, α i / p i) - 1) * f u) (Set.Ioo t₁ t₂)) :
    IntegrableOn
      (fun x : Fin n → ℝ => (∏ i, (x i : ℂ) ^ (α i - 1)) *
        f (∑ i, (x i / a i) ^ p i))
      {x | (∀ i, 0 < x i) ∧ t₁ < ∑ i, (x i / a i) ^ p i ∧
        ∑ i, (x i / a i) ^ p i < t₂} ∧
    (∫ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧
        t₁ < ∑ i, (x i / a i) ^ p i ∧ ∑ i, (x i / a i) ^ p i < t₂},
      (∏ i, (x i : ℂ) ^ (α i - 1)) * f (∑ i, (x i / a i) ^ p i)) =
      (∏ i, (a i : ℂ) ^ α i * Complex.Gamma (α i / p i) / p i) /
        Complex.Gamma (∑ i, α i / p i) *
        ∫ u in Set.Ioo t₁ t₂, (u : ℂ) ^ ((∑ i, α i / p i) - 1) * f u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let β (i : Fin (n + 1)) := α i / (p i : ℂ)
  have hβ : ∀ i, 0 < (β i).re := by
    intro i
    simpa only [β, Complex.div_ofReal_re] using div_pos (hα i) (hp i)
  have hchange :=
    powerSimplex_change a p α ha hp (r := 1) zero_lt_one (s := Ioo t₁ t₂) measurableSet_Ioo f
  simp only [one_mul, ofReal_one, one_cpow, mul_one, div_one, Set.mem_Ioo] at hchange
  have hr := integral_and_integrable_liouville_standard β hβ ht₁ f hint
  have hrI := hr.2
  simp only [β, Set.mem_Ioo] at hrI
  refine ⟨hchange.1.mpr hr.1, ?_⟩
  rw [hchange.2, hrI]
  rw [← mul_assoc, ← mul_div_assoc, ← prod_mul_distrib]
  congr 2
  exact prod_congr rfl fun i _ => by ring

/-- Liouville's reduction of a continuous radial-shell integral to one dimension.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.8.5. The number of coordinates is positive. -/
theorem integral_liouville {n : ℕ} (hn : 0 < n) (a p : Fin n → ℝ)
    (α : Fin n → ℂ) (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i)
    (hα : ∀ i, 0 < (α i).re) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc t₁ t₂)) :
    IntegrableOn
      (fun x : Fin n → ℝ => (∏ i, (x i : ℂ) ^ (α i - 1)) *
        f (∑ i, (x i / a i) ^ p i))
      {x | (∀ i, 0 < x i) ∧ t₁ < ∑ i, (x i / a i) ^ p i ∧
        ∑ i, (x i / a i) ^ p i < t₂} ∧
    (∫ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧
        t₁ < ∑ i, (x i / a i) ^ p i ∧ ∑ i, (x i / a i) ^ p i < t₂},
      (∏ i, (x i : ℂ) ^ (α i - 1)) * f (∑ i, (x i / a i) ^ p i)) =
      (∏ i, (a i : ℂ) ^ α i * Complex.Gamma (α i / p i) / p i) /
        Complex.Gamma (∑ i, α i / p i) *
        ∫ u in Set.Ioo t₁ t₂, (u : ℂ) ^ ((∑ i, α i / p i) - 1) * f u := by
  let β := ∑ i, α i / (p i : ℂ)
  have hs : -1 < (β - 1).re := by
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    simp only [sub_re, one_re, lt_sub_iff_add_lt, neg_add_cancel, β, re_sum,
      Complex.div_ofReal_re]
    exact sum_pos (fun i _ => div_pos (hα i) (hp i)) univ_nonempty
  have hpow : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (β - 1)) (Ioo t₁ t₂) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_cpow' hs)).mono_set Ioo_subset_Ioc_self
  have hf' : AEStronglyMeasurable f (volume.restrict (Ioo t₁ t₂)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hI : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (β - 1) * f u) (Ioo t₁ t₂) := by
    refine (hpow.norm.const_mul C).mono' (hpow.aestronglyMeasurable.mul hf') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC u (Ioo_subset_Icc_self hu)) (norm_nonneg _)
  exact integral_liouville_core hn a p α ha hp hα ht₁ f hI

/-- Liouville's formula under integrability of the weighted radial factor.
Andrews–Askey–Roy, *Special Functions*, Theorem 1.8.5. -/
theorem integral_liouville_of_integrable {n : ℕ} (hn : 0 < n)
    (a p : Fin n → ℝ) (α : Fin n → ℂ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < (α i).re)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (f : ℝ → ℂ)
    (hint : IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ ((∑ i, α i / p i) - 1) * f u) (Set.Ioo t₁ t₂)) :
    IntegrableOn
      (fun x : Fin n → ℝ => (∏ i, (x i : ℂ) ^ (α i - 1)) *
        f (∑ i, (x i / a i) ^ p i))
      {x | (∀ i, 0 < x i) ∧ t₁ < ∑ i, (x i / a i) ^ p i ∧
        ∑ i, (x i / a i) ^ p i < t₂} ∧
    (∫ x : Fin n → ℝ in {x | (∀ i, 0 < x i) ∧
        t₁ < ∑ i, (x i / a i) ^ p i ∧ ∑ i, (x i / a i) ^ p i < t₂},
      (∏ i, (x i : ℂ) ^ (α i - 1)) * f (∑ i, (x i / a i) ^ p i)) =
      (∏ i, (a i : ℂ) ^ α i * Complex.Gamma (α i / p i) / p i) /
        Complex.Gamma (∑ i, α i / p i) *
        ∫ u in Set.Ioo t₁ t₂, (u : ℂ) ^ ((∑ i, α i / p i) - 1) * f u := by
  -- The change of variables uses absolute integrability of the weighted radial factor.
  exact integral_liouville_core hn a p α ha hp hα ht₁ f hint


/-- The volume of a coordinate ellipsoid. Andrews–Askey–Roy, *Special Functions*,
Corollary 1.8.4. -/
theorem volume_ellipsoid {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    volume {x : Fin n → ℝ | ∑ i, (x i / a i) ^ 2 < 1} =
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * (∏ i, a i) /
        Real.Gamma (1 + (n : ℝ) / 2)) := by
  classical
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (a i) (ha i).ne'
  have hL (x : Fin n → ℝ) (i : Fin n) : L x i = a i * x i := rfl
  have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L.toLinearMap =
      Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [hL, Pi.basisFun_apply, Matrix.diagonal_apply, Pi.single_apply]
  have hd : LinearMap.det L.toLinearMap = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)), hm, Matrix.det_diagonal]
  let S : Set (Fin n → ℝ) := {x | ∑ i, |x i| ^ (2 : ℝ) < 1}
  have hS : L '' S = {x : Fin n → ℝ | ∑ i, (x i / a i) ^ 2 < 1} := by
    apply Set.ext
    intro y
    obtain ⟨x, rfl⟩ := L.surjective y
    simp only [mem_image, mem_ofPred_eq, (L.injective.eq_iff), exists_eq_right, hL]
    change (∑ i, |x i| ^ (2 : ℝ) < 1) ↔ ∑ i, (a i * x i / a i) ^ 2 < 1
    simp [sq_abs, mul_div_cancel_left₀ _ (ha _).ne']
  rw [← hS]
  change volume (L.toLinearMap '' S) = _
  rw [((volume : Measure (Fin n → ℝ)).addHaar_image_linearMap L.toLinearMap S), hd,
    abs_of_pos (Finset.prod_pos fun i _ => ha i)]
  have hv := MeasureTheory.volume_sum_rpow_lt_one (Fin n) (p := 2) (by norm_num)
  change volume S = _ at hv
  rw [hv]
  rw [show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  norm_num only [Fintype.card_fin, Nat.cast_ofNat, one_div] at *
  rw [show 2 * (1 / (2 : ℝ) * √Real.pi) = √Real.pi by ring]
  rw [← ENNReal.ofReal_mul (le_of_lt (Finset.prod_pos fun i _ => ha i)),
    ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
  rw [add_comm (1 : ℝ), mul_comm (Real.pi ^ ((n : ℝ) / 2)), ← mul_div_assoc,
    show (1 / 2 : ℝ) * n = n / 2 by ring]

end DLMF.Gamma
