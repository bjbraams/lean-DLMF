/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.DifferentialOperators
import DLMF.GeneralizedHypergeometric.AsymptoticResidues
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationBoundary
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerGResidues
import DLMF.GeneralizedHypergeometric.PrincipalParameterAnalyticity
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The generalized hypergeometric infinity connection formula

DLMF 16.8.8 groups the simple Barnes residues by the upper parameter. The resulting reciprocal
series give the identity for `|z| > 1`; analytic continuation and the two boundary limits give
the whole nonsingular logarithm sheet. Joint parameter continuity includes terminating cases.
DLMF 16.8.9 uses the reciprocal coordinate centered at an arbitrary point and evaluates
the Taylor coefficients of the transformed solutions.
-/

public noncomputable section

open Complex Filter Set Finset
open scoped Real Topology ComplexConjugate

namespace DLMF.Hypergeometric

/-- Upper parameters of the infinity solution associated with index j. -/
private def infinityUpperVector {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) : Fin (q + 1) → ℂ :=
  Fin.cons (a j) (fun i => 1 + a j - b i)

/-- Lower parameter differences omitting the distinguished upper parameter. -/
private def infinityLowerVector {q : ℕ} (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) :
    Fin q → ℂ :=
  fun i => 1 + a j - a (j.succAbove i)

/-- Prepending a vector entry inserts one multiset element. -/
private theorem parametersOfFin_cons {p : ℕ} (x : ℂ) (a : Fin p → ℂ) :
    parametersOfFin (Fin.cons x a) = x ::ₘ parametersOfFin a := by
  simp [parametersOfFin, List.ofFn_succ]

/-- Mapping vector coordinates commutes with forming the parameter multiset. -/
private theorem parametersOfFin_map {p : ℕ} (a : Fin p → ℂ) (f : ℂ → ℂ) :
    (parametersOfFin a).map f = parametersOfFin (fun j => f (a j)) := by
  simp [parametersOfFin, List.map_ofFn, Function.comp_def]

/-- Parameter multiset membership is witnessed by an index. -/
private theorem mem_parametersOfFin_iff {p : ℕ} (a : Fin p → ℂ) {x : ℂ} :
    x ∈ parametersOfFin a ↔ ∃ j, a j = x := by
  simp [parametersOfFin, List.mem_ofFn]

/-- Deleting one indexed entry erases one copy from the parameter multiset. -/
private theorem parametersOfFin_erase {q : ℕ} (a : Fin (q + 1) → ℂ) (j : Fin (q + 1)) :
    (parametersOfFin a).erase (a j) = parametersOfFin (fun i : Fin q => a (j.succAbove i)) := by
  classical
  have he : (List.ofFn (id : Fin (q + 1) → Fin (q + 1)) : Multiset _) =
      j ::ₘ (List.ofFn j.succAbove : Multiset _) := by
    refine (Multiset.Nodup.ext ?_ ?_).2 ?_
    · simpa only [Multiset.coe_nodup] using
        (List.nodup_ofFn_ofInjective (f := (id : Fin (q + 1) → Fin (q + 1))) fun _ _ h => h)
    · apply Multiset.nodup_cons.mpr
      refine ⟨?_, List.nodup_ofFn_ofInjective j.succAbove_right_injective⟩
      simp only [Multiset.mem_coe, List.mem_ofFn, not_exists]
      exact j.succAbove_ne
    · intro k
      simp only [Multiset.mem_coe, List.mem_ofFn, Multiset.mem_cons, id_eq, exists_eq]
      constructor
      · intro _
        by_cases h : k = j
        · exact Or.inl h
        · exact Or.inr ⟨(finSuccAboveEquiv j).symm ⟨k, h⟩,
            congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k, h⟩)⟩
      · simp
  have H := congrArg (Multiset.map a) he
  simp only [Multiset.map_cons, Multiset.map_coe, List.map_ofFn, Function.comp_def, id_eq] at H
  rw [parametersOfFin, H, Multiset.erase_cons_head, parametersOfFin]

/-- Nonintegral upper differences give regular lower parameters at infinity. -/
private theorem infinityLower_regular {q : ℕ} {a : Fin (q + 1) → ℂ}
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n) (j : Fin (q + 1)) :
    LowerParametersRegular (parametersOfFin (infinityLowerVector a j)) := by
  intro x hx n he
  obtain ⟨i, rfl⟩ := (mem_parametersOfFin_iff (infinityLowerVector a j)).mp hx
  apply hdiff _ _ (j.succAbove_ne i) ((n : ℤ) + 1)
  push_cast
  dsimp only [infinityLowerVector] at he
  linear_combination -he

/-- The infinity logarithmic solution expressed through ordered vectors. -/
private theorem eq_infinityLog_vectors {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) (w : ℂ) :
    generalizedFrobeniusInfinityLog a b j w =
      exp (-a j * w) * generalizedHGNegativeLog
        (parametersOfFin (infinityUpperVector a b j))
        (parametersOfFin (infinityLowerVector a j)) (-w) := by
  rw [generalizedFrobeniusInfinityLog, parametersOfFin_erase, parametersOfFin_map,
    ← parametersOfFin_cons, parametersOfFin_map, infinityUpperVector]
  rfl

/-- A product omitting one index equals the product over the remaining ordered indices. -/
private theorem prod_erase_eq_prod_succAbove {q : ℕ} {M : Type*} [CommMonoid M]
    (j : Fin (q + 1)) (f : Fin (q + 1) → M) :
    ∏ k ∈ univ.erase j, f k = ∏ i : Fin q, f (j.succAbove i) := by
  classical
  have he : (univ : Finset (Fin q)).image j.succAbove = univ.erase j := by
    ext k
    simp [Fin.image_succAbove_univ]
  rw [← he, Finset.prod_image j.succAbove_right_injective.injOn]

/-- The Gamma product of a parameter vector factors over its indices. -/
private theorem gammaProduct_applied_parametersOfFin {p : ℕ} (a : Fin p → ℂ) :
    gammaProduct (parametersOfFin a) = ∏ i, Gamma (a i) := by
  simp [gammaProduct, parametersOfFin, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- A downward Gamma shift is a signed quotient by a rising factorial. -/
private theorem Gamma_sub_nat_eq_ratio_pochhammer {z : ℂ} (hz : ∀ r : ℤ, z ≠ r) (n : ℕ) :
    Gamma (z - n) = (-1 : ℂ)^n * Gamma z / pochhammer (1 - z) n := by
  have hP : pochhammer (1 - z) n ≠ 0 := by
    refine pochhammer_ne_zero_of_not_neg_nat (fun k h => hz ((k : ℤ) + 1) ?_) n
    push_cast
    linear_combination -h
  apply (eq_div_iff hP).2
  have hz0 : ∀ k : ℕ, Gamma (z - k) ≠ 0 := fun k =>
    Gamma_ne_zero (fun m h => hz ((k : ℤ) - m) (by push_cast; linear_combination h))
  have H := congrArg (Gamma (z - n) * Gamma z * ·) (inv_Gamma_sub_nat z n)
  field_simp [hz0, show Gamma z ≠ 0 by simpa using hz0 0] at H
  have hs : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow]; simp
  calc Gamma (z - n) * pochhammer (1 - z) n =
      Gamma (z - n) * ((-1 : ℂ)^n * (-1 : ℂ)^n) * pochhammer (1 - z) n := by
        rw [hs, mul_one]
    _ = _ := by linear_combination -((-1 : ℂ)^n) * H

/-- Gamma scaling converts the residue coefficient into the infinity connection coefficient. -/
private theorem scaled_infinityConnectionCoeff {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b)) (j : Fin (q + 1)) :
    gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedInfinityConnectionCoeff a b j =
      Gamma (a j) * (∏ i : Fin q, Gamma (a (j.succAbove i) - a j)) *
        (∏ i : Fin q, (Gamma (b i - a j))⁻¹) := by
  have haNonzero (i : Fin (q + 1)) : Gamma (a i) ≠ 0 :=
    Gamma_ne_zero (ha _ ((mem_parametersOfFin_iff a).mpr ⟨i, rfl⟩))
  have hk : (∏ i : Fin q, Gamma (a (j.succAbove i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => haNonzero _
  have hb' : (gammaProduct (parametersOfFin b)) ≠ 0 := gammaProduct_ne_zero hb
  have hB : shiftParameters (parametersOfFin b) (-a j) =
      parametersOfFin (fun i => b i - a j) := by
    simp [shiftParameters, parametersOfFin_map, sub_eq_add_neg]
  rw [generalizedInfinityConnectionCoeff, hB,
    gammaProduct_applied_parametersOfFin (fun i : Fin q => b i - a j),
    prod_erase_eq_prod_succAbove, prod_erase_eq_prod_succAbove,
    gammaProduct_applied_parametersOfFin a, Fin.prod_univ_succAbove _ j]
  have hInv : (∏ i : Fin q, Gamma (b i - a j))⁻¹ =
      ∏ i : Fin q, (Gamma (b i - a j))⁻¹ := (Finset.prod_inv_distrib _).symm
  simp only [div_eq_mul_inv, mul_inv_rev, hInv]
  set A := ∏ i : Fin q, Gamma (a (j.succAbove i)) with hA
  set B := gammaProduct (parametersOfFin b) with hB''
  set C := ∏ i : Fin q, (Gamma (b i - a j))⁻¹ with hC
  field_simp [hk, hb']

set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
/-- The logarithmic residue term is the weighted infinity solution. -/
private theorem generalizedHTermLog_eq_connection_coeff {q : ℕ} (a : Fin (q + 1) → ℂ)
    (b : Fin q → ℂ) (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (w : ℂ) (j : Fin (q + 1)) (n : ℕ) :
    generalizedHTermLog a b w (j, n) =
      (gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
          generalizedInfinityConnectionCoeff a b j) *
        (exp (-a j * w) * (generalizedHypergeometricCoeff
          (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j)) n * (-exp (-w)) ^ n)) := by
  have hA (k : ℕ) : a j ≠ -k := ha _ ((mem_parametersOfFin_iff a).mpr ⟨j, rfl⟩) k
  have hAΓ : Gamma (a j + n) = Gamma (a j) * pochhammer (a j) n := by
    have H := Gamma_add_nat_div_Gamma_eq (n := n) (a j) hA
    exact ((div_eq_iff (Gamma_ne_zero hA)).mp H).trans (mul_comm _ _)
  have heN (i : Fin q) : Gamma (a (j.succAbove i) - a j - n) =
      (-1 : ℂ) ^ n * Gamma (a (j.succAbove i) - a j) /
        pochhammer (infinityLowerVector a j i) n := by
    rw [Gamma_sub_nat_eq_ratio_pochhammer (hdiff _ _ (j.succAbove_ne i))]
    congr 2
    unfold infinityLowerVector
    ring
  have heD (i : Fin q) : (Gamma (b i + (-a j - n)))⁻¹ =
      (-1 : ℂ) ^ n * pochhammer (1 + a j - b i) n * (Gamma (b i - a j))⁻¹ := by
    rw [show b i + (-a j - n) = b i - a j - n by ring, inv_Gamma_sub_nat]
    congr 3
    ring
  have hB : shiftParameters (parametersOfFin b) (-a j - n) =
      parametersOfFin (fun i => b i + (-a j - n)) := by
    simp [shiftParameters, parametersOfFin_map]
  have hs : (((-1 : ℂ) ^ n) ^ q) * (((-1 : ℂ) ^ n) ^ q) = 1 := by
    rw [← mul_pow, ← mul_pow]
    simp
  rw [generalizedHTermLog, scaled_infinityConnectionCoeff a b ha hb, hB,
    gammaProduct_applied_parametersOfFin, hAΓ, prod_erase_eq_prod_succAbove]
  dsimp only
  simp only [div_eq_mul_inv, ← prod_inv_distrib]
  simp_rw [heN, heD]
  simp only [div_eq_mul_inv, prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, generalizedHypergeometricCoeff, pochhammerProduct_parametersOfFin,
    infinityUpperVector, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv_rev,
    ← Finset.prod_inv_distrib]
  rw [neg_pow (exp (-w)), ← exp_nat_mul]
  rw [show (-a j - (n : ℂ)) * w = -a j * w + (n : ℂ) * -w by ring]
  simp only [exp_add]
  linear_combination
    ((-1 : ℂ) ^ n * (↑n.factorial)⁻¹ * (Gamma (a j) * pochhammer (a j) n) *
        ((∏ i : Fin q, Gamma (a (j.succAbove i) - a j)) *
          ∏ i : Fin q, (pochhammer (infinityLowerVector a j i) n)⁻¹) *
        ((∏ i : Fin q, pochhammer (1 + a j - b i) n) *
          ∏ i : Fin q, (Gamma (b i - a j))⁻¹) *
        (exp (-a j * w) * exp ((n : ℂ) * -w))) * hs

/-- The pole labels correspond bijectively to the nonresonant pole set. -/
private def generalizedHPoleEquiv {p : ℕ} (a : Fin p → ℂ)
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) :
    (Fin p × ℕ) ≃ generalizedHPoleSet a := by
  let f (i : Fin p × ℕ) : generalizedHPoleSet a := ⟨-a i.1 - i.2, i.1, i.2, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have H := congrArg Subtype.val h
    change -a i.1 - (i.2 : ℂ) = -a j.1 - (j.2 : ℂ) at H
    have h₁ : i.1 = j.1 := by
      by_contra hn
      apply hdiff _ _ hn ((j.2 : ℤ) - i.2)
      push_cast
      linear_combination -H
    have h₂ : (i.2 : ℂ) = j.2 := by rw [h₁] at H; linear_combination -H
    exact Prod.ext h₁ (by exact_mod_cast h₂)
  · rintro ⟨s, j, k, rfl⟩
    exact ⟨(j, k), rfl⟩

/-- The nonresonant connection formula holds for positive real logarithmic coordinate inside the
strip. -/
private theorem generalizedHypergeometric_infinity_connection_exterior {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r)
    {w : ℂ} (hw : |w.im| < π) (hr : 0 < w.re) :
    generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w =
      ∑ j, generalizedInfinityConnectionCoeff a b j * generalizedFrobeniusInfinityLog a b j w := by
  let C := gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b)
  have hC : C ≠ 0 := div_ne_zero (gammaProduct_ne_zero ha) (gammaProduct_ne_zero hb)
  let e := generalizedHPoleEquiv a hdiff
  have H := e.hasSum_iff.mpr (generalizedH_balanced_converges a b ha hb hr hw.le)
  have hT : HasSum (generalizedHTermLog a b w)
      (C * generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w) := by
    refine H.congr_fun fun i => ?_
    change generalizedHTermLog a b w i = generalizedHResidueLog a b w (-a i.1 - i.2)
    exact (generalizedH_simple_residue a b ha hdiff w i.1 i.2).symm
  have hDif : (-w).im ≠ π := by
    have hh := (abs_lt.mp hw).1
    rw [neg_im]
    linarith
  have hNorm : ‖-exp (-w)‖ < 1 := by
    rw [norm_neg, norm_exp, neg_re, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hr
  have hrow (j : Fin (q + 1)) : HasSum (fun n => generalizedHTermLog a b w (j, n))
      (C * (generalizedInfinityConnectionCoeff a b j *
        generalizedFrobeniusInfinityLog a b j w)) := by
    have hsize : (parametersOfFin (infinityUpperVector a b j)).card ≤
        (parametersOfFin (infinityLowerVector a j)).card + 1 := by simp [parametersOfFin]
    have hseries := hasSum_generalizedHypergeometric_of_norm_lt_one hsize
      (infinityLower_regular hdiff j) hNorm
    have H' := (hseries.mul_left (exp (-a j * w))).mul_left
      (C * generalizedInfinityConnectionCoeff a b j)
    rw [eq_infinityLog_vectors, generalizedHGNegativeLog, ite_eq_right hDif, ← mul_assoc C]
    exact H'.congr_fun fun n => generalizedHTermLog_eq_connection_coeff a b ha hb hdiff w j n
  apply mul_left_cancel₀ hC
  rw [← hT.tsum_eq, hT.summable.tsum_prod, Finset.mul_sum]
  simp only [tsum_fintype, (hrow _).tsum_eq]

/-- The logarithmic strip of imaginary part strictly between minus π and π. -/
private def infinityLogStrip : Set ℂ := {w | |w.im| < π}

/-- The strip is the inverse image of the open argument interval. -/
private theorem infinityLogStrip_eq_preimage : infinityLogStrip = im ⁻¹' Ioo (-π) π := by
  ext w
  change |w.im| < π ↔ -π < w.im ∧ w.im < π
  exact abs_lt

/-- The strict imaginary-part bounds define an open strip. -/
private theorem isOpen_infinityLogStrip : IsOpen infinityLogStrip := by
  rw [infinityLogStrip_eq_preimage]
  exact isOpen_Ioo.preimage continuous_im

/-- The logarithmic strip is convex. -/
private theorem convex_infinityLogStrip : Convex ℝ infinityLogStrip := by
  rw [infinityLogStrip_eq_preimage]
  exact (convex_Ioo (𝕜 := ℝ) (-π : ℝ) (π : ℝ)).linear_preimage imCLM.toLinearMap

/-- The negated exponential maps the strip into the hypergeometric cut plane. -/
private theorem neg_exp_mem_cutPlane_of_mem_infinityLogStrip {w : ℂ}
    (hw : w ∈ infinityLogStrip) : -exp w ∈ cutPlane := by
  have h := mem_slitPlane_iff.mp (exp_mem_slitPlane_of_abs_im_lt hw)
  apply mem_cutPlane.mpr
  rw [sub_neg_eq_add, mem_slitPlane_iff]
  rcases h with h | h
  · left; simp only [add_re, one_re]; linarith
  · right; simpa only [add_im, one_im, zero_add] using h

/-- The negative logarithmic branch is analytic on the strip. -/
private theorem analyticOnNhd_generalizedHGNegativeLog_infinityLogStrip {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) :
    AnalyticOnNhd ℂ (generalizedHGNegativeLog a b) infinityLogStrip := by
  intro w hw
  refine (((analyticOnNhd_generalizedHypergeometric_cutPlane h _)
    (neg_exp_mem_cutPlane_of_mem_infinityLogStrip hw)).comp (f := fun z : ℂ => -exp z)
      (by fun_prop)).congr ?_
  have hN := isOpen_infinityLogStrip.mem_nhds hw
  filter_upwards [hN] with u hu
  have he : u.im ≠ π := (abs_lt.mp (show |u.im| < π from hu)).2.ne
  simp only [Function.comp_apply, generalizedHGNegativeLog, ite_eq_right he]

/-- Analytic continuation gives the nonresonant connection throughout the open strip. -/
private theorem generalizedHypergeometric_infinity_connection_interior {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r)
    {w : ℂ} (hw : |w.im| < π) :
    generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w =
      ∑ j, generalizedInfinityConnectionCoeff a b j * generalizedFrobeniusInfinityLog a b j w := by
  have hA : AnalyticOnNhd ℂ (generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b))
      infinityLogStrip := analyticOnNhd_generalizedHGNegativeLog_infinityLogStrip (by
        simp [parametersOfFin])
  have hB : AnalyticOnNhd ℂ
      (fun z => ∑ j, generalizedInfinityConnectionCoeff a b j *
        generalizedFrobeniusInfinityLog a b j z) infinityLogStrip := by
    intro z hz
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    have hEq : generalizedFrobeniusInfinityLog a b j = fun u =>
        exp (-a j * u) * generalizedHGNegativeLog
          (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j)) (-u) :=
      funext (eq_infinityLog_vectors a b j)
    rw [hEq]
    refine (show AnalyticAt ℂ (fun u : ℂ => exp (-a j * u)) z by fun_prop).mul ?_
    have hNeg : -z ∈ infinityLogStrip := by
      change |(-z).im| < π
      simpa only [neg_im, abs_neg] using (show |z.im| < π from hz)
    have H := analyticOnNhd_generalizedHGNegativeLog_infinityLogStrip
      (a := parametersOfFin (infinityUpperVector a b j))
      (b := parametersOfFin (infinityLowerVector a j)) (by simp [parametersOfFin])
    exact (H _ hNeg).comp (f := fun u : ℂ => -u) analyticAt_id.neg
  have hOne : (1 : ℂ) ∈ infinityLogStrip := by change |(1 : ℂ).im| < π; simp [Real.pi_pos]
  have hNear : generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) =ᶠ[𝓝 (1 : ℂ)]
      fun z => ∑ j, generalizedInfinityConnectionCoeff a b j *
        generalizedFrobeniusInfinityLog a b j z := by
    have hRe : {u : ℂ | 0 < u.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [isOpen_infinityLogStrip.mem_nhds hOne, hRe] with u hu hru
    exact generalizedHypergeometric_infinity_connection_exterior a b ha hb hdiff hu hru
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB convex_infinityLogStrip.isPreconnected hOne
    hNear hw

/-- The generalized function depends continuously on regular parameter vectors. -/
private theorem continuousAt_generalizedHypergeometric_vector {p q : ℕ} (h : p ≤ q + 1)
    {z : ℂ} (hz : p = q + 1 → z ≠ 1) {a : Fin p → ℂ} {b : Fin q → ℂ}
    (hb : LowerParametersRegular (parametersOfFin b)) :
    ContinuousAt (fun P : (Fin p → ℂ) × (Fin q → ℂ) => generalizedHypergeometric
      (parametersOfFin P.1) (parametersOfFin P.2) z) (a, b) := by
  simp only [generalizedHypergeometric, gammaProduct_applied_parametersOfFin]
  refine ContinuousAt.mul ?_
    ((differentiable_regularizedGeneralizedHypergeometric_parameter h hz).continuous.continuousAt)
  refine tendsto_finsetProd _ fun i _ => ?_
  have hi := hb (b i) ((mem_parametersOfFin_iff b).2 ⟨i, rfl⟩)
  exact (continuousAt_Gamma _ hi).comp (f := fun P : (Fin p → ℂ) × (Fin q → ℂ) => P.2 i)
    (((continuous_apply i).comp continuous_snd).continuousAt)

/-- The negative logarithmic solution varies continuously with the parameter vectors. -/
private theorem continuousAt_generalizedHGNegativeLog_vector {p q : ℕ} (h : p ≤ q + 1)
    {w : ℂ} (hw : -exp w ≠ 1) {a : Fin p → ℂ} {b : Fin q → ℂ}
    (hb : LowerParametersRegular (parametersOfFin b)) :
    ContinuousAt (fun P : (Fin p → ℂ) × (Fin q → ℂ) => generalizedHGNegativeLog
      (parametersOfFin P.1) (parametersOfFin P.2) w) (a, b) := by
  simp only [generalizedHGNegativeLog]
  split_ifs
  · have hbC : LowerParametersRegular (parametersOfFin (fun i => conj (b i))) := by
      intro x hx n he
      obtain ⟨i, rfl⟩ := (mem_parametersOfFin_iff _).1 hx
      exact hb (b i) ((mem_parametersOfFin_iff b).2 ⟨i, rfl⟩) n (by
        simpa only [map_neg, map_natCast, conj_conj] using congrArg (starRingEnd ℂ) he)
    have hneC : conj (-exp w) ≠ 1 := fun e => hw (by
      simpa only [conj_conj, map_one] using congrArg (starRingEnd ℂ) e)
    let L (P : (Fin p → ℂ) × (Fin q → ℂ)) :=
      (fun i => conj (P.1 i), fun i => conj (P.2 i))
    have hL : Continuous L := by
      refine Continuous.prodMk ?_ ?_ <;> apply continuous_pi <;> intro i
      · exact continuous_conj.comp ((continuous_apply i).comp continuous_fst)
      · exact continuous_conj.comp ((continuous_apply i).comp continuous_snd)
    let F (Q : (Fin p → ℂ) × (Fin q → ℂ)) :=
      generalizedHypergeometric (parametersOfFin Q.1) (parametersOfFin Q.2) (conj (-exp w))
    have hF : ContinuousAt F (L (a, b)) :=
      continuousAt_generalizedHypergeometric_vector h (fun _ => hneC) hbC
    have H : ContinuousAt (F ∘ L) (a, b) := hF.comp (f := L) hL.continuousAt
    have H' : ContinuousAt ((starRingEnd ℂ) ∘ F ∘ L) (a, b) :=
      continuous_conj.continuousAt.comp (f := F ∘ L) H
    have e : (fun P : (Fin p → ℂ) × (Fin q → ℂ) => generalizedHypergeometricLower
        (parametersOfFin P.1) (parametersOfFin P.2) (-exp w)) = (starRingEnd ℂ) ∘ F ∘ L := by
      funext P
      change conj (generalizedHypergeometric ((parametersOfFin P.1).map conj)
        ((parametersOfFin P.2).map conj) (conj (-exp w))) = _
      simp only [parametersOfFin_map, F, L, Function.comp_apply]
    rwa [e]
  · exact continuousAt_generalizedHypergeometric_vector h (fun _ => hw) hb

/-- Common imaginary displacement of every vector entry. -/
private def imaginaryShift {p : ℕ} (a : Fin p → ℂ) (t : ℝ) : Fin p → ℂ :=
  fun i => a i + (t : ℂ) * I

/-- The displaced parameter vector varies continuously with the displacement. -/
private theorem continuous_imaginaryShift {p : ℕ} (a : Fin p → ℂ) :
    Continuous (imaginaryShift a) := by
  exact continuous_pi fun i => by unfold imaginaryShift; fun_prop

/-- Small nonzero imaginary shifts avoid exceptional parameters. -/
private theorem eventually_imaginaryShift_regular {p : ℕ} (a : Fin p → ℂ) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), LowerParametersRegular (parametersOfFin (imaginaryShift a t)) := by
  have H (i : Fin p) : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ -(a i).im := by
    by_cases h : (a i).im = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [h, neg_zero, mem_compl_iff, mem_singleton_iff] using ht
    · have hne : (0 : ℝ) ≠ -(a i).im := (neg_ne_zero.mpr h).symm
      exact (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds
  filter_upwards [Filter.eventually_all.mpr H] with t ht
  intro x hx n he
  obtain ⟨i, rfl⟩ := (mem_parametersOfFin_iff (imaginaryShift a t)).1 hx
  have hI := congrArg im he
  simp only [imaginaryShift, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_one, zero_mul, add_zero, neg_im, natCast_im, neg_zero] at hI
  exact ht i (by linarith)

/-- The connection coefficient varies continuously under the common imaginary shift. -/
private theorem continuous_infinityConnectionCoeff_imaginaryShift {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) (j : Fin (q + 1)) :
    Continuous (fun t => generalizedInfinityConnectionCoeff (imaginaryShift a t) b j) := by
  classical
  have hshift (t : ℝ) :
      shiftParameters (parametersOfFin b) (-imaginaryShift a t j) =
        parametersOfFin (fun i => b i - (a j + (t : ℂ) * I)) := by
    simp [shiftParameters, parametersOfFin_map, imaginaryShift, sub_eq_add_neg]
  simp_rw [generalizedInfinityConnectionCoeff, hshift]
  simp only [gammaProduct_applied_parametersOfFin, imaginaryShift, add_sub_add_right_eq_sub,
    div_eq_mul_inv, mul_inv_rev, ← prod_inv_distrib]
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · refine continuous_finsetProd _ fun i _ => ?_
    exact differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  · refine continuous_finsetProd _ fun i _ => ?_
    exact differentiable_one_div_Gamma.continuous.comp (by fun_prop)

/-- The logarithmic infinity term is continuous under the imaginary displacement. -/
private theorem continuousAt_infinityLog_imaginaryShift {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) {w : ℂ}
    (hw : -exp w ≠ 1) :
    ContinuousAt (fun t => generalizedFrobeniusInfinityLog (imaginaryShift a t) b j w) 0 := by
  have hRev : -exp (-w) ≠ 1 := fun h => hw (by
    rw [exp_neg, neg_inv, inv_eq_one] at h
    exact h)
  let L (t : ℝ) := (infinityUpperVector (imaginaryShift a t) b j,
    infinityLowerVector (imaginaryShift a t) j)
  have hL : Continuous L := by
    refine Continuous.prodMk ?_ ?_
    · apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · change Continuous (fun t : ℝ => a j + (t : ℂ) * I)
        fun_prop
      · change Continuous (fun t : ℝ => 1 + (a j + (t : ℂ) * I) - b k)
        fun_prop
    · apply continuous_pi
      intro i
      change Continuous (fun t : ℝ => 1 + (a j + (t : ℂ) * I) - (a (j.succAbove i) + (t : ℂ) * I))
      fun_prop
  have h₀ : imaginaryShift a 0 = a := by ext i; simp [imaginaryShift]
  have hLB : LowerParametersRegular (parametersOfFin (L 0).2) := by
    change LowerParametersRegular (parametersOfFin (infinityLowerVector (imaginaryShift a 0) j))
    rw [h₀]
    exact infinityLower_regular hdiff j
  have H := (continuousAt_generalizedHGNegativeLog_vector (p := q + 1) (q := q)
    le_rfl hRev hLB).comp (f := L) hL.continuousAt
  simp only [eq_infinityLog_vectors, imaginaryShift]
  have hE : Continuous (fun t : ℝ => exp (-(a j + (t : ℂ) * I) * w)) := by fun_prop
  exact hE.continuousAt.mul H

/-- Vertical approach to a signed boundary of the logarithmic strip. -/
private def logStripApproach (x ε t : ℝ) : ℂ :=
  (x : ℂ) + ((ε * t : ℝ) : ℂ) * I

/-- The imaginary coordinate records the signed approach parameter. -/
private theorem logStripApproach_im (x ε t : ℝ) : (logStripApproach x ε t).im = ε * t := by
  simp [logStripApproach]

/-- The vertical approach depends continuously on its height. -/
private theorem continuous_logStripApproach (x ε : ℝ) : Continuous (logStripApproach x ε) := by
  unfold logStripApproach
  fun_prop

/-- Negating the approach reverses the abscissa and the boundary sign. -/
private theorem neg_logStripApproach (x ε t : ℝ) :
    -logStripApproach x ε t = logStripApproach (-x) (-ε) t := by
  simp only [logStripApproach, neg_mul, ofReal_neg]
  ring

/-- At a strip boundary the negated exponential is positive real. -/
private theorem neg_exp_logStripApproach_endpoint (x : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    -exp (logStripApproach x ε π) = (Real.exp x : ℂ) := by
  rcases hε with rfl | rfl
  · rw [logStripApproach, one_mul, exp_add, exp_pi_mul_I, ← ofReal_exp, mul_neg_one, neg_neg]
  · rw [logStripApproach, neg_one_mul, ofReal_neg, neg_mul, exp_add, exp_neg, exp_pi_mul_I,
      inv_neg_one, ← ofReal_exp, mul_neg_one, neg_neg]

/-- Approaching the endpoint from below reaches the signed strip boundary. -/
private theorem tendsto_logStripApproach_left (a b : Multiset ℂ)
    (hc : a.card = b.card + 1) (hb : LowerParametersRegular b) (x : ℝ) (hx : x ≠ 0)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun t => generalizedHGNegativeLog a b (logStripApproach x ε t))
      (𝓝[<] (π : ℝ)) (𝓝 (generalizedHGNegativeLog a b (logStripApproach x ε π))) := by
  let L : Filter ℝ := 𝓝[<] (π : ℝ)
  let f (t : ℝ) := -exp (logStripApproach x ε t)
  have hLim : Tendsto f L (𝓝 (Real.exp x : ℂ)) := by
    rw [← neg_exp_logStripApproach_endpoint x hε]
    have H : Continuous f := (continuous_exp.comp (continuous_logStripApproach x ε)).neg
    exact H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hInt : ∀ᶠ t : ℝ in L, t ∈ Ioo 0 π := Ioo_mem_nhdsLT Real.pi_pos
  have hTrail : ∀ᶠ t : ℝ in L, logStripApproach x ε t ∈ infinityLogStrip := by
    filter_upwards [hInt] with t ht
    change |(logStripApproach x ε t).im| < π
    rw [logStripApproach_im]
    rcases hε with rfl | rfl
    · simpa only [one_mul, abs_of_pos ht.1] using ht.2
    · simpa only [neg_one_mul, abs_neg, abs_of_pos ht.1] using ht.2
  have hEq : (fun t => generalizedHGNegativeLog a b (logStripApproach x ε t)) =ᶠ[L]
      (generalizedHypergeometric a b ∘ f) := by
    filter_upwards [hTrail] with t ht
    have H := (abs_lt.mp (show |(logStripApproach x ε t).im| < π from ht)).2.ne
    simp only [generalizedHGNegativeLog, Function.comp_apply, f, ite_eq_right H]
  by_cases hxp : x < 0
  · have hCut : ((Real.exp x : ℝ) : ℂ) ∈ cutPlane := by
      apply mem_cutPlane.mpr
      exact mem_slitPlane_iff.mpr (Or.inl (by simp; exact (Real.exp_lt_one_iff.mpr hxp)))
    have hValue : generalizedHGNegativeLog a b (logStripApproach x ε π) =
        generalizedHypergeometric a b (Real.exp x : ℂ) := by
      unfold generalizedHGNegativeLog
      rw [neg_exp_logStripApproach_endpoint x hε]
      split_ifs
      · exact generalizedHypergeometricLower_eq_of_mem_cutPlane hc.le hb hCut
      · rfl
    rw [hValue]
    have H := (analyticOnNhd_generalizedHypergeometric_cutPlane hc.le _ hCut).continuousAt
    exact (H.tendsto.comp hLim).congr' hEq.symm
  have hExp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr
    (lt_of_le_of_ne (le_of_not_gt hxp) hx.symm)
  rcases hε with rfl | rfl
  · have hSide : Tendsto f L (𝓝[{z : ℂ | z.im < 0}] (Real.exp x : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hLim ?_
      filter_upwards [hInt] with t ht
      change (-exp (logStripApproach x 1 t)).im < 0
      rw [neg_im, exp_im, logStripApproach_im, one_mul]
      exact neg_neg_of_pos (mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ht))
    have hLow : (generalizedHypergeometric a b ∘ f) =ᶠ[L]
        (generalizedHypergeometricLower a b ∘ f) := by
      filter_upwards [hTrail] with t ht
      exact (generalizedHypergeometricLower_eq_of_mem_cutPlane hc.le hb
        (neg_exp_mem_cutPlane_of_mem_infinityLogStrip ht)).symm
    rw [generalizedHGNegativeLog, logStripApproach_im, one_mul, ite_eq_left rfl,
      neg_exp_logStripApproach_endpoint x (Or.inl rfl)]
    exact ((tendsto_generalizedHypergeometricLower_lower_cut hc hExp).comp hSide).congr'
      (hEq.trans hLow).symm
  · have hSide : Tendsto f L (𝓝[{z : ℂ | 0 < z.im}] (Real.exp x : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hLim ?_
      filter_upwards [hInt] with t ht
      change 0 < (-exp (logStripApproach x (-1) t)).im
      rw [neg_im, exp_im, logStripApproach_im, neg_one_mul, Real.sin_neg, mul_neg, neg_neg]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo ht)
    rw [generalizedHGNegativeLog, logStripApproach_im, neg_one_mul,
      ite_eq_right (by linarith [Real.pi_pos]), neg_exp_logStripApproach_endpoint x (Or.inr rfl)]
    exact ((tendsto_generalizedHypergeometric_upper_cut hc hExp).comp hSide).congr' hEq.symm

/-- The nonresonant infinity connection extends to regular parameters on the chosen sheet. -/
private theorem generalizedHypergeometric_infinity_connection_regular {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r)
    {w : ℂ} (hw : |w.im| ≤ π) (hw₁ : -exp w ≠ 1) :
    generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w =
      ∑ j, generalizedInfinityConnectionCoeff a b j * generalizedFrobeniusInfinityLog a b j w := by
  rcases hw.lt_or_eq with hi | he
  · exact generalizedHypergeometric_infinity_connection_interior a b ha hb hdiff hi
  obtain ⟨ε, hε, hW⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ logStripApproach w.re ε π = w := by
    rcases le_or_gt 0 w.im with h | h
    · exact ⟨1, Or.inl rfl, Complex.ext (by simp [logStripApproach]) (by
        rw [logStripApproach_im, one_mul, ← abs_of_nonneg h, he])⟩
    · exact ⟨-1, Or.inr rfl, Complex.ext (by simp [logStripApproach]) (by
        rw [logStripApproach_im, neg_one_mul, ← he, abs_of_neg h, neg_neg])⟩
  have hx : w.re ≠ 0 := by
    intro hr
    apply hw₁
    rw [← hW, neg_exp_logStripApproach_endpoint _ hε, hr, Real.exp_zero, ofReal_one]
  let L : Filter ℝ := 𝓝[<] (π : ℝ)
  have hL : L.NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Real.pi_pos⟩
  have hC : (parametersOfFin a).card = (parametersOfFin b).card + 1 := by simp [parametersOfFin]
  have hF := tendsto_logStripApproach_left (parametersOfFin a) (parametersOfFin b) hC hb
    w.re hx hε
  have hG j : Tendsto (fun t => generalizedInfinityConnectionCoeff a b j *
        generalizedFrobeniusInfinityLog a b j (logStripApproach w.re ε t)) L
      (𝓝 (generalizedInfinityConnectionCoeff a b j *
        generalizedFrobeniusInfinityLog a b j (logStripApproach w.re ε π))) := by
    have hl := tendsto_logStripApproach_left
      (parametersOfFin (infinityUpperVector a b j))
      (parametersOfFin (infinityLowerVector a j)) (by simp [parametersOfFin])
      (infinityLower_regular hdiff j) (-w.re) (neg_ne_zero.mpr hx) (ε := -ε) (by
        rcases hε with rfl | rfl
        · exact Or.inr (by norm_num)
        · exact Or.inl (by norm_num))
    have hExp :
        Tendsto (fun t : ℝ => exp (-a j * logStripApproach w.re ε t)) L
          (𝓝 (exp (-a j * logStripApproach w.re ε π))) :=
      ((continuous_exp.comp (continuous_const.mul
        (continuous_logStripApproach w.re ε))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa only [eq_infinityLog_vectors, neg_logStripApproach] using
      (hExp.mul hl).const_mul (generalizedInfinityConnectionCoeff a b j)
  rw [← hW]
  refine tendsto_nhds_unique_of_eventuallyEq hF (tendsto_finsetSum _ fun j _ => hG j) ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
  have hi : |(logStripApproach w.re ε t).im| < π := by
    rw [logStripApproach_im]
    rcases hε with rfl | rfl
    · simpa only [one_mul, abs_of_pos ht.1] using ht.2
    · simpa only [neg_one_mul, abs_neg, abs_of_pos ht.1] using ht.2
  exact generalizedHypergeometric_infinity_connection_interior a b ha hb hdiff hi

/-- The connection formula on both correlated closed log(-z) cut sides. -/
@[dlmf 16.8.E8]
theorem generalizedHypergeometric_infinity_connection {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hz : -Complex.exp w ≠ 1) :
    generalizedHGNegativeLog (parametersOfFin a) (parametersOfFin b) w =
      ∑ j, generalizedInfinityConnectionCoeff a b j * generalizedFrobeniusInfinityLog a b j w := by
  let L : Filter ℝ := 𝓝[≠] (0 : ℝ)
  have hL : L.NeBot := inferInstance
  have h₀ : imaginaryShift a 0 = a := by ext i; simp [imaginaryShift]
  let P (t : ℝ) := (imaginaryShift a t, b)
  have hP : Continuous P := (continuous_imaginaryShift a).prodMk continuous_const
  have hP₀ : P 0 = (a, b) := by simp [P, h₀]
  let f (t : ℝ) := generalizedHGNegativeLog
    (parametersOfFin (imaginaryShift a t)) (parametersOfFin b) w
  let g (t : ℝ) := ∑ j, generalizedInfinityConnectionCoeff (imaginaryShift a t) b j *
        generalizedFrobeniusInfinityLog (imaginaryShift a t) b j w
  have hF : ContinuousAt f 0 := by
    have HF : ContinuousAt (fun Q : (Fin (q + 1) → ℂ) × (Fin q → ℂ) =>
        generalizedHGNegativeLog (parametersOfFin Q.1) (parametersOfFin Q.2) w) (P 0) := by
      rw [hP₀]
      exact continuousAt_generalizedHGNegativeLog_vector le_rfl hz hb
    exact HF.comp (f := P) hP.continuousAt
  have hG : ContinuousAt g 0 := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (continuous_infinityConnectionCoeff_imaginaryShift a b j).continuousAt.mul
      (continuousAt_infinityLog_imaginaryShift a b hdiff j hz)
  have hEq : f =ᶠ[L] g := by
    filter_upwards [eventually_imaginaryShift_regular a] with t ht
    refine generalizedHypergeometric_infinity_connection_regular (imaginaryShift a t) b ht hb
      (fun i j hij r he => hdiff i j hij r ?_) hw hz
    simpa only [imaginaryShift, add_sub_add_right_eq_sub] using he
  have H := tendsto_nhds_unique_of_eventuallyEq
    (hF.tendsto.mono_left (show L ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds))
    (hG.tendsto.mono_left nhdsWithin_le_nhds) hEq
  simpa only [f, g, h₀] using H

/-! ## Connection at a displaced center -/

section

open ODE

/-- The Taylor coefficient at zero normalized by the factorial. -/
private def taylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / n.factorial

/-- An analytic power series determines the normalized derivative coefficients. -/
private theorem eq_taylorCoefficient_of_hasFPowerSeriesAt {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    taylorCoefficient f = c := by
  have he := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  exact (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he).symm

/-- The Taylor coefficients of a negative binomial power with scaled argument. -/
private theorem taylorCoefficient_one_add_mul_neg_cpow (a c : ℂ) (n : ℕ) :
    taylorCoefficient (fun y : ℂ => (1 + c * y) ^ (-a)) n =
      pochhammer a n / n.factorial * (-c) ^ n := by
  let G : ℂ → ℂ := ordinaryHypergeometric a 1 1
  have hSeries : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ
      (gaussHypergeometricCoeff a 1 1)) 0 :=
    (hasFPowerSeriesOnBall_ordinaryHypergeometric a 1 1).hasFPowerSeriesAt
  have hg := congrFun (eq_taylorCoefficient_of_hasFPowerSeriesAt hSeries) n
  have e : (fun y : ℂ => (1 + c * y) ^ (-a)) =ᶠ[𝓝 0] (fun y => G ((-c) * y)) := by
    have hC : Continuous (fun y : ℂ => (-c) * y) := continuous_const.mul continuous_id
    have hN : ∀ᶠ y : ℂ in 𝓝 0, ‖(-c) * y‖ < 1 := by
      exact (isOpen_lt (continuous_norm.comp hC) continuous_const).mem_nhds (by simp)
    filter_upwards [hN] with y hy
    have hC1 : ∀ k : ℕ, (k : ℂ) ≠ -(1 : ℂ) := fun k h =>
      one_not_neg_nat k (neg_eq_iff_eq_neg.mp h.symm)
    simpa only [G, neg_mul, sub_neg_eq_add] using
      (ordinaryHypergeometric_eq_one_sub_neg_cpow (a := a) (c := 1) hC1 hy).symm
  unfold taylorCoefficient
  rw [e.iteratedDeriv_eq, TauCeti.iteratedDeriv_comp_mul_left]
  simp only [mul_zero, smul_eq_mul, mul_div_assoc]
  change (-c) ^ n * taylorCoefficient G n = _
  rw [hg, gaussHypergeometricCoeff_self_right]
  ring

/-- The displaced reciprocal coordinate y/(1+cy). -/
private def displacedReciprocal (c y : ℂ) : ℂ := y / (1 + c * y)

/-- The hypergeometric factor in displaced reciprocal coordinates with its binomial weight. -/
private def displacedFrame (c a : ℂ) (f : ℂ → ℂ) (y : ℂ) : ℂ :=
  (1 + c * y) ^ (-a) * f (displacedReciprocal c y)

/-- The binomial factor is analytic near the origin. -/
private theorem analyticAt_one_add_mul_cpow {c y : ℂ} (h : 1 + c * y ∈ slitPlane) (a : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => (1 + c * u) ^ a) y := by
  exact (show AnalyticAt ℂ (fun u : ℂ => 1 + c * u) y by fun_prop).cpow
    (analyticAt_const (v := a)) h

/-- Differentiation of a Taylor polynomial recovers the corresponding coefficient data. -/
private theorem iteratedDeriv_taylorPolynomial (f : ℂ → ℂ) {k m : ℕ} (hk : k < m) :
    iteratedDeriv k (fun y : ℂ => ∑ i ∈ range m, taylorCoefficient f i * y ^ i) 0 =
      iteratedDeriv k f 0 := by
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk) (fun i _ h => by
    simp only [ite_eq_right h.symm, Nat.cast_zero, mul_zero])]
  simp only [ite_true, taylorCoefficient]
  exact div_mul_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)

/-- An analytic germ splits locally into a Taylor polynomial and a higher-order remainder. -/
private theorem eventuallyEq_taylorPolynomial_add_remainder {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ f =ᶠ[𝓝 0] fun y =>
      (∑ i ∈ range m, taylorCoefficient f i * y ^ i) + y ^ m * R y := by
  let P (y : ℂ) := ∑ i ∈ range m, taylorCoefficient f i * y ^ i
  have hP : AnalyticAt ℂ P 0 := Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop
  have h := hf.sub hP
  have hO : (m : ℕ∞) ≤ analyticOrderAt (fun y => f y - P y) 0 := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h).2 fun i hi => ?_
    rw [iteratedDeriv_sub hf.contDiffAt hP.contDiffAt, iteratedDeriv_taylorPolynomial f hi,
      sub_self]
  obtain ⟨R, hR, hEq⟩ := (natCast_le_analyticOrderAt h).1 hO
  refine ⟨R, hR, ?_⟩
  filter_upwards [hEq] with y hy
  simpa only [sub_zero, smul_eq_mul, add_comm] using eq_add_of_sub_eq hy

set_option maxHeartbeats 1000000 in
/-- The displaced coefficient is a finite combination of original Taylor coefficients. -/
private theorem taylorCoefficient_displacedFrame (a c : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoefficient (displacedFrame c a f) n =
      ∑ k ∈ range (n + 1), taylorCoefficient f k *
        (pochhammer (a + k) (n - k) / (n-k).factorial * (-c) ^ (n-k)) := by
  have hV : AnalyticAt ℂ (fun y : ℂ => 1 + c * y) 0 := by fun_prop
  have hV0 : (1 + c * (0 : ℂ)) ≠ 0 := by simp
  have hφ : AnalyticAt ℂ (displacedReciprocal c) 0 := by
    exact AnalyticAt.div (f := id) (g := fun y : ℂ => 1 + c * y) analyticAt_id hV hV0
  have hφ0 : displacedReciprocal c 0 = 0 := by simp [displacedReciprocal]
  obtain ⟨R, hR, hEq⟩ := eventuallyEq_taylorPolynomial_add_remainder hf (n+1)
  have hφL : Tendsto (displacedReciprocal c) (𝓝 0) (𝓝 0) := by
    simpa only [hφ0] using hφ.continuousAt.tendsto
  have hEq' : ∀ᶠ y : ℂ in 𝓝 0, f (displacedReciprocal c y) =
      (∑ i ∈ range (n+1), taylorCoefficient f i * displacedReciprocal c y ^ i) +
        displacedReciprocal c y ^ (n + 1) * R (displacedReciprocal c y) := hφL.eventually hEq
  have hN : ∀ᶠ y : ℂ in 𝓝 0, 1 + c * y ∈ slitPlane := by
    have hPoint : (1 + c * (0 : ℂ)) ∈ slitPlane := by simpa only [mul_zero, add_zero]
      using one_mem_slitPlane
    exact hV.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hPoint)
  let S (y : ℂ) := ∑ k ∈ range (n + 1),
    y ^ k * (taylorCoefficient f k * (1 + c * y) ^ (-a - (k : ℂ)))
  let T (y : ℂ) := (1 + c * y) ^ (-a) * ((1 + c * y)⁻¹ ^ (n+1) * R (displacedReciprocal c y))
  have hC (r : ℂ) : AnalyticAt ℂ (fun y : ℂ => (1 + c * y) ^ r) 0 :=
    analyticAt_one_add_mul_cpow (by simp [one_mem_slitPlane]) r
  have hT : AnalyticAt ℂ T 0 :=
    (hC (-a)).mul (((hV.inv hV0).pow (n+1)).mul (hR.comp_of_eq hφ hφ0))
  have hS (i : ℕ) : AnalyticAt ℂ
      (fun y : ℂ => y ^ i * (taylorCoefficient f i * (1 + c * y) ^ (-a - (i : ℂ)))) 0 :=
    (analyticAt_id.pow i).mul (analyticAt_const.mul (hC _))
  have hFT : displacedFrame c a f =ᶠ[𝓝 0] fun y => S y + y ^ (n+1) * T y := by
    filter_upwards [hEq', hN] with y hy hsy
    have hv := slitPlane_ne_zero hsy
    have hTerm (k : ℕ) : (1 + c * y) ^ (-a) *
        (taylorCoefficient f k * displacedReciprocal c y ^ k) =
        y ^ k * (taylorCoefficient f k * (1 + c * y) ^ (-a - (k : ℂ))) := by
      rw [displacedReciprocal, div_pow, sub_eq_add_neg, cpow_add _ _ hv, cpow_neg _ (k : ℂ),
        cpow_natCast]
      ring
    simp only [displacedFrame, S, T]
    rw [hy, mul_add, mul_sum, sum_congr rfl fun k _ => hTerm k, displacedReciprocal,
      div_eq_mul_inv, mul_pow]
    ring
  have hSA : ContDiffAt ℂ n S 0 :=
    (Finset.analyticAt_fun_sum _ (fun k _ => hS k)).contDiffAt
  have hTail : ContDiffAt ℂ n (fun y : ℂ => y ^ (n + 1) * T y) 0 :=
    ((show AnalyticAt ℂ (fun y : ℂ => y ^ (n + 1)) 0 by fun_prop).mul hT).contDiffAt
  change iteratedDeriv n (displacedFrame c a f) 0 / _ = _
  rw [hFT.iteratedDeriv_eq, iteratedDeriv_fun_add hSA hTail,
    iteratedDeriv_pow_mul_zero hT.contDiffAt (n+1),
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, add_zero]
  dsimp only [S]
  rw [iteratedDeriv_fun_sum (fun k _ => (hS k).contDiffAt), sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hK : ContDiffAt ℂ n
      (fun y : ℂ => taylorCoefficient f k * (1 + c * y) ^ (-a - (k : ℂ))) 0 :=
    (analyticAt_const.mul (hC _)).contDiffAt
  rw [iteratedDeriv_pow_mul_zero hK k, iteratedDeriv_const_mul_field]
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hD : (n.descFactorial k : ℂ) * ((n-k).factorial : ℂ) = n.factorial := by
    exact_mod_cast (mul_comm _ _).trans (Nat.factorial_mul_descFactorial hkn)
  have hm : ((n-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← hD]
  have hEqCoef := taylorCoefficient_one_add_mul_neg_cpow (a + k) c (n-k)
  rw [show -(a + (k : ℂ)) = -a - k by ring] at hEqCoef
  change _ = taylorCoefficient f k * _
  rw [← hEqCoef]
  have hD₀ : (n.descFactorial k : ℂ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hD
    exact (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hD.symm
  unfold taylorCoefficient
  field_simp [hD₀, hm]

/-- The convergence radius determined by distances from the new center to zero and one. -/
private def displacedReciprocalRadius (c : ℂ) : ℝ := (max ‖c‖ ‖c - 1‖)⁻¹

/-- The maximum distance to the two distinct singular points is positive. -/
private theorem max_norm_one_sub_pos (c : ℂ) : 0 < max ‖c‖ ‖c - 1‖ := by
  by_cases h : c = 0
  · simp [h]
  · exact (norm_pos_iff.mpr h).trans_le (le_max_left _ _)

/-- Inside the displaced disk the scaled variable has norm below one. -/
private theorem norm_mul_lt_one_of_mem_displacedReciprocalBall {c y : ℂ}
    (hy : y ∈ Metric.ball 0 (displacedReciprocalRadius c)) :
    ‖c * y‖ < 1 ∧ ‖(c - 1) * y‖ < 1 := by
  let R := max ‖c‖ ‖c - 1‖
  have hR : 0 < R := max_norm_one_sub_pos c
  have hy' : ‖y‖ < R⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm, displacedReciprocalRadius, R]
    using hy
  have hmul := mul_lt_mul_of_pos_left hy' hR
  rw [mul_inv_cancel₀ hR.ne'] at hmul
  rw [norm_mul, norm_mul]
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)).trans_lt hmul,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)).trans_lt hmul⟩

/-- Adding one to a point of the open unit disk gives positive real part. -/
private theorem re_one_add_pos_of_norm_lt_one {z : ℂ} (h : ‖z‖ < 1) : 0 < (1 + z).re := by
  simp only [add_re, one_re]
  linarith [(abs_le.mp (abs_re_le_norm z)).1]

/-- A quotient of two right-half-plane points avoids the branch cut. -/
private theorem div_mem_slitPlane_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    u / v ∈ slitPlane := by
  apply mem_slitPlane_iff_not_le_zero.mpr
  intro h
  have hv0 : v ≠ 0 := by intro e; simp [e] at hv
  obtain ⟨hRe, hIm⟩ := Complex.le_def.mp h
  simp only [zero_re, zero_im] at hRe hIm
  have he := congrArg re (div_mul_cancel₀ u hv0)
  rw [mul_re, hIm, zero_mul, sub_zero] at he
  exact hu.not_ge (he ▸ mul_nonpos_of_nonpos_of_nonneg hRe hv.le)

/-- The displaced reciprocal map takes the convergence disk into the cut plane. -/
private theorem displacedReciprocal_mem_cutPlane {c y : ℂ}
    (hy : y ∈ Metric.ball 0 (displacedReciprocalRadius c)) :
    displacedReciprocal c y ∈ cutPlane := by
  obtain ⟨h₁, h₂⟩ := norm_mul_lt_one_of_mem_displacedReciprocalBall hy
  have hv := re_one_add_pos_of_norm_lt_one h₁
  have hu := re_one_add_pos_of_norm_lt_one h₂
  have hv0 : 1 + c * y ≠ 0 := by
    intro he
    rw [he, zero_re] at hv
    exact lt_irrefl _ hv
  apply mem_cutPlane.mpr
  have he : 1 - displacedReciprocal c y = (1 + (c - 1) * y) / (1 + c * y) := by
    rw [displacedReciprocal]
    apply (eq_div_iff hv0).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hv0]
    ring
  rw [he]
  exact div_mem_slitPlane_of_re_pos hu hv

/-- The weighted displaced function is analytic on its reciprocal disk. -/
private theorem analyticOnNhd_displacedFrame {A B : Multiset ℂ}
    (hSize : A.card ≤ B.card + 1) (c a : ℂ) :
    AnalyticOnNhd ℂ (displacedFrame c a (generalizedHypergeometric A B))
      (Metric.ball 0 (displacedReciprocalRadius c)) := by
  intro y hy
  have hV : 1 + c * y ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl
    (re_one_add_pos_of_norm_lt_one (norm_mul_lt_one_of_mem_displacedReciprocalBall hy).1))
  have hφ : AnalyticAt ℂ (displacedReciprocal c) y :=
    AnalyticAt.div (f := id) (g := fun u : ℂ => 1 + c * u) analyticAt_id
      (by fun_prop) (slitPlane_ne_zero hV)
  exact (analyticAt_one_add_mul_cpow hV (-a)).mul
    (((analyticOnNhd_generalizedHypergeometric_cutPlane hSize _)
      (displacedReciprocal_mem_cutPlane hy)).comp hφ)

/-- The Taylor series recovers the displaced analytic function in the disk. -/
private theorem hasSum_displacedFrame {A B : Multiset ℂ}
    (hSize : A.card ≤ B.card + 1) {c : ℂ} (a : ℂ) {y : ℂ}
    (hy : y ∈ Metric.ball 0 (displacedReciprocalRadius c)) :
    HasSum (fun n => taylorCoefficient
      (displacedFrame c a (generalizedHypergeometric A B)) n * y ^ n)
      (displacedFrame c a (generalizedHypergeometric A B) y) := by
  have H := Complex.hasSum_taylorSeries_on_ball
    (analyticOnNhd_displacedFrame hSize c a).differentiableOn hy
  refine H.congr_fun fun n => ?_
  simp only [taylorCoefficient, div_eq_mul_inv, sub_zero, smul_eq_mul]
  ring

/-- The Gamma ratio agrees with the normalized infinity coefficient. -/
private theorem gammaRatio_eq_scaled_infinityCoeff {q : ℕ} (a : Fin (q + 1) → ℂ)
    (b : Fin q → ℂ) (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) (k : ℕ) :
    Gamma (a j + k) / k.factorial * (∏ i ∈ univ.erase j, Gamma (a i - a j - k)) /
        gammaProduct (shiftParameters (parametersOfFin b) (-a j - k)) =
      (gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedInfinityConnectionCoeff a b j) *
        generalizedHypergeometricCoeff (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j)) k := by
  have H := generalizedHTermLog_eq_connection_coeff a b ha hb hdiff 0 j k
  simp only [generalizedHTermLog, mul_zero, neg_zero, exp_zero, one_mul, mul_one] at H
  apply mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0))
  simp only [div_eq_mul_inv] at *
  linear_combination H

/-- The centered regularized summand expressed through shifted coefficients. -/
private theorem centered_regularizedSummand_eq {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) {n l : ℕ}
    (hl : l ≤ n) :
    (∏ i ∈ univ.erase j, Gamma (a i - a j - n)) *
      regularizedHGFunCoeff (shiftParameters (parametersOfFin a) (-a j - n))
        (shiftParameters (parametersOfFin b) (-a j - n)) l =
      (pochhammer (-(n : ℂ)) l / l.factorial) *
        ((∏ i ∈ univ.erase j, Gamma (a i - a j - (n-l : ℕ))) /
          gammaProduct (shiftParameters (parametersOfFin b) (-a j - (n-l : ℕ)))) := by
  classical
  have hA (t : ℂ) : shiftParameters (parametersOfFin a) t =
      parametersOfFin (fun i => a i + t) := by
    exact parametersOfFin_map a _
  have hB (t : ℂ) : shiftParameters (parametersOfFin b) t =
      parametersOfFin (fun i => b i + t) := by
    exact parametersOfFin_map b _
  have hprod : ∏ i : Fin (q + 1), pochhammer (a i + (-a j - n)) l =
      pochhammer (-(n : ℂ)) l *
        ∏ i ∈ univ.erase j, pochhammer (a i - a j - n) l := by
    rw [Fin.prod_univ_succAbove _ j, prod_erase_eq_prod_succAbove]
    simp only [show a j + (-a j - n) = -(n : ℂ) by ring]
    congr 1
    apply prod_congr rfl fun i _ => ?_
    congr 1
    ring
  have hΓ : (∏ i ∈ univ.erase j, Gamma (a i - a j - n)) *
      (∏ i ∈ univ.erase j, pochhammer (a i - a j - n) l) =
        ∏ i ∈ univ.erase j, Gamma (a i - a j - (n-l : ℕ)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hni (k : ℕ) : a i - a j - (n : ℂ) ≠ -k := fun he =>
      hdiff i j (ne_of_mem_erase hi) ((n : ℤ) - k) (by push_cast; linear_combination he)
    rw [← (Gamma_add_nat_eq_pochhammer_mul_Gamma' hni _).trans (mul_comm _ _)]
    congr 1
    rw [Nat.cast_sub hl]
    ring
  have hBΓ : (∏ i : Fin q, Gamma (b i + (-a j - n) + l)) =
      gammaProduct (shiftParameters (parametersOfFin b) (-a j - (n-l : ℕ))) := by
    rw [hB, gammaProduct_applied_parametersOfFin]
    apply prod_congr rfl fun i _ => ?_
    congr 1
    rw [Nat.cast_sub hl]
    ring
  rw [regularizedHGFunCoeff, hA, hB]
  conv_lhs =>
    simp only [parametersOfFin, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn,
      List.prod_ofFn, Function.comp_apply]
  rw [hprod, hBΓ, ← hΓ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The centered coefficient summand agrees with the corresponding Taylor contribution. -/
private theorem centered_coefficient_summand_eq {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) (c : ℂ) {n l : ℕ}
    (hl : l ≤ n) :
    Gamma (a j + n) / n.factorial * (∏ i ∈ univ.erase j, Gamma (a i - a j - n)) *
      regularizedHGFunCoeff (shiftParameters (parametersOfFin a) (-a j - n))
        (shiftParameters (parametersOfFin b) (-a j - n)) l * c ^ l =
      (gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedInfinityConnectionCoeff a b j) *
      (generalizedHypergeometricCoeff (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j)) (n-l) *
        (pochhammer (a j + (n-l : ℕ)) l / l.factorial * (-c) ^ l)) := by
  conv_rhs => rw [← mul_assoc, ← gammaRatio_eq_scaled_infinityCoeff a b ha hb hdiff j]
  have hΓ : Gamma (a j + (n-l : ℕ)) * pochhammer (a j + (n-l : ℕ)) l = Gamma (a j + n) := by
    have han (k : ℕ) : a j + ((n-l : ℕ) : ℂ) ≠ -k := fun h =>
      ha _ ((mem_parametersOfFin_iff a).2 ⟨j, rfl⟩) (k + (n-l)) (by push_cast; linear_combination h)
    rw [← (Gamma_add_nat_eq_pochhammer_mul_Gamma' han _).trans (mul_comm _ _)]
    congr 1
    rw [Nat.cast_sub hl]
    ring
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hk : ((n-l).factorial : ℂ) ≠ 0 := by exact_mod_cast (n-l).factorial_ne_zero
  have H : (n.descFactorial l : ℂ) / n.factorial = ((n-l).factorial : ℂ)⁻¹ := by
    apply (div_eq_iff hn).2
    exact (eq_inv_mul_iff_mul_eq₀ hk).2 (by exact_mod_cast Nat.factorial_mul_descFactorial hl)
  rw [mul_assoc (Gamma (a j + n) / n.factorial),
    centered_regularizedSummand_eq a b hdiff j hl, pochhammer_neg_coe_nat, neg_pow c]
  simp only [div_eq_mul_inv]
  rw [← hΓ]
  simp only [div_eq_mul_inv] at H
  linear_combination
    (Gamma (a j + (n-l : ℕ)) * pochhammer (a j + (n-l : ℕ)) l *
      ((-1 : ℂ)^l * (l.factorial : ℂ)⁻¹) *
      (∏ i ∈ univ.erase j, Gamma (a i - a j - (n-l : ℕ))) *
      (gammaProduct (shiftParameters (parametersOfFin b) (-a j - (n-l : ℕ))))⁻¹ * c ^ l) * H

/-- The exterior of both singular distances with compatible logarithmic cuts. -/
private def exteriorDisplacedDomain (c : ℂ) : Set ℂ :=
  {z : ℂ | max ‖c‖ ‖c - 1‖ < ‖z - c‖ ∧ c - z ∈ slitPlane ∧ z ∈ cutPlane}

/-- The displaced exterior domain is open. -/
private theorem isOpen_exteriorDisplacedDomain (c : ℂ) : IsOpen (exteriorDisplacedDomain c) := by
  have hNorm : Continuous (fun z : ℂ => ‖z-c‖) := by fun_prop
  exact (isOpen_lt continuous_const hNorm).inter
    ((isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).inter isOpen_cutPlane)

/-- A reference argument lies in the displaced exterior domain. -/
private theorem mem_exteriorDisplacedDomain_anchor (c : ℂ) :
    c - ((max ‖c‖ ‖c - 1‖ + 1 : ℝ) : ℂ) ∈ exteriorDisplacedDomain c := by
  let R := max ‖c‖ ‖c - 1‖
  let T := R + 1
  have hR : 0 < R := max_norm_one_sub_pos c
  have hT : 0 < T := by dsimp [T]; linarith
  change R < ‖c - (T : ℂ) - c‖ ∧ c - (c - (T : ℂ)) ∈ slitPlane ∧ _ ∈ cutPlane
  refine ⟨?_, ?_, ?_⟩
  · rw [show c - (T : ℂ) - c = -(T : ℂ) by ring, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_pos hT]
    exact lt_add_one _
  · rw [sub_sub_cancel]
    exact ofReal_mem_slitPlane.mpr hT
  · apply mem_cutPlane.mpr
    apply mem_slitPlane_iff.mpr
    left
    simp only [sub_re, one_re, ofReal_re]
    linarith [re_le_norm c, le_max_left ‖c‖ ‖c - 1‖]

/-- The reciprocal centered argument belongs to the convergence disk. -/
private theorem centeredInverse_mem_ball {c z : ℂ} (hz : z ∈ exteriorDisplacedDomain c) :
    (z - c)⁻¹ ∈ Metric.ball 0 (displacedReciprocalRadius c) := by
  have hR : 0 < max ‖c‖ ‖c - 1‖ := max_norm_one_sub_pos c
  rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_inv, displacedReciprocalRadius]
  exact inv_strictAnti₀ hR hz.1

/-- The centered reciprocal coordinate is nonzero. -/
private theorem centeredInverse_ne_zero {c z : ℂ} (hz : z ∈ exteriorDisplacedDomain c) :
    z - c ≠ 0 := by
  intro he
  have hp := hz.1
  rw [he, norm_zero] at hp
  exact (max_norm_one_sub_pos c).not_gt hp

/-- The negated argument factors through its displacement from the center. -/
private theorem neg_eq_centered_mul {c z : ℂ} (h : z - c ≠ 0) :
    -z = (c - z) * (1 + c * (z-c)⁻¹) := by
  have he : c - z = -(z-c) := by ring
  calc
    -z = (c - z) + c * ((c - z) * (z-c)⁻¹) := by
      conv_rhs => rw [he, neg_mul, mul_inv_cancel₀ h, mul_neg_one]
      ring
    _ = _ := by ring

/-- The displaced reciprocal substitution restores the original reciprocal variable. -/
private theorem displacedReciprocal_centeredInverse {c z : ℂ}
    (h : z - c ≠ 0) (hz : z ≠ 0) :
    displacedReciprocal c ((z-c)⁻¹) = z⁻¹ := by
  have hP : (1 + c * (z-c)⁻¹) * (z-c) = z := by
    rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]
    ring
  have hv : 1 + c * (z-c)⁻¹ ≠ 0 := left_ne_zero_of_mul (by rwa [hP])
  rw [displacedReciprocal, ← one_div (a := z), eq_div_iff hz]
  calc
    (z-c)⁻¹ / (1 + c * (z-c)⁻¹) * z = (z-c)⁻¹ * (z-c) := by
      calc
        _ = (z-c)⁻¹ / (1 + c * (z-c)⁻¹) * ((1 + c * (z-c)⁻¹) * (z-c)) :=
          congrArg (fun t => (z-c)⁻¹ / (1 + c * (z-c)⁻¹) * t) hP.symm
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hv]
    _ = 1 := inv_mul_cancel₀ h

/-- The local solution about infinity written relative to the shifted center. -/
private def displacedSolution {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) (c z : ℂ) : ℂ :=
  (c - z) ^ (-a j) * displacedFrame c (a j)
    (generalizedHypergeometric (parametersOfFin (infinityUpperVector a b j))
      (parametersOfFin (infinityLowerVector a j))) ((z-c)⁻¹)

set_option maxHeartbeats 850000 in
/-- The displaced solution is analytic throughout its exterior domain. -/
private theorem analyticOnNhd_displacedSolution {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (j : Fin (q + 1)) (c : ℂ) : AnalyticOnNhd ℂ (displacedSolution a b j c)
      (exteriorDisplacedDomain c) := by
  intro z hz
  have hP : AnalyticAt ℂ (fun u : ℂ => u - c) z := by fun_prop
  have hφ : AnalyticAt ℂ (fun u : ℂ => (u-c)⁻¹) z :=
    AnalyticAt.inv (f := fun u : ℂ => u-c) hP (centeredInverse_ne_zero hz)
  have hV : AnalyticAt ℂ (fun u : ℂ => c - u) z := by fun_prop
  have hC := analyticOnNhd_displacedFrame
    (A := parametersOfFin (infinityUpperVector a b j))
    (B := parametersOfFin (infinityLowerVector a j)) (by simp [parametersOfFin]) c (a j)
      _ (centeredInverse_mem_ball hz)
  have hPow : AnalyticAt ℂ (fun u : ℂ => (c-u)^(-a j)) z :=
    hV.cpow (analyticAt_const (v := -a j)) hz.2.1
  unfold displacedSolution
  exact hPow.mul (hC.comp (f := fun u : ℂ => (u-c)⁻¹) hφ)

/-- Compatible logarithms identify the original and displaced infinity solutions. -/
private theorem eq_displacedSolution_of_log_branches {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (c : ℂ) {z : ℂ}
    (hz : z ∈ exteriorDisplacedDomain c) (hslit : -z ∈ slitPlane)
    (hArg : (c-z).arg + (1 + c * (z-c)⁻¹).arg ∈ Ioc (-π) π) :
    generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) z =
      ∑ j, generalizedInfinityConnectionCoeff a b j * displacedSolution a b j c z := by
  let w := log (-z)
  have hz0 : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hslit)
  have hz1 : z ≠ 1 := by intro e; exact slitPlane_ne_zero (mem_cutPlane.mp hz.2.2) (by simp [e])
  have hw : |w.im| < π := by
    rw [show w.im = arg (-z) from log_im _]
    exact abs_arg_lt_pi_of_mem_slitPlane hslit
  have hzEq : -exp w = z := by
    rw [show w = log (-z) from rfl, exp_log (neg_ne_zero.mpr hz0), neg_neg]
  have hZInv : -exp (-w) = z⁻¹ := by
    rw [exp_neg, neg_inv, hzEq]
  have hPi : w.im ≠ π := (abs_lt.mp hw).2.ne
  have hNegPi : (-w).im ≠ π := by rw [neg_im]; linarith [(abs_lt.mp hw).1]
  have he := generalizedHypergeometric_infinity_connection a b hb hdiff hw.le (by rwa [hzEq])
  simp only [generalizedHGNegativeLog, ite_eq_right hPi, hzEq] at he
  rw [he]
  refine sum_congr rfl fun j _ => congrArg (generalizedInfinityConnectionCoeff a b j * ·) ?_
  rw [eq_infinityLog_vectors, generalizedHGNegativeLog, ite_eq_right hNegPi, hZInv,
    displacedSolution, displacedFrame,
    displacedReciprocal_centeredInverse (centeredInverse_ne_zero hz) hz0]
  have hPow : exp (-a j * w) = (-z) ^ (-a j) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hz0), show w = log (-z) from rfl, mul_comm]
  rw [hPow, neg_eq_centered_mul (centeredInverse_ne_zero hz), mul_cpow hArg]
  ring

/-- The generalized function is the sum of its displaced infinity solutions. -/
private theorem generalizedHypergeometric_eq_sum_displacedSolution {q : ℕ}
    (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ) (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (c : ℂ) {z : ℂ}
    (hz : z ∈ generalizedCenteredInfinityDomain c) :
    generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) z =
      ∑ j, generalizedInfinityConnectionCoeff a b j * displacedSolution a b j c z := by
  let T := max ‖c‖ ‖c - 1‖ + 1
  let z₀ : ℂ := c - (T : ℂ)
  let S := generalizedCenteredInfinityDomain c
  have hS : S = connectedComponentIn (exteriorDisplacedDomain c) z₀ := by
    simp only [S, generalizedCenteredInfinityDomain, exteriorDisplacedDomain, z₀, T, ofReal_add,
      ofReal_one]
  have hSub : S ⊆ exteriorDisplacedDomain c := by rw [hS]; exact connectedComponentIn_subset _ _
  have hSPre : IsPreconnected S := by rw [hS]; exact isPreconnected_connectedComponentIn
  have hAnchor : z₀ ∈ exteriorDisplacedDomain c := mem_exteriorDisplacedDomain_anchor c
  have hAnchorS : z₀ ∈ S := by rw [hS]; exact mem_connectedComponentIn hAnchor
  have hT : 0 < T := by dsimp [T]; linarith [max_norm_one_sub_pos c]
  have hLeft : 0 < (-z₀).re := by
    simp only [z₀, sub_re, ofReal_re, neg_sub]
    dsimp [T]
    linarith [re_le_norm c, le_max_left ‖c‖ ‖c - 1‖]
  have hNeg0 : -z₀ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hLeft)
  have hBase0 : (1 + c * (z₀-c)⁻¹) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl
    (re_one_add_pos_of_norm_lt_one
      (norm_mul_lt_one_of_mem_displacedReciprocalBall (centeredInverse_mem_ball hAnchor)).1))
  have hT0 : c - z₀ = (T : ℂ) := by simp [z₀]
  let φ (x : ℂ) := arg (c-x) + arg (1 + c * (x-c)⁻¹)
  have hφ0 : φ z₀ ∈ Ioo (-π) π := by
    dsimp [φ]
    rw [hT0, arg_ofReal_of_nonneg hT.le, zero_add]
    exact abs_lt.mp (abs_arg_lt_pi_of_mem_slitPlane hBase0)
  have hφc : ContinuousAt φ z₀ := by
    have h₁ : ContinuousAt (fun x : ℂ => c - x) z₀ := by fun_prop
    have h₂ : ContinuousAt (fun x : ℂ => 1 + c * (x-c)⁻¹) z₀ := by
      have := centeredInverse_ne_zero hAnchor
      fun_prop
    exact ((continuousAt_arg (by rw [hT0]; exact ofReal_mem_slitPlane.mpr hT)).comp h₁).add
      ((continuousAt_arg hBase0).comp (f := fun x : ℂ => 1 + c * (x-c)⁻¹) h₂)
  have hNear : generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) =ᶠ[𝓝 z₀]
      (fun x => ∑ j, generalizedInfinityConnectionCoeff a b j * displacedSolution a b j c x) := by
    have hSlit : ∀ᶠ x in 𝓝 z₀, -x ∈ slitPlane :=
      continuous_neg.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds hNeg0)
    filter_upwards [(isOpen_exteriorDisplacedDomain c).mem_nhds hAnchor, hSlit,
      hφc.eventually_mem (isOpen_Ioo.mem_nhds hφ0)] with x hx hSlit hArg
    exact eq_displacedSolution_of_log_branches a b hb hdiff c hx hSlit ⟨hArg.1, hArg.2.le⟩
  have hF : AnalyticOnNhd ℂ (generalizedHypergeometric (parametersOfFin a) (parametersOfFin b))
      S := (analyticOnNhd_generalizedHypergeometric_cutPlane (by simp [parametersOfFin])).mono
        (fun _ hx => (hSub hx).2.2)
  have hG : AnalyticOnNhd ℂ (fun x => ∑ j, generalizedInfinityConnectionCoeff a b j *
        displacedSolution a b j c x) S := by
    intro x hx
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    exact analyticOnNhd_displacedSolution a b j c _ (hSub hx)
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hSPre hAnchorS hNear hz

set_option maxHeartbeats 850000 in
/-- The centered infinity summand equals its weighted Taylor term. -/
private theorem centeredInfinityTerm_eq_taylor {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) (c z : ℂ) (n : ℕ) :
    generalizedCenteredInfinityTerm a b c z j n =
      (gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedInfinityConnectionCoeff a b j) *
        (taylorCoefficient (displacedFrame c (a j) (generalizedHypergeometric
          (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j)))) n * (z-c)⁻¹ ^ n) := by
  let A := parametersOfFin (infinityUpperVector a b j)
  let B := parametersOfFin (infinityLowerVector a j)
  let C := gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
    generalizedInfinityConnectionCoeff a b j
  let f := generalizedHypergeometric A B
  have hSize : A.card ≤ B.card + 1 := by simp [A, B, parametersOfFin]
  have hTaylor : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (generalizedHypergeometricCoeff A B)) 0 1 :=
    hasFPowerSeriesOnBall_generalizedHypergeometric A B hSize (infinityLower_regular hdiff j)
  have hc : taylorCoefficient f = generalizedHypergeometricCoeff A B :=
    eq_taylorCoefficient_of_hasFPowerSeriesAt hTaylor.hasFPowerSeriesAt
  have hCoeff := taylorCoefficient_displacedFrame (a j) c hTaylor.analyticAt n
  rw [hc] at hCoeff
  let term (k : ℕ) := generalizedHypergeometricCoeff A B k *
    (pochhammer (a j + k) (n - k) / (n-k).factorial * (-c)^(n-k))
  have hC : taylorCoefficient (displacedFrame c (a j) f) n =
      ∑ k ∈ range (n+1), term k := hCoeff
  let L := Gamma (a j + n) / n.factorial * (∏ i ∈ univ.erase j, Gamma (a i - a j - n))
  let M (l : ℕ) := regularizedHGFunCoeff (shiftParameters (parametersOfFin a) (-a j - n))
    (shiftParameters (parametersOfFin b) (-a j - n)) l
  have hPoly : L * (∑ l ∈ range (n+1), M l * c^l) = C * (∑ k ∈ range (n+1), term k) := by
    have hr := Finset.sum_range_reflect term (n+1)
    rw [← hr, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    simp only [Nat.add_sub_cancel, term, Nat.sub_sub_self hln, ← mul_assoc L]
    exact centered_coefficient_summand_eq a b ha hb hdiff j c hln
  change _ = C * (taylorCoefficient (displacedFrame c (a j) f) n * (z-c)⁻¹ ^ n)
  rw [generalizedCenteredInfinityTerm, hC, zpow_neg, zpow_natCast, ← inv_pow, ← mul_assoc C]
  exact congrArg (· * (z-c)⁻¹ ^ n) hPoly

/-- The centered series sums to the corresponding infinity solution. -/
private theorem hasSum_centeredInfinityTerm {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
    (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ r : ℤ, a i - a j ≠ r) (j : Fin (q + 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ exteriorDisplacedDomain c) :
    HasSum (generalizedCenteredInfinityTerm a b c z j)
      ((gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
        generalizedInfinityConnectionCoeff a b j) *
        displacedFrame c (a j) (generalizedHypergeometric
          (parametersOfFin (infinityUpperVector a b j))
          (parametersOfFin (infinityLowerVector a j))) ((z-c)⁻¹)) := by
  let A := parametersOfFin (infinityUpperVector a b j)
  let B := parametersOfFin (infinityLowerVector a j)
  let C := gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b) *
    generalizedInfinityConnectionCoeff a b j
  have hSize : A.card ≤ B.card + 1 := by simp [A, B, parametersOfFin]
  have hG := hasSum_displacedFrame hSize (a j) (centeredInverse_mem_ball hz)
  exact (hG.mul_left C).congr_fun (centeredInfinityTerm_eq_taylor a b ha hb hdiff j c z)

/-- The convergent displaced-center expansion with correlated principal branches and all regularized
finite inner polynomials. -/
@[dlmf 16.8.E9]
theorem generalizedHypergeometric_centered_infinity_connection {q : ℕ} (a : Fin (q + 1) → ℂ)
    (b : Fin q → ℂ)
    (ha : LowerParametersRegular (parametersOfFin a))
        (hb : LowerParametersRegular (parametersOfFin b))
    (hdiff : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n)
    (z₀ : ℂ) {z : ℂ} (hz : z ∈ generalizedCenteredInfinityDomain z₀) :
    ∃ v : Fin (q + 1) → ℂ,
      (∀ j, HasSum (generalizedCenteredInfinityTerm a b z₀ z j) (v j)) ∧
      gammaProduct (parametersOfFin a) *
          regularizedGeneralizedHypergeometric (parametersOfFin a) (parametersOfFin b) z =
        ∑ j, (z₀ - z) ^ (-a j) * v j := by
  let c := z₀
  have hExterior : z ∈ exteriorDisplacedDomain c :=
    connectedComponentIn_subset (exteriorDisplacedDomain c) _ hz
  let K := gammaProduct (parametersOfFin a) / gammaProduct (parametersOfFin b)
  let v (j : Fin (q + 1)) :=
    (K * generalizedInfinityConnectionCoeff a b j) *
      displacedFrame c (a j) (generalizedHypergeometric
        (parametersOfFin (infinityUpperVector a b j))
        (parametersOfFin (infinityLowerVector a j))) ((z-c)⁻¹)
  refine ⟨v, fun j => hasSum_centeredInfinityTerm a b ha hb hdiff j c hExterior, ?_⟩
  have hScale : gammaProduct (parametersOfFin a) *
      regularizedGeneralizedHypergeometric (parametersOfFin a) (parametersOfFin b) z =
      K * generalizedHypergeometric (parametersOfFin a) (parametersOfFin b) z := by
    rw [generalizedHypergeometric, ← mul_assoc]
    simp only [K, div_mul_cancel₀ _ (gammaProduct_ne_zero hb)]
  rw [hScale, generalizedHypergeometric_eq_sum_displacedSolution a b hb hdiff c hz, mul_sum]
  exact sum_congr rfl fun j _ => by simp only [v, displacedSolution]; ring

end

end DLMF.Hypergeometric
