/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Symmetric
import DLMF.EllipticIntegrals.Basic.SymmetricProperties

import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.SymmetricRCAddition
import DLMF.EllipticIntegrals.SymmetricSpecialCases
import DLMF.EllipticIntegrals.SymmetricSpecialValues
import Carlson.Elliptic.Landen
import Carlson.Elliptic.CompleteK
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.ReductionTables
import Carlson.RPolynomial.GeneratingIdentities

/-!
# Landen and Gauss transformations of Carlson integrals

The Landen substitution gives the third-kind transformation for positive real first
two roots, with explicit principal-root conditions on the two transformed nodes
and slit-plane conditions on the poles. The positive real specializations give
DLMF 19.22.4 and 19.22.19–21, including conjugate transformed nodes.

## Main results

* `quadraticTransformationP` defines the principal radicals in DLMF 19.22.5 and 19.22.16.
* `symmetricEllipticRF_sq_landen_of_nonneg_re` and
  `symmetricEllipticRJ_sq_landen_of_nonneg_re` give the first- and third-kind
  transformations with explicit conditions on the complex nodes.
* The positive-real forms of 19.22.4 and 19.22.18–21 are in the `Real` namespace.
  The continuation along connected complex deformations is in
  `DLMF.EllipticIntegrals.SymmetricLandenContinuation`.

The proofs use `Carlson.landenSub` and `Carlson.regCarlsonR_landen_of_cpow` from lean-codes.
The third-kind transformation is from Zill and Carlson, *Symmetric Elliptic Integrals
of the Third Kind*, §5, pp. 206–208.

-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.EllipticIntegrals

/-- DLMF 19.22.5 and 19.22.16: the transformed root
`(√((p + x)(p + y)) + s √((p - x)(p - y))) / 2` with principal square roots and `s = ±1`.
Taking `p = z` gives the transformed third root of the incomplete integrals. -/
@[expose, dlmf 19.22.E5, dlmf 19.22.E16]
def quadraticTransformationP (s x y p : ℂ) : ℂ :=
  ((((p + x) * (p + y)) ^ (1 / 2 : ℂ)) + s * (((p - x) * (p - y)) ^ (1 / 2 : ℂ))) / 2

/-- DLMF 19.22.6 (first two identities, all complex values): `p₊ p₋ = pa`,
`p₊² + p₋² = p² + xy`, `a = (x + y)/2`. -/
@[dlmf 19.22.E6]
theorem quadraticTransformationP_mul_add (x y p : ℂ) :
    quadraticTransformationP 1 x y p * quadraticTransformationP (-1) x y p = p * ((x + y) / 2) ∧
      quadraticTransformationP 1 x y p ^ 2 + quadraticTransformationP (-1) x y p ^ 2 =
          p ^ 2 + x * y := by
  have h1 := cpow_half_mul_cpow_half ((p + x) * (p + y))
  have h2 := cpow_half_mul_cpow_half ((p - x) * (p - y))
  unfold quadraticTransformationP
  constructor
  · linear_combination (1 / 4 : ℂ) * h1 - (1 / 4 : ℂ) * h2
  · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-- A positive real factor can be separated from a principal power. -/
private lemma positive_ofReal_mul_cpow {a : ℝ} (ha : 0 < a) (z : ℂ)
    (r : ℂ) : ((a : ℂ) * z) ^ r = (a : ℂ) ^ r * z ^ r :=
  Complex.mul_cpow (by simpa only [arg_ofReal_of_nonneg ha.le, zero_add] using
    (show z.arg ∈ Ioc (-π) π from ⟨neg_pi_lt_arg _, arg_le_pi _⟩)) r

/-- The derivatives and radicals of the Landen substitution on the positive integration ray. -/
private lemma landen_root_product {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Z V W : ℂ} (hZ : IsCarlsonArgument Z) (hV : 0 ≤ V.re) (hW : 0 ≤ W.re)
    (hadd : V + W = Z + (x * y : ℝ))
    (hmul : V * W = Z * ((((x + y) / 2) ^ 2 : ℝ) : ℂ)) {s : ℝ} (hs : 0 < s) :
    let a : ℝ := (x + y) / 2
    let t := Carlson.landenSub x y s
    let j := (s + x * a) * (s + y * a) / (s + a ^ 2) ^ 2
    ((j : ℂ) * (carlsonRootProduct Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) t)⁻¹ =
      (carlsonRootProduct V ((a : ℂ) ^ 2) W s)⁻¹) ∧
    ((j : ℂ) * (((t : ℂ) + Z) ^ (1 / 2 : ℂ))⁻¹ =
      ((s + x * a : ℝ) : ℂ) * ((s + y * a : ℝ) : ℂ) / ((s + a ^ 2 : ℝ) : ℂ) *
        (carlsonRootProduct V ((a : ℂ) ^ 2) W s)⁻¹) := by
  intro a t j
  have ha : 0 < a := by dsimp [a]; positivity
  set A := s + a ^ 2
  set B := s + x * a
  set C := s + y * a
  set T := (t : ℂ) + Z with hTdef
  have hA : 0 < A := by positivity
  have hB : 0 < B := add_pos hs (mul_pos hx ha)
  have hC : 0 < C := add_pos hs (mul_pos hy ha)
  have ht : 0 < t := Carlson.landenSub_pos hx hy hs
  have hT : T ∈ slitPlane := by
    rcases hZ with hZ | hZ
    · rcases mem_slitPlane_iff.mp hZ with h | h
      · exact mem_slitPlane_iff.mpr (Or.inl (by simp [T]; linarith))
      · exact mem_slitPlane_iff.mpr (Or.inr (by simpa [T] using h))
    · rw [hTdef, hZ, add_zero]
      exact ofReal_mem_slitPlane.mpr ht
  have hx' : (t : ℂ) + (x : ℂ) ^ 2 = ((B ^ 2 / A : ℝ) : ℂ) := by
    exact_mod_cast (add_comm t (x ^ 2)).trans (Carlson.landenSub_add_sq_left hx hy hs)
  have hy' : (t : ℂ) + (y : ℂ) ^ 2 = ((C ^ 2 / A : ℝ) : ℂ) := by
    exact_mod_cast (add_comm t (y ^ 2)).trans (Carlson.landenSub_add_sq_right hx hy hs)
  have hs' : (s : ℂ) + (a : ℂ) ^ 2 = (A : ℂ) := by simp only [A, ofReal_add, ofReal_pow]
  have hfac : ((s : ℂ) + V) * ((s : ℂ) + W) = (A : ℂ) * T := by
    have hAt : (A : ℂ) * (t : ℂ) = (s : ℂ) * ((s : ℂ) + (x * y : ℝ)) := by
      exact_mod_cast (mul_comm A t).trans (div_mul_cancel₀ _ hA.ne')
    calc
      _ = (s : ℂ) ^ 2 + s * (V + W) + V * W := by ring
      _ = _ := by
        rw [hadd, hmul, hTdef, mul_add (A : ℂ), hAt]
        simp only [A, a]
        push_cast
        ring
  have hroot (u : ℝ) (hu : 0 < u) : ((u ^ 2 / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((u / √A : ℝ) : ℂ) := by
    rw [Carlson.ofReal_cpow_half (by positivity), Real.sqrt_div' _ hA.le, Real.sqrt_sq hu.le]
  have hroots : carlsonRootProduct V ((a : ℂ) ^ 2) W s = (A : ℂ) * T ^ (1 / 2 : ℂ) := by
    unfold carlsonRootProduct
    rw [hs', mul_comm (((s : ℂ) + V) ^ _), mul_assoc, ← Carlson.mul_cpow_of_re_pos
      (by simp; linarith : 0 < ((s : ℂ) + V).re) (by simp; linarith : 0 < ((s : ℂ) + W).re),
      hfac, positive_ofReal_mul_cpow hA T, ← mul_assoc, cpow_half_mul_cpow_half]
  have hleft : carlsonRootProduct Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) t =
      T ^ (1 / 2 : ℂ) * (B : ℂ) * C / A := by
    rw [carlsonRootProduct, hx', hy', hroot B hB, hroot C hC, ofReal_div, ofReal_div, ← hTdef]
    have hsq : ((√A : ℝ) : ℂ) ^ 2 = A := by exact_mod_cast Real.sq_sqrt hA.le
    generalize T ^ (1 / 2 : ℂ) = D
    calc
      _ = D * (B : ℂ) * C / ((√A : ℝ) : ℂ) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have hj : (j : ℂ) = (B : ℂ) * C / (A : ℂ) ^ 2 := by
    simp only [j, A, B, C, ofReal_div, ofReal_mul, ofReal_pow]
  have hAc : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hBc : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  have hCc : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC.ne'
  have hTc : T ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hT))
  rw [hj, hroots, hleft]
  exact ⟨by field_simp, by field_simp⟩

/-- The Landen substitution converts the third-kind integrand, with its coefficient, to a
linear combination of the transformed third and first kinds and the degenerate first kind. -/
private lemma landen_third_kind_integrand {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Z V W p P Q : ℂ} (hZ : IsCarlsonArgument Z) (hV : 0 ≤ V.re) (hW : 0 ≤ W.re)
    (hp : p ∈ slitPlane) (hP : P ∈ slitPlane) (hQ : Q ∈ slitPlane)
    (hadd : V + W = Z + (x * y : ℝ))
    (hmul : V * W = Z * ((((x + y) / 2) ^ 2 : ℝ) : ℂ))
    (hpadd : P + Q = p + (x * y : ℝ))
    (hpmul : P * Q = p * ((((x + y) / 2) ^ 2 : ℝ) : ℂ)) {s : ℝ} (hs : 0 < s) :
    let a : ℝ := (x + y) / 2
    let t := Carlson.landenSub x y s
    let j := (s + x * a) * (s + y * a) / (s + a ^ 2) ^ 2
    let L := carlsonRootProduct Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) t
    let R := carlsonRootProduct V ((a : ℂ) ^ 2) W s
    (P - Q) * ((j : ℂ) * (L * ((t : ℂ) + p))⁻¹) =
      2 * (P - (a : ℂ) ^ 2) * (R * ((s : ℂ) + P))⁻¹ - R⁻¹ +
        (j : ℂ) * ((((t : ℂ) + Z) ^ (1 / 2 : ℂ)) * ((t : ℂ) + p))⁻¹ := by
  intro a t j L R
  obtain ⟨hF, hRC⟩ := landen_root_product hx hy hZ hV hW hadd hmul hs
  set A := s + a ^ 2
  set B := s + x * a
  set C := s + y * a
  have hA : 0 < A := by positivity
  have ht : 0 < t := Carlson.landenSub_pos hx hy hs
  have hPP := ofReal_add_ne_zero_of_isCarlsonArgument hs (Or.inl hP)
  have hQQ := ofReal_add_ne_zero_of_isCarlsonArgument hs (Or.inl hQ)
  have hp' := ofReal_add_ne_zero_of_isCarlsonArgument ht (Or.inl hp)
  have hAc : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr hA.ne'
  have hfac : ((s : ℂ) + P) * ((s : ℂ) + Q) = (A : ℂ) * ((t : ℂ) + p) := by
    have hAt : (A : ℂ) * (t : ℂ) = (s : ℂ) * ((s : ℂ) + (x * y : ℝ)) := by
      exact_mod_cast (mul_comm A t).trans (div_mul_cancel₀ _ hA.ne')
    calc
      _ = (s : ℂ) ^ 2 + s * (P + Q) + P * Q := by ring
      _ = _ := by
        rw [hpadd, hpmul, mul_add (A : ℂ), hAt]
        simp only [A, a]
        push_cast
        ring
  have he : (((t : ℂ) + p))⁻¹ = (A : ℂ) / (((s : ℂ) + P) * ((s : ℂ) + Q)) := by
    rw [hfac]; field_simp
  have hf : (j : ℂ) * L⁻¹ = R⁻¹ := hF
  have hc : (j : ℂ) * (((t : ℂ) + Z) ^ (1 / 2 : ℂ))⁻¹ =
      (B : ℂ) * C / A * R⁻¹ := hRC
  simp only [mul_inv, ← mul_assoc (j : ℂ), hf, hc, he]
  suffices heq : (P - Q) * ((A : ℂ) / (((s : ℂ) + P) * ((s : ℂ) + Q))) =
      2 * (P - (a : ℂ) ^ 2) * ((s : ℂ) + P)⁻¹ - 1 +
        ((B : ℂ) * C) / (((s : ℂ) + P) * ((s : ℂ) + Q)) by
    have hcancel : ((B : ℂ) * C / A * R⁻¹) *
        ((A : ℂ) / (((s : ℂ) + P) * ((s : ℂ) + Q))) =
        R⁻¹ * ((B : ℂ) * C / (((s : ℂ) + P) * ((s : ℂ) + Q))) := by
      field_simp
    rw [hcancel]
    linear_combination R⁻¹ * heq
  field_simp
  simp only [A, B, C, a]
  push_cast at hpadd hpmul ⊢
  linear_combination (((x : ℂ) + y) / 2) ^ 2 * hpadd - hpmul

/-- Change of variables on the positive ray under the Landen substitution. -/
private lemma integral_landenSub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (f : ℝ → ℂ) :
    (∫ t in Ioi (0 : ℝ), f t) =
      ∫ s in Ioi (0 : ℝ), (((s + x * ((x + y) / 2)) * (s + y * ((x + y) / 2)) /
        (s + ((x + y) / 2) ^ 2) ^ 2 : ℝ) : ℂ) * f (Carlson.landenSub x y s) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (Carlson.hasDerivAt_landenSub hx hy hs).hasDerivWithinAt)
    (Carlson.injOn_landenSub hx hy) f
  rw [Carlson.image_landenSub hx hy] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  simp only [real_smul, abs_of_pos (by positivity : 0 <
    (s + x * ((x + y) / 2)) * (s + y * ((x + y) / 2)) / (s + ((x + y) / 2) ^ 2) ^ 2)]

/-- The degenerate first-kind kernel remains integrable after the Landen substitution. -/
private lemma integrableOn_landenSub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun s : ℝ => (((s + x * ((x + y) / 2)) * (s + y * ((x + y) / 2)) /
        (s + ((x + y) / 2) ^ 2) ^ 2 : ℝ) : ℂ) * f (Carlson.landenSub x y s)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s hs => (Carlson.hasDerivAt_landenSub hx hy hs).hasDerivWithinAt)
    (Carlson.injOn_landenSub hx hy) f
  rw [Carlson.image_landenSub hx hy] at h
  refine (h.mp hf).congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 < s := hs
  simp only [real_smul, abs_of_pos (by positivity : 0 <
    (s + x * ((x + y) / 2)) * (s + y * ((x + y) / 2)) / (s + ((x + y) / 2) ^ 2) ^ 2)]

/-- The third-kind quadratic identity for the square of the Landen substitution.
The first two old roots are positive real, the two new nodes are in the closed right
half-plane, and the third old node may vanish. The poles are off the integration ray. -/
private lemma symmetricEllipticRJ_landen {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Z V W p P Q : ℂ} (hZ : IsCarlsonArgument Z) (hV : 0 ≤ V.re) (hW : 0 ≤ W.re)
    (hV₀ : IsCarlsonArgument V) (hW₀ : W ∈ slitPlane)
    (hp : p ∈ slitPlane) (hP : P ∈ slitPlane) (hQ : Q ∈ slitPlane)
    (hadd : V + W = Z + (x * y : ℝ))
    (hmul : V * W = Z * ((((x + y) / 2) ^ 2 : ℝ) : ℂ))
    (hpadd : P + Q = p + (x * y : ℝ))
    (hpmul : P * Q = p * ((((x + y) / 2) ^ 2 : ℝ) : ℂ)) :
    let a : ℝ := (x + y) / 2
    (P - Q) * symmetricEllipticRJ Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) p =
      2 * (P - (a : ℂ) ^ 2) * symmetricEllipticRJ V ((a : ℂ) ^ 2) W P -
        3 * symmetricEllipticRF V ((a : ℂ) ^ 2) W + 3 * symmetricEllipticRC Z p := by
  intro a
  let j (s : ℝ) := (s + x * a) * (s + y * a) / (s + a ^ 2) ^ 2
  let L (t : ℝ) := carlsonRootProduct Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) t
  let R (s : ℝ) := carlsonRootProduct V ((a : ℂ) ^ 2) W s
  let C (t : ℝ) := ((((t : ℂ) + Z) ^ (1 / 2 : ℂ)) * ((t : ℂ) + p))⁻¹
  let J (s : ℝ) := (R s * ((s : ℂ) + P))⁻¹
  let S : Set ℝ := Ioi 0
  have ha : 0 < a := by dsimp [a]; positivity
  have has : (a : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (sq_pos_of_pos ha)
  have hJ : IntegrableOn J S := integrableOn_symmetricEllipticRJ_integrand hV₀ has hW₀ hP
  have hF : IntegrableOn (fun s => (R s)⁻¹) S :=
    integrableOn_symmetricEllipticRF_integrand hV₀ has hW₀
  have hC : IntegrableOn (fun s => (j s : ℂ) * C (Carlson.landenSub x y s)) S :=
    integrableOn_landenSub hx hy (integrableOn_symmetricEllipticRC_integrand hZ hp)
  have hi : (∫ s in S, (P - Q) * ((j s : ℂ) *
        (L (Carlson.landenSub x y s) * ((Carlson.landenSub x y s : ℝ) + p))⁻¹)) =
      ∫ s in S, 2 * (P - (a : ℂ) ^ 2) * J s - (R s)⁻¹ +
        (j s : ℂ) * C (Carlson.landenSub x y s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    exact landen_third_kind_integrand hx hy hZ hV hW hp hP hQ hadd hmul hpadd hpmul hs
  have hsubJ := integral_landenSub hx hy (fun t => (L t * ((t : ℂ) + p))⁻¹)
  have hsubC := integral_landenSub hx hy C
  have hJP : Integrable (fun s => 2 * (P - (a : ℂ) ^ 2) * J s) (volume.restrict S) :=
    hJ.const_mul _
  have hdiff : Integrable (fun s => 2 * (P - (a : ℂ) ^ 2) * J s - (R s)⁻¹)
      (volume.restrict S) := hJP.sub hF
  rw [integral_const_mul, integral_add hdiff hC, integral_sub hJP hF, integral_const_mul,
    ← hsubJ, ← hsubC] at hi
  simp only [symmetricEllipticRJ, ite_eq_right (not_isNegReal_of_mem_slitPlane hp),
    ite_eq_right (not_isNegReal_of_mem_slitPlane hP),
    symmetricEllipticRF, symmetricEllipticRC_eq_integral (not_isNegReal_of_mem_slitPlane hp)]
  dsimp only [L, J, C, R, S] at hi
  linear_combination (3 / 2 : ℂ) * hi

/-- The two squared transformed nodes have sum `p² + xy` and product `p² a²`. -/
private lemma quadraticTransformationP_sq_relations (x y p : ℂ) {s : ℂ}
    (hs : s = 1 ∨ s = -1) :
    quadraticTransformationP s x y p ^ 2 + quadraticTransformationP (-s) x y p ^ 2 = p ^ 2 + x * y ∧
    quadraticTransformationP s x y p ^ 2 * quadraticTransformationP (-s) x y p ^ 2 =
      p ^ 2 * ((x + y) / 2) ^ 2 := by
  obtain ⟨hm, ha⟩ := quadraticTransformationP_mul_add x y p
  have hsq := congrArg (fun z : ℂ => z ^ 2) hm
  simp only [mul_pow] at hsq
  rcases hs with rfl | rfl
  · exact ⟨ha, hsq⟩
  · simpa only [neg_neg, add_comm, mul_comm] using And.intro ha hsq

/-- A nonzero complex number in the closed right half-plane belongs to the slit plane. -/
private lemma mem_slitPlane_of_re_nonneg_of_ne_zero {w : ℂ} (hw : 0 ≤ w.re) (hn : w ≠ 0) :
    w ∈ slitPlane := by
  by_cases h : 0 < w.re
  · exact mem_slitPlane_iff.mpr (Or.inl h)
  · refine mem_slitPlane_iff.mpr (Or.inr fun him => hn ?_)
    apply Complex.ext
    · simpa only [zero_re] using le_antisymm (le_of_not_gt h) hw
    · simpa only [zero_im] using him

/-- A complex number in the closed right half-plane is an admissible Carlson node. -/
private lemma isCarlsonArgument_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : IsCarlsonArgument w :=
  if hn : w = 0 then Or.inr hn else Or.inl (mem_slitPlane_of_re_nonneg_of_ne_zero hw hn)

/-- Two complex numbers with positive real sum and product have positive real parts. -/
private lemma re_pos_of_sum_prod {V W : ℂ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hadd : V + W = b) (hmul : V * W = c) : 0 < V.re ∧ 0 < W.re := by
  have hre := congrArg Complex.re hadd
  have him := congrArg Complex.im hadd
  have hpre := congrArg Complex.re hmul
  have hpim := congrArg Complex.im hmul
  simp only [add_re, ofReal_re] at hre
  simp only [add_im, ofReal_im] at him
  simp only [mul_re, ofReal_re] at hpre
  simp only [mul_im, ofReal_im] at hpim
  by_cases hv : V.im = 0
  · have hw : W.im = 0 := by linarith
    simp only [hv, hw, mul_zero, sub_zero] at hpre
    constructor
    · by_contra h
      have hv' := le_of_not_gt h
      have hw' : 0 < W.re := by linarith
      have hh := mul_nonpos_of_nonpos_of_nonneg hv' hw'.le
      linarith
    · by_contra h
      have hw' := le_of_not_gt h
      have hv' : 0 < V.re := by linarith
      have hh := mul_nonpos_of_nonneg_of_nonpos hv'.le hw'
      linarith
  · have hw : W.im = -V.im := by linarith
    have he : (W.re - V.re) * V.im = 0 := by rw [hw] at hpim; linear_combination hpim
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hv)
    exact ⟨by linarith, by linarith⟩

/-- For positive real input roots both squared Landen nodes have positive real parts.
This includes the case where the transformed roots are conjugates. -/
private lemma re_quadraticTransformationP_sq_pos {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    0 < (quadraticTransformationP s x y p ^ 2).re ∧
      0 < (quadraticTransformationP (-s) x y p ^ 2).re := by
  obtain ⟨ha, hm⟩ := quadraticTransformationP_sq_relations x y p hs
  apply re_pos_of_sum_prod (b := p ^ 2 + x * y) (c := p ^ 2 * ((x + y) / 2) ^ 2)
    (by positivity) (by positivity)
  · push_cast
    exact ha
  · push_cast
    exact hm

/-- The first-kind integrals agree under the Landen substitution for admissible old nodes and
transformed nodes in the closed right half-plane. -/
private lemma symmetricEllipticRF_landen {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Z V W : ℂ} (hZ : IsCarlsonArgument Z) (hV : 0 ≤ V.re) (hW : 0 ≤ W.re)
    (hadd : V + W = Z + (x * y : ℝ))
    (hmul : V * W = Z * ((((x + y) / 2) ^ 2 : ℝ) : ℂ)) :
    symmetricEllipticRF Z ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) =
      symmetricEllipticRF V ((((x : ℂ) + y) / 2) ^ 2) W := by
  unfold symmetricEllipticRF
  rw [integral_landenSub hx hy]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h := (landen_root_product hx hy hZ hV hW hadd hmul hs).1
  simpa only [ofReal_div, ofReal_add, ofReal_ofNat] using h

/-- DLMF 19.22.18 with positive real `x,y` and an admissible complex third node, when both
transformed nodes have nonnegative real part. All Carlson integrals take principal roots. -/
@[dlmf 19.22.E18 "restricted: positive real x and y and closed right-half-plane transformed nodes"]
theorem symmetricEllipticRF_sq_landen_of_nonneg_re {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {z : ℂ} (hz : IsCarlsonArgument (z ^ 2))
    (hzMinus : 0 ≤ (quadraticTransformationP (-1) x y z ^ 2).re)
    (hzPlus : 0 ≤ (quadraticTransformationP 1 x y z ^ 2).re) :
    symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) (z ^ 2) =
      symmetricEllipticRF (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
        (quadraticTransformationP 1 x y z ^ 2) := by
  obtain ⟨hadd, hmul⟩ :=
    quadraticTransformationP_sq_relations x y z (s := -1) (Or.inr rfl)
  rw [neg_neg, ← ofReal_mul] at hadd
  have hm : quadraticTransformationP (-1) x y z ^ 2 * quadraticTransformationP 1 x y z ^ 2 =
      z ^ 2 * ((((x + y) / 2) ^ 2 : ℝ) : ℂ) := by
    simpa only [ofReal_pow, ofReal_div, ofReal_add, ofReal_ofNat, neg_neg] using hmul
  have h := symmetricEllipticRF_landen hx hy hz hzMinus hzPlus hadd hm
  rw [symmetricEllipticRF_comm_left ((x : ℂ) ^ 2) (z ^ 2), symmetricEllipticRF_comm_right
    ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) (z ^ 2), symmetricEllipticRF_comm_left
    (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)] at h
  exact h

/-- DLMF 19.22.18 for all positive real roots, including conjugate transformed nodes. -/
@[dlmf 19.22.E18 "restricted to positive real inputs"]
theorem Real.symmetricEllipticRF_sq_landen {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) =
      symmetricEllipticRF (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
        (quadraticTransformationP 1 x y z ^ 2) := by
  have hzSq : (z : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  obtain ⟨hp, hm⟩ := re_quadraticTransformationP_sq_pos hx hy hz (Or.inl rfl)
  exact symmetricEllipticRF_sq_landen_of_nonneg_re hx hy (Or.inl hzSq) hm.le hp.le

/-- DLMF 19.22.20 for positive real `x,y`, with admissible third node, transformed nodes
in the closed right half-plane, and all three poles off the nonpositive real ray. -/
@[dlmf 19.22.E20 "restricted: positive real x and y, with explicit conditions on nodes and poles"]
theorem symmetricEllipticRJ_sq_landen_of_nonneg_re {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {z p s : ℂ} (hz : IsCarlsonArgument (z ^ 2)) (hp : p ^ 2 ∈ slitPlane)
    (hs : s = 1 ∨ s = -1)
    (hzMinus : 0 ≤ (quadraticTransformationP (-1) x y z ^ 2).re)
    (hzPlus : 0 ≤ (quadraticTransformationP 1 x y z ^ 2).re)
    (hzPlus_ne : quadraticTransformationP 1 x y z ^ 2 ≠ 0)
    (hpSign : quadraticTransformationP s x y p ^ 2 ∈ slitPlane)
    (hpOpposite : quadraticTransformationP (-s) x y p ^ 2 ∈ slitPlane) :
    (quadraticTransformationP s x y p ^ 2 - quadraticTransformationP (-s) x y p ^ 2) *
        symmetricEllipticRJ ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) (z ^ 2) (p ^ 2) =
      2 * (quadraticTransformationP s x y p ^ 2 - (((x + y : ℂ) / 2) ^ 2)) *
          symmetricEllipticRJ (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
            (quadraticTransformationP 1 x y z ^ 2) (quadraticTransformationP s x y p ^ 2) -
        3 * symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) (z ^ 2) +
        3 * symmetricEllipticRC (z ^ 2) (p ^ 2) := by
  obtain ⟨hzAdd, hzMul⟩ :=
    quadraticTransformationP_sq_relations x y z (s := -1) (Or.inr rfl)
  obtain ⟨hpAdd, hpMul⟩ := quadraticTransformationP_sq_relations x y p hs
  rw [neg_neg, ← ofReal_mul] at hzAdd
  rw [neg_neg] at hzMul
  rw [← ofReal_mul] at hpAdd
  have hzMul' : quadraticTransformationP (-1) x y z ^ 2 * quadraticTransformationP 1 x y z ^ 2 =
      z ^ 2 * ((((x + y) / 2) ^ 2 : ℝ) : ℂ) := by
    simpa only [ofReal_add, ofReal_ofNat, ofReal_div, ofReal_pow] using hzMul
  have hpMul' : quadraticTransformationP s x y p ^ 2 * quadraticTransformationP (-s) x y p ^ 2 =
      p ^ 2 * ((((x + y) / 2) ^ 2 : ℝ) : ℂ) := by
    simpa only [ofReal_add, ofReal_ofNat, ofReal_div, ofReal_pow] using hpMul
  have h := symmetricEllipticRJ_landen hx hy hz hzMinus hzPlus
    (isCarlsonArgument_of_re_nonneg hzMinus)
    (mem_slitPlane_of_re_nonneg_of_ne_zero hzPlus hzPlus_ne)
    hp hpSign hpOpposite hzAdd hzMul' hpAdd hpMul'
  have hF := symmetricEllipticRF_sq_landen_of_nonneg_re hx hy hz hzMinus hzPlus
  simp only [ofReal_add, ofReal_div, ofReal_ofNat] at h
  rw [symmetricEllipticRJ_comm_left ((x : ℂ) ^ 2) (z ^ 2), symmetricEllipticRJ_comm_right
    ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) (z ^ 2)] at h
  rw [symmetricEllipticRJ_comm_left (((x + y : ℂ) / 2) ^ 2)
    (quadraticTransformationP (-1) x y z ^ 2), symmetricEllipticRF_comm_left
    (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2), ← hF] at h
  exact h

/-- DLMF 19.22.20 for positive real `x,y,z,p` and either choice of sign. The principal
complex roots also cover the cases where a transformed pair is conjugate. -/
@[dlmf 19.22.E20 "restricted to positive real inputs"]
theorem Real.symmetricEllipticRJ_sq_landen {x y z p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hp : 0 < p) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (quadraticTransformationP s x y p ^ 2 - quadraticTransformationP (-s) x y p ^ 2) *
        symmetricEllipticRJ ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) ((p : ℂ) ^ 2) =
      2 * (quadraticTransformationP s x y p ^ 2 - (((x + y : ℂ) / 2) ^ 2)) *
          symmetricEllipticRJ (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
            (quadraticTransformationP 1 x y z ^ 2) (quadraticTransformationP s x y p ^ 2) -
        3 * symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) +
        3 * symmetricEllipticRC ((z : ℂ) ^ 2) ((p : ℂ) ^ 2) := by
  have hsq {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  obtain ⟨hzPlus, hzMinus⟩ := re_quadraticTransformationP_sq_pos hx hy hz (Or.inl rfl)
  obtain ⟨hpSign, hpOpposite⟩ := re_quadraticTransformationP_sq_pos hx hy hp hs
  have hzn : quadraticTransformationP 1 x y z ^ 2 ≠ 0 := by
    intro h
    simp only [h, zero_re, lt_irrefl] at hzPlus
  exact symmetricEllipticRJ_sq_landen_of_nonneg_re hx hy (Or.inl (hsq hz)) (hsq hp) hs hzMinus.le
    hzPlus.le hzn (mem_slitPlane_iff.mpr (Or.inl hpSign))
    (mem_slitPlane_iff.mpr (Or.inl hpOpposite))

/-- For positive real `p`, the normalization at a zero first argument is `π/(2p)`. -/
private lemma symmetricEllipticRC_zero_sq_real {p : ℝ} (hp : 0 < p) :
    symmetricEllipticRC 0 ((p : ℂ) ^ 2) = π / (2 * p) := by
  have hs : ((p : ℂ) ^ 2) ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  have h := sqrt_mul_symmetricEllipticRC_zero hs
  rw [← ofReal_pow, Carlson.ofReal_cpow_half (sq_nonneg p), Real.sqrt_sq hp.le] at h
  apply (mul_left_cancel₀ (ofReal_ne_zero.mpr hp.ne'))
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [← ofReal_pow, h]
  field_simp

/-- DLMF 19.22.4 for positive real roots `x,y,p` and either sign, including when
the transformed poles are conjugates. The zero node is handled in the integral substitution. -/
@[dlmf 19.22.E4 "restricted to positive real inputs"]
theorem Real.symmetricEllipticRJ_zero_sq {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (quadraticTransformationP s x y p ^ 2 - quadraticTransformationP (-s) x y p ^ 2) *
        symmetricEllipticRJ 0 ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((p : ℂ) ^ 2) =
      2 * (quadraticTransformationP s x y p ^ 2 - (((x + y : ℂ) / 2) ^ 2)) *
          symmetricEllipticRJ 0 (x * y) (((x + y : ℂ) / 2) ^ 2)
            (quadraticTransformationP s x y p ^ 2) -
        3 * symmetricEllipticRF 0 (x * y) (((x + y : ℂ) / 2) ^ 2) + 3 * π / (2 * p) := by
  have hpSq : ((p : ℂ) ^ 2) ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  have hxy : 0 < x * y := mul_pos hx hy
  obtain ⟨hpA, hpB⟩ := re_quadraticTransformationP_sq_pos hx hy hp hs
  obtain ⟨hadd, hmul⟩ := quadraticTransformationP_sq_relations x y p hs
  rw [← ofReal_mul] at hadd
  have hmul' : quadraticTransformationP s x y p ^ 2 * quadraticTransformationP (-s) x y p ^ 2 =
      (p : ℂ) ^ 2 * ((((x + y) / 2) ^ 2 : ℝ) : ℂ) := by
    simpa only [ofReal_add, ofReal_ofNat, ofReal_div, ofReal_pow] using hmul
  have h := symmetricEllipticRJ_landen hx hy (Z := 0) (V := 0) (W := ((x * y : ℝ) : ℂ))
    (Or.inr rfl) (by simp) (by simpa only [ofReal_re] using hxy.le)
    (Or.inr rfl) (ofReal_mem_slitPlane.mpr hxy) hpSq
    (mem_slitPlane_iff.mpr (Or.inl hpA)) (mem_slitPlane_iff.mpr (Or.inl hpB))
    (by simp) (by simp) hadd hmul'
  simp only [ofReal_mul, ofReal_add, ofReal_div, ofReal_ofNat] at h
  rw [symmetricEllipticRJ_comm_right 0 (x * y) (((x + y : ℂ) / 2) ^ 2),
    symmetricEllipticRF_comm_right 0 (x * y) (((x + y : ℂ) / 2) ^ 2),
    symmetricEllipticRC_zero_sq_real hp] at h
  linear_combination h

/-- DLMF 19.22.19 for positive real `x,y,z` and either sign, by specializing the pole of
the third-kind identity to the third node. -/
@[dlmf 19.22.E19 "restricted to positive real inputs"]
theorem Real.symmetricEllipticRD_sq_landen {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (quadraticTransformationP s x y z ^ 2 - quadraticTransformationP (-s) x y z ^ 2) *
        symmetricEllipticRD ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) =
      2 * (quadraticTransformationP s x y z ^ 2 - (((x + y : ℂ) / 2) ^ 2)) *
          symmetricEllipticRD (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-s) x y z ^ 2)
            (quadraticTransformationP s x y z ^ 2) -
        3 * symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) + 3 / z := by
  have hzSq : ((z : ℂ) ^ 2) ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  have hRC : symmetricEllipticRC ((z : ℂ) ^ 2) ((z : ℂ) ^ 2) = (z : ℂ)⁻¹ := by
    rw [symmetricEllipticRC_eq_symmetricEllipticRF _ (not_isNegReal_of_mem_slitPlane hzSq),
      symmetricEllipticRF_self hzSq, ← ofReal_pow, Carlson.ofReal_cpow_neg_half (sq_pos_of_pos hz),
      Real.sqrt_sq hz.le, ofReal_inv]
  have h := Real.symmetricEllipticRJ_sq_landen hx hy hz hz hs
  rw [hRC] at h
  rcases hs with rfl | rfl
  · simpa only [symmetricEllipticRD, div_eq_mul_inv] using h
  · rw [symmetricEllipticRJ_comm_right (((x + y : ℂ) / 2) ^ 2)
      (quadraticTransformationP 1 x y z ^ 2) (quadraticTransformationP (-1) x y z ^ 2)] at h
    simpa only [neg_neg, symmetricEllipticRD, div_eq_mul_inv] using h

/-- DLMF 19.22.21 for positive real `x,y,z`. The two transformed nodes may be conjugate. -/
@[dlmf 19.22.E21 "restricted to positive real inputs"]
theorem Real.symmetricEllipticRG_sq_landen {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    2 * symmetricEllipticRG ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) =
      4 * symmetricEllipticRG (((x + y : ℂ) / 2) ^ 2) (quadraticTransformationP (-1) x y z ^ 2)
        (quadraticTransformationP 1 x y z ^ 2) -
        x * y * symmetricEllipticRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) - z := by
  let a : ℝ := (x + y) / 2
  let V := quadraticTransformationP (-1) x y z ^ 2
  let W := quadraticTransformationP 1 x y z ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hsq {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow]
    exact ofReal_mem_slitPlane.mpr (by positivity)
  obtain ⟨hW, hV⟩ := re_quadraticTransformationP_sq_pos hx hy hz (Or.inl rfl)
  have hWs : W ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hW)
  have hVs : V ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hV)
  obtain ⟨hadd, hmul⟩ := quadraticTransformationP_sq_relations x y z (s := -1) (Or.inr rfl)
  have hP (t : ℂ) (s : ℝ) (hs : 0 < s) :
      (V + s) ^ t * (W + s) ^ t =
        ((s ^ 2 + (z ^ 2 + x * y) * s + (z * a) ^ 2 : ℝ) : ℂ) ^ t := by
    rw [← Carlson.mul_cpow_of_re_pos (by simp; linarith : 0 < (V + s).re)
      (by simp; linarith : 0 < (W + s).re)]
    congr 1
    simp only [ofReal_add, ofReal_pow, ofReal_mul, a, ofReal_div, ofReal_ofNat]
    simp only [neg_neg] at hadd hmul
    linear_combination (s : ℂ) * hadd + hmul
  have hL := Carlson.regCarlsonR_landen_of_cpow hx hy hz hVs hWs hP (1 / 2)
  have hT : Carlson.carlsonR (1 / 2) ![1 / 2, 1 / 2, -1 / 2]
        ![((x : ℂ) ^ 2), ((y : ℂ) ^ 2), ((z : ℂ) ^ 2)] =
      Carlson.carlsonR (1 / 2) ![3 / 2, -1 / 2, -1 / 2] ![((a : ℂ) ^ 2), V, W] := by
    unfold Carlson.carlsonR
    norm_num [Fin.sum_univ_three] at hL ⊢
    push_cast at hL
    exact Or.inl (by simpa only [a, ofReal_add, ofReal_div, ofReal_ofNat] using hL)
  have h1 := Carlson.carlsonR_half_half_half_neg_half (hsq hx) (hsq hy) (hsq hz)
  have h2 := Carlson.carlsonR_half_three_halves_neg_half_neg_half (hsq ha) hVs hWs
  have hF := symmetricEllipticRF_sq_landen_of_nonneg_re hx hy (Or.inl (hsq hz)) hV.le hW.le
  have hpV : V.re > 0 := hV
  have hpW : W.re > 0 := hW
  have hVW : V * W = (((z * a) ^ 2 : ℝ) : ℂ) := by
    simp only [ofReal_pow, ofReal_mul, a, ofReal_div, ofReal_add, ofReal_ofNat]
    simpa only [V, W, neg_neg, mul_pow] using hmul
  have hQ : V * W * (((a : ℂ) ^ 2) ^ (-1 / 2 : ℂ) * V ^ (-1 / 2 : ℂ) *
      W ^ (-1 / 2 : ℂ)) = z := by
    rw [mul_assoc (((a : ℂ) ^ 2) ^ (-1 / 2 : ℂ)),
      ← Carlson.mul_cpow_of_re_pos hpV hpW, hVW, ← ofReal_pow,
      Carlson.ofReal_cpow_neg_half (sq_pos_of_pos ha),
      Carlson.ofReal_cpow_neg_half (sq_pos_of_pos (mul_pos hz ha)),
      Real.sqrt_sq ha.le, Real.sqrt_sq (mul_nonneg hz.le ha.le)]
    push_cast
    have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have hzC : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
    field_simp
  rw [hT, h2] at h1
  have hF' : Carlson.carlsonRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) =
      Carlson.carlsonRF ((a : ℂ) ^ 2) V W := by
    rw [← symmetricEllipticRF_eq_carlsonRF (hsq hx) (hsq hy) (hsq hz),
      ← symmetricEllipticRF_eq_carlsonRF (hsq ha) hVs hWs]
    simpa only [a, V, W, ofReal_div, ofReal_add, ofReal_ofNat] using hF
  rw [← hF'] at h1
  have hgoal : 2 * Carlson.carlsonRG ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) =
      4 * Carlson.carlsonRG ((a : ℂ) ^ 2) V W -
        x * y * Carlson.carlsonRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) - z := by
    simp only [neg_neg] at hadd
    have hsum : V + W = (z : ℂ) ^ 2 + x * y := hadd
    linear_combination -h1 - hQ -
      Carlson.carlsonRF ((x : ℂ) ^ 2) ((y : ℂ) ^ 2) ((z : ℂ) ^ 2) * hsum
  rw [← symmetricEllipticRG_eq_carlsonRG (hsq hx) (hsq hy) (hsq hz),
    ← symmetricEllipticRG_eq_carlsonRG (hsq ha) hVs hWs,
    ← symmetricEllipticRF_eq_carlsonRF (hsq hx) (hsq hy) (hsq hz)] at hgoal
  simpa only [a, V, W, ofReal_div, ofReal_add, ofReal_ofNat] using hgoal

end DLMF.EllipticIntegrals
