/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Lame.Polynomials.Basic
public import DLMF.Lame.Polynomials.Basis
import DLMF.Lame.Polynomials.Zeros
import DLMF.Lame.Existence
import DLMF.Elliptic.Basic.Jacobi
import DLMF.JacobiElliptic.SpecialValues.RealBridges
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.Lame.Polynomials.DifferentialEquation.GreenIdentities
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elliptic coordinates for Lamé polynomial products

On the two sides the squared Jacobi sine gives the coordinates `sn²(s,k)` and
`dn⁻²(τ,k')`. Each coordinate is strictly increasing on its interval.
-/

public noncomputable section

open Complex DLMF.Elliptic DLMF.JacobiElliptic Set Polynomial

namespace DLMF.Lame

namespace Real

/-- The horizontal Lamé coordinate `sn²(s,k)` for real argument `s` and modulus `k`. -/
abbrev productHorizontal (k s : ℝ) : ℝ := Real.jacobiSnOfParameter s (k ^ 2) ^ 2
/-- The vertical Lamé coordinate `1/dn²(τ,k')` with complementary parameter `1 - k²`. -/
abbrev productVertical (k τ : ℝ) : ℝ := (Real.jacobiDnOfParameter τ (1 - k ^ 2) ^ 2)⁻¹

/-- The closed rectangle `[0,K(k)] × [0,K(k')]` for Lamé product orthogonality. -/
abbrev productRectangle (k : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (Real.completeEllipticKOfParameter (k ^ 2)) ×ˢ
    Icc 0 (Real.completeEllipticKOfParameter (1 - k ^ 2))

/-- The open rectangle `(0,K(k)) × (0,K(k'))` for the two Lamé coordinates. -/
abbrev productOpenRectangle (k : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2)) ×ˢ
    Ioo 0 (Real.completeEllipticKOfParameter (1 - k ^ 2))

/-- The two squared Jacobi sine coordinates, in increasing order. -/
@[expose]
def productCoordinates (k : ℝ) (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![productHorizontal k p.1, productVertical k p.2]

/-- The squared Jacobi sine is continuous on the real axis for `0 < k < 1`. -/
lemma continuous_productHorizontal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Continuous (productHorizontal k) := by
  exact (Real.continuous_jacobiSnOfParameter (by nlinarith : k ^ 2 < 1)).pow 2

/-- For `k > 0` the reciprocal squared Jacobi delta amplitude at parameter `1 - k²` is continuous
on the real axis. -/
lemma continuous_productVertical {k : ℝ} (hk0 : 0 < k) : Continuous (productVertical k) := by
  have hm : 1 - k ^ 2 < 1 := by nlinarith
  exact ((Real.continuous_jacobiDnOfParameter hm).pow 2).inv₀
    (fun τ => (pow_pos (Real.jacobiDnOfParameter_pos hm τ) 2).ne')

/-- The pair of Lamé coordinates is jointly continuous for fixed `0 < k < 1`. -/
lemma continuous_productCoordinates {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Continuous (productCoordinates k) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_productHorizontal hk0 hk1).comp continuous_fst
  · exact (continuous_productVertical hk0).comp continuous_snd

/-- The horizontal coordinate increases strictly on `[0,K(k)]` for `0 < k < 1`. -/
lemma strictMonoOn_productHorizontal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMonoOn (productHorizontal k) (Icc 0 (Real.completeEllipticKOfParameter (k ^ 2))) := by
  have hm : k ^ 2 < 1 := by nlinarith
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_productHorizontal hk0 hk1).continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [((Real.hasDerivAt_jacobiSnOfParameter hm s).fun_pow 2).deriv]
  exact mul_pos (mul_pos (by norm_num) (pow_pos (jacobiSnOfParameter_pos_of_mem_Ioo hk0 hk1 hs) 1))
    (mul_pos (jacobiCnOfParameter_pos_of_mem_Ioo hk0 hk1 hs) (Real.jacobiDnOfParameter_pos hm s))

/-- The vertical coordinate increases strictly on `[0,K(k')]` for `0 < k < 1`. -/
lemma strictMonoOn_productVertical {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    StrictMonoOn (productVertical k) (Icc 0 (Real.completeEllipticKOfParameter (1 - k ^ 2))) := by
  obtain ⟨hl, hh, hsq⟩ := comodulus_mem_Ioo hk0 hk1
  have hm : 1 - k ^ 2 < 1 := by nlinarith
  have hc : Continuous (fun τ => Real.jacobiDnOfParameter τ (1 - k ^ 2) ^ 2) :=
    (Real.continuous_jacobiDnOfParameter hm).pow 2
  have hanti : StrictAntiOn (fun τ => Real.jacobiDnOfParameter τ (1 - k ^ 2) ^ 2)
      (Icc 0 (Real.completeEllipticKOfParameter (1 - k ^ 2))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun τ hτ => ?_
    rw [interior_Icc] at hτ
    have hτ' : τ ∈ Ioo 0 (Real.completeEllipticKOfParameter (Real.sqrt (1 - k ^ 2) ^ 2)) := by
      rwa [hsq]
    have hs := jacobiSnOfParameter_pos_of_mem_Ioo hl hh hτ'
    have hn := jacobiCnOfParameter_pos_of_mem_Ioo hl hh hτ'
    rw [hsq] at hs hn
    rw [((Real.hasDerivAt_jacobiDnOfParameter hm τ).fun_pow 2).deriv]
    have hpos : 0 < 1 - k ^ 2 := by nlinarith
    have hd := Real.jacobiDnOfParameter_pos hm τ
    rw [mul_neg, neg_lt_zero]
    positivity
  intro x hx y hy hxy
  exact inv_strictAnti₀ (pow_pos (Real.jacobiDnOfParameter_pos hm y) 2) (hanti hx hy hxy)

/-- For every real modulus and real argument the squared Jacobi sine is at most one. -/
lemma productHorizontal_le_one {k : ℝ} (s : ℝ) : productHorizontal k s ≤ 1 := by
  nlinarith [Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq s (k ^ 2),
    sq_nonneg (Real.jacobiCnOfParameter s (k ^ 2))]

/-- For `0 < k < 1` the vertical coordinate is at least one on the real axis. -/
lemma one_le_productVertical {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (τ : ℝ) :
    1 ≤ productVertical k τ := by
  have hm : 1 - k ^ 2 < 1 := by nlinarith
  have hd := pow_pos (Real.jacobiDnOfParameter_pos hm τ) 2
  have hdn : Real.jacobiDnOfParameter τ (1 - k ^ 2) ^ 2 ≤ 1 := by
    nlinarith [Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm τ,
      mul_nonneg (by nlinarith : 0 ≤ 1 - k ^ 2)
        (sq_nonneg (Real.jacobiSnOfParameter τ (1 - k ^ 2)))]
  rw [productVertical, ← one_div, le_div_iff₀ hd, one_mul]
  exact hdn

/-- The horizontal coordinate is strictly below one on `(0,K(k))` for `0 < k < 1`. -/
lemma productHorizontal_lt_one {k s : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hs : s ∈ Ioo 0 (Real.completeEllipticKOfParameter (k ^ 2))) : productHorizontal k s < 1 := by
  nlinarith [Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq s (k ^ 2),
    pow_pos (jacobiCnOfParameter_pos_of_mem_Ioo hk0 hk1 hs) 2]

/-- The weight is positive in the interior of the rectangle. -/
lemma productWeight_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {p : ℝ × ℝ}
    (hp : p ∈ productOpenRectangle k) : 0 < productVertical k p.2 - productHorizontal k p.1 :=
  sub_pos.mpr ((productHorizontal_lt_one hk0 hk1 hp.1).trans_le (one_le_productVertical hk0 hk1 _))

end Real

open DLMF.Lame.Real

/-- For `0 < k < 1` the Lamé orthogonality weight is the real difference of the vertical and
horizontal coordinates, viewed in `ℂ`. -/
lemma lameOrthWeight_eq_ofReal {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (p : ℝ × ℝ) :
    lameOrthWeight k p.1 p.2 = ((productVertical k p.2 - productHorizontal k p.1 : ℝ) : ℂ) := by
  rw [lameOrthWeight_def, jacobiSn_K_add_I_mul hk0 hk1, jacobiSn_ofReal hk0 hk1]
  simp only [inv_pow, ofReal_sub, ofReal_inv, ofReal_pow]

/-- The Lamé orthogonality weight is jointly continuous for fixed `0 < k < 1`. -/
lemma continuous_lameOrthWeight_uncurry {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Continuous (fun p : ℝ × ℝ => lameOrthWeight k p.1 p.2) := by
  simp only [lameOrthWeight_eq_ofReal hk0 hk1]
  exact continuous_ofReal.comp (((continuous_productVertical hk0).comp continuous_snd).sub
    ((continuous_productHorizontal hk0 hk1).comp continuous_fst))

/-- The factor, common to a fixed type, accompanying the two polynomial evaluations. -/
def productPrefactor (t : LamePolynomialType) (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  let a := (p.1 : ℂ)
  let b := (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) + I * p.2
  t.prefactor a k * (if t = .sE ∨ t = .scE ∨ t = .sdE ∨ t = .scdE then jacobiSn a k else 1) *
    (t.prefactor b k * (if t = .sE ∨ t = .scE ∨ t = .sdE ∨ t = .scdE then jacobiSn b k else 1))

/-- For `0 < k < 1` each Lamé type has a continuous product prefactor on the real plane. -/
lemma continuous_productPrefactor {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) : Continuous (productPrefactor t k) := by
  let a (p : ℝ × ℝ) := (p.1 : ℂ)
  let b (p : ℝ × ℝ) := (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) + I * p.2
  have ha : Continuous a := continuous_ofReal.comp continuous_fst
  have hb : Continuous b :=
    continuous_const.add ((continuous_ofReal.comp continuous_snd).const_mul I)
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  have h {z : (ℝ × ℝ) → ℂ} (hz : Continuous z) (hr : ∀ p, IsJacobiRegular .n (z p) k) :
      Continuous (fun p => jacobiSn (z p) k) ∧ Continuous (fun p => jacobiCn (z p) k) ∧
        Continuous (fun p => jacobiDn (z p) k) := by
    refine ⟨continuous_iff_continuousAt.mpr fun p => ?_,
      continuous_iff_continuousAt.mpr fun p => ?_, continuous_iff_continuousAt.mpr fun p => ?_⟩
    · exact (hasDerivAt_jacobiSn hk (hr p)).continuousAt.comp hz.continuousAt
    · exact (hasDerivAt_jacobiCn hk (hr p)).continuousAt.comp hz.continuousAt
    · exact (hasDerivAt_jacobiDn hk (hr p)).continuousAt.comp hz.continuousAt
  obtain ⟨hs₁, hc₁, hd₁⟩ := h ha fun p => isJacobiRegular_ofReal hk0 hk1 p.1
  obtain ⟨hs₂, hc₂, hd₂⟩ := h hb fun p => isJacobiRegular_K_add_I_mul hk0 hk1 p.2
  dsimp only [a] at hs₁ hc₁ hd₁
  dsimp only [b] at hs₂ hc₂ hd₂
  change Continuous (fun p => productPrefactor t k p)
  cases t <;> simp [productPrefactor, LamePolynomialType.prefactor] <;> fun_prop

/-- The sign of the squared prefactor, determined by whether it contains the Jacobi cosine. -/
def productPrefactorSign (t : LamePolynomialType) : ℝ :=
  if t = .cE ∨ t = .scE ∨ t = .cdE ∨ t = .scdE then -1 else 1

/-- The signed square of the prefactor is positive real on the open rectangle. -/
lemma productPrefactor_sq_signed {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) {p : ℝ × ℝ} (hp : p ∈ productOpenRectangle k) :
    let A := (productPrefactorSign t : ℂ) * productPrefactor t k p ^ 2
    A = (A.re : ℂ) ∧ 0 < A.re := by
  let a := (p.1 : ℂ)
  let b := (Real.completeEllipticKOfParameter (k ^ 2) : ℂ) + I * p.2
  let x := productHorizontal k p.1
  let y := productVertical k p.2
  have hx : 0 < x := pow_pos (jacobiSnOfParameter_pos_of_mem_Ioo hk0 hk1 hp.1) 2
  have hx₁ : x < 1 := productHorizontal_lt_one hk0 hk1 hp.1
  have hy₁ : 1 < y := by
    have hmono := strictMonoOn_productVertical hk0 hk1
    have h := hmono (show 0 ∈ Icc 0 (Real.completeEllipticKOfParameter (1 - k ^ 2)) from
      ⟨le_rfl, (hp.2.1.trans hp.2.2).le⟩) (Ioo_subset_Icc_self hp.2) hp.2.1
    simpa [productVertical, (jacobi_zero (by nlinarith : 1 - k ^ 2 < 1)).2.2] using h
  have hy : 0 < y := zero_lt_one.trans hy₁
  have hkx : 0 < 1 - k ^ 2 * x := by
    have hxk := mul_lt_mul_of_pos_right hx₁ (sq_pos_of_pos hk0)
    nlinarith
  have hky : 0 < 1 - k ^ 2 * y := by
    obtain ⟨hl, hh, hsq⟩ := comodulus_mem_Ioo hk0 hk1
    have hhτ : p.2 ∈ Ioo 0 (Real.completeEllipticKOfParameter (Real.sqrt (1 - k ^ 2) ^ 2)) := by
      rw [hsq]
      exact hp.2
    have hc := jacobiCnOfParameter_pos_of_mem_Ioo hl hh hhτ
    rw [hsq] at hc
    have hm : 1 - k ^ 2 < 1 := by nlinarith
    have hd := pow_pos (Real.jacobiDnOfParameter_pos hm p.2) 2
    have hineq : k ^ 2 < Real.jacobiDnOfParameter p.2 (1 - k ^ 2) ^ 2 := by
      nlinarith [Real.jacobiSnOfParameter_sq_add_jacobiCnOfParameter_sq p.2 (1 - k ^ 2),
        Real.mul_jacobiSnOfParameter_sq_add_jacobiDnOfParameter_sq hm p.2,
        mul_pos (by nlinarith : 0 < 1 - k ^ 2) (pow_pos hc 2)]
    change 0 < 1 - k ^ 2 * (Real.jacobiDnOfParameter p.2 (1 - k ^ 2) ^ 2)⁻¹
    rw [sub_pos, ← div_eq_mul_inv, div_lt_one hd]
    exact hineq
  have hs₁ : jacobiSn a k ^ 2 = (x : ℂ) := by
    rw [jacobiSn_ofReal hk0 hk1, ← ofReal_pow]
  have hs₂ : jacobiSn b k ^ 2 = (y : ℂ) := by
    rw [jacobiSn_K_add_I_mul hk0 hk1, ← ofReal_pow, inv_pow]
  have hk := ofReal_mem_jacobiModulusDomain hk0 hk1
  obtain ⟨hc₁, hd₁⟩ := jacobi_sq_sum hk (isJacobiRegular_ofReal hk0 hk1 p.1)
  obtain ⟨hc₂, hd₂⟩ := jacobi_sq_sum hk (isJacobiRegular_K_add_I_mul hk0 hk1 p.2)
  change jacobiSn a k ^ 2 + jacobiCn a k ^ 2 = 1 at hc₁
  change (k : ℂ) ^ 2 * jacobiSn a k ^ 2 + jacobiDn a k ^ 2 = 1 at hd₁
  change jacobiSn b k ^ 2 + jacobiCn b k ^ 2 = 1 at hc₂
  change (k : ℂ) ^ 2 * jacobiSn b k ^ 2 + jacobiDn b k ^ 2 = 1 at hd₂
  rw [hs₁] at hc₁ hd₁
  rw [hs₂] at hc₂ hd₂
  have hC₁ : jacobiCn a k ^ 2 = ((1 - x : ℝ) : ℂ) := by push_cast; linear_combination hc₁
  have hD₁ : jacobiDn a k ^ 2 = ((1 - k ^ 2 * x : ℝ) : ℂ) := by push_cast; linear_combination hd₁
  have hC₂ : jacobiCn b k ^ 2 = ((1 - y : ℝ) : ℂ) := by push_cast; linear_combination hc₂
  have hD₂ : jacobiDn b k ^ 2 = ((1 - k ^ 2 * y : ℝ) : ℂ) := by push_cast; linear_combination hd₂
  have hxc : 0 < 1 - x := sub_pos.mpr hx₁
  have hyc : 0 < y - 1 := sub_pos.mpr hy₁
  rw [show (1 - y : ℝ) = -(y - 1) by ring] at hC₂
  dsimp only [a] at hs₁ hC₁ hD₁
  dsimp only [b] at hs₂ hC₂ hD₂
  cases t <;> simp [productPrefactorSign, productPrefactor, LamePolynomialType.prefactor] <;>
    simp [mul_pow, hs₁, hs₂, hC₁, hC₂, hD₁, hD₂, ← ofReal_mul] <;> try positivity
  all_goals
    constructor
    · push_cast
      ring
    · try simp only [show (1 - y : ℝ) = -(y - 1) by ring, mul_neg, neg_mul, neg_lt_zero]
      positivity

/-- For `0 < k < 1` the Lamé product factors into its type-dependent prefactor and two evaluations
of the same polynomial at the horizontal and vertical coordinates. -/
lemma lameProduct_eq_prefactor_mul_eval {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (t : LamePolynomialType) (n m : ℕ) (p : ℝ × ℝ) :
    lameProduct t n m k p.1 p.2 = productPrefactor t k p *
      ∏ j : Fin 2, ((lameSqPoly t n m k).map Complex.ofRealHom).eval
        (productCoordinates k p j : ℂ) := by
  simp only [lameProduct, lamePolynomialE, sum_lamePolynomialCoeff_mul_basis,
    Fin.prod_univ_two, productCoordinates, productPrefactor]
  rw [jacobiSn_ofReal hk0 hk1, jacobiSn_K_add_I_mul hk0 hk1, ← ofReal_pow, ← ofReal_pow, inv_pow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (algebraMap ℝ ℂ) = Complex.ofRealHom from rfl]
  ring

end DLMF.Lame
