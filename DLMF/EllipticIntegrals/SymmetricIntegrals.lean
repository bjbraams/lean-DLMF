/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Symmetric
import Dirichlet.Average.TwoNode
import Mathlib.Analysis.SpecialFunctions.Arsinh
import DLMFMathlib.MeasureTheory.Integral.Trigonometric
import DLMFMathlib.Analysis.Integral.DirichletThreeNode
import DLMFMathlib.MeasureTheory.Integral.IntervalSymmetry
import DLMF.EllipticIntegrals.SymmetricRCAddition
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.ReductionRelations
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
public import DLMF.EllipticIntegrals.SymmetricComplete

/-!
# Integral representations of the symmetric elliptic integrals (DLMF §19.23)

Spherical-average and unit-interval representations of `R_F`, `R_G` and of the general
`R_{-a}(𝐛; 𝐳)`. The trigonometric and hyperbolic representations of the complete integrals
(DLMF 19.23.1–19.23.5) and the two-node formula 19.23.8 live in
`DLMF.EllipticIntegrals.SymmetricComplete`.

## Main definitions

* `sphereQuadraticForm`: the quadratic form of (19.23.6).

## Main results

* `symmetricEllipticRF_eq_sphere_integral`, `symmetricEllipticRG_eq_sphere_integral`: `R_F` and
  `R_G` as averages over the unit sphere (DLMF 19.23.6, 19.23.6_5).
* `symmetricEllipticR_three_eq_integral_sphere`: `R_{-a}(𝐛; 𝐳)` for `n = 3` (DLMF 19.23.9).
* `symmetricEllipticR_eq_integral_unitInterval`: Euler's integral over `[0, 1]` for general `n`
  (DLMF 19.23.10, stronger than DLMF).

## Implementation notes

All functions are DLMF's (`DLMF.EllipticIntegrals.symmetricEllipticRF` etc.); principal powers are
used throughout, and on the stated domains every base lies in the open right half-plane, so no
branch question arises. The boundary case for the square-root sphere integral uses Mathlib’s
`Complex.continuousAt_cpow_const_of_re_pos`, continuity of compact interval integrals, and
`lean-codes`’ `Carlson.tendsto_carlsonRG_zero`. The three-node formula uses the
stick-breaking identity
`MeasureTheory.DirichletThreeNode.regDirichletIntegral_fin_three_ofReal` and the
quarter-period sine and cosine substitutions. The Euler
integral (19.23.10) comes from `lean-codes`' unit-interval representation
`Carlson.regCarlsonR_eq_unitIntervalIntegral` (Carlson 1977, (6.8-6)).

DLMF 19.16.2_5 defines `DLMF.EllipticIntegrals.symmetricEllipticRG`.
The integral representations in this module use that normalization.

## References

* NIST DLMF §19.23.
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, Exercises 5.9-19, 5.9-20 and
  (6.8-2); formalized in `lean-codes` (`Carlson.*`).
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-! ### Averages over the sphere (19.23.6), (19.23.6_5) -/

/-- The quadratic form `x sin² θ cos² φ + y sin² θ sin² φ + z cos² θ` of (19.23.6). -/
@[expose]
def sphereQuadraticForm (x y z : ℂ) (θ φ : ℝ) : ℂ :=
  x * (Real.sin θ : ℂ) ^ 2 * (Real.cos φ : ℂ) ^ 2 + y * (Real.sin θ : ℂ) ^ 2 *
      (Real.sin φ : ℂ) ^ 2 +
    z * (Real.cos θ : ℂ) ^ 2

/-- Reflection symmetry folds the sphere integral into the two quarter periods.
No integrability hypothesis is needed for the totalized integrals. -/
theorem sphere_integral_eq_eight_mul_quarter (f : ℂ → ℂ) (x y z : ℂ) :
    (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
      f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ)) =
    8 * ∫ φ in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ) := by
  have htwo : 2 * (π / 2) = (π : ℝ) := by ring
  have hθ (φ : ℝ) : (∫ θ in (0 : ℝ)..π,
      f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ)) =
      2 * ∫ θ in (0 : ℝ)..(π / 2),
      f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ) := by
    have h := intervalIntegral.integral_eq_two_smul_of_reflection
      (fun θ => f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ))
      (T := π / 2) (by positivity) (fun θ => ?_)
    · simpa only [htwo, Complex.real_smul,
        ofReal_ofNat] using h
    · rw [show 2 * (π / 2) - θ = π - θ by ring]
      simp only [sphereQuadraticForm, Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg, neg_sq]
  let g : ℝ → ℂ := fun φ => ∫ θ in (0 : ℝ)..π,
    f (sphereQuadraticForm x y z θ φ) * (Real.sin θ : ℂ)
  have hg₁ : ∀ φ, g (2 * π - φ) = g φ := by
    intro φ
    dsimp only [g]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [sphereQuadraticForm, Real.sin_two_pi_sub, Real.cos_two_pi_sub,
      ofReal_neg, neg_sq]
  have hg₂ : ∀ φ, g (2 * (π / 2) - φ) = g φ := by
    intro φ
    rw [show 2 * (π / 2) - φ = π - φ by ring]
    dsimp only [g]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [sphereQuadraticForm, Real.sin_pi_sub, Real.cos_pi_sub, ofReal_neg, neg_sq]
  have h₁ := intervalIntegral.integral_eq_two_smul_of_reflection g
    (T := π) Real.pi_pos.le hg₁
  have h₂ := intervalIntegral.integral_eq_two_smul_of_reflection g
    (T := π / 2) (by positivity) hg₂
  simp only [Complex.real_smul, ofReal_ofNat,
    htwo] at h₁ h₂
  rw [h₁, h₂]
  simp only [g]
  simp_rw [hθ]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The spherical average for three equal Dirichlet parameters `1/2`, with positive real
parts of the nodes and an arbitrary complex exponent. -/
theorem symmetricEllipticR_three_half_eq_sphere_integral (a : ℂ)
    {x y z : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (hz : 0 < z.re) :
    symmetricEllipticR a (fun _ : Fin 3 => 1 / 2) ![x, y, z] =
      (1 / (4 * π)) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        sphereQuadraticForm x y z θ φ ^ (-a) * (Real.sin θ : ℂ) := by
  have hb : ∀ _ : Fin 3, (0 : ℝ) < (1 / 2) := fun _ => by norm_num
  have hpos : ∀ i : Fin 3, 0 < (![x, y, z] i).re := by
    intro i; fin_cases i <;> assumption
  have h := symmetricEllipticR_three_eq_integral_sphere_identity a hb hpos
  simp only [show (fun _ : Fin 3 => ((1 / 2 : ℝ) : ℂ)) = fun _ => 1 / 2 by ext; push_cast; rfl,
    show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Real.rpow_zero, Fin.prod_univ_three,
    mul_one, Fin.sum_univ_three] at h
  norm_num only at h
  simp only [ofReal_div, ofReal_one, ofReal_ofNat, mul_one] at h
  have hc : 4 * Gamma (3 / 2 : ℂ) /
      (Gamma (1 / 2 : ℂ) * Gamma (1 / 2) * Gamma (1 / 2)) = 2 / π := by
    rw [Carlson.Gamma_three_halves]
    calc
      _ = 2 / (Gamma (1 / 2 : ℂ) * Gamma (1 / 2)) := by
        field_simp [Gamma_one_half_ne_zero]
        ring
      _ = _ := by rw [Gamma_one_half_mul_self]
  have hbase (θ φ : ℝ) : ∑ j, (![x, y, z] j) * ((directionCosines θ φ j : ℝ) : ℂ) ^ 2 =
      sphereQuadraticForm x y z θ φ := by
    simp only [Fin.sum_univ_three, directionCosines, sphereQuadraticForm,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ofReal_mul]
    ring
  simp only [Fin.sum_univ_three] at hbase
  simp_rw [hbase] at h
  rw [hc] at h
  rw [h, sphere_integral_eq_eight_mul_quarter (fun w : ℂ => w ^ (-a)) x y z]
  field_simp
  ring

/-- The polar-angle integral is a degenerate elliptic integral when both nodes have
positive real parts. -/
private lemma integral_sin_div_sqrt_quarter_eq_symmetricEllipticRC_of_pos {A z : ℂ}
    (hA : 0 < A.re) (hz : 0 < z.re) :
    (∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) /
      (A * (Real.sin θ : ℂ) ^ 2 + z * (Real.cos θ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
      symmetricEllipticRC z A := by
  have h := symmetricEllipticR_two_eq_integral_trig (1 / 2)
    (b₁ := 1 / 2) (b₂ := 1) (by norm_num) (by norm_num) hz hA
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at h
  rw [← symmetricEllipticRC_eq_symmetricEllipticR (Or.inl hz) (Or.inl hA)] at h
  have hB : betaIntegral (1 / 2 : ℂ) 1 = 2 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
      show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, Carlson.Gamma_three_halves]
    norm_num only [Gamma_one, mul_one]
    field_simp [Gamma_one_half_ne_zero]
    rw [div_self Gamma_one_half_ne_zero]
  rw [hB] at h
  norm_num only [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
    show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.rpow_zero, Real.rpow_one,
    one_mul, Complex.ofReal_one, div_self (by norm_num : (2 : ℂ) ≠ 0)] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [add_comm (A * (Real.sin θ : ℂ) ^ 2), div_eq_mul_inv,
    inv_cpow_half_eq_cpow_neg_half]
  ring_nf

/-- The polar-angle integral with a zero axial node is a degenerate elliptic integral. -/
private lemma integral_sin_div_sqrt_quarter_eq_symmetricEllipticRC_zero {A : ℂ}
    (hA : 0 < A.re) :
    (∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) /
      (A * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
      symmetricEllipticRC 0 A := by
  have hroot : A ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl hA)))
  apply mul_left_cancel₀ hroot
  rw [sqrt_mul_symmetricEllipticRC_zero (Or.inl hA)]
  rw [← intervalIntegral.integral_const_mul]
  have hI : (∫ θ in (0 : ℝ)..(π / 2), A ^ (1 / 2 : ℂ) *
      ((Real.sin θ : ℂ) / (A * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ))) =
      ∫ _θ in (0 : ℝ)..(π / 2), (1 : ℂ) := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    rw [mul_comm A ((Real.sin θ : ℂ) ^ 2), ← ofReal_pow,
      TauCeti.ofReal_mul_cpow (sq_nonneg _) A (1 / 2), ofReal_pow,
      TauCeti.ofReal_pow_cpow hs.le]
    norm_num only [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one]
    field_simp [hroot, ofReal_ne_zero.mpr hs.ne']
    rw [div_self (ofReal_ne_zero.mpr hs.ne')]
  rw [hI]
  simp

/-- The quarter-period average of `R_C`, allowing one vanishing node. -/
theorem integral_symmetricEllipticRC_quarter_eq_symmetricEllipticRF
    {x y z : ℂ} (h : CarlsonRightHalfDomain x y z) :
    (∫ φ in (0 : ℝ)..(π / 2),
      symmetricEllipticRC z (x * (Real.cos φ : ℂ) ^ 2 + y * (Real.sin φ : ℂ) ^ 2)) =
      (π / 2 : ℂ) * symmetricEllipticRF x y z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hx : x = 0
  · subst x
    have hy : 0 < y.re := h.2.1.resolve_right (h.2.2.2.1 rfl).1
    have hz : 0 < z.re := h.2.2.1.resolve_right (h.2.2.2.1 rfl).2
    simp only [zero_mul, zero_add]
    have hi := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
      (fun φ => symmetricEllipticRC z (y * (Real.cos φ : ℂ) ^ 2)) (π / 2)
    simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub] at hi
    rw [hi]
    have havg := (symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC hz hy).1
    rw [symmetricEllipticRF_comm_right 0 y z] at havg
    field_simp [hπ] at havg ⊢
    linear_combination -havg
  · have hxpos := h.1.resolve_right hx
    by_cases hy : y = 0
    · subst y
      have hzpos := h.2.2.1.resolve_right (h.2.2.2.2 rfl)
      simp only [zero_mul, add_zero]
      have havg := (symmetricEllipticRF_zero_eq_integral_symmetricEllipticRC hzpos hxpos).1
      rw [← symmetricEllipticRF_comm_left x 0 z, ← symmetricEllipticRF_comm_right 0 x z]
      field_simp [hπ] at havg ⊢
      linear_combination -havg
    · have hypos := h.2.1.resolve_right hy
      have hzarg : IsCarlsonArgument z := h.2.2.1.imp (fun hz => Or.inl hz) id
      have havg := symmetricEllipticRF_eq_integral_symmetricEllipticRC hzarg hxpos hypos
      rw [symmetricEllipticRF_comm_left x z y, symmetricEllipticRF_comm_right x y z] at havg
      field_simp [hπ] at havg ⊢
      linear_combination -havg

/-- DLMF 19.23.6: `4π R_F(x, y, z) = ∫₀^{2π} ∫₀^π sin θ dθ dφ /
(x sin² θ cos² φ + y sin² θ sin² φ + z cos² θ)^{1/2}`, for `x, y, z` with positive real parts,
at most one of them `0` (19.23.p3). -/
@[dlmf 19.23.E6]
theorem symmetricEllipticRF_eq_sphere_integral {x y z : ℂ} (h : CarlsonRightHalfDomain x y z) :
    4 * π * symmetricEllipticRF x y z = ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
      (Real.sin θ : ℂ) / sphereQuadraticForm x y z θ φ ^ (1 / 2 : ℂ) := by
  have hquarter (φ : ℝ) (hφ : φ ∈ Ioo (0 : ℝ) (π / 2)) :
      (∫ θ in (0 : ℝ)..(π / 2), sphereQuadraticForm x y z θ φ ^ (-1 / 2 : ℂ) *
        (Real.sin θ : ℂ)) =
      symmetricEllipticRC z (x * (Real.cos φ : ℂ) ^ 2 + y * (Real.sin φ : ℂ) ^ 2) := by
    let A := x * (Real.cos φ : ℂ) ^ 2 + y * (Real.sin φ : ℂ) ^ 2
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hs : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hA : 0 < A.re := by
      have hre : A.re = x.re * Real.cos φ ^ 2 + y.re * Real.sin φ ^ 2 := by
        simp only [A, add_re, ← ofReal_pow, re_mul_ofReal]
      rw [hre]
      rcases h.1 with hx | hx
      · have hyn : 0 ≤ y.re := h.2.1.elim le_of_lt (fun hy => by simp [hy])
        exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_pos hc))
          (mul_nonneg hyn (sq_nonneg _))
      · have hy : 0 < y.re := h.2.1.resolve_right (h.2.2.2.1 hx).1
        simp only [hx, zero_re, zero_mul, zero_add]
        exact mul_pos hy (sq_pos_of_pos hs)
    have hb (θ : ℝ) : sphereQuadraticForm x y z θ φ =
        A * (Real.sin θ : ℂ) ^ 2 + z * (Real.cos θ : ℂ) ^ 2 := by
      dsimp only [sphereQuadraticForm, A]
      ring
    have hconv : (∫ θ in (0 : ℝ)..(π / 2), sphereQuadraticForm x y z θ φ ^ (-1 / 2 : ℂ) *
        (Real.sin θ : ℂ)) = ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ : ℂ) /
          (A * (Real.sin θ : ℂ) ^ 2 + z * (Real.cos θ : ℂ) ^ 2) ^ (1 / 2 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [hb, div_eq_mul_inv (Real.sin θ : ℂ) _, inv_cpow_half_eq_cpow_neg_half]
      ring
    rw [hconv]
    rcases h.2.2.1 with hz | hz
    · exact integral_sin_div_sqrt_quarter_eq_symmetricEllipticRC_of_pos hA hz
    · subst z
      simp only [zero_mul, add_zero]
      exact integral_sin_div_sqrt_quarter_eq_symmetricEllipticRC_zero hA
  have hI : (∫ φ in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
      sphereQuadraticForm x y z θ φ ^ (-1 / 2 : ℂ) * (Real.sin θ : ℂ)) =
      ∫ φ in (0 : ℝ)..(π / 2),
        symmetricEllipticRC z (x * (Real.cos φ : ℂ) ^ 2 + y * (Real.sin φ : ℂ) ^ 2) :=
    intervalIntegral.integral_congr_Ioo_of_le (by positivity) hquarter
  symm
  calc
    _ = ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        sphereQuadraticForm x y z θ φ ^ (-1 / 2 : ℂ) * (Real.sin θ : ℂ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only
      rw [div_eq_mul_inv, inv_cpow_half_eq_cpow_neg_half]
      ring
    _ = 8 * ∫ φ in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        sphereQuadraticForm x y z θ φ ^ (-1 / 2 : ℂ) * (Real.sin θ : ℂ) :=
      sphere_integral_eq_eight_mul_quarter (fun w => w ^ (-1 / 2 : ℂ)) x y z
    _ = _ := by rw [hI, integral_symmetricEllipticRC_quarter_eq_symmetricEllipticRF h]; ring

/-- The principal square-root sphere integral is continuous on triples in the closed
right half-plane, including vanishing nodes. -/
theorem continuous_sphere_sqrt_integral :
    Continuous (fun v : {w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} =>
      ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        sphereQuadraticForm (v.1 0) (v.1 1) (v.1 2) θ φ ^ (1 / 2 : ℂ) *
          (Real.sin θ : ℂ)) := by
  let F : ({w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} × ℝ) → ℝ → ℂ := fun p θ =>
    sphereQuadraticForm (p.1.1 0) (p.1.1 1) (p.1.1 2) θ p.2 ^ (1 / 2 : ℂ) *
      (Real.sin θ : ℂ)
  have hQ : Continuous (fun p : ({w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} × ℝ) × ℝ =>
      sphereQuadraticForm (p.1.1.1 0) (p.1.1.1 1) (p.1.1.1 2) p.2 p.1.2) := by
    have hc (j : Fin 3) : Continuous (fun p :
        ({w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} × ℝ) × ℝ => p.1.1.1 j) :=
      (continuous_apply j).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    unfold sphereQuadraticForm
    fun_prop
  have hn (p : ({w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} × ℝ) × ℝ) :
      0 ≤ (sphereQuadraticForm (p.1.1.1 0) (p.1.1.1 1) (p.1.1.1 2) p.2 p.1.2).re := by
    simp only [sphereQuadraticForm, add_re, ← ofReal_pow, re_mul_ofReal]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (p.1.1.2 0) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (p.1.1.2 1) (sq_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (p.1.1.2 2) (sq_nonneg _))
  have hr : Continuous (fun p :
      ({w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} × ℝ) × ℝ =>
      sphereQuadraticForm (p.1.1.1 0) (p.1.1.1 1) (p.1.1.1 2) p.2 p.1.2 ^ (1 / 2 : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact Filter.Tendsto.comp
      (continuousAt_cpow_const_of_re_pos (Or.inl (hn p))
        (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)) (hQ.tendsto p)
  have hf : Continuous F.uncurry :=
    hr.mul (by fun_prop)
  have hinner := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf
    (0 : ℝ) π
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun v : {w : Fin 3 → ℂ // ∀ j, 0 ≤ (w j).re} => fun φ =>
      ∫ θ in (0 : ℝ)..π, F (v, φ) θ) hinner (0 : ℝ) (2 * π)
/-- The sphere average for `R_G` when all node real parts are positive. -/
private lemma symmetricEllipticRG_eq_sphere_integral_of_pos {x y z : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) (hz : 0 < z.re) :
    symmetricEllipticRG x y z = (1 / (4 * π)) * ∫ φ in (0 : ℝ)..(2 * π),
      ∫ θ in (0 : ℝ)..π, sphereQuadraticForm x y z θ φ ^ (1 / 2 : ℂ) *
        (Real.sin θ : ℂ) := by
  rw [symmetricEllipticRG_eq_symmetricEllipticR (Or.inl hx) (Or.inl hy) (Or.inl hz)]
  simpa only [neg_div, neg_neg] using
    symmetricEllipticR_three_half_eq_sphere_integral (-1 / 2) hx hy hz

/-- The third node can tend to zero from the right half-plane. -/
private lemma tendsto_symmetricEllipticRG_zero {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Tendsto (fun z => symmetricEllipticRG x y z) (𝓝[{z : ℂ | 0 < z.re}] 0)
      (𝓝 (symmetricEllipticRG x y 0)) := by
  have h0 : symmetricEllipticRG x y 0 = (π / 4 : ℂ) * Carlson.carlsonRE x y := by
    rw [← symmetricEllipticRG_comm_right x y 0, symmetricEllipticRG_comm_left 0 x y,
      (symmetricEllipticRG_zero_left (Or.inl hx) (Or.inl hy)).1,
      symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain (Or.inl hx) (Or.inl hy))]
    unfold Carlson.carlsonRE Carlson.TwoVariable.pair
    norm_num
  rw [h0]
  apply (Carlson.tendsto_carlsonRG_zero hx hy).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (symmetricEllipticRG_eq_carlsonRG (Or.inl hx) (Or.inl hy) (Or.inl hz)).symm

/-- A convergent path of positive nodes extends the sphere average to its endpoint. -/
private lemma symmetricEllipticRG_eq_sphere_integral_of_path
    {v : ℝ → Fin 3 → ℂ} (hv : Continuous v) (hn : ∀ t j, 0 ≤ (v t j).re)
    (hp : ∀ t : ℝ, 0 < t → ∀ j, 0 < (v t j).re)
    (hlim : Tendsto (fun t => symmetricEllipticRG (v t 0) (v t 1) (v t 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (symmetricEllipticRG (v 0 0) (v 0 1) (v 0 2)))) :
    symmetricEllipticRG (v 0 0) (v 0 1) (v 0 2) =
      (1 / (4 * π)) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        sphereQuadraticForm (v 0 0) (v 0 1) (v 0 2) θ φ ^ (1 / 2 : ℂ) *
          (Real.sin θ : ℂ) := by
  let w : ℝ → {u : Fin 3 → ℂ // ∀ j, 0 ≤ (u j).re} := fun t => ⟨v t, hn t⟩
  have hw : Continuous w := hv.subtype_mk _
  have hc := (continuous_sphere_sqrt_integral.comp hw).const_mul (1 / (4 * π) : ℂ)
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply tendsto_nhds_unique hlim
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (symmetricEllipticRG_eq_sphere_integral_of_pos (hp t ht 0) (hp t ht 1) (hp t ht 2)).symm

/-- DLMF 19.23.6_5: `R_G(x, y, z) = (1/(4π)) ∫₀^{2π} ∫₀^π
(x sin² θ cos² φ + y sin² θ sin² φ + z cos² θ)^{1/2} sin θ dθ dφ`, for `x, y, z` with positive
real parts, at most one of them `0` (19.23.p3). -/
@[dlmf 19.23.E6_5]
theorem symmetricEllipticRG_eq_sphere_integral {x y z : ℂ} (h : CarlsonRightHalfDomain x y z) :
    symmetricEllipticRG x y z = (1 / (4 * π)) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
      sphereQuadraticForm x y z θ φ ^ (1 / 2 : ℂ) * (Real.sin θ : ℂ) := by
  have hsq : Tendsto (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{w : ℂ | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) := by fun_prop
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos ht
  rcases h with ⟨hx, hy, hz, hxy, hyz⟩
  by_cases hx0 : x = 0
  · subst x
    have hypos := hy.resolve_right (hxy rfl).1
    have hzpos := hz.resolve_right (hxy rfl).2
    have H := symmetricEllipticRG_eq_sphere_integral_of_path
      (v := fun t => ![((t ^ 2 : ℝ) : ℂ), y, z]) (by fun_prop)
      (fun t j => by fin_cases j; exact sq_nonneg t; exact hypos.le; exact hzpos.le)
      (fun t ht j => by fin_cases j; exact sq_pos_of_pos ht; exact hypos; exact hzpos) ?_
    · simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero] using H
    · have hl := (tendsto_symmetricEllipticRG_zero hypos hzpos).comp hsq
      simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero,
        symmetricEllipticRG_comm_left, symmetricEllipticRG_comm_right] using hl
  · have hxpos := hx.resolve_right hx0
    by_cases hy0 : y = 0
    · subst y
      have hzpos := hz.resolve_right (hyz rfl)
      have H := symmetricEllipticRG_eq_sphere_integral_of_path
        (v := fun t => ![x, ((t ^ 2 : ℝ) : ℂ), z]) (by fun_prop)
        (fun t j => by fin_cases j; exact hxpos.le; exact sq_nonneg t; exact hzpos.le)
        (fun t ht j => by fin_cases j; exact hxpos; exact sq_pos_of_pos ht; exact hzpos) ?_
      · simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero]
            using H
      · have hl := (tendsto_symmetricEllipticRG_zero hxpos hzpos).comp hsq
        simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero,
          symmetricEllipticRG_comm_right] using hl
    · have hypos := hy.resolve_right hy0
      rcases hz with hz | rfl
      · exact symmetricEllipticRG_eq_sphere_integral_of_pos hxpos hypos hz
      · have H := symmetricEllipticRG_eq_sphere_integral_of_path
          (v := fun t => ![x, y, ((t ^ 2 : ℝ) : ℂ)]) (by fun_prop)
          (fun t j => by fin_cases j; exact hxpos.le; exact hypos.le; exact sq_nonneg t)
          (fun t ht j => by fin_cases j; exact hxpos; exact hypos; exact sq_pos_of_pos ht) ?_
        · simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero]
              using H
        · have hl := (tendsto_symmetricEllipticRG_zero hxpos hypos).comp hsq
          simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, zero_pow (by decide : (2 : ℕ) ≠ 0), ofReal_zero]
              using hl

/-- DLMF 19.23.9 (`n = 3`): with `l₁, l₂, l₃` any permutation `σ` of
`sin θ cos φ, sin θ sin φ, cos θ`,
`R_{-a}(𝐛; 𝐳) = 4 Γ(b₁ + b₂ + b₃)/(Γ(b₁) Γ(b₂) Γ(b₃)) ∫₀^{π/2} ∫₀^{π/2}
(∑ⱼ zⱼ lⱼ²)^{-a} ∏ⱼ lⱼ^{2bⱼ-1} sin θ dθ dφ`, for `bⱼ > 0`, `ℜ zⱼ > 0`; `a` any complex
number. -/
@[dlmf 19.23.E9]
theorem symmetricEllipticR_three_eq_integral_sphere (a : ℂ) {b : Fin 3 → ℝ} (hb : ∀ j, 0 < b j)
    {z : Fin 3 → ℂ} (hz : ∀ j, 0 < (z j).re) (σ : Equiv.Perm (Fin 3)) :
    symmetricEllipticR a (fun j => (b j : ℂ)) z =
      4 * Gamma (∑ j, (b j : ℂ)) / (∏ j, Gamma (b j : ℂ)) *
        ∫ φ in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
          (∑ j, z j * ((directionCosines θ φ (σ j) : ℝ) : ℂ) ^ 2) ^ (-a) *
            ((∏ j, directionCosines θ φ (σ j) ^ (2 * b j - 1) : ℝ) : ℂ) *
              (Real.sin θ : ℂ) := by
  have h := symmetricEllipticR_three_eq_integral_sphere_identity a
    (b := b ∘ σ.symm) (z := z ∘ σ.symm) (fun j => hb (σ.symm j))
    (fun j => hz (σ.symm j))
  have hperm := symmetricEllipticR_comp_perm σ.symm a (fun j => (b j : ℂ))
    (z := z) (fun j => Or.inl (hz j))
  simp only [Function.comp_def] at h hperm
  rw [hperm, Equiv.sum_comp σ.symm (fun j => (b j : ℂ)),
    Equiv.prod_comp σ.symm (fun j => Gamma (b j : ℂ))] at h
  have hsum (θ φ : ℝ) :
      (∑ j, z (σ.symm j) * ((directionCosines θ φ j : ℝ) : ℂ) ^ 2) =
        ∑ j, z j * ((directionCosines θ φ (σ j) : ℝ) : ℂ) ^ 2 := by
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.sum_comp σ (fun j => z (σ.symm j) * ((directionCosines θ φ j : ℝ) : ℂ) ^ 2)).symm
  have hprod (θ φ : ℝ) :
      (∏ j, directionCosines θ φ j ^ (2 * b (σ.symm j) - 1)) =
        ∏ j, directionCosines θ φ (σ j) ^ (2 * b j - 1) := by
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun j => directionCosines θ φ j ^ (2 * b (σ.symm j) - 1))).symm
  simpa only [hsum, hprod] using h

/-- DLMF 19.23.10, **stronger than DLMF**: Euler's integral
`R_{-a}(𝐛; 𝐳) = B(a, a')⁻¹ ∫₀¹ u^{a-1} (1 - u)^{a'-1} ∏ⱼ (1 - u + u zⱼ)^{-bⱼ} du`,
`a + a' = ∑ bⱼ`, `zⱼ ∈ ℂ \ (-∞, 0]`. DLMF assumes `a, a' > 0`; here `a, a'` and `𝐛` are complex
with `ℜ a, ℜ a' > 0`. From `lean-codes`' `Carlson.regCarlsonR_eq_unitIntervalIntegral`. -/
@[dlmf 19.23.E10]
theorem symmetricEllipticR_eq_integral_unitInterval {ι : Type*} [Fintype ι] {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re) (hsum : a + a' = ∑ i, b i)
    (hz : z ∈ Carlson.carlsonRSlitDomain) :
    symmetricEllipticR a b z = (betaIntegral a a')⁻¹ * ∫ u in (0 : ℝ)..1,
      (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) * ∏ i, ((1 - u : ℂ) + (u : ℂ) * z i) ^ (-b i) := by
  rw [symmetricEllipticR_of_mem _ _ hz]
  unfold Carlson.carlsonR
  have hct : 0 < ((∑ i, b i) + -a).re := by
    rw [← hsum]; simp only [add_re, neg_re]; linarith
  rw [Carlson.regCarlsonR_eq_unitIntervalIntegral (t := -a) (by simpa using ha) hct hz,
    neg_neg, show (∑ i, b i) + -a = a' by rw [← hsum]; ring]
  unfold Carlson.carlsonRUnitIntervalIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hsum,
    inv_betaIntegral ha ha']
  ring

end DLMF.EllipticIntegrals
