/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.HarmonicDecomposition.Addition
public import DLMF.Legendre.Basic.LegendrePolynomial
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Zonal harmonics, Funk–Hecke and the spherical addition theorem in three dimensions

This file states the results of AAR §§9.6–9.7 in three dimensions, in terms of the Legendre
polynomials `P_k`: the Poisson-kernel expansion, the reproducing property of zonal kernels, the
Funk–Hecke formula and the addition theorem. Each is the case `n = 3` of the corresponding
result in `DLMF.SphericalHarmonics.HarmonicDecomposition` for the sphere in `ℝⁿ`, `n ≥ 3`, where
the Gegenbauer parameter `λ = (n-2)/2` is `1/2`, `C_k^{(1/2)} = P_k`, the kernel weight
`(k+λ)/λ` is `2k+1` and the sphere area `2π^{n/2}/Γ(n/2)` is `4π`.

## Main results

* `hasSum_two_mul_add_one_mul_legendrePolynomialP_mul_pow`:
  `(1 - r²)/(1 - 2rt + r²)^{3/2} = ∑ (2j+1) P_j(t) r^j`.
* `two_mul_add_one_mul_integral_legendrePolynomialP_mul_eval`:
  `(2j+1) ∫ P_j(ξ·y) S(y) dσ(y) = 4π δ_{jk} S(ξ)` for harmonic homogeneous
  `S` of degree `k`.
* `integral_comp_dot_mul_eval_harmonic`, `integral_comp_dot_mul_eval_harmonic_real`: the Funk–Hecke
  formula (AAR Theorem 9.7.1).
* `addition_theorem_of_mem_sphere`, `addition_theorem`: the addition theorem (AAR
  Theorem 9.6.3) for unit vectors and in coordinates.
-/

public noncomputable section

open Complex MeasureTheory Metric Set Filter InnerProductSpace
open scoped Real Topology
open DLMF.OrthogonalPolynomials MvPolynomial

namespace DLMF.SphericalHarmonics

/-- At `n = 3` the Gegenbauer parameter `(n-2)/2` is `1/2`, and `C_j^{(1/2)} = P_j`. -/
private lemma ultrasphericalPolynomial_three (j : ℕ) (x : ℂ) :
    ultrasphericalPolynomial ((((3 : ℕ) : ℂ) - 2) / 2) j x = legendrePolynomialP j x := by
  rw [legendre_eq_ultrasphericalPolynomial]
  norm_num

/-- At `n = 3` the kernel weight `(j+λ)/λ`, `λ = (n-2)/2`, is `2j+1`. -/
private lemma kernelWeight_three (j : ℕ) :
    ((j : ℂ) + (((3 : ℕ) : ℂ) - 2) / 2) / ((((3 : ℕ) : ℂ) - 2) / 2) = 2 * j + 1 := by
  norm_num
  ring

/-- The Poisson-kernel expansion `(1 - r²)/(1 - 2rt + r²)^{3/2} = ∑ (2j+1) P_j(t) r^j`. -/
theorem hasSum_two_mul_add_one_mul_legendrePolynomialP_mul_pow {t : ℝ} (ht : |t| ≤ 1) {r : ℝ}
    (hr : |r| < 1) :
    HasSum (fun j : ℕ => (2 * j + 1 : ℂ) * legendrePolynomialP j t * (r : ℂ) ^ j)
      (((1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have h := ZonalDimension.hasSum_mul_ultrasphericalPolynomial_mul_pow (n := 3) le_rfl ht hr
  rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num] at h
  refine h.congr_fun fun j => ?_
  rw [ultrasphericalPolynomial_three, kernelWeight_three]

/-- The area of the unit sphere in `ℝ³`. -/
theorem toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * π := by
  have := sphericalHarmonicInner_one_three
  simpa [sphericalHarmonicInner] using this

/-- On the unit sphere, `|ξ · y| ≤ 1`. -/
theorem abs_sum_mul_le_one_of_mem_sphere (ξ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |∑ i, ξ.val i * y.val i| ≤ 1 :=
  ZonalDimension.abs_sum_mul_le_one ξ y

/-- **Reproducing property of zonal Legendre kernels** (AAR §9.6): for a harmonic homogeneous
polynomial `S` of degree `k` in three variables,
`(2j+1) ∫ P_j(ξ·y) S(y) dσ(y) = 4π δ_{jk} S(ξ)`. Proved from the Poisson representation and the
expansion of the Poisson kernel in Legendre polynomials. -/
theorem two_mul_add_one_mul_integral_legendrePolynomialP_mul_eval {k : ℕ}
    {S : MvPolynomial (Fin 3) ℝ} (hS : S ∈ harmonicSubmodule _ ℝ k)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (j : ℕ) :
    (2 * j + 1 : ℂ) * (∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      legendrePolynomialP j (∑ i, ξ.val i * y.val i : ℝ) * (eval (fun i => y.val i) S : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      if j = k then 4 * π * (eval (fun i => ξ.val i) S : ℂ) else 0 := by
  have h := ZonalDimension.mul_integral_ultrasphericalPolynomial_mul_eval (n := 3) le_rfl hS ξ j
  simp only [ultrasphericalPolynomial_three, kernelWeight_three,
    toSphere_real_univ_fin_three] at h
  rw [h]
  push_cast
  rfl

/-- The complexified real Legendre polynomial. -/
theorem natDegree_map_legendrePolynomial (j : ℕ) :
    ((DLMF.Legendre.legendrePolynomial j).map Complex.ofRealHom).natDegree = j := by
  rw [Polynomial.natDegree_map, DLMF.Legendre.legendrePolynomial, Polynomial.natDegree_comp,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)),
    Polynomial.natDegree_shiftedLegendre]
  have : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num),
      show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [this, mul_one]

/-- **Funk–Hecke formula** in three dimensions (AAR Theorem 9.7.1), proved from the reproducing
property of the zonal kernels, the Legendre expansion of polynomials and Weierstrass
approximation. -/
theorem integral_comp_dot_mul_eval_harmonic {k : ℕ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1) 1))
    (S : MvPolynomial (Fin 3) ℝ) (hS : S ∈ harmonicSubmodule _ ℝ k)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f (∑ i, x.val i * y.val i) * (MvPolynomial.eval (fun i => y.val i) S : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (2 * π : ℂ) * (∫ t : ℝ in (-1 : ℝ)..1, f t * legendrePolynomialP k t) *
        (MvPolynomial.eval (fun i => x.val i) S : ℂ) := by
  have h := funk_hecke_dimension (n := 3) le_rfl k hf S hS x
  have h1 : (((3 : ℕ) : ℂ) - 1) / 2 = 1 := by norm_num
  have h0 : (((3 : ℕ) : ℝ) - 3) / 2 = 0 := by norm_num
  have hP : legendrePolynomialP k 1 = 1 := by
    simp [legendrePolynomialP, jacobiPolynomialP, Nat.factorial_ne_zero]
  simp only [h1, h0, Complex.cpow_one, Complex.Gamma_one, ultrasphericalPolynomial_three, hP,
    Real.rpow_zero, Complex.ofReal_one, mul_one, div_one] at h
  exact h

/-- `P_k(t)` on the real line is the real polynomial `legendrePolynomial k`. -/
theorem legendrePolynomialP_ofReal_eq_eval_legendrePolynomial (k : ℕ) (t : ℝ) :
    legendrePolynomialP k t = (((DLMF.Legendre.legendrePolynomial k).eval t : ℝ) : ℂ) := by
  rw [DLMF.Legendre.legendrePolynomialP_eq_eval, Polynomial.eval_map,
    show (t : ℂ) = Complex.ofRealHom t from rfl, Polynomial.eval₂_at_apply]
  rfl

/-- Real orthogonality: `∫_{-1}^1 P_k² = 2/(2k+1)`. -/
theorem integral_eval_legendrePolynomial_mul_self (k : ℕ) :
    ∫ s : ℝ in (-1 : ℝ)..1, (DLMF.Legendre.legendrePolynomial k).eval s *
      (DLMF.Legendre.legendrePolynomial k).eval s = 2 / (2 * k + 1) := by
  have h := legendre_orthogonality k k
  simp only [ite_true, legendrePolynomialP_ofReal_eq_eval_legendrePolynomial] at h
  simp_rw [← Complex.ofReal_mul] at h
  rw [intervalIntegral.integral_ofReal] at h
  apply Complex.ofReal_injective
  rw [h]; push_cast; ring

/-- Real form of the Funk–Hecke formula for continuous real profiles. -/
theorem integral_comp_dot_mul_eval_harmonic_real {k : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    {S : MvPolynomial (Fin 3) ℝ} (hS : S ∈ harmonicSubmodule _ ℝ k)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g (∑ i, ξ.val i * y.val i) * eval (fun i => y.val i) S
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      2 * π * (∫ s : ℝ in (-1 : ℝ)..1, g s * (DLMF.Legendre.legendrePolynomial k).eval s) *
        eval (fun i => ξ.val i) S := by
  have h := integral_comp_dot_mul_eval_harmonic (f := fun s => (g s : ℂ))
    (continuous_ofReal.comp hg).continuousOn S hS ξ
  simp only [legendrePolynomialP_ofReal_eq_eval_legendrePolynomial] at h
  simp_rw [← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- `P_0 = 1` as a real polynomial. -/
theorem eval_legendrePolynomial_zero (s : ℝ) : (DLMF.Legendre.legendrePolynomial 0).eval s = 1 := by
  have h := legendrePolynomialP_ofReal_eq_eval_legendrePolynomial 0 s
  rw [legendrePolynomialP_zero] at h
  exact_mod_cast h.symm

/-- **Addition theorem on the sphere** (AAR Theorem 9.6.3), for unit vectors. The proof shows
that the defect `y ↦ c P_k(ξ·y) - ∑ S_m(ξ) S_m(y)` has squared norm `c - ∑ S_m(ξ)²`, whose
integral over `ξ` vanishes. -/
theorem addition_theorem_of_mem_sphere {k : ℕ}
    (S : Fin (2 * k + 1) → MvPolynomial (Fin 3) ℝ)
    (hS : ∀ m, S m ∈ harmonicSubmodule _ ℝ k)
    (horth : ∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (2 * k + 1) / (4 * π) * (DLMF.Legendre.legendrePolynomial k).eval (∑ i, ξ.val i * η.val i) =
      ∑ m, eval (fun i => ξ.val i) (S m) * eval (fun i => η.val i) (S m) := by
  have hd := harmonicHomogeneousDim_three k
  have h := ZonalDimension.addition_sphere (n := 3) le_rfl k (fun m => S (Fin.cast hd m))
    (fun m => hS _) (fun i j => by simp only [horth, Fin.cast_inj]) ξ η
  rw [← Fin.sum_congr' (fun m => eval (fun i => ξ.val i) (S m) * eval (fun i => η.val i) (S m))
    hd, ← h, toSphere_real_univ_fin_three, ultrasphericalPolynomial_three,
    legendrePolynomialP_ofReal_eq_eval_legendrePolynomial, Complex.ofReal_re]
  congr 1
  push_cast
  ring

/-- **Addition theorem for spherical harmonics** (AAR Theorem 9.6.3), in coordinates. -/
theorem addition_theorem {k : ℕ}
    (S : Fin (2 * k + 1) → MvPolynomial (Fin 3) ℝ)
    (hS : ∀ m, S m ∈ harmonicSubmodule _ ℝ k)
    (horth : ∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0)
    (x y : Fin 3 → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    (2 * k + 1 : ℂ) / (4 * π) * legendrePolynomialP k (∑ i, x i * y i : ℝ) =
      ∑ m : Fin (2 * k + 1),
        (MvPolynomial.eval x (S m) : ℂ) * (MvPolynomial.eval y (S m) : ℂ) := by
  have h := addition_theorem_of_mem_sphere S hS horth ⟨_, ZonalDimension.toLp_mem_sphere hx⟩
    ⟨_, ZonalDimension.toLp_mem_sphere hy⟩
  rw [legendrePolynomialP_ofReal_eq_eval_legendrePolynomial]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  exact h'

end DLMF.SphericalHarmonics
