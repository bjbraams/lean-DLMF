/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.Basic
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import DLMF.SphericalHarmonics.ZonalTools
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.MvPolynomial
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.SphericalHarmonics.FourierBessel
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.BoundsZeros.PointwiseBounds
import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
import DLMF.OrthogonalPolynomials.Series.HermiteGenerating

/-!
# Zonal harmonics and addition in arbitrary dimension

The algebraic Fischer decomposition and dimension formulas are supplied by pinned TauCeti.
This module states the zonal, unisolvence, addition and Funk–Hecke results of Andrews,
Askey and Roy, *Special Functions*, §§9.3–9.7 beyond the three-dimensional API.
Surface integrals use the existing unnormalized `Measure.toSphere` convention.
-/

public section

open MvPolynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.SphericalHarmonics

/-- Euler's identity for a homogeneous polynomial of degree `k`, evaluated at a point:
`∑ᵢ xᵢ ∂ᵢP(x) = k P(x)`. -/
theorem sum_mul_eval_pderiv_of_isHomogeneous {n k : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous k) (x : Fin n → ℝ) :
    ∑ i, x i * eval x (pderiv i P) = k * eval x P := by
  have h := congrArg (eval x) hP.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using h

/-- The polynomial-coordinate spherical Laplacian eigenvalue identity for a homogeneous
harmonic polynomial, at every point and in every dimension. Stronger than Andrews–Askey–Roy,
*Special Functions*, §9.5, which assumes `n ≥ 2` and `x` on the unit sphere. -/
theorem spherical_laplacian_eigenvalue' {n k : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : IsHarmonicHomogeneous k P) (x : Fin n → ℝ) :
    (∑ i, eval x (pderiv i (pderiv i P))) -
        (∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P))) -
        (n - 1 : ℝ) * (∑ i, x i * eval x (pderiv i P)) =
      -(k : ℝ) * (k + n - 2) * eval x P := by
  obtain ⟨hhom, hlap⟩ := hP
  have hL : ∑ i, eval x (pderiv i (pderiv i P)) = 0 := by
    simpa [laplacianEuclidean, map_sum] using congrArg (eval x) hlap
  have hE := sum_mul_eval_pderiv_of_isHomogeneous hhom x
  have hD : ∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P)) =
      ((k - 1 : ℕ) : ℝ) * (k * eval x P) := by
    rw [Finset.sum_comm, ← hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← sum_mul_eval_pderiv_of_isHomogeneous (hhom.pderiv (i := j)) x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hD, hE]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.cast_sub hk]
    push_cast
    ring

/-- The polynomial-coordinate spherical Laplacian eigenvalue identity for a homogeneous
harmonic polynomial. Andrews–Askey–Roy, *Special Functions*, §9.5.
The expression is the tangential Laplacian on the unit sphere. -/
theorem spherical_laplacian_eigenvalue {n k : ℕ} (_hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hP : IsHarmonicHomogeneous k P) (x : Fin n → ℝ) (_hx : ∑ i, x i ^ 2 = 1) :
    (∑ i, eval x (pderiv i (pderiv i P))) -
        (∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P))) -
        (n - 1 : ℝ) * (∑ i, x i * eval x (pderiv i P)) =
      -(k : ℝ) * (k + n - 2) * eval x P :=
  spherical_laplacian_eigenvalue' hP x

/-- A homogeneous polynomial that vanishes on the unit sphere is zero. -/
theorem eq_zero_of_eval_sphere_eq_zero {n k : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous k)
    (h : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, eval (fun i => x.val i) P = 0) :
    P = 0 := by
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero]
  set w : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm y
  by_cases hw : w = 0
  · let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [u]
    have hy : y = (0 : ℝ) • fun i => u i := by
      funext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hw
      simpa [w] using this
    rw [hy, hP.eval_smul, h ⟨u, hu⟩, mul_zero]
  · have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, hw0]
    have hy : y = ‖w‖ • fun i => u i := by
      funext i
      simp only [u, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
      rfl
    rw [hy, hP.eval_smul, h ⟨u, hu⟩, mul_zero]

/-- A set of as many sphere points as the harmonic dimension determines every harmonic
of a fixed degree. Andrews–Askey–Roy, *Special Functions*, Theorem 9.6.4, p. 458.
This is the evaluation-functional form of the zonal basis result. -/
theorem exists_unisolvent_sphere_points {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ η : Fin (harmonicHomogeneousDim n k) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Function.Injective (fun P : harmonicSubmodule (Fin n) ℝ k =>
        fun j => eval (fun i => (η j).val i) P.val) := by
  set V := harmonicSubmodule (Fin n) ℝ k
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Module.Dual ℝ V := fun x =>
    (aeval fun i => x.val i).toLinearMap.comp V.subtype
  have hφ (x) (P : V) : φ x P = eval (fun i => x.val i) P.val := by
    simp [φ]
  have hsep (P : V) (hP : ∀ x, φ x P = 0) : P = 0 := by
    have hhom : P.val.IsHomogeneous k :=
      (isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr P.2).1
    exact Subtype.ext (eq_zero_of_eval_sphere_eq_zero (by omega) hhom fun x => by
      rw [← hφ]; exact hP x)
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun P hP => ?_
    by_contra hc
    exact hP (hsep P fun x => by_contra fun h => hc ⟨φ x, ⟨x, rfl⟩, h⟩)
  obtain ⟨κ, a, -, hspan', hli⟩ := exists_linearIndependent' ℝ φ
  rw [hspan] at hspan'
  let b := Module.Basis.mk hli hspan'.ge
  let _ : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card κ = harmonicHomogeneousDim n k := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq,
      harmonicHomogeneousDim_eq_finrank]
  let e : Fin (harmonicHomogeneousDim n k) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, fun P Q hPQ => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  have hle : Submodule.span ℝ (Set.range (φ ∘ a)) ≤ (Module.Dual.eval ℝ V (P - Q)).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := congrFun hPQ (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    simp [hφ, this]
  intro f
  have hf : f ∈ (Module.Dual.eval ℝ V (P - Q)).ker := hle (hspan' ▸ Submodule.mem_top)
  simpa using hf

section ZonalDimension

open Complex Metric Set Filter DLMF.OrthogonalPolynomials
open scoped Topology

namespace ZonalDimension

/-- DLMF 18.9.7 in the form `(j+λ)/λ C_j^{(λ)} = C_j^{(λ+1)} - C_{j-2}^{(λ+1)}`. -/
theorem ultraspherical_kernel_coeff {lam : ℂ} (hlam : 0 < lam.re) (j : ℕ) (x : ℂ) :
    ((j + lam) / lam) * ultrasphericalPolynomial lam j x =
      ultrasphericalPolynomial (lam + 1) j x -
        (if j < 2 then 0 else ultrasphericalPolynomial (lam + 1) (j - 2) x) := by
  have hl : lam ≠ 0 := fun h => by simp [h] at hlam
  have hl' : -1 / 2 < lam.re := by linarith
  have hl1 : -1 / 2 < (lam + 1).re := by simp; linarith
  rcases j with _ | _ | j
  · simp [ultrasphericalPolynomial_zero, hl]
  · simp only [show (0 + 1 : ℕ) < 2 by norm_num, ite_true, sub_zero, zero_add]
    rw [ultrasphericalPolynomial_one_eq hl', ultrasphericalPolynomial_one_eq hl1]
    field_simp
    push_cast; ring
  · have h := ultrasphericalPolynomial_raise_parameter hl' j x
    simp only [show ¬ (j + 2 < 2) by omega, ite_false, show j + 2 - 2 = j by omega]
    rw [div_mul_eq_mul_div, div_eq_iff hl]
    push_cast
    linear_combination h

/-- The Poisson kernel of the unit ball of `ℝⁿ` in Gegenbauer polynomials:
`(1 - r²)/(1 - 2rt + r²)^{n/2} = ∑ (j+λ)/λ C_j^{(λ)}(t) r^j` with `λ = (n-2)/2`. -/
theorem kernel_hasSum {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : |t| ≤ 1) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ => ((j + ((n : ℂ) - 2) / 2) / (((n : ℂ) - 2) / 2)) *
        ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j t * (r : ℂ) ^ j)
      (((1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
  set lam : ℂ := ((n : ℂ) - 2) / 2 with hlam_def
  have hlam : 0 < lam.re := by simp [hlam_def]; linarith
  have hz : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hG := ultrasphericalPolynomial_generating_function (lam := lam + 1)
    (by simp; linarith) ht hz
  have hpos : 0 < 1 - 2 * r * t + r ^ 2 := by
    have h1 : |r * t| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg t]
    nlinarith [abs_lt.mp h1, sq_nonneg (r - t), sq_nonneg r, abs_le.mp ht]
  have hval : (1 - 2 * (t : ℂ) * r + (r : ℂ) ^ 2) ^ (-(lam + 1)) =
      (((1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) / 2))⁻¹ : ℝ) := by
    rw [show (1 - 2 * (t : ℂ) * r + (r : ℂ) ^ 2) = ((1 - 2 * r * t + r ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.cpow_neg, ← Real.rpow_neg hpos.le,
      Complex.ofReal_cpow hpos.le]
    push_cast
    rw [Complex.cpow_neg, hlam_def]
    congr 2
    ring
  rw [hval] at hG
  have hG2 : HasSum (fun j : ℕ =>
      (if j < 2 then 0 else ultrasphericalPolynomial (lam + 1) (j - 2) (t : ℂ)) *
      (r : ℂ) ^ j) ((r : ℂ) ^ 2 * (((1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) / 2))⁻¹ : ℝ)) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [show ∀ j : ℕ, ¬ (j + 2 < 2) from fun j => by omega, ite_false,
      Nat.add_sub_cancel, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, ite_true, zero_mul,
      add_zero, sub_zero]
    have := hG.mul_left ((r : ℂ) ^ 2)
    refine this.congr_fun fun j => ?_
    ring
  have h := hG.sub hG2
  convert h using 1
  · funext j
    rw [ultraspherical_kernel_coeff hlam]; ring
  · push_cast
    rw [div_eq_mul_inv]; ring

/-- The kernel identity on the sphere of `ℝⁿ`: `(1 - r²)/(1 - 2rt + r²)^{n/2}` is the sphere
area times the Tau Ceti Poisson kernel at `r ξ`. -/
theorem kernel_eq {n : ℕ} (hn : 1 ≤ n) (ξ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ}
    (hr : |r| < 1) :
    (1 - r ^ 2) / (1 - 2 * r * (∑ i, ξ.val i * y.val i) + r ^ 2) ^ ((n : ℝ) / 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        TauCeti.ballPoissonKernel n (r • ξ.val) y.val := by
  rw [zonal_inner, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    TauCeti.ballPoissonKernel_def]
  have hξ := norm_eq_of_mem_sphere ξ
  have hy := norm_eq_of_mem_sphere y
  have hx : ‖r • ξ.val‖ = |r| := by rw [norm_smul, hξ, mul_one, Real.norm_eq_abs]
  have hd : ‖r • ξ.val - y.val‖ ^ 2 = 1 - 2 * r * inner ℝ ξ.val y.val + r ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, real_inner_smul_left, sq_abs]; ring
  have hpow : (1 - 2 * r * inner ℝ ξ.val y.val + r ^ 2) ^ ((n : ℝ) / 2) =
      ‖r • ξ.val - y.val‖ ^ n := by
    rw [← hd, ← Real.rpow_natCast (‖r • ξ.val - y.val‖) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast]
    congr 1
    push_cast; ring
  rw [hpow, hx, sq_abs]
  have hp := TauCeti.volume_real_unitBall_pos n
  have hne : ‖r • ξ.val - y.val‖ ≠ 0 := by
    have := norm_sub_norm_le y.val (r • ξ.val)
    rw [norm_sub_rev, hy, hx] at this
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

/-- Coefficient extraction for power series whose coefficients are dominated by a sequence
`d` with `‖d j‖ 4^{-j}` bounded. -/
theorem coeff_eq_ite {c d : ℕ → ℂ} {M B : ℝ} (hM : 0 ≤ M) (hc : ∀ j, ‖c j‖ ≤ M * ‖d j‖)
    (hdB : ∀ j, ‖d j‖ * (1 / 4) ^ j ≤ B) (e : ℂ) (k : ℕ)
    (key : ∀ r : ℝ, |r| < 1 / 2 → HasSum (fun j => (r : ℂ) ^ j * c j) ((r : ℂ) ^ k * e))
    (j : ℕ) : c j = if j = k then e else 0 := by
  set b : ℕ → ℂ := fun j => (c j - if j = k then e else 0) * ((1 / 4 : ℝ) : ℂ) ^ j with hbdef
  have hb := zonal_coeff_eq_zero b (M * B + ‖e‖) (fun j => by
    simp only [hbdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h4 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h40 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j := by positivity
    have h2 : ‖(if j = k then e else 0)‖ ≤ ‖e‖ := by split_ifs <;> simp
    have h1 : ‖c j - if j = k then e else 0‖ ≤ M * ‖d j‖ + ‖e‖ :=
      (norm_sub_le _ _).trans (add_le_add (hc j) h2)
    have he : 0 ≤ ‖e‖ := norm_nonneg e
    have hB := hdB j
    have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) h40).trans hB
    calc ‖c j - if j = k then e else 0‖ * (1 / 4) ^ j
        ≤ (M * ‖d j‖ + ‖e‖) * (1 / 4) ^ j := by gcongr
      _ ≤ M * B + ‖e‖ := by nlinarith [mul_le_mul_of_nonneg_left hB hM]
      _ ≤ (M * B + ‖e‖) * (j + 1) := by nlinarith [mul_nonneg hM hB0]) (fun r hr => by
      have hr4 : |r * (1 / 4)| < 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith [abs_nonneg r]
      have h1 := key (r * (1 / 4)) hr4
      have h2 : HasSum (fun j => ((r * (1 / 4) : ℝ) : ℂ) ^ j * (if j = k then e else 0))
          (((r * (1 / 4) : ℝ) : ℂ) ^ k * e) := by
        have := hasSum_ite_eq k (((r * (1 / 4) : ℝ) : ℂ) ^ k * e)
        convert this using 1
        funext j; split_ifs with h <;> simp [h]
      have := h1.sub h2
      rw [sub_self] at this
      refine this.congr_fun fun j => ?_
      simp only [hbdef]; push_cast; ring) j
  have h4 : ((1 / 4 : ℝ) : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hbdef, mul_eq_zero, h4, or_false, sub_eq_zero] at hb
  exact hb

/-- The ultraspherical polynomial `C_j^{(λ)}` as a complex polynomial, by its recurrence. -/
def gegenbauerPoly (lam : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.C (2 * lam) * Polynomial.X
  | n + 2 => Polynomial.C (1 / (n + 2 : ℂ)) *
      (Polynomial.C (2 * (n + lam + 1)) * Polynomial.X * gegenbauerPoly lam (n + 1) -
        Polynomial.C (n + 2 * lam) * gegenbauerPoly lam n)

/-- `gegenbauerPoly` evaluates to the ultraspherical polynomial. -/
theorem eval_gegenbauerPoly {lam : ℂ} (hlam : -1 / 2 < lam.re) (n : ℕ) (x : ℂ) :
    (gegenbauerPoly lam n).eval x = ultrasphericalPolynomial lam n x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [gegenbauerPoly, ultrasphericalPolynomial_zero]
    | 1, _ => simp [gegenbauerPoly, ultrasphericalPolynomial_one_eq hlam]
    | n + 2, ih =>
      have h := ultrasphericalPolynomial_recurrence hlam n x
      have h2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
      simp only [gegenbauerPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, ih n (by omega), ih (n + 1) (by omega)]
      rw [← h]
      field_simp

/-- `gegenbauerPoly lam n` has degree at most `n`. -/
theorem natDegree_gegenbauerPoly_le (lam : ℂ) (n : ℕ) :
    (gegenbauerPoly lam n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [gegenbauerPoly]
    | 1, _ =>
      simp only [gegenbauerPoly]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    | n + 2, ih =>
      simp only [gegenbauerPoly]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ ?_))
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have := ih (n + 1) (by omega)
        have h1 := (Polynomial.natDegree_C_mul_le (2 * ((n : ℂ) + lam + 1)) Polynomial.X).trans
          Polynomial.natDegree_X_le
        omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans ((ih n (by omega)).trans (by omega))

/-- For `λ > 0` the leading coefficient of `gegenbauerPoly λ n` is nonzero. -/
theorem coeff_gegenbauerPoly_ne_zero {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerPoly lam n).coeff n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [gegenbauerPoly]
    | 1, _ =>
      simp [gegenbauerPoly]; exact_mod_cast hlam.ne'
    | n + 2, ih =>
      have hlow : (gegenbauerPoly lam n).coeff (n + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_gegenbauerPoly_le _ n).trans_lt (by omega))
      simp only [gegenbauerPoly, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hlow, mul_zero,
        sub_zero, mul_assoc, Polynomial.coeff_X_mul]
      have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
      have h3 : (n : ℂ) + lam + 1 ≠ 0 := by
        have : (0 : ℝ) < n + lam + 1 := by positivity
        exact_mod_cast this.ne'
      simpa [h2, h3] using ih (n + 1) (by omega)

/-- For `λ > 0`, `gegenbauerPoly λ n` has degree exactly `n`. -/
theorem natDegree_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauerPoly lam n).natDegree = n :=
  le_antisymm (natDegree_gegenbauerPoly_le _ n)
    (Polynomial.le_natDegree_of_ne_zero (coeff_gegenbauerPoly_ne_zero hlam n))

/-- On `[-1, 1]` the Gegenbauer polynomial of parameter `(n-2)/2` is bounded by its value
at `1` (DLMF 18.14.4). -/
theorem norm_ultrasphericalPolynomial_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j t‖ ≤
      ‖ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j 1‖ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n : ℂ) - 2) / 2 = (((n - 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  have h := ultrasphericalPolynomial_bound_at_one (lam := (n - 2) / 2) (by linarith) ht j
  rw [hcast, ultrasphericalPolynomial_at_one]
  refine h.trans ?_
  rw [norm_div, Complex.norm_natCast]
  gcongr
  exact Complex.re_le_norm _

/-- The kernel coefficients `(j+λ)/λ C_j^{(λ)}(1)` grow at most geometrically. -/
theorem exists_kernelCoeff_bound {n : ℕ} (hn : 3 ≤ n) : ∃ B : ℝ, ∀ j : ℕ,
    ‖((j + ((n : ℂ) - 2) / 2) / (((n : ℂ) - 2) / 2)) *
      ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j 1‖ * (3 / 4) ^ j ≤ B := by
  have h := (kernel_hasSum hn (t := 1) (by norm_num) (r := 3 / 4)
    (by rw [abs_of_pos (by norm_num)]; norm_num)).summable
  have ht := h.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨B, fun j => ?_⟩
  have := hB ⟨j, rfl⟩
  simpa [norm_mul, norm_pow] using this

/-- **Reproducing property of zonal Gegenbauer kernels** in `ℝⁿ`, `n ≥ 3`, with
`λ = (n-2)/2`: for a harmonic homogeneous `S` of degree `k`,
`(j+λ)/λ ∫ C_j^{(λ)}(ξ·y) S(y) dσ(y) = |S^{n-1}| δ_{jk} S(ξ)`. -/
theorem reproduce {n : ℕ} (hn : 3 ≤ n) {k : ℕ} {S : MvPolynomial (Fin n) ℝ}
    (hS : IsHarmonicHomogeneous k S) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (j : ℕ) :
    ((j + ((n : ℂ) - 2) / 2) / (((n : ℂ) - 2) / 2)) *
      (∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j (∑ i, ξ.val i * y.val i : ℝ) *
          (eval (fun i => y.val i) S : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      if j = k then ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ : ℂ) *
        (eval (fun i => ξ.val i) S : ℂ) else 0 := by
  set lam : ℂ := ((n : ℂ) - 2) / 2 with hlam
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  set ev : EuclideanSpace ℝ (Fin n) → ℝ := fun z => eval (fun i => z i) S
  set t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y => ∑ i, ξ.val i * y.val i
    with htdef
  set w : ℕ → ℂ := fun j => (j + lam) / lam with hw
  set d : ℕ → ℂ := fun j => w j * ultrasphericalPolynomial lam j 1 with hd
  have ht : ∀ y, |t y| ≤ 1 := fun y => by
    simp only [htdef]
    rw [zonal_inner]
    have := abs_real_inner_le_norm ξ.val y.val
    rwa [norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere y, mul_one] at this
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  set G : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ :=
    fun j y => ultrasphericalPolynomial lam j (t y) * (ev y : ℂ) with hGdef
  have hev_cont : Continuous ev := (zonal_contDiff S).continuous
  have ht_cont : Continuous t := by
    simp only [htdef]; fun_prop
  have hL (j : ℕ) : Continuous fun x : ℝ => ultrasphericalPolynomial lam j x := by
    have hl : -1 / 2 < lam.re := by
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      simp [hlam]; linarith
    simp_rw [← eval_gegenbauerPoly hl]
    exact (Polynomial.continuous _).comp continuous_ofReal
  have hG_cont : ∀ j, Continuous (G j) := fun j =>
    ((hL j).comp ht_cont).mul (continuous_ofReal.comp (hev_cont.comp continuous_subtype_val))
  have hG_int : ∀ j, Integrable (G j) σ := fun j =>
    (hG_cont j).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨M, hM⟩ :=
    (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).exists_bound_of_continuousOn
    (f := fun y => (ev y : ℂ))
    (continuous_ofReal.comp (hev_cont.comp continuous_subtype_val)).continuousOn
  have hGb : ∀ j y, ‖G j y‖ ≤ ‖ultrasphericalPolynomial lam j 1‖ * M := by
    intro j y
    rw [norm_mul]
    gcongr
    · exact norm_ultrasphericalPolynomial_le hn j (ht y)
    · exact hM y (mem_univ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨EuclideanSpace.single ⟨0, hn1⟩ 1, by simp⟩
    (mem_univ _))
  set A := σ.real univ
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hGi : ∀ j, ∫ y, ‖G j y‖ ∂σ ≤ ‖ultrasphericalPolynomial lam j 1‖ * M * A := by
    intro j
    calc ∫ y, ‖G j y‖ ∂σ ≤ ∫ _y, ‖ultrasphericalPolynomial lam j 1‖ * M ∂σ :=
          integral_mono (hG_int j).norm (integrable_const _) (hGb j)
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  set c : ℕ → ℂ := fun j => w j * ∫ y, G j y ∂σ with hcdef
  have hc : ∀ j, ‖c j‖ ≤ (M * A) * ‖d j‖ := by
    intro j
    simp only [hcdef, hd, norm_mul]
    have := (norm_integral_le_integral_norm _).trans (hGi j)
    calc ‖w j‖ * ‖∫ y, G j y ∂σ‖ ≤ ‖w j‖ * (‖ultrasphericalPolynomial lam j 1‖ * M * A) := by
          gcongr
      _ = _ := by ring
  obtain ⟨B, hB⟩ := exists_kernelCoeff_bound hn
  have hB' : ∀ j, ‖d j‖ * (3 / 4) ^ j ≤ B := hB
  -- the generating identity for small `r`
  have key : ∀ r : ℝ, |r| < 1 / 2 →
      HasSum (fun j => (r : ℂ) ^ j * c j) ((r : ℂ) ^ k * (A * ev ξ)) := by
    intro r hr
    have hr1 : |r| < 1 := by linarith
    set F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ :=
      fun j y => (w j * (r : ℂ) ^ j) * G j y with hF
    have hF_int : ∀ j, Integrable (F j) σ := fun j => (hG_int j).const_mul _
    have hF_norm : ∀ j, ∫ y, ‖F j y‖ ∂σ ≤ B * (M * A) * ((4 / 3) * |r|) ^ j := by
      intro j
      have h1 : ∀ y, ‖F j y‖ = (‖w j‖ * |r| ^ j) * ‖G j y‖ := by
        intro y
        simp only [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [h1]
      rw [integral_const_mul]
      have h2 := hGi j
      have h3 : ‖d j‖ * (3 / 4) ^ j ≤ B := hB' j
      have h34 : (0 : ℝ) < (3 / 4) ^ j := by positivity
      have hdj : ‖d j‖ ≤ B * (4 / 3) ^ j := by
        rw [show (4 / 3 : ℝ) ^ j = ((3 / 4) ^ j)⁻¹ by rw [← inv_pow]; norm_num]
        rw [le_mul_inv_iff₀ h34]; exact h3
      have hdj' : ‖w j‖ * ‖ultrasphericalPolynomial lam j 1‖ = ‖d j‖ := by
        simp only [hd, norm_mul]
      calc ‖w j‖ * |r| ^ j * ∫ y, ‖G j y‖ ∂σ
          ≤ ‖w j‖ * |r| ^ j * (‖ultrasphericalPolynomial lam j 1‖ * M * A) := by gcongr
        _ = ‖d j‖ * (M * A) * |r| ^ j := by rw [← hdj']; ring
        _ ≤ B * (4 / 3) ^ j * (M * A) * |r| ^ j := by gcongr
        _ = B * (M * A) * ((4 / 3) * |r|) ^ j := by rw [mul_pow]; ring
    have hρ : (4 / 3) * |r| < 1 := by linarith
    have hsumm : Summable fun j : ℕ => B * (M * A) * ((4 / 3) * |r|) ^ j :=
      (summable_geometric_of_lt_one (by positivity) hρ).mul_left _
    have hF_sum : Summable fun j => ∫ y, ‖F j y‖ ∂σ :=
      Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) hF_norm hsumm
    have hI := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hpt : ∀ y, ∑' j, F j y =
        (((1 - r ^ 2) / (1 - 2 * r * t y + r ^ 2) ^ ((n : ℝ) / 2) * ev y : ℝ) : ℂ) := by
      intro y
      have h := (kernel_hasSum hn (ht y) hr1).mul_right (ev y : ℂ)
      rw [Complex.ofReal_mul, ← h.tsum_eq]
      congr 1; funext j
      simp only [hF, hGdef, hw]; ring
    simp_rw [hpt] at hI
    rw [integral_complex_ofReal] at hI
    have hker : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (1 - r ^ 2) / (1 - 2 * r * t y + r ^ 2) ^ ((n : ℝ) / 2) * ev y =
          A * (TauCeti.ballPoissonKernel n (r • ξ.val) y.val * ev y) := by
      intro y
      rw [kernel_eq hn1 ξ y hr1, mul_assoc]
    simp_rw [hker] at hI
    rw [integral_const_mul, ← TauCeti.ballPoissonIntegral_def] at hI
    have hrx : ‖r • ξ.val‖ < 1 := by
      rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs]; exact hr1
    have hpo := zonal_poisson (f := ev) (by omega)
      (zonal_harmonicOnNhd hS.2 _) hev_cont.continuousOn hrx
    rw [hpo] at hI
    have hsm : ev (r • ξ.val) = r ^ k * ev ξ :=
      hS.1.eval₂_const_mul (RingHom.id ℝ) (fun j => ξ.val j) r
    rw [hsm] at hI
    convert hI using 1
    · funext j
      simp only [hF, hcdef]
      rw [integral_const_mul]; ring
    · push_cast; ring
  have hdB : ∀ j, ‖d j‖ * (1 / 4) ^ j ≤ B := fun j =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      (norm_nonneg _)).trans (hB' j)
  have := coeff_eq_ite (mul_nonneg hM0 hA0) hc hdB (A * ev ξ) k key j
  exact this

/-- The normalization identity linking the Funk–Hecke constant, the Gegenbauer norm
(DLMF 18.3.T1) and the kernel weight `(k+λ)/λ` to the sphere area `2π^{n/2}/Γ(n/2)`. -/
theorem funkHecke_const {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
        (Complex.Gamma (((n : ℂ) - 1) / 2) *
          ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1)) *
      ((2 : ℂ) ^ (1 - 2 * (((n - 2) / 2 : ℝ) : ℂ)) * Real.pi *
          Complex.Gamma (k + 2 * (((n - 2) / 2 : ℝ) : ℂ)) /
        ((k + (((n - 2) / 2 : ℝ) : ℂ)) * Complex.Gamma (((n - 2) / 2 : ℝ) : ℂ) ^ 2 *
          k.factorial)) *
      ((k + ((n : ℂ) - 2) / 2) / (((n : ℂ) - 2) / 2)) =
    ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) : ℝ) : ℂ) := by
  have hcast : (((n - 2) / 2 : ℝ) : ℂ) = ((n : ℂ) - 2) / 2 := by push_cast; ring
  rw [hcast]
  set l : ℂ := ((n : ℂ) - 2) / 2 with hl
  have hlre : 0 < l.re := by simp [hl]; linarith
  have hl0 : l ≠ 0 := fun h => by simp [h] at hlre
  have h2lre : 0 < (2 * l).re := by simp; linarith
  have hn1 : ((n : ℂ) - 1) / 2 = l + 1 / 2 := by rw [hl]; ring
  have hn2 : ((n : ℂ) / 2) = l + 1 := by rw [hl]; ring
  have hR : ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) ^ (l + 1) / Complex.Gamma (l + 1) := by
    rw [← hn2]
    push_cast
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
    push_cast; rfl
  rw [hR, hn1, ultrasphericalPolynomial_at_one, add_comm (k : ℂ) (2 * l),
    DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma h2lre, Complex.Gamma_add_one l hl0]
  have hdup := Complex.Gamma_mul_Gamma_add_half l
  set s : ℂ := ((√π : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hπ : (Real.pi : ℂ) = s * s := by
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hpow : (Real.pi : ℂ) ^ (l + 1) = (Real.pi : ℂ) ^ (l + 1 / 2) * s := by
    have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [show l + 1 = (l + 1 / 2) + 1 / 2 by ring, Complex.cpow_add _ _ hπ0, hs,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; rfl
  have he0 : (2 : ℂ) ^ (1 - 2 * l) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have hG2 : Complex.Gamma (2 * l) =
      Complex.Gamma l * Complex.Gamma (l + 1 / 2) / ((2 : ℂ) ^ (1 - 2 * l) * s) := by
    rw [hdup]; field_simp
  have hGl : Complex.Gamma l ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hlre
  have hGh : Complex.Gamma (l + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hP : DLMF.Hypergeometric.pochhammer (2 * l) k ≠ 0 := by
    have h := DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma h2lre k
    intro h0
    rw [h0, zero_mul] at h
    exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith) h
  have hkl : (k : ℂ) + l ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hlre]
  have hpow0 : (Real.pi : ℂ) ^ (l + 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [hG2, hpow, hπ]
  set g := Complex.Gamma (l + 1 / 2)
  set p := (Real.pi : ℂ) ^ (l + 1 / 2)
  set q := DLMF.Hypergeometric.pochhammer (2 * l) k
  field_simp

/-- Induction principle: a property of complex polynomials that is additive and holds for all
multiples of the Gegenbauer polynomials `C_j^{(λ)}`, `λ > 0`, holds for all polynomials. -/
theorem gegenbauer_induction {lam : ℝ} (hlam : 0 < lam) (Φ : Polynomial ℂ → Prop)
    (hadd : ∀ p q, Φ p → Φ q → Φ (p + q))
    (hbase : ∀ (a : ℂ) (j : ℕ), Φ (Polynomial.C a * gegenbauerPoly lam j))
    (Q : Polynomial ℂ) : Φ Q := by
  induction h : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    set L := gegenbauerPoly lam d
    have hLd : L.natDegree = d := natDegree_gegenbauerPoly hlam d
    have hL0 : L.coeff d ≠ 0 := coeff_gegenbauerPoly_ne_zero hlam d
    set c := Q.coeff d / L.coeff d
    have hR : (Q - Polynomial.C c * L).coeff d = 0 := by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, c, div_mul_cancel₀ _ hL0, sub_self]
    have hle : (Q - Polynomial.C c * L).natDegree ≤ d := (Polynomial.natDegree_sub_le_of_le h.le
      ((Polynomial.natDegree_C_mul_le c L).trans hLd.le)).trans (max_self d).le
    rw [show Q = Polynomial.C c * L + (Q - Polynomial.C c * L) by ring]
    refine hadd _ _ (hbase c d) ?_
    by_cases hR0 : Q - Polynomial.C c * L = 0
    · rw [hR0]; simpa using hbase 0 0
    exact ih _ (lt_of_le_of_ne hle fun he => hR0 (Polynomial.leadingCoeff_eq_zero.mp
      (by rw [Polynomial.leadingCoeff, he, hR]))) _ rfl

/-- The Gegenbauer orthogonality relation (DLMF 18.3.T1) for `λ = (n-2)/2`, with the real
weight `(1 - t²)^{(n-3)/2}`. -/
theorem ultraspherical_orthogonality_dim {n : ℕ} (hn : 3 ≤ n) (j k : ℕ) :
    ∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial (((n : ℂ) - 2) / 2) j t *
      ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k t *
        ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ) =
      if j = k then (2 : ℂ) ^ (1 - 2 * (((n - 2) / 2 : ℝ) : ℂ)) * Real.pi *
          Complex.Gamma (k + 2 * (((n - 2) / 2 : ℝ) : ℂ)) /
        ((k + (((n - 2) / 2 : ℝ) : ℂ)) * Complex.Gamma (((n - 2) / 2 : ℝ) : ℂ) ^ 2 *
          k.factorial) else 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := ultrasphericalPolynomial_orthogonality (lam := (n - 2) / 2) (by linarith) j k
  rw [← h]
  have hcast : (((n - 2) / 2 : ℝ) : ℂ) = ((n : ℂ) - 2) / 2 := by push_cast; ring
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [hcast]
  congr 1
  rw [Complex.ofReal_cpow hx2]
  push_cast
  congr 1
  ring

/-- Complex Weierstrass approximation on `[-1,1]`: a continuous `f : ℝ → ℂ` is within `2ε` of a
complex polynomial, uniformly on `[-1,1]`. -/
theorem exists_poly_near {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Polynomial ℂ, ∀ s ∈ Icc (-1 : ℝ) 1, ‖f s - Q.eval (s : ℂ)‖ ≤ 2 * ε := by
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun s => (f s).re)
    (Complex.continuous_re.comp_continuousOn hf) ε hε
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun s => (f s).im)
    (Complex.continuous_im.comp_continuousOn hf) ε hε
  set Q : Polynomial ℂ := p₁.map Complex.ofRealHom +
    Polynomial.C Complex.I * p₂.map Complex.ofRealHom with hQ
  have hQe : ∀ s : ℝ,
      Q.eval (s : ℂ) = ((p₁.eval s : ℝ) : ℂ) + Complex.I * ((p₂.eval s : ℝ) : ℂ) := by
    intro s
    simp only [hQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map]
    rw [show (s : ℂ) = Complex.ofRealHom s from rfl, Polynomial.eval₂_at_apply,
      Polynomial.eval₂_at_apply]
    rfl
  refine ⟨Q, fun s hs => ?_⟩
  rw [hQe s]
  have hre := hp₁ s hs
  have him := hp₂ s hs
  have hfs : f s = ((f s).re : ℂ) + Complex.I * ((f s).im : ℂ) := by
    rw [mul_comm]; exact (Complex.re_add_im (f s)).symm
  rw [hfs]
  have : ((f s).re : ℂ) + Complex.I * ((f s).im : ℂ) -
      (((p₁.eval s : ℝ) : ℂ) + Complex.I * ((p₂.eval s : ℝ) : ℂ)) =
      (((f s).re - p₁.eval s : ℝ) : ℂ) + Complex.I * (((f s).im - p₂.eval s : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm (f s).im]
  linarith

/-- A complex number with `‖a‖ ≤ ε C` for every `ε > 0` is zero. -/
theorem eq_zero_of_norm_le_mul {a : ℂ} (C : ℝ) (h : ∀ ε : ℝ, 0 < ε → ‖a‖ ≤ ε * C) :
    a = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
  calc ‖a‖ ≤ δ / (|C| + 1) * C := h _ (by positivity)
    _ ≤ δ / (|C| + 1) * (|C| + 1) := by gcongr; linarith [le_abs_self C]
    _ = 0 + δ := by field_simp; ring

end ZonalDimension

open ZonalDimension in
/-- Funk–Hecke in arbitrary dimension, for the actual surface measure of the sphere.
Andrews–Askey–Roy, *Special Functions*, Theorem 9.7.1, p. 460.
-/
theorem funk_hecke_dimension {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (P : MvPolynomial (Fin n) ℝ) (hP : IsHarmonicHomogeneous k P)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (∑ i, x.val i * y.val i) * (eval (fun i => y.val i) P : ℂ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      (2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
        (Complex.Gamma (((n : ℂ) - 1) / 2) *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1)) *
        (∫ t : ℝ in (-1 : ℝ)..1, f t *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k t *
          ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ)) *
        (eval (fun i => x.val i) P : ℂ) := by
  set lam : ℂ := ((n : ℂ) - 2) / 2 with hlam
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hl : -1 / 2 < lam.re := by simp [hlam]; linarith
  set K : ℂ := 2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
    (Complex.Gamma (((n : ℂ) - 1) / 2) * ultrasphericalPolynomial lam k 1) with hK
  set wt : ℝ → ℂ := fun s => (((1 - s ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ) : ℂ) with hwt
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere with hσ
  set ev : EuclideanSpace ℝ (Fin n) → ℝ := fun z => eval (fun i => z i) P
  set t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y => ∑ i, x.val i * y.val i
    with htdef
  have ht : ∀ y, t y ∈ Icc (-1 : ℝ) 1 := fun y => by
    refine abs_le.mp ?_
    simp only [htdef]
    rw [zonal_inner]
    have := abs_real_inner_le_norm x.val y.val
    rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at this
  have hev_cont : Continuous ev := (zonal_contDiff P).continuous
  have ht_cont : Continuous t := by simp only [htdef]; fun_prop
  have hevc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => (ev y : ℂ) :=
    continuous_ofReal.comp (hev_cont.comp continuous_subtype_val)
  have hL (j : ℕ) : Continuous fun s : ℝ => ultrasphericalPolynomial lam j s := by
    simp_rw [← eval_gegenbauerPoly hl]
    exact (Polynomial.continuous _).comp continuous_ofReal
  have hwc : Continuous wt := continuous_ofReal.comp
    ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub (continuous_pow 2)))
  have hwb : ∀ s ∈ Icc (-1 : ℝ) 1, ‖wt s‖ ≤ 1 := by
    intro s hs
    have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith
    simp only [hwt, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 h1 (by linarith)
  obtain ⟨M, hM⟩ :=
    (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).exists_bound_of_continuousOn
    (f := fun y => (ev y : ℂ)) hevc.continuousOn
  set D : (ℝ → ℂ) → ℂ := fun g => (∫ y, g (t y) * (ev y : ℂ) ∂σ) -
    K * (∫ s : ℝ in (-1 : ℝ)..1, g s * ultrasphericalPolynomial lam k s * wt s) * (ev x : ℂ)
    with hD
  have hint1 : ∀ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) →
      Integrable (fun y => g (t y) * (ev y : ℂ)) σ := by
    intro g hg
    have : Continuous fun y => g (t y) * (ev y : ℂ) :=
      (hg.comp_continuous ht_cont ht).mul hevc
    exact this.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : ∀ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) →
      IntervalIntegrable (fun s => g s * ultrasphericalPolynomial lam k s * wt s) volume
        (-1) 1 := by
    intro g hg
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    exact (hg.mul (hL k).continuousOn).mul hwc.continuousOn
  have hDsub : ∀ g₁ g₂ : ℝ → ℂ, ContinuousOn g₁ (Icc (-1) 1) → ContinuousOn g₂ (Icc (-1) 1) →
      D (fun s => g₁ s - g₂ s) = D g₁ - D g₂ := by
    intro g₁ g₂ h₁ h₂
    simp only [hD, sub_mul]
    rw [integral_sub (hint1 g₁ h₁) (hint1 g₂ h₂),
      intervalIntegral.integral_sub (hint2 g₁ h₁) (hint2 g₂ h₂)]
    ring
  have hDadd : ∀ g₁ g₂ : ℝ → ℂ, ContinuousOn g₁ (Icc (-1) 1) → ContinuousOn g₂ (Icc (-1) 1) →
      D (fun s => g₁ s + g₂ s) = D g₁ + D g₂ := by
    intro g₁ g₂ h₁ h₂
    simp only [hD, add_mul]
    rw [integral_add (hint1 g₁ h₁) (hint1 g₂ h₂),
      intervalIntegral.integral_add (hint2 g₁ h₁) (hint2 g₂ h₂)]
    ring
  set c1 := ‖ultrasphericalPolynomial lam k 1‖ with hc1
  have hDbound : ∀ g : ℝ → ℂ, ∀ ε : ℝ, (∀ s ∈ Icc (-1 : ℝ) 1, ‖g s‖ ≤ ε) →
      ‖D g‖ ≤ ε * M * σ.real univ + ‖K‖ * (ε * c1 * 2) * ‖(ev x : ℂ)‖ := by
    intro g ε hg
    simp only [hD]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => ?_)).trans
        (le_of_eq rfl)
      rw [norm_mul]
      exact mul_le_mul (hg _ (ht y)) (hM y (mem_univ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hg _ (ht y)))
    · rw [norm_mul, norm_mul]
      gcongr
      have hb : ∀ s ∈ Set.uIoc (-1 : ℝ) 1,
          ‖g s * ultrasphericalPolynomial lam k s * wt s‖ ≤ ε * c1 := by
        intro s hs
        rw [uIoc_of_le (by norm_num)] at hs
        have hs' : s ∈ Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        rw [norm_mul, norm_mul]
        have ha := hg s hs'
        have hb := norm_ultrasphericalPolynomial_le hn k (abs_le.mpr hs')
        have hε : 0 ≤ ε := (norm_nonneg _).trans ha
        calc ‖g s‖ * ‖ultrasphericalPolynomial lam k s‖ * ‖wt s‖ ≤ ε * c1 * 1 :=
              mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hε) (hwb s hs') (norm_nonneg _)
                (mul_nonneg hε (norm_nonneg _))
          _ = ε * c1 := mul_one _
      have := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at this
      exact this
  -- `D` vanishes on polynomials
  have hDpoly : ∀ Q : Polynomial ℂ, D (fun s => Q.eval (s : ℂ)) = 0 := by
    intro Q
    refine gegenbauer_induction (lam := (n - 2) / 2) (by linarith)
      (fun Q => D (fun s => Q.eval (s : ℂ)) = 0) ?_ ?_ Q
    · intro p q hp hq
      simp only [Polynomial.eval_add]
      rw [hDadd (fun s : ℝ => p.eval (s : ℂ)) (fun s : ℝ => q.eval (s : ℂ))
        ((Polynomial.continuous p).comp continuous_ofReal).continuousOn
        ((Polynomial.continuous q).comp continuous_ofReal).continuousOn, hp, hq, add_zero]
    · intro a j
      have hcast : (((n - 2) / 2 : ℝ) : ℂ) = lam := by rw [hlam]; push_cast; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hcast, eval_gegenbauerPoly hl]
      have hrep := reproduce hn hP x j
      have horth := ultraspherical_orthogonality_dim hn j k
      have hconst := funkHecke_const hn k
      rw [← toSphere_real_univ_euclidean hn1] at hconst
      simp only [hD]
      simp_rw [mul_assoc a]
      rw [integral_const_mul, intervalIntegral.integral_const_mul]
      rw [horth]
      have hlam0 : lam ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [hlam] at this; linarith
      have hj : ((j : ℂ) + lam) / lam ≠ 0 := by
        refine div_ne_zero ?_ hlam0
        intro h0; have := congrArg Complex.re h0; simp [hlam] at this; linarith
      split_ifs at hrep ⊢ with hjk
      · subst hjk
        have hI : (∫ y, ultrasphericalPolynomial lam j (t y) * (ev y : ℂ) ∂σ) =
            (σ.real univ : ℂ) * (ev x : ℂ) / (((j : ℂ) + lam) / lam) := by
          rw [eq_div_iff hj, mul_comm]; exact hrep
        rw [← hlam] at hconst
        rw [← hK, ← hσ] at hconst
        rw [hI, ← hconst, mul_div_right_comm, mul_div_cancel_right₀ _ hj]
        ring
      · have hI : (∫ y, ultrasphericalPolynomial lam j (t y) * (ev y : ℂ) ∂σ) = 0 := by
          rcases mul_eq_zero.mp hrep with h | h
          · exact absurd h hj
          · exact h
        rw [hI]; ring
  -- approximation
  have hKε : ∀ ε : ℝ, 0 < ε →
      ‖D f‖ ≤ ε * (2 * M * σ.real univ + ‖K‖ * (4 * c1) * ‖(ev x : ℂ)‖) := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := exists_poly_near hf ε hε
    have hQc : ContinuousOn (fun s : ℝ => Q.eval (s : ℂ)) (Icc (-1) 1) :=
      ((Polynomial.continuous Q).comp continuous_ofReal).continuousOn
    have hfQ := hDsub f (fun s => Q.eval (s : ℂ)) hf hQc
    rw [hDpoly Q, sub_zero] at hfQ
    rw [← hfQ]
    refine (hDbound (fun s => f s - Q.eval (s : ℂ)) (2 * ε) hQ).trans (le_of_eq ?_)
    ring
  have hD0 : D f = 0 := eq_zero_of_norm_le_mul _ hKε
  simp only [hD, sub_eq_zero] at hD0
  exact hD0

namespace ZonalDimension

/-- The Pochhammer symbol at a positive integer is a binomial coefficient:
`(m)_k = k! \binom{m+k-1}{k}`. -/
theorem pochhammer_natCast_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    DLMF.Hypergeometric.pochhammer (m : ℂ) k = k.factorial * ((m + k - 1).choose k : ℕ) := by
  induction k with
  | zero => simp [DLMF.Hypergeometric.pochhammer_zero]
  | succ k ih =>
    rw [DLMF.Hypergeometric.pochhammer_succ, ih]
    have h := Nat.add_one_mul_choose_eq (m + k - 1) k
    rw [show m + k - 1 + 1 = m + (k + 1) - 1 by omega] at h
    have h' : ((m + (k + 1) - 1 : ℕ) : ℂ) * ((m + k - 1).choose k : ℕ) =
        ((m + (k + 1) - 1).choose (k + 1) : ℕ) * (k + 1) := by exact_mod_cast h
    have hc : ((m + (k + 1) - 1 : ℕ) : ℂ) = m + k := by
      rw [show m + (k + 1) - 1 = m + k by omega]; push_cast; ring
    rw [hc] at h'
    push_cast [Nat.factorial_succ]
    linear_combination (k.factorial : ℂ) * h'

/-- The dimension of the harmonic homogeneous polynomials of degree `k` in `n ≥ 3` variables
is `(k+λ)/λ C_k^{(λ)}(1)` with `λ = (n-2)/2`. -/
theorem harmonicHomogeneousDim_eq {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (harmonicHomogeneousDim n k : ℂ) = ((k + ((n : ℂ) - 2) / 2) / (((n : ℂ) - 2) / 2)) *
      ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hl : (((m + 2 : ℕ) : ℂ) - 2) / 2 = (m : ℂ) / 2 := by push_cast; ring
  rw [ultrasphericalPolynomial_at_one, hl, show 2 * ((m : ℂ) / 2) = m by ring,
    pochhammer_natCast_eq hm, harmonicHomogeneousDim_def]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rcases k with _ | _ | j
  · simp; field_simp
  · simp only [show ¬ (2 ≤ 0 + 1) by omega, ite_false, Nat.sub_zero]
    rw [show m + 2 + (0 + 1) - 1 = m + 2 by omega, show m + (0 + 1) - 1 = m by omega]
    simp only [Nat.choose_one_right, zero_add]
    push_cast
    field_simp
    ring
  · simp only [show 2 ≤ j + 1 + 1 by omega, ite_true]
    set a := m + j + 1
    rw [show m + 2 + (j + 1 + 1) - 1 = a + 2 by omega, show m + 2 + (j + 1 + 1) - 3 = a by omega,
      show j + 1 + 1 - 2 = j by omega, show m + (j + 1 + 1) - 1 = a by omega]
    have hp1 : (a + 2).choose (j + 2) = (a + 1).choose (j + 1) + (a + 1).choose (j + 2) :=
      Nat.choose_succ_succ' (a + 1) (j + 1)
    have hp2 : (a + 1).choose (j + 1) = a.choose j + a.choose (j + 1) :=
      Nat.choose_succ_succ' a j
    have hp3 : (a + 1).choose (j + 2) = a.choose (j + 1) + a.choose (j + 2) :=
      Nat.choose_succ_succ' a (j + 1)
    have hr : a.choose (j + 2) * (j + 2) = a.choose (j + 1) * m := by
      have := Nat.choose_succ_right_eq a (j + 1)
      rwa [show a - (j + 1) = m by omega] at this
    have hN : (a + 2).choose (j + 2) - a.choose j = 2 * a.choose (j + 1) + a.choose (j + 2) := by
      omega
    rw [hN]
    have hr' : (a.choose (j + 2) : ℂ) * (j + 2) = (a.choose (j + 1) : ℂ) * m := by
      exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-2 : ℂ) * hr'

/-- On the real line the Gegenbauer polynomials of real parameter are real. -/
theorem exists_eval_gegenbauerPoly_eq_ofReal (lam : ℝ) (k : ℕ) (s : ℝ) :
    ∃ r : ℝ, (gegenbauerPoly lam k).eval (s : ℂ) = r := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ⟨1, by simp [gegenbauerPoly]⟩
    | 1, _ => exact ⟨2 * lam * s, by simp [gegenbauerPoly]⟩
    | k + 2, ih =>
      obtain ⟨r₁, h₁⟩ := ih (k + 1) (by omega)
      obtain ⟨r₀, h₀⟩ := ih k (by omega)
      refine ⟨1 / (k + 2) * (2 * (k + lam + 1) * s * r₁ - (k + 2 * lam) * r₀), ?_⟩
      simp only [gegenbauerPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, h₁, h₀]
      push_cast
      ring

/-- The Gegenbauer polynomial of parameter `(n-2)/2` is real on the real line. -/
theorem ofReal_re_ultrasphericalPolynomial {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (s : ℝ) :
    (((ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k s).re : ℝ) : ℂ) =
      ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k s := by
  have hcast : ((n : ℂ) - 2) / 2 = (((n - 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hl : -1 / 2 < ((((n - 2) / 2 : ℝ) : ℂ)).re := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp; linarith
  obtain ⟨r, hr⟩ := exists_eval_gegenbauerPoly_eq_ofReal ((n - 2) / 2) k s
  rw [hcast, ← eval_gegenbauerPoly hl, hr, Complex.ofReal_re]

/-- `C_k^{((n-2)/2)}(1) ≠ 0` for `n ≥ 3`. -/
theorem ultrasphericalPolynomial_one_ne_zero {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1 ≠ 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ultrasphericalPolynomial_at_one]
  refine div_ne_zero ?_ (by exact_mod_cast k.factorial_ne_zero)
  have h2l : 0 < (2 * (((n : ℂ) - 2) / 2)).re := by simp; linarith
  have h := DLMF.Hypergeometric.Gamma_add_nat_eq_pochhammer_mul_Gamma h2l k
  intro h0
  rw [h0, zero_mul] at h
  exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith) h

/-- A coordinate vector with unit sum of squares, as a point of the unit sphere. -/
theorem toLp_mem_sphere {n : ℕ} {v : Fin n → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, hv, Real.sqrt_one]

/-- The Funk–Hecke inputs of the addition theorem in real form, with `ν = (k+λ)/λ`,
`λ = (n-2)/2`, `p = C_k^{(λ)}` on the real line and `A = |S^{n-1}|`:
`∫ p(ξ·y) S(y) dσ(y) = (A/ν) S(ξ)` and `∫ p(ξ·y)² dσ(y) = (A/ν) p(1)`. -/
theorem addition_inputs {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∀ S : MvPolynomial (Fin n) ℝ, IsHarmonicHomogeneous k S →
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (∑ i, ξ.val i * y.val i : ℝ)).re *
          eval (fun i => y.val i) S ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ /
          ((k + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2)) * eval (fun i => ξ.val i) S) ∧
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (∑ i, ξ.val i * y.val i : ℝ)).re *
        (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (∑ i, ξ.val i * y.val i : ℝ)).re
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ /
          ((k + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2)) *
          (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1).re := by
  set lam : ℂ := ((n : ℂ) - 2) / 2 with hlam
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere with hσ
  set A := σ.real univ with hA
  set νr : ℝ := (k + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2) with hνr
  have hν : (νr : ℂ) = ((k : ℂ) + lam) / lam := by rw [hνr, hlam]; push_cast; ring
  have hl2 : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by linarith
  have hν0 : νr ≠ 0 := by
    rw [hνr]
    exact div_ne_zero (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hl2).ne' hl2.ne'
  have hreal : ∀ s : ℝ, (((ultrasphericalPolynomial lam k s).re : ℝ) : ℂ) =
      ultrasphericalPolynomial lam k s := ofReal_re_ultrasphericalPolynomial hn k
  set K : ℂ := 2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
    (Complex.Gamma (((n : ℂ) - 1) / 2) * ultrasphericalPolynomial lam k 1) with hK
  set h : ℂ := (2 : ℂ) ^ (1 - 2 * (((n - 2) / 2 : ℝ) : ℂ)) * Real.pi *
      Complex.Gamma (k + 2 * (((n - 2) / 2 : ℝ) : ℂ)) /
    ((k + (((n - 2) / 2 : ℝ) : ℂ)) * Complex.Gamma (((n - 2) / 2 : ℝ) : ℂ) ^ 2 *
      k.factorial) with hh
  have hconst := funkHecke_const hn k
  rw [← toSphere_real_univ_euclidean hn1, ← hlam, ← hK, ← hh, ← hσ, ← hA, ← hν] at hconst
  have hKh : K * h = (A / νr : ℝ) := by
    push_cast
    rw [← hconst, mul_div_cancel_right₀ _ (by exact_mod_cast hν0)]
  have horth : ∫ t : ℝ in (-1 : ℝ)..1, ultrasphericalPolynomial lam k t *
      ultrasphericalPolynomial lam k t * ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ) = h := by
    have := ultraspherical_orthogonality_dim hn k k
    simp only [↓reduceIte] at this
    exact this
  have hpc : Continuous fun s : ℝ => ultrasphericalPolynomial lam k s := by
    have hl : -1 / 2 < lam.re := by simp [hlam]; linarith
    simp_rw [← eval_gegenbauerPoly hl]
    exact (Polynomial.continuous _).comp continuous_ofReal
  refine ⟨fun S hS => ?_, ?_⟩
  · have hfh := funk_hecke_dimension hn k hpc.continuousOn S hS ξ
    rw [← hlam, ← hK, horth, hKh] at hfh
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, hreal]
    rw [hfh]
  · have hfh := funk_hecke_dimension hn 0 (f := fun s => ultrasphericalPolynomial lam k s *
      ultrasphericalPolynomial lam k s) (hpc.mul hpc).continuousOn (C 1)
      (isHarmonicHomogeneous_C n 1) ξ
    simp only [eval_C, Complex.ofReal_one, mul_one, ultrasphericalPolynomial_zero] at hfh
    rw [horth] at hfh
    have hK0 : 2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) / Complex.Gamma (((n : ℂ) - 1) / 2) =
        K * ultrasphericalPolynomial lam k 1 := by
      have hc1 : ultrasphericalPolynomial lam k 1 ≠ 0 := ultrasphericalPolynomial_one_ne_zero hn k
      rw [hK]; field_simp
    rw [hK0, mul_assoc, mul_comm (ultrasphericalPolynomial lam k 1), ← mul_assoc, hKh] at hfh
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, hreal]
    have h1 := hreal 1
    push_cast at h1
    rw [hfh, h1]

/-- **Addition theorem on the sphere of `ℝⁿ`**, `n ≥ 3`, for unit vectors, in real form:
`(ν/A) p(ξ·η) = ∑ S_m(ξ) S_m(η)` with `ν = (k+λ)/λ`, `p = C_k^{(λ)}`, `A = |S^{n-1}|`. The defect
`y ↦ (ν/A) p(ξ·y) - ∑ S_m(ξ) S_m(y)` has squared norm `(ν/A) p(1) - ∑ S_m(ξ)²`, whose
integral over `ξ` vanishes by the dimension formula. -/
theorem addition_sphere {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (S : Fin (harmonicHomogeneousDim n k) → MvPolynomial (Fin n) ℝ)
    (hS : ∀ m, IsHarmonicHomogeneous k (S m))
    (horth : ∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (k + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2) /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ *
        (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (∑ i, ξ.val i * η.val i : ℝ)).re =
      ∑ m, eval (fun i => ξ.val i) (S m) * eval (fun i => η.val i) (S m) := by
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere with hσ
  set A := σ.real univ with hA
  set ν : ℝ := (k + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2) with hν
  set c : ℝ := ν / A with hc
  set p : ℝ → ℝ := fun s => (ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k s).re with hp
  set a : Fin (harmonicHomogeneousDim n k) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun m y => eval (fun i => y.val i) (S m)
  set t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun ξ y => ∑ i, ξ.val i * y.val i with ht
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hA0 : 0 < A := by
    rw [hA, hσ, toSphere_real_univ_euclidean hn1]
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n / 2)
    positivity
  have hl2 : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by linarith
  have hν0 : 0 < ν := div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hl2) hl2
  have hp_cont : Continuous p := by
    have hl : -1 / 2 < (((n : ℂ) - 2) / 2).re := by simp; linarith
    have : (fun s : ℝ => ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k s) =
        fun s : ℝ => (gegenbauerPoly (((n : ℂ) - 2) / 2) k).eval (s : ℂ) := by
      funext s; rw [eval_gegenbauerPoly hl]
    exact Complex.continuous_re.comp (by
      rw [this]; exact (Polynomial.continuous _).comp continuous_ofReal)
  have ha_cont : ∀ m, Continuous (a m) := fun m =>
    (zonal_contDiff (S m)).continuous.comp continuous_subtype_val
  have ht_cont : ∀ ξ, Continuous (t ξ) := fun ξ => by simp only [ht]; fun_prop
  have hcinv : c * (A / ν) = 1 := by rw [hc]; field_simp
  have hN : (harmonicHomogeneousDim n k : ℝ) = ν * p 1 := by
    have h := harmonicHomogeneousDim_eq hn k
    have h1 := ofReal_re_ultrasphericalPolynomial hn k 1
    push_cast at h1
    rw [← h1] at h
    apply Complex.ofReal_injective
    push_cast [h, hν, hp]
    ring
  have hint : ∀ {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}, Continuous g →
      Integrable g σ := fun hg => hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hzero : ∀ {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}, Continuous g → 0 ≤ g →
      ∫ y, g y ∂σ = 0 → ∀ y, g y = 0 := by
    intro g hg h0 hi y
    have h1 := (integral_eq_zero_iff_of_nonneg h0 (hint hg)).mp hi
    exact congrFun ((Continuous.ae_eq_iff_eq σ hg continuous_const).mp h1) y
  -- Funk–Hecke inputs
  have h1 : ∀ m ξ, ∫ y, p (t ξ y) * a m y ∂σ = A / ν * a m ξ := fun m ξ =>
    (addition_inputs hn k ξ).1 (S m) (hS m)
  have h0 : ∀ ξ, ∫ y, p (t ξ y) * p (t ξ y) ∂σ = A / ν * p 1 := fun ξ =>
    (addition_inputs hn k ξ).2
  have hinner : ∀ m m', ∫ y, a m y * a m' y ∂σ = if m = m' then 1 else 0 := horth
  -- the squared defect
  set F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun ξ y => c * p (t ξ y) - ∑ m, a m ξ * a m y with hF
  have hF_cont : ∀ ξ, Continuous (F ξ) := fun ξ =>
    (continuous_const.mul (hp_cont.comp (ht_cont ξ))).sub
      (continuous_finsetSum _ fun m _ => continuous_const.mul (ha_cont m))
  have hQ : ∀ ξ, ∫ y, F ξ y ^ 2 ∂σ = c * p 1 - ∑ m, a m ξ ^ 2 := by
    intro ξ
    have hexp : ∀ y, F ξ y ^ 2 = c ^ 2 * (p (t ξ y) * p (t ξ y)) -
        ∑ m, (2 * c * a m ξ) * (p (t ξ y) * a m y) +
        ∑ m, ∑ m', (a m ξ * a m' ξ) * (a m y * a m' y) := by
      intro y
      simp only [hF]
      rw [sub_sq, sq (∑ m, a m ξ * a m y), Finset.sum_mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun m _ => ?_; ring
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_; ring
    simp_rw [hexp]
    have hi1 : Integrable (fun y => c ^ 2 * (p (t ξ y) * p (t ξ y))) σ :=
      hint (continuous_const.mul
        ((hp_cont.comp (ht_cont ξ)).mul (hp_cont.comp (ht_cont ξ))))
    have hi2 : ∀ m, Integrable (fun y => (2 * c * a m ξ) * (p (t ξ y) * a m y)) σ :=
      fun m => hint (continuous_const.mul ((hp_cont.comp (ht_cont ξ)).mul (ha_cont m)))
    have hi3 : ∀ m m', Integrable (fun y => (a m ξ * a m' ξ) * (a m y * a m' y)) σ :=
      fun m m' => hint (continuous_const.mul ((ha_cont m).mul (ha_cont m')))
    have hs2 : Integrable (fun y => ∑ m, (2 * c * a m ξ) * (p (t ξ y) * a m y)) σ :=
      integrable_finsetSum _ fun m _ => hi2 m
    have hs3 : Integrable (fun y => ∑ m, ∑ m', (a m ξ * a m' ξ) * (a m y * a m' y)) σ :=
      integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hi3 m m'
    have hs12 : Integrable (fun y => c ^ 2 * (p (t ξ y) * p (t ξ y)) -
        ∑ m, (2 * c * a m ξ) * (p (t ξ y) * a m y)) σ := hi1.sub hs2
    rw [integral_add hs12 hs3, integral_sub hi1 hs2,
      integral_finsetSum _ fun m _ => hi2 m,
      integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hi3 m m',
      integral_const_mul, h0]
    simp_rw [integral_finsetSum _ fun m' _ => hi3 _ m', integral_const_mul, h1, hinner]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have : ∀ m, 2 * c * a m ξ * (A / ν * a m ξ) = 2 * a m ξ ^ 2 := by
      intro m
      linear_combination (2 * a m ξ ^ 2) * hcinv
    simp_rw [this]
    rw [← Finset.mul_sum]
    simp only [← sq]
    linear_combination (c * p 1) * hcinv
  -- integrate over `ξ`
  set q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun ξ => c * p 1 - ∑ m, a m ξ ^ 2
    with hq
  have hq_cont : Continuous q :=
    continuous_const.sub (continuous_finsetSum _ fun m _ => (ha_cont m).pow 2)
  have hq0 : 0 ≤ q := fun ξ => by
    simp only [hq, Pi.zero_apply]
    rw [← hQ ξ]; exact integral_nonneg fun y => sq_nonneg _
  have hqint : ∫ ξ, q ξ ∂σ = 0 := by
    have hia : ∀ m, Integrable (fun ξ => a m ξ ^ 2) σ := fun m => hint ((ha_cont m).pow 2)
    rw [hq, integral_sub (integrable_const _) (integrable_finsetSum _ fun m _ => hia m),
      integral_finsetSum _ fun m _ => hia m, integral_const, smul_eq_mul]
    have : ∀ m, ∫ ξ, a m ξ ^ 2 ∂σ = 1 := by
      intro m
      have := hinner m m
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at this
      simpa only [sq] using this
    simp_rw [this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hN, ← hA, hc]
    field_simp
    ring
  have hqz := hzero hq_cont hq0 hqint ξ
  have hFz : ∫ y, F ξ y ^ 2 ∂σ = 0 := by rw [hQ ξ]; exact hqz
  have hF0 := hzero ((hF_cont ξ).pow 2) (fun y => sq_nonneg _) hFz η
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hF0
  simp only [hF, sub_eq_zero] at this
  exact this

end ZonalDimension
end ZonalDimension

/-- The addition formula for an orthonormal real harmonic basis in any dimension at least
three. Andrews–Askey–Roy, *Special Functions*, Theorem 9.6.3, p. 456.
The coefficient uses unnormalized surface area. -/
theorem spherical_addition_dimension {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (S : Fin (harmonicHomogeneousDim n k) → MvPolynomial (Fin n) ℝ)
    (hS : ∀ j, IsHarmonicHomogeneous k (S j))
    (horth : ∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0)
    (x y : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
    (∑ j, (eval x (S j) : ℂ) * (eval y (S j) : ℂ)) =
      (harmonicHomogeneousDim n k : ℂ) * Complex.Gamma ((n : ℂ) / 2) /
        (2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2)) *
        (DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k
          (∑ i, x i * y i : ℝ) /
        DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1) := by
  have hn1 : 1 ≤ n := by omega
  have hmain := ZonalDimension.addition_sphere hn k S hS horth
    ⟨_, ZonalDimension.toLp_mem_sphere hx⟩ ⟨_, ZonalDimension.toLp_mem_sphere hy⟩
  have hA : (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2) / Complex.Gamma ((n : ℂ) / 2) := by
    rw [toSphere_real_univ_euclidean hn1]
    push_cast
    rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
    push_cast; rfl
  have hc1 := ZonalDimension.ultrasphericalPolynomial_one_ne_zero hn k
  have hG : Complex.Gamma ((n : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
  rw [ZonalDimension.harmonicHomogeneousDim_eq hn k,
    ← ZonalDimension.ofReal_re_ultrasphericalPolynomial hn k (∑ i, x i * y i)]
  calc (∑ j, (eval x (S j) : ℂ) * (eval y (S j) : ℂ))
      = ((∑ j, eval x (S j) * eval y (S j) : ℝ) : ℂ) := by push_cast; rfl
    _ = _ := by
      rw [← hmain]
      push_cast
      rw [hA]
      field_simp

section ZonalGenerator

open Complex Metric Set DLMF.OrthogonalPolynomials

namespace ZonalDimension

open Matrix

/-- An orthonormal basis of the harmonic homogeneous polynomials of degree `k`, with the
expansion of every such polynomial in it. -/
theorem exists_orthonormal_harmonic {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ S : Fin (harmonicHomogeneousDim n k) → MvPolynomial (Fin n) ℝ,
      (∀ m, IsHarmonicHomogeneous k (S m)) ∧
      (∀ i j, sphericalHarmonicInner (S i) (S j) = if i = j then 1 else 0) ∧
      ∀ P, IsHarmonicHomogeneous k P → P = ∑ m, sphericalHarmonicInner P (S m) • S m := by
  set V := harmonicSubmodule (Fin n) ℝ k
  have hc (P : MvPolynomial (Fin n) ℝ) :
      Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => eval (fun i => x.val i) P :=
    (zonal_contDiff P).continuous.comp continuous_subtype_val
  have hi (P Q : MvPolynomial (Fin n) ℝ) : Integrable (fun x => eval (fun i => x.val i) P *
      eval (fun i => x.val i) Q) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    ((hc P).mul (hc Q)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ
    (fun P Q : V => sphericalHarmonicInner P.1 Q.1)
    (fun P P' Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_add, map_add, add_mul]
      exact integral_add (hi _ _) (hi _ _))
    (fun c P Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_smul, smul_eval, mul_assoc]
      exact integral_const_mul _ _)
    (fun P Q Q' => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_add, map_add, mul_add]
      exact integral_add (hi _ _) (hi _ _))
    (fun c P Q => by
      simp only [sphericalHarmonicInner_def, Submodule.coe_smul, smul_eval, mul_left_comm _ c]
      exact integral_const_mul _ _)
  have hB (P Q : V) : B P Q = sphericalHarmonicInner P.1 Q.1 := rfl
  have hsymm : LinearMap.IsSymm B := ⟨fun P Q => by
    simp only [hB, sphericalHarmonicInner_def, mul_comm, RingHom.id_apply]⟩
  have hpos (P : V) (hP : P ≠ 0) : 0 < B P P := by
    rw [hB, sphericalHarmonicInner_def]
    refine lt_of_le_of_ne (integral_nonneg fun x => mul_self_nonneg _) fun h0 => hP ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hi P.1 P.1)).mp
      h0.symm
    have h2 := (Continuous.ae_eq_iff_eq _ ((hc P.1).mul (hc P.1)) continuous_const).mp h1
    have hhom := (isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr P.2).1
    exact Subtype.ext (eq_zero_of_eval_sphere_eq_zero hn hhom fun x =>
      mul_self_eq_zero.mp (congrFun h2 x))
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hd (a : Fin (Module.finrank ℝ V)) : 0 < B (v a) (v a) := hpos _ (v.ne_zero a)
  let w : Fin (Module.finrank ℝ V) → V := fun a => (Real.sqrt (B (v a) (v a)))⁻¹ • v a
  have hw (a b) : B (w a) (w b) = if a = b then 1 else 0 := by
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd a).le, inv_mul_cancel₀ (hd a).ne']
    · rw [hv hab]; ring
  let e : Fin (harmonicHomogeneousDim n k) ≃ Fin (Module.finrank ℝ V) :=
    finCongr (harmonicHomogeneousDim_eq_finrank n k)
  refine ⟨fun m => (w (e m)).1, fun m =>
    isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr (w (e m)).2, fun i j => ?_, ?_⟩
  · rw [← hB, hw]; exact if_congr e.injective.eq_iff rfl rfl
  · intro P hP
    have hPV : P ∈ V := isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mp hP
    let p : V := ⟨P, hPV⟩
    have hrep (b) : B p (v b) = v.repr p b * B (v b) (v b) := by
      conv_lhs => rw [← v.sum_repr p]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b (fun a _ hab => by rw [hv hab, mul_zero]) (by simp)]
    have hsum : p = ∑ a, B p (w a) • w a := by
      conv_lhs => rw [← v.sum_repr p]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w, map_smul, smul_eq_mul, smul_smul, hrep]
      congr 1
      set s := Real.sqrt (B (v a) (v a))
      have h2 : s * s = B (v a) (v a) := Real.mul_self_sqrt (hd a).le
      have h0 : s ≠ 0 := (Real.sqrt_pos.mpr (hd a)).ne'
      rw [← h2]
      field_simp
    have := congrArg Subtype.val hsum
    simp only [p, Submodule.coe_sum, Submodule.coe_smul] at this
    conv_lhs => rw [this]
    rw [← e.sum_comp]
    rfl

/-- A Householder reflection maps a unit vector `u` to a unit vector `w` and fixes every vector
equidistant from them. -/
theorem exists_orthogonal_swap {n : ℕ} {u w : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A *ᵥ u = w ∧
      ∀ z, z ⬝ᵥ u = z ⬝ᵥ w → A *ᵥ z = z := by
  by_cases huw : u = w
  · exact ⟨1, one_mem _, by simp [huw], fun z _ => by simp⟩
  set v := u - w with hv
  have hvv : 0 < v ⬝ᵥ v := by
    rcases (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i) : 0 ≤ v ⬝ᵥ v).lt_or_eq
      with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)) huw
  set c := 2 / (v ⬝ᵥ v) with hc
  have hA (z : Fin n → ℝ) : (1 - c • vecMulVec v v) *ᵥ z = z - (c * (v ⬝ᵥ z)) • v := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  refine ⟨1 - c • vecMulVec v v, ?_, ?_, fun z hz => ?_⟩
  · rw [mem_orthogonalGroup_iff]
    have hT : (1 - c • vecMulVec v v)ᵀ = 1 - c • vecMulVec v v := by
      rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hMM : (c • vecMulVec v v) * (c • vecMulVec v v) = (c + c) • vecMulVec v v := by
      rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
      congr 1
      rw [hc]; field_simp; ring
    rw [hT, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hMM, add_smul]
    abel
  · rw [hA]
    have h1 : c * (v ⬝ᵥ u) = 1 := by
      have : v ⬝ᵥ v = 2 * (v ⬝ᵥ u) := by
        simp only [hv, sub_dotProduct, dotProduct_sub, hu, hw, dotProduct_comm w u]; ring
      rw [hc, this]; field_simp [(by linarith : v ⬝ᵥ u ≠ 0)]
    rw [h1, one_smul, hv, sub_sub_cancel]
  · have h0 : v ⬝ᵥ z = 0 := by
      simp only [hv, sub_dotProduct, dotProduct_comm u z, dotProduct_comm w z, hz, sub_self]
    rw [hA, h0, mul_zero, zero_smul, sub_zero]

/-- A point of the unit sphere has unit coordinate sum of squares. -/
theorem dotProduct_self_sphere {n : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (fun i => y.val i) ⬝ᵥ (fun i => y.val i) = 1 := by
  have h := norm_eq_of_mem_sphere y
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h

/-- A unit vector orthogonal to a given unit vector, in dimension at least two. -/
theorem exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n) {η : Fin n → ℝ} (hη : η ⬝ᵥ η = 1) :
    ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 ∧ η ⬝ᵥ e = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, η j * η j < 1 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : (n : ℝ) ≤ η ⬝ᵥ η := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
      simpa [dotProduct] using this
    rw [hη] at this
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set e' := Pi.single j 1 - η j • η
  have h1 : η ⬝ᵥ e' = 0 := by simp [e', dotProduct_sub, dotProduct_smul, hη]
  have h2 : e' ⬝ᵥ e' = 1 - η j * η j := by
    simp [e', sub_dotProduct, dotProduct_sub, dotProduct_smul, hη]
  have h3 : 0 < e' ⬝ᵥ e' := by rw [h2]; linarith
  refine ⟨(Real.sqrt (e' ⬝ᵥ e'))⁻¹ • e', ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  · rw [dotProduct_smul, h1, smul_zero]

end ZonalDimension

open Matrix in
/-- Zonal harmonics invariant under the stabilizer of a unit vector form a line.
Andrews–Askey–Roy, *Special Functions*, Lemma 9.6.1, p. 454.
Invariance is polynomial invariance, including all radii. -/
theorem exists_zonal_generator {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (η : Fin n → ℝ) (hη : ∑ i, η i ^ 2 = 1) :
    ∃ Z : MvPolynomial (Fin n) ℝ, IsHarmonicHomogeneous k Z ∧ Z ≠ 0 ∧
      (∀ (A : Matrix.orthogonalGroup (Fin n) ℝ),
        (A : Matrix (Fin n) (Fin n) ℝ).mulVec η = η →
        ∀ x : Fin n → ℝ, eval ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x) Z = eval x Z) ∧
      ∀ P : MvPolynomial (Fin n) ℝ, IsHarmonicHomogeneous k P →
        (∀ (A : Matrix.orthogonalGroup (Fin n) ℝ),
          (A : Matrix (Fin n) (Fin n) ℝ).mulVec η = η →
          ∀ x : Fin n → ℝ, eval ((A : Matrix (Fin n) (Fin n) ℝ).mulVec x) P = eval x P) →
        ∃ c : ℝ, P = c • Z := by
  have hn1 : 1 ≤ n := by omega
  have hη' : η ⬝ᵥ η = 1 := by simpa [dotProduct, sq] using hη
  obtain ⟨S, hS, horth, hexp⟩ := ZonalDimension.exists_orthonormal_harmonic hn1 k
  have hadd := spherical_addition_dimension hn k S hS horth
  set Z := ∑ m, eval η (S m) • S m with hZ
  have hZev (x : Fin n → ℝ) : eval x Z = ∑ m, eval η (S m) * eval x (S m) := by
    simp [hZ, map_sum, smul_eval]
  have hZh : IsHarmonicHomogeneous k Z := isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mpr
    (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (isHarmonicHomogeneous_iff_mem_harmonicSubmodule.mp (hS m)))
  have hsq (x : Fin n → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
  have hZunit (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) : (eval x Z : ℂ) =
      (harmonicHomogeneousDim n k : ℂ) * Complex.Gamma ((n : ℂ) / 2) /
        (2 * (Real.pi : ℂ) ^ ((n : ℂ) / 2)) *
        (DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k (η ⬝ᵥ x : ℝ) /
        DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1) := by
    rw [hZev]; push_cast; exact hadd η x hη (by rwa [hsq])
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 := ZonalDimension.ultrasphericalPolynomial_one_ne_zero hn k
  refine ⟨Z, hZh, fun h0 => ?_, fun A hAη x => ?_, fun P hP hPinv => ?_⟩
  · have h := hZunit η hη'
    rw [h0, map_zero, hη', Complex.ofReal_one, div_self hc1, mul_one, Complex.ofReal_zero,
      ZonalDimension.harmonicHomogeneousDim_eq hn k] at h
    have hl : (((n : ℂ) - 2) / 2) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hkl : ((k : ℂ) + ((n : ℂ) - 2) / 2) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hG : Complex.Gamma ((n : ℂ) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hπ : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hkl hl) hc1) hG)
      (mul_ne_zero two_ne_zero hπ)) h.symm
  · obtain ⟨A, hA⟩ := A
    change A *ᵥ η = η at hAη
    change eval (A *ᵥ x) Z = eval x Z
    have hvec (w : Fin n → ℝ) : (A *ᵥ w) ᵥ* A = w := by
      rw [← vecMul_transpose, vecMul_vecMul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA,
        vecMul_one]
    have hdot (w w' : Fin n → ℝ) : (A *ᵥ w) ⬝ᵥ (A *ᵥ w') = w ⬝ᵥ w' := by
      rw [dotProduct_mulVec, hvec]
    have hηA (w : Fin n → ℝ) : η ⬝ᵥ (A *ᵥ w) = η ⬝ᵥ w := by
      rw [← hAη, hdot, hAη]
    by_cases hx0 : x = 0
    · rw [hx0, mulVec_zero]
    have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (fun h => hx0 (dotProduct_self_eq_zero.mp h.symm))
    set r := Real.sqrt (x ⬝ᵥ x)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr hxx).ne'
    set u := r⁻¹ • x
    have hu : u ⬝ᵥ u = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hxx.le, inv_mul_cancel₀ hxx.ne']
    have hxu : x = r • u := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [hxu, mulVec_smul, hZh.1.eval_smul, hZh.1.eval_smul]
    congr 1
    apply Complex.ofReal_injective
    rw [hZunit _ ((hdot u u).trans hu), hZunit u hu, hηA]
  · have hPinv' : ∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A *ᵥ η = η →
        ∀ x, eval (A *ᵥ x) P = eval x P := fun A hA hAη x => hPinv ⟨A, hA⟩ hAη x
    obtain ⟨e, he, hηe⟩ := ZonalDimension.exists_unit_orthogonal (by omega) hη'
    set f : ℝ → ℝ := fun t => eval (t • η + Real.sqrt (1 - t ^ 2) • e) P with hfdef
    have hf (y : Fin n → ℝ) (hy : y ⬝ᵥ y = 1) : eval y P = f (η ⬝ᵥ y) := by
      set t := η ⬝ᵥ y
      set d := y - t • η
      have hdd : d ⬝ᵥ d = 1 - t ^ 2 := by
        simp only [d, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hy, hη',
          smul_eq_mul, dotProduct_comm y η, t]
        ring
      by_cases hd : d = 0
      · rw [hd, dotProduct_zero] at hdd
        rw [hfdef]; dsimp only
        rw [← hdd, Real.sqrt_zero, zero_smul, add_zero, ← sub_eq_zero.mp hd]
      have hdd0 : 0 < d ⬝ᵥ d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (fun h => hd (dotProduct_self_eq_zero.mp h.symm))
      set s := Real.sqrt (d ⬝ᵥ d)
      have hs : s ≠ 0 := (Real.sqrt_pos.mpr hdd0).ne'
      have hu : (s⁻¹ • d) ⬝ᵥ (s⁻¹ • d) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hdd0.le, inv_mul_cancel₀ hdd0.ne']
      obtain ⟨A, hA, hAu, hAfix⟩ := ZonalDimension.exists_orthogonal_swap hu he
      have hηd : η ⬝ᵥ (s⁻¹ • d) = 0 := by
        simp only [dotProduct_smul, d, dotProduct_sub, hη', t, smul_eq_mul]; ring
      have hAη := hAfix η (by rw [hηd, hηe])
      have hy' : y = t • η + s • (s⁻¹ • d) := by
        rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; simp [d]
      rw [← hPinv' A hA hAη y, hy', mulVec_add, mulVec_smul, mulVec_smul, hAη, hAu, hfdef]
      dsimp only
      rw [show s = Real.sqrt (1 - t ^ 2) by rw [← hdd]]
    have hfc : Continuous f := (MvPolynomial.continuous_eval P).comp (by fun_prop)
    set K := (2 * (Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) /
        (Complex.Gamma (((n : ℂ) - 1) / 2) *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k 1)) *
        (∫ t : ℝ in (-1 : ℝ)..1, (f t : ℂ) *
          DLMF.OrthogonalPolynomials.ultrasphericalPolynomial (((n : ℂ) - 2) / 2) k t *
          ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) : ℝ))
    have hinner (m) : sphericalHarmonicInner P (S m) = K.re * eval η (S m) := by
      have hfh := funk_hecke_dimension hn k (f := fun t => (f t : ℂ))
        (Complex.continuous_ofReal.comp hfc).continuousOn (S m) (hS m)
        ⟨_, ZonalDimension.toLp_mem_sphere hη⟩
      have h1 : sphericalHarmonicInner P (S m) =
          ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f (∑ i, η i * y.val i) * eval (fun i => y.val i) (S m)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
        rw [sphericalHarmonicInner_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
          simp only; rw [hf _ (ZonalDimension.dotProduct_self_sphere y)]; rfl)
      rw [h1]
      have h2 := congrArg Complex.re hfh
      simp_rw [← Complex.ofReal_mul] at h2
      rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_mul_ofReal] at h2
      exact h2
    refine ⟨K.re, ?_⟩
    conv_lhs => rw [hexp P hP]
    simp only [hinner, hZ, Finset.smul_sum, smul_smul]

end ZonalGenerator
end DLMF.SphericalHarmonics
